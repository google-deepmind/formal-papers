module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeAlgebra
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeAlgebraBridge
public import PaperLib.Combinatorics.SimplePolytope.FaceVector
public import PaperLib.Combinatorics.SimplePolytope.Homeomorph
public import PaperLib.Combinatorics.SimplePolytope.NormalFan

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Exact Hilbert Function Equals Combinatorial `h`-Vector for Simple Polytopes

This module proves that McMullen's polytope algebra `A^*(T)` has Hilbert function equal to the
combinatorial `h`-vector in every degree for every compact simple geometric `H`-polytope of
dimension `n ≥ 2`.

By dimension induction on facet differentiation, the mixed vertex derivative of `T.volumePoly` is
strictly positive at every vertex `I ∈ T.vertices`. Choosing a generic linear functional `c`
separating vertices and non-orthogonal to all vertex edge rays partitions each vertex `I` into
descending and ascending active facets `downFacets` and `upFacets`. The down-facet monomial
classes of degree `k` are linearly independent by triangularity of the Poincaré pairing against
up-facet classes, and span `A^k(T)` by downward induction on `⟪v_I, c⟫` using translation and
Stanley--Reisner relations. Comparing this explicit basis count with the Morse-theoretic `h`-vector
count yields `H(A^*(T_P), k) = h_k(P)` for all `k ≤ n`.

All proofs use standard Lean axioms only.
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.Convex
open PaperLib _root_.Convex

namespace SimplePolytopeType
open _root_.Convex.SimplePolytopeType
/-! ### Part 1: Strict positivity of vertex mixed derivatives -/

section VertexDerivativePositivity

private lemma degree_eq_of_isHomogeneous {N d : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous d) {α : Fin N →₀ ℕ} (hα : P.coeff α ≠ 0) : α.degree = d := by
  rw [Finsupp.degree_eq_weight_one]; exact hP hα

private lemma eq_C_constantCoeff_of_isHomogeneous_zero {N : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous 0) : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
  ext α
  by_cases hα : α = 0
  · subst hα; simp [MvPolynomial.constantCoeff_eq]
  · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    by_contra hne
    have hdeg := degree_eq_of_isHomogeneous hP hne
    refine hα (Finsupp.ext fun i ↦ ?_)
    have hle : α i ≤ α.degree := by
      rw [Finsupp.degree_apply]
      by_cases hi : i ∈ α.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    simp only [FunLike.coe_zero, Pi.zero_apply]; omega

private lemma pderiv_aeval_poly {M N : ℕ} (f : Fin M → MvPolynomial (Fin N) ℝ)
    (Q : MvPolynomial (Fin M) ℝ) (j : Fin N) :
    MvPolynomial.pderiv j (MvPolynomial.aeval f Q) =
      ∑ k : Fin M, MvPolynomial.pderiv j (f k) * MvPolynomial.aeval f (MvPolynomial.pderiv k Q)
        := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [map_add, mul_add, Finset.sum_add_distrib, hP, hQ]
  | mul_X P m hP =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hP]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      MvPolynomial.aeval_X, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hdelta : ∑ k : Fin M, MvPolynomial.pderiv j (f k) * (MvPolynomial.aeval f P *
        MvPolynomial.aeval f (if m = k then (1 : MvPolynomial (Fin M) ℝ) else 0)) =
        MvPolynomial.aeval f P * MvPolynomial.pderiv j (f m) := by
      rw [Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro k _ hkm; simp [hkm.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hdelta]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma pderiv_aeval_facetHeightMap_eq {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (i j : Fin N) (hji : j ≠ i) (hj : j ∈ T.neighborFinset i)
    (Q : MvPolynomial (Fin (T.neighborCount i)) ℝ) :
    let k₀ := (T.neighborEquiv i).symm ⟨j, hj⟩
    MvPolynomial.pderiv j (MvPolynomial.aeval (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k) Q)
      = (T.facetNormalScale i k₀)⁻¹ •
        MvPolynomial.aeval (fun m ↦ linearFormOfLM (T.facetHeightMap hn i) m)
          (MvPolynomial.pderiv k₀ Q) := by
  intro k₀; rw [pderiv_aeval_poly]
  have hp : ∀ k : Fin (T.neighborCount i),
      MvPolynomial.pderiv j (linearFormOfLM (T.facetHeightMap hn i) k) =
        if T.neighborIdx i k = j then MvPolynomial.C (T.facetNormalScale i k)⁻¹ else 0 :=
    fun k ↦ by
      rw [pderiv_linearFormOfLM, facetHeightMap_apply, Pi.single_eq_of_ne hji.symm, zero_mul,
        sub_zero]
      by_cases hkj : T.neighborIdx i k = j <;> simp [hkj]
  simp_rw [hp]; rw [Finset.sum_eq_single k₀]
  · have hk₀ : T.neighborIdx i k₀ = j := T.neighborIdx_symm_apply i ⟨j, hj⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk₀ h), ← MvPolynomial.smul_eq_C_mul]
  · intro k _ hkk₀
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (T.neighborIdx_injective i
      (h.trans (T.neighborIdx_symm_apply i ⟨j, hj⟩).symm)) hkk₀), zero_mul]
  · intro h; exact absurd (Finset.mem_univ k₀) h

private lemma polyDiffOp_prod_X_aeval_facetHeightMap {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) (i : Fin N) (A : Finset (Fin N)) (hA_ne : ∀ j ∈ A, j ≠ i)
    (hA_nb : ∀ j ∈ A, j ∈ T.neighborFinset i) (Q : MvPolynomial (Fin (T.neighborCount i)) ℝ) :
    ∃ c : ℝ, 0 < c ∧
      polyDiffOp (∏ j ∈ A, MvPolynomial.X j)
        (MvPolynomial.aeval (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k) Q) =
      c • MvPolynomial.aeval (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k)
        (polyDiffOp (∏ j ∈ A.attach,
          MvPolynomial.X ((T.neighborEquiv i).symm ⟨j.val, hA_nb j.val j.property⟩)) Q) := by
  classical
  induction A using Finset.induction generalizing Q with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert j A hjA ih =>
    have hji := hA_ne j (Finset.mem_insert_self j A)
    have hj_nb := hA_nb j (Finset.mem_insert_self j A)
    let k₀ := (T.neighborEquiv i).symm ⟨j, hj_nb⟩
    have hA_nb' : ∀ a ∈ A, a ∈ T.neighborFinset i := fun a ha ↦
      hA_nb a (Finset.mem_insert_of_mem ha)
    obtain ⟨c, hc_pos, hc⟩ := ih (fun a ha ↦ hA_ne a (Finset.mem_insert_of_mem ha)) hA_nb'
      (MvPolynomial.pderiv k₀ Q)
    refine ⟨(T.facetNormalScale i k₀)⁻¹ * c,
      mul_pos (inv_pos.mpr (T.facetNormalScale_pos i k₀)) hc_pos, ?_⟩
    rw [Finset.prod_insert hjA, mul_comm, map_mul, mul_apply_eq_comp, polyDiffOp_X]
    change polyDiffOp (∏ a ∈ A, MvPolynomial.X a) (MvPolynomial.pderiv j
      (MvPolynomial.aeval (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k) Q)) = _
    rw [pderiv_aeval_facetHeightMap_eq T hn i j hji hj_nb Q, map_smul, hc, smul_smul]; congr 2
    let g : Fin N → MvPolynomial (Fin (T.neighborCount i)) ℝ := fun a ↦
      if ha : a ∈ T.neighborFinset i then MvPolynomial.X ((T.neighborEquiv i).symm ⟨a, ha⟩) else 1
    have hattach : ∀ (B : Finset (Fin N)) (hB : ∀ a ∈ B, a ∈ T.neighborFinset i),
        (∏ x ∈ B.attach, (MvPolynomial.X ((T.neighborEquiv i).symm ⟨x.val, hB x.val x.property⟩) :
          MvPolynomial (Fin (T.neighborCount i)) ℝ)) = ∏ a ∈ B, g a := fun B hB ↦ by
      rw [← Finset.prod_attach B g]; exact Finset.prod_congr rfl fun x _ ↦ by simp [g, hB x.val
          x.property]
    have hprod_eq : (∏ x ∈ (insert j A).attach,
          (MvPolynomial.X ((T.neighborEquiv i).symm ⟨x.val, hA_nb x.val x.property⟩) :
            MvPolynomial (Fin (T.neighborCount i)) ℝ)) =
        (∏ x ∈ A.attach, MvPolynomial.X
            ((T.neighborEquiv i).symm ⟨x.val, hA_nb' x.val x.property⟩)) *
          MvPolynomial.X k₀ := by
      rw [hattach _ hA_nb, hattach _ hA_nb', Finset.prod_insert hjA, mul_comm]; simp [g, hj_nb, k₀]
    rw [hprod_eq, map_mul, mul_apply_eq_comp, polyDiffOp_X]; rfl

private lemma image_erase_mem_facetType_vertices {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) (hne : T.cone.Nonempty) {I : Finset (Fin N)} (hI : I ∈ T.vertices)
    {i : Fin N} (hi : i ∈ I) (hnb : ∀ j ∈ I.erase i, j ∈ T.neighborFinset i) :
    (I.erase i).attach.image (fun j ↦ (T.neighborEquiv i).symm ⟨j.val, hnb j.val j.property⟩) ∈
      (T.facetType hn i).vertices := by
  classical
  obtain ⟨h, hh⟩ := hne; let T' := T.facetType hn i; let h' := T.facetHeightMap hn i h
  have hh' : h' ∈ T'.cone := T.facetHeightMap_mem_cone hn i hh
  let K : Finset (Fin (T.neighborCount i)) :=
    (I.erase i).attach.image (fun j ↦ (T.neighborEquiv i).symm ⟨j.val, hnb j.val j.property⟩)
  have hx_facet : T.vertexPoint I h ∈ facetSet T.normals h i :=
    ⟨T.vertexPoint_mem_halfspacePolytope hh hI, T.inner_vertexPoint_eq hI h hi⟩
  rw [← T.facetEmbed_image_halfspacePolytope hn i hh] at hx_facet
  obtain ⟨y, hy_mem, hy_eq⟩ := hx_facet
  have hy_tight : ∀ k ∈ K, ⟪y, T'.normals k⟫ = h' k := fun k hk ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    have hdiff := T.inner_facetEmbed_neighborIdx hn i h y
      ((T.neighborEquiv i).symm ⟨j.val, hnb j.val j.property⟩)
    rw [hy_eq, T.neighborIdx_symm_apply, T.inner_vertexPoint_eq hI h
        (Finset.mem_erase.mp j.property).2,
      sub_self] at hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left
      (T.facetNormalScale_pos i ((T.neighborEquiv i).symm ⟨j.val, hnb j.val j.property⟩)).ne')
  have hy_hull : y ∈ convexHull ℝ ((fun J ↦ T'.vertexPoint J h') ''
      (T'.vertices : Set (Finset (Fin (T.neighborCount i))))) := hh'.2.1 ▸ hy_mem
  rw [← Finset.coe_image, Finset.convexHull_eq] at hy_hull
  obtain ⟨w, hw0, hw1, hcm⟩ := hy_hull
  have hex : ∃ z ∈ T'.vertices.image (fun J ↦ T'.vertexPoint J h'), w z ≠ 0 := by
    by_contra hall; push Not at hall; have h0 := Finset.sum_eq_zero hall; linarith
  obtain ⟨z, hz_mem, hwz⟩ := hex; obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hz_mem
  have hKJ : K ⊆ J := fun k hk ↦
    T'.mem_vertex_of_centerMass_tight hh' hw0 hw1 hJ hwz (by rw [hcm]; exact hy_tight k hk)
  have hK_card : K.card = n - 1 := by
    rw [Finset.card_image_of_injective _ fun a b hab ↦ Subtype.ext <| by
      simpa only [neighborIdx_symm_apply] using congrArg (fun k ↦ T.neighborIdx i k) hab,
      Finset.card_attach, Finset.card_erase_of_mem hi, T.card_vertex I hI]
  have hEq := Finset.eq_of_subset_of_card_le hKJ (by rw [T'.card_vertex J hJ, hK_card])
  change K ∈ T'.vertices; rw [hEq]; exact hJ

/-- For every simple polytope type `T` of dimension `n ≥ 1` with nonempty realization cone and
every vertex `I ∈ T.vertices`, the mixed vertex derivative of `T.volumePoly` is strictly
positive. -/
theorem constantCoeff_polyDiffOp_prod_X_vertex_pos :
    ∀ {n N : ℕ} (T : SimplePolytopeType n N), 1 ≤ n → T.cone.Nonempty →
      ∀ {I : Finset (Fin N)}, I ∈ T.vertices →
        0 < MvPolynomial.constantCoeff (polyDiffOp (∏ i ∈ I, MvPolynomial.X i) (volumePoly T))
  | 0, _, _, hn, _, _, _ => by omega
  | 1, N, T, _, _, I, hI => by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (T.card_vertex I hI)
    rw [Finset.prod_singleton, polyDiffOp_X, volumePoly_one]
    change 0 < MvPolynomial.constantCoeff (MvPolynomial.pderiv i (∑ j : Fin N, MvPolynomial.X j))
    rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [MvPolynomial.pderiv_X_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  | m + 2, N, T, _, hne, I, hI => by
    classical
    have hn : 2 ≤ m + 2 := Nat.le_add_left 2 m
    obtain ⟨i, hiI⟩ := Finset.card_pos.mp (by rw [T.card_vertex I hI]; omega : 0 < I.card)
    let I' := I.erase i
    have hprod_split : ∏ j ∈ I, (MvPolynomial.X j : MvPolynomial (Fin N) ℝ) =
        (∏ j ∈ I', MvPolynomial.X j) * MvPolynomial.X i := by
      rw [mul_comm, ← Finset.mul_prod_erase I _ hiI]
    rw [hprod_split, map_mul, mul_apply_eq_comp, polyDiffOp_X]
    change 0 < MvPolynomial.constantCoeff
      (polyDiffOp (∏ j ∈ I', MvPolynomial.X j) (MvPolynomial.pderiv i (volumePoly T)))
    rw [(pderiv_volumePoly T) hn hne i]
    have hnb : ∀ j ∈ I', j ∈ T.neighborFinset i := fun j hj ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, (Finset.mem_erase.mp hj).1, I, hI, hiI, (Finset.mem_erase.mp hj).2⟩
    obtain ⟨c, hc_pos, hc⟩ := polyDiffOp_prod_X_aeval_facetHeightMap T hn i I'
      (fun j hj ↦ (Finset.mem_erase.mp hj).1) hnb (volumePoly (T.facetType hn i))
    rw [hc]
    let K : Finset (Fin (T.neighborCount i)) :=
      I'.attach.image (fun j ↦ (T.neighborEquiv i).symm ⟨j.val, hnb j.val j.property⟩)
    have hK_prod :
        (∏ j ∈ I'.attach, (MvPolynomial.X ((T.neighborEquiv i).symm ⟨j.val, hnb j.val j.property⟩) :
          MvPolynomial (Fin (T.neighborCount i)) ℝ)) = ∏ k ∈ K, MvPolynomial.X k := by
      symm; refine Finset.prod_image fun a _ b _ hab ↦ Subtype.ext ?_
      simpa only [neighborIdx_symm_apply] using congrArg (fun k ↦ T.neighborIdx i k) hab
    rw [hK_prod]
    have hK_mem := image_erase_mem_facetType_vertices T hn hne hI hiI hnb
    have hfac_hne : (T.facetType hn i).cone.Nonempty :=
      let ⟨h, hh⟩ := hne; ⟨T.facetHeightMap hn i h, T.facetHeightMap_mem_cone hn i hh⟩
    let Q := polyDiffOp (∏ k ∈ K, MvPolynomial.X k) (volumePoly (T.facetType hn i))
    have hQ_pos := constantCoeff_polyDiffOp_prod_X_vertex_pos (T.facetType hn i) (by omega)
      hfac_hne hK_mem
    have hK_hom : (∏ k ∈ K, (MvPolynomial.X k : MvPolynomial _ ℝ)).IsHomogeneous (m + 1) := by
      simpa [(T.facetType hn i).card_vertex K hK_mem] using MvPolynomial.IsHomogeneous.prod K
        (fun k ↦ MvPolynomial.X k) (fun _ ↦ 1) (fun k _ ↦ MvPolynomial.isHomogeneous_X ℝ k)
    have hQ_C : Q = MvPolynomial.C (MvPolynomial.constantCoeff Q) :=
      eq_C_constantCoeff_of_isHomogeneous_zero <| by
        simpa using isHomogeneous_polyDiffOp hK_hom (isHomogeneous_volumePoly (T.facetType hn i))
          le_rfl
    change 0 < MvPolynomial.constantCoeff
      (c • MvPolynomial.aeval (fun k ↦ linearFormOfLM (T.facetHeightMap hn i) k) Q)
    rw [hQ_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_C]
    exact mul_pos hc_pos hQ_pos

end VertexDerivativePositivity

/-! ### Part 2: Generic linear functionals and down/up facet partitions -/

section GenericFunctional

/-- A linear functional `c` is generic for `(T, h)` if it separates all vertex points
`T.vertexPoint I h` and is non-orthogonal to every edge ray at every vertex. -/
@[expose] def IsGenericFunctional {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ I ∈ T.vertices, ∀ J ∈ T.vertices, I ≠ J → ⟪T.vertexPoint I h, c⟫ ≠ ⟪T.vertexPoint J h, c⟫) ∧
  (∀ I (hI : I ∈ T.vertices) (i : Fin N) (hi : i ∈ I),
    ⟪(T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ ≠ 0)

theorem isGenericFunctional_def {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    (IsGenericFunctional T) h c =
      ((∀ I ∈ T.vertices, ∀ J ∈ T.vertices, I ≠ J →
        ⟪T.vertexPoint I h, c⟫ ≠ ⟪T.vertexPoint J h, c⟫) ∧
      (∀ I (hI : I ∈ T.vertices) (i : Fin N) (hi : i ∈ I),
        ⟪(T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ ≠ 0)) := rfl

theorem isGenericFunctional_iff {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    (IsGenericFunctional T) h c ↔
      (∀ I ∈ T.vertices, ∀ J ∈ T.vertices, I ≠ J →
        ⟪T.vertexPoint I h, c⟫ ≠ ⟪T.vertexPoint J h, c⟫) ∧
      (∀ I (hI : I ∈ T.vertices) (i : Fin N) (hi : i ∈ I),
        ⟪(T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ ≠ 0) := Iff.rfl

/-- The descending active facets at vertex `I ∈ T.vertices` with respect to `c`: facets `i ∈ I`
whose incident edge ray `d_i` pointing into the polytope satisfies `⟪d_i, c⟫ < 0`. -/
noncomputable def downFacets {n N : ℕ} (T : SimplePolytopeType n N)
    (c : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin N)} (hI : I ∈ T.vertices) : Finset (Fin N) :=
  @Finset.filter _ (fun i ↦
    if hi : i ∈ I then ⟪(T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ < 0 else False)
    (Classical.decPred _) I

/-- The ascending active facets at vertex `I ∈ T.vertices` with respect to `c`: facets `i ∈ I`
whose incident edge ray `d_i` pointing into the polytope satisfies `0 < ⟪d_i, c⟫`. -/
noncomputable def upFacets {n N : ℕ} (T : SimplePolytopeType n N)
    (c : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin N)} (hI : I ∈ T.vertices) : Finset (Fin N) :=
  @Finset.filter _ (fun i ↦
    if hi : i ∈ I then 0 < ⟪(T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ else False)
    (Classical.decPred _) I

theorem mem_downFacets_iff {n N : ℕ} (T : SimplePolytopeType n N)
    (c : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin N)} (hI : I ∈ T.vertices) {i : Fin N} :
    i ∈ (downFacets T) c hI ↔
      ∃ hi : i ∈ I, ⟪(T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ < 0 := by
  simp only [downFacets, Finset.mem_filter]
  exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨hi, by simpa only [hi, ↓reduceDIte] using hlt⟩,
    fun ⟨hi, hlt⟩ ↦ ⟨hi, by simpa only [hi, ↓reduceDIte] using hlt⟩⟩

theorem mem_upFacets_iff {n N : ℕ} (T : SimplePolytopeType n N)
    (c : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin N)} (hI : I ∈ T.vertices) {i : Fin N} :
    i ∈ (upFacets T) c hI ↔
      ∃ hi : i ∈ I, 0 < ⟪(T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ := by
  simp only [upFacets, Finset.mem_filter]
  exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨hi, by simpa only [hi, ↓reduceDIte] using hlt⟩,
    fun ⟨hi, hlt⟩ ↦ ⟨hi, by simpa only [hi, ↓reduceDIte] using hlt⟩⟩

@[simp]
theorem downFacets_zero {n N : ℕ} (T : SimplePolytopeType n N)
    {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    (downFacets T) 0 hI = ∅ := by
  ext i
  simp [mem_downFacets_iff]

@[simp]
theorem upFacets_zero {n N : ℕ} (T : SimplePolytopeType n N)
    {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    (upFacets T) 0 hI = ∅ := by
  ext i
  simp [mem_upFacets_iff]

@[simp]
theorem downFacets_neg {n N : ℕ} (T : SimplePolytopeType n N)
    (c : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    (downFacets T) (-c) hI = (upFacets T) c hI := by
  ext i
  simp [mem_downFacets_iff, mem_upFacets_iff, inner_neg_right]

@[simp]
theorem upFacets_neg {n N : ℕ} (T : SimplePolytopeType n N)
    (c : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    (upFacets T) (-c) hI = (downFacets T) c hI := by
  ext i
  simp [mem_downFacets_iff, mem_upFacets_iff, inner_neg_right]

theorem downFacets_subset {n N : ℕ} (T : SimplePolytopeType n N)
    (c : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    (downFacets T) c hI ⊆ I := fun _ hi ↦ ((mem_downFacets_iff T) c hI).mp hi |>.1

theorem upFacets_subset {n N : ℕ} (T : SimplePolytopeType n N)
    (c : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    (upFacets T) c hI ⊆ I := fun _ hi ↦ ((mem_upFacets_iff T) c hI).mp hi |>.1

theorem disjoint_downFacets_upFacets {n N : ℕ} (T : SimplePolytopeType n N)
    (c : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    Disjoint ((downFacets T) c hI) ((upFacets T) c hI) :=
  Finset.disjoint_left.mpr fun _ hd hu ↦
    lt_asymm (((mem_downFacets_iff T) c hI).mp hd).2 (((mem_upFacets_iff T) c hI).mp hu).2

theorem downFacets_union_upFacets {n N : ℕ} (T : SimplePolytopeType n N) {h : Fin N → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} (hc : (IsGenericFunctional T) h c)
    {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    (downFacets T) c hI ∪ (upFacets T) c hI = I := by
  ext i; simp only [Finset.mem_union, mem_downFacets_iff, mem_upFacets_iff]
  refine ⟨fun h0 ↦ h0.elim (fun x ↦ x.1) (fun x ↦ x.1), fun hi ↦ ?_⟩
  rcases lt_or_gt_of_ne (hc.2 I hI i hi) with hlt | hgt
  · exact Or.inl ⟨hi, hlt⟩
  · exact Or.inr ⟨hi, hgt⟩

theorem card_downFacets_add_card_upFacets {n N : ℕ} (T : SimplePolytopeType n N) {h : Fin N → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} (hc : (IsGenericFunctional T) h c)
    {I : Finset (Fin N)} (hI : I ∈ T.vertices) :
    ((downFacets T) c hI).card + ((upFacets T) c hI).card = n := by
  rw [← Finset.card_union_of_disjoint ((disjoint_downFacets_upFacets T) c hI),
    (downFacets_union_upFacets T) hc hI, T.card_vertex I hI]

private lemma exists_forall_inner_ne_zero {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (h0 : ∀ v ∈ S, v ≠ 0) : ∃ c : EuclideanSpace ℝ (Fin n), ∀ v ∈ S, ⟪v, c⟫ ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert w s _ ih =>
    obtain ⟨c, hc⟩ := ih fun v hv ↦ h0 v (Finset.mem_insert_of_mem hv)
    by_cases hwc : ⟪w, c⟫ ≠ 0
    · exact ⟨c, fun v hv ↦ (Finset.mem_insert.mp hv).elim (fun h ↦ h ▸ hwc) (hc v)⟩
    · push Not at hwc
      have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr (h0 w (Finset.mem_insert_self w s))
      let B : Finset ℝ := (s.filter fun v ↦ ⟪v, w⟫ ≠ 0).image fun v ↦ -⟪v, c⟫ / ⟪v, w⟫
      let t' : ℝ := if hB : B.Nonempty then max 0 (B.max' hB) + 1 else 1
      have ht'_ne : t' ≠ 0 := by
        dsimp only [t']; split_ifs with hB
        · linarith [le_max_left 0 (B.max' hB)]
        · exact one_ne_zero
      have ht'_not : t' ∉ B := by
        by_cases hB : B.Nonempty
        · intro hm; simp only [t', hB, ↓reduceDIte] at hm
          linarith [Finset.le_max' B _ hm, le_max_right 0 (B.max' hB)]
        · exact fun hm ↦ hB ⟨t', hm⟩
      refine ⟨c + t' • w, fun v hv ↦ ?_⟩
      rw [inner_add_right, real_inner_smul_right]
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · rw [hwc, zero_add]; exact mul_ne_zero ht'_ne hww.ne'
      · by_cases hvw : ⟪v, w⟫ = 0
        · rw [hvw, mul_zero, add_zero]; exact hc v hvs
        · exact fun hsum ↦ ht'_not (Finset.mem_image.mpr
            ⟨v, Finset.mem_filter.mpr ⟨hvs, hvw⟩, by field_simp; linarith⟩)

/-- Every realization `h ∈ T.cone` of a simple polytope type admits a generic linear functional. -/
theorem exists_isGenericFunctional {n N : ℕ} (T : SimplePolytopeType n N) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) : ∃ c : EuclideanSpace ℝ (Fin n), (IsGenericFunctional T) h c := by
  classical
  have hv_inj : ∀ I ∈ T.vertices, ∀ J ∈ T.vertices, T.vertexPoint I h = T.vertexPoint J h →
      I = J := fun I hI J hJ heq ↦ Finset.eq_of_subset_of_card_le (fun m hm ↦ by
    by_contra hm2
    have hlt := hh.1 J hJ m hm2; rw [← heq, T.inner_vertexPoint_eq hI h hm] at hlt
    exact lt_irrefl _ hlt) (by rw [T.card_vertex I hI, T.card_vertex J hJ])
  let S₁ := ((T.vertices ×ˢ T.vertices).filter fun p ↦ p.1 ≠ p.2).image
    fun p ↦ T.vertexPoint p.1 h - T.vertexPoint p.2 h
  let S₂ := (T.vertices.attach.sigma fun I ↦ I.val.attach).image
    fun p ↦ (T.vertexInnerEquiv p.1.property).symm (Pi.single p.2 (-1))
  obtain ⟨c, hc⟩ := exists_forall_inner_ne_zero (S₁ ∪ S₂) fun v hv ↦ by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨hp_prod, hne⟩ := Finset.mem_filter.mp hp
      exact sub_ne_zero.mpr fun heq ↦
        hne (hv_inj p.1 (Finset.mem_product.mp hp_prod).1 p.2 (Finset.mem_product.mp hp_prod).2 heq)
    · obtain ⟨⟨I, i⟩, _, rfl⟩ := Finset.mem_image.mp hv2
      intro h0; have h1 :=
          (T.inner_dual_neg_basis I.property i.property 0).1 i.val i.property; simp [h0] at h1
  exact ⟨c, fun I hI J hJ hne heq ↦ hc _ (Finset.mem_union_left S₂ <| Finset.mem_image.mpr
      ⟨(I, J), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI, hJ⟩, hne⟩, rfl⟩)
      (by rw [inner_sub_left, heq, sub_self]),
    fun I hI i hi ↦ hc _ (Finset.mem_union_right S₁ <| Finset.mem_image.mpr
      ⟨⟨⟨I, hI⟩, ⟨i, hi⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩,
        rfl⟩)⟩

private lemma inner_vertexPoint_le_of_downFacets_subset {n N : ℕ} (T : SimplePolytopeType n N)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) {c : EuclideanSpace ℝ (Fin n)}
    (hc : (IsGenericFunctional T) h c) {I J : Finset (Fin N)} (hI : I ∈ T.vertices)
    (hJ : J ∈ T.vertices) (hsub : (downFacets T) c hI ⊆ J) :
    ⟪T.vertexPoint I h, c⟫ ≤ ⟪T.vertexPoint J h, c⟫ := by
  let b := T.vertexBasis hI
  have hc_sum : c = ∑ i ∈ I.attach, b.repr c i • T.normals i.val := by
    conv_lhs => rw [← b.sum_repr c]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [b]
  rw [hc_sum, inner_sum, inner_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right, T.inner_vertexPoint_eq hI h i.property]
  by_cases hid : i.val ∈ (downFacets T) c hI
  · rw [T.inner_vertexPoint_eq hJ h (hsub hid)]
  · have hup : i.val ∈ (upFacets T) c hI :=
      (Finset.mem_union.mp
          (((downFacets_union_upFacets T) hc hI).symm ▸ i.property)).resolve_left hid
    obtain ⟨_, hgt⟩ := ((mem_upFacets_iff T) c hI).mp hup
    exact mul_le_mul_of_nonpos_left (T.vertexPoint_mem_halfspacePolytope hh hJ i.val)
      (by linarith [(T.inner_dual_neg_basis hI i.property c).2])

private lemma inner_vertexPoint_le_of_upFacets_subset {n N : ℕ} (T : SimplePolytopeType n N)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) {c : EuclideanSpace ℝ (Fin n)}
    (hc : (IsGenericFunctional T) h c) {I J : Finset (Fin N)} (hI : I ∈ T.vertices)
    (hJ : J ∈ T.vertices) (hsub : (upFacets T) c hI ⊆ J) :
    ⟪T.vertexPoint J h, c⟫ ≤ ⟪T.vertexPoint I h, c⟫ := by
  have hc_neg : (IsGenericFunctional T) h (-c) :=
    ⟨fun A hA B hB hne heq ↦ hc.1 A hA B hB hne (by simpa [inner_neg_right] using heq),
      fun A hA i hi heq ↦ hc.2 A hA i hi (by simpa [inner_neg_right] using heq)⟩
  have hsub' : (downFacets T) (-c) hI ⊆ J := fun i hi ↦ hsub <| by
    obtain ⟨hiI, hlt⟩ := ((mem_downFacets_iff T) (-c) hI).mp hi
    exact ((mem_upFacets_iff T) c hI).mpr ⟨hiI, by rw [inner_neg_right] at hlt; linarith⟩
  have hle := inner_vertexPoint_le_of_downFacets_subset T hh hc_neg hI hJ hsub'
  rw [inner_neg_right, inner_neg_right] at hle; linarith

private lemma exists_pos_mul_lt_of_forall_pos {N : ℕ} {S : Finset (Fin N)} {a s : Fin N → ℝ}
    (hs : ∀ j ∈ S, 0 < s j) : ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ S, ε * a j < s j := by
  by_cases hS : S.Nonempty
  · let M : ℝ := S.sup' hS (fun j ↦ |a j|) + 1; let δ : ℝ := S.inf' hS s
    have hM : 0 < M := by
      obtain ⟨j₀, hj₀⟩ := hS; linarith [abs_nonneg (a j₀), Finset.le_sup' (fun j ↦ |a j|) hj₀]
    have hδ : 0 < δ := (Finset.lt_inf'_iff hS).mpr hs
    refine ⟨δ / (2 * M), by positivity, fun j hj ↦ ?_⟩
    have h1 : a j ≤ M := by linarith [le_abs_self (a j), Finset.le_sup' (fun j ↦ |a j|) hj]
    have h2 : (δ / (2 * M)) * a j ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp)
    linarith [Finset.inf'_le s hj]
  · exact ⟨1, zero_lt_one, fun j hj ↦ absurd ⟨j, hj⟩ hS⟩

private lemma downFacets_subset_of_isMin {n N : ℕ} (T : SimplePolytopeType n N) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) {c : EuclideanSpace ℝ (Fin n)} {σ I : Finset (Fin N)}
    (hI : I ∈ T.vertices) (hσI : σ ⊆ I)
    (hmin : ∀ J ∈ T.vertices, σ ⊆ J → ⟪T.vertexPoint I h, c⟫ ≤ ⟪T.vertexPoint J h, c⟫) :
    (downFacets T) c hI ⊆ σ := by
  classical
  intro i hi; by_contra hiσ
  obtain ⟨hiI, hlt⟩ := ((mem_downFacets_iff T) c hI).mp hi
  let d := (T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hiI⟩ (-1))
  have hd_in := (T.inner_dual_neg_basis hI hiI c).1
  obtain ⟨ε, hε, hε_lt⟩ := exists_pos_mul_lt_of_forall_pos
    (S := Finset.univ.filter (· ∉ I)) (a := fun j ↦ ⟪d, T.normals j⟫)
    (s := fun j ↦ h j - ⟪T.vertexPoint I h, T.normals j⟫)
    fun j hj ↦ sub_pos.mpr (hh.1 I hI j (Finset.mem_filter.mp hj).2)
  let x := T.vertexPoint I h + ε • d
  have hx_mem : x ∈ halfspacePolytope T.normals h := fun j ↦ by
    change ⟪T.vertexPoint I h + ε • d, T.normals j⟫ ≤ h j
    rw [inner_add_left, real_inner_smul_left]
    by_cases hj : j ∈ I
    · rw [T.inner_vertexPoint_eq hI h hj, hd_in j hj]; split_ifs <;> linarith
    · linarith [hε_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
  have hx_eq : ∀ k ∈ σ, ⟪x, T.normals k⟫ = h k := fun k hk ↦ by
    have hki : k ≠ i := fun h0 ↦ hiσ (h0 ▸ hk)
    change ⟪T.vertexPoint I h + ε • d, T.normals k⟫ = h k
    rw [inner_add_left, real_inner_smul_left, T.inner_vertexPoint_eq hI h (hσI hk),
      hd_in k (hσI hk)]
    simp [hki]
  have hx_hull : x ∈ convexHull ℝ ((fun J ↦ T.vertexPoint J h) ''
      (T.vertices : Set (Finset (Fin N)))) := hh.2.1 ▸ hx_mem
  rw [← Finset.coe_image, Finset.convexHull_eq] at hx_hull
  obtain ⟨w, hw0, hw1, hcm⟩ := hx_hull
  have hxc : ⟪T.vertexPoint I h, c⟫ ≤ ⟪x, c⟫ := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ id hw1, sum_inner]
    calc ⟪T.vertexPoint I h, c⟫
        = ∑ y ∈ T.vertices.image (fun J ↦ T.vertexPoint J h),
            w y * ⟪T.vertexPoint I h, c⟫ := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ y ∈ T.vertices.image (fun J ↦ T.vertexPoint J h), ⟪w y • y, c⟫ :=
            Finset.sum_le_sum fun y hy ↦ by
              rw [real_inner_smul_left]
              by_cases hwy : w y = 0
              · simp [hwy]
              · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hy
                exact mul_le_mul_of_nonneg_left (hmin J hJ fun k hk ↦
                  T.mem_vertex_of_centerMass_tight hh hw0 hw1 hJ hwy
                    (by rw [hcm]; exact hx_eq k hk)) (hw0 _ hy)
  have hcalc : ⟪x, c⟫ = ⟪T.vertexPoint I h, c⟫ + ε * ⟪d, c⟫ := by
    change ⟪T.vertexPoint I h + ε • d, c⟫ = _; rw [inner_add_left, real_inner_smul_left]
  nlinarith

private lemma upFacets_subset_of_isMax {n N : ℕ} (T : SimplePolytopeType n N) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) {c : EuclideanSpace ℝ (Fin n)} {σ I : Finset (Fin N)}
    (hI : I ∈ T.vertices) (hσI : σ ⊆ I)
    (hmax : ∀ J ∈ T.vertices, σ ⊆ J → ⟪T.vertexPoint J h, c⟫ ≤ ⟪T.vertexPoint I h, c⟫) :
    (upFacets T) c hI ⊆ σ := fun i hi ↦ by
  obtain ⟨hiI, hgt⟩ := ((mem_upFacets_iff T) c hI).mp hi
  exact downFacets_subset_of_isMin T hh (c := -c) hI hσI
    (fun J hJ hσJ ↦ by rw [inner_neg_right, inner_neg_right]; linarith [hmax J hJ hσJ])
    (((mem_downFacets_iff T) (-c) hI).mpr ⟨hiI, by rw [inner_neg_right]; linarith⟩)

end GenericFunctional

/-! ### Part 3 & 4: Exact Hilbert function via down-facet basis -/

section HilbertBasis

private lemma isHomogeneous_prod_X {N : ℕ} (S : Finset (Fin N)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)).IsHomogeneous S.card := by
  simpa using MvPolynomial.IsHomogeneous.prod S (fun i ↦ MvPolynomial.X i) (fun _ ↦ 1)
    (fun i _ ↦ MvPolynomial.isHomogeneous_X ℝ i)

private lemma prod_X_eq_monomial {N : ℕ} (S : Finset (Fin N)) :
    ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin N) ℝ) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  classical
  induction S using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma sum_single_one_apply {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    (∑ j ∈ S, Finsupp.single j (1 : ℕ)) i = if i ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, Finsupp.single_apply, ih]
    by_cases hai : a = i
    · subst hai; simp [ha]
    · simp [Ne.symm hai]

private lemma monomial_mem_polytopeAnnIdeal_of_not_face {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 1 ≤ n) (hne : T.cone.Nonempty) {e : Fin N →₀ ℕ}
    (he : ¬ ∃ I ∈ T.vertices, e.support ⊆ I) :
    MvPolynomial.monomial e (1 : ℝ) ∈ (polytopeAnnIdeal T) := by
  let s : Fin N →₀ ℕ := ∑ i ∈ e.support, Finsupp.single i 1
  have hs_le : s ≤ e := fun i ↦ by
    rw [sum_single_one_apply]; split_ifs with hi
    · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    · exact Nat.zero_le _
  have hprod : MvPolynomial.monomial e (1 : ℝ) =
      (∏ i ∈ e.support, MvPolynomial.X i) * MvPolynomial.monomial (e - s) 1 := by
    rw [prod_X_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le hs_le]
  rw [hprod]
  exact (polytopeAnnIdeal T).mul_mem_right _
    ((prod_X_mem_polytopeAnnIdeal_of_not_face T) hn hne he)

/-- **Exact Hilbert function of McMullen's polytope algebra**: for any simple polytope type `T` of
dimension `n ≥ 2`, `h ∈ T.cone`, generic functional `c`, and any degree `k : ℕ`, the Hilbert
function `H(A^*(T), k)` equals the number of vertices of `T` having exactly `k` descending facets
with respect to `c`. -/
theorem hilbertFun_polytopeAnnIdeal_eq_card_downFacets {n m : ℕ}
    (T : SimplePolytopeType n (m + 1)) (hn : 2 ≤ n) {h : Fin (m + 1) → ℝ} (hh : h ∈ T.cone)
    {c : EuclideanSpace ℝ (Fin n)} (hc : (IsGenericFunctional T) h c) (k : ℕ) :
    MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) k =
      (T.vertices.attach.filter fun I ↦ ((downFacets T) c I.property).card = k).card := by
  classical
  have hne : T.cone.Nonempty := ⟨h, hh⟩
  let S := T.vertices.attach.filter fun I ↦ ((downFacets T) c I.property).card = k
  let xVec : S → homogeneousQuotient m (polytopeAnnIdeal T) k := fun I ↦
    Submodule.Quotient.mk ⟨∏ i ∈ (downFacets T) c I.val.property, MvPolynomial.X i,
      by rw [← (Finset.mem_filter.mp I.property).2]; exact isHomogeneous_prod_X _⟩
  let yVec : S → homogeneousQuotient m (polytopeAnnIdeal T) (n - k) := fun I ↦
    Submodule.Quotient.mk ⟨∏ i ∈ (upFacets T) c I.val.property, MvPolynomial.X i, by
      have hcard : ((upFacets T) c I.val.property).card = n - k := by
        have := (card_downFacets_add_card_upFacets T) hc I.val.property
        have := (Finset.mem_filter.mp I.property).2; omega
      rw [← hcard]; exact isHomogeneous_prod_X _⟩
  have hpair_pos : ∀ I : S, 0 < (polytopePairing T) k (xVec I) (yVec I) := fun I ↦ by
    rw [polytopePairing_apply]
    change 0 < MvPolynomial.constantCoeff
      (polyDiffOp ((∏ i ∈ (downFacets T) c I.val.property, MvPolynomial.X i) *
        (∏ j ∈ (upFacets T) c I.val.property, MvPolynomial.X j)) (volumePoly T))
    rw [← Finset.prod_union ((disjoint_downFacets_upFacets T) c I.val.property),
      (downFacets_union_upFacets T) hc I.val.property]
    exact (constantCoeff_polyDiffOp_prod_X_vertex_pos T) (by omega) hne I.val.property
  have hpair_zero : ∀ I J : S, ⟪T.vertexPoint J.val.val h, c⟫ < ⟪T.vertexPoint I.val.val h, c⟫ →
      (polytopePairing T) k (xVec I) (yVec J) = 0 := fun I J hlt ↦ by
    rw [polytopePairing_apply]
    have hnot : ¬ ∃ K ∈ T.vertices, (downFacets T) c I.val.property ∪
        (upFacets T) c J.val.property ⊆ K := by
      rintro ⟨K, hK, hsub⟩
      have h1 := inner_vertexPoint_le_of_downFacets_subset T hh hc I.val.property hK
        (Finset.subset_union_left.trans hsub)
      have h2 := inner_vertexPoint_le_of_upFacets_subset T hh hc J.val.property hK
        (Finset.subset_union_right.trans hsub)
      linarith
    have hmem_mul :
        (∏ i ∈ (downFacets T) c I.val.property, (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℝ)) *
          (∏ j ∈ (upFacets T) c J.val.property, MvPolynomial.X j) ∈ (polytopeAnnIdeal T) := by
      rw [← Finset.prod_union_inter]
      exact (polytopeAnnIdeal T).mul_mem_right _
        ((prod_X_mem_polytopeAnnIdeal_of_not_face T) (by omega) hne hnot)
    rw [mem_polytopeAnnIdeal_iff] at hmem_mul
    change MvPolynomial.constantCoeff (polyDiffOp _ (volumePoly T)) = 0
    rw [hmem_mul, map_zero]
  have hli : LinearIndependent ℝ xVec := by
    rw [Fintype.linearIndependent_iff]; intro g hsum
    by_contra hne_all; push Not at hne_all
    let A : Finset S := Finset.univ.filter fun I ↦ g I ≠ 0
    obtain ⟨I₀, hI₀A, hI₀_min⟩ := A.exists_min_image (fun I ↦ ⟪T.vertexPoint I.val.val h, c⟫)
      (let ⟨I, hI⟩ := hne_all; ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩⟩)
    have h0 : (polytopePairing T) k (∑ I : S, g I • xVec I) (yVec I₀) = 0 := by
      rw [hsum, map_zero, LinearMap.zero_apply]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single I₀] at h0
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
      exact (Finset.mem_filter.mp hI₀A).2 ((mul_eq_zero.mp h0).resolve_right (hpair_pos I₀).ne')
    · intro I _ hII₀
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hgI : g I = 0
      · rw [hgI, zero_mul]
      · have hle := hI₀_min I (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hgI⟩)
        have hI_ne : I.val.val ≠ I₀.val.val := fun heq ↦ hII₀ (Subtype.ext (Subtype.ext heq))
        rw [hpair_zero I I₀ (lt_of_le_of_ne hle
            (hc.1 I₀.val.val I₀.val.property I.val.val I.val.property hI_ne.symm)),
          mul_zero]
    · intro h; exact absurd (Finset.mem_univ I₀) h
  let spanX := Submodule.span ℝ (Set.range xVec)
  let mkMon (e : Fin (m + 1) →₀ ℕ) (he : e.degree = k) :
      homogeneousQuotient m (polytopeAnnIdeal T) k :=
    Submodule.Quotient.mk ⟨MvPolynomial.monomial e 1, MvPolynomial.isHomogeneous_monomial 1 he⟩
  let rankAbove (I : Finset (Fin (m + 1))) : ℕ :=
    (T.vertices.filter fun J ↦ ⟪T.vertexPoint I h, c⟫ < ⟪T.vertexPoint J h, c⟫).card
  have hspan_face : ∀ (r : ℕ) (I : Finset (Fin (m + 1))) (hI : I ∈ T.vertices),
      rankAbove I = r → ∀ (e : Fin (m + 1) →₀ ℕ) (he : e.degree = k), e.support ⊆ I →
        (∀ J ∈ T.vertices, e.support ⊆ J → ⟪T.vertexPoint I h, c⟫ ≤ ⟪T.vertexPoint J h, c⟫) →
        mkMon e he ∈ spanX := fun r ↦ by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro I hI hr e he heI hmin
      have hdown_sub := downFacets_subset_of_isMin T hh hI heI hmin
      by_cases hstep : ∃ i ∈ I, 1 ≤ e i ∧ (downFacets T) c hI ⊆ (e - Finsupp.single i 1).support
      · obtain ⟨i, hiI, hei, hdown_e'⟩ := hstep
        let e' := e - Finsupp.single i 1
        have he_eq : e' + Finsupp.single i 1 = e := by
          ext j; simp only [e', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hij
          · subst hij; omega
          · simp
        have he'_deg : e'.degree + 1 = k := by
          have := congrArg Finsupp.degree he_eq; rwa [map_add, Finsupp.degree_single, he] at this
        have he_r_deg : ∀ r' : Fin (m + 1), (e' + Finsupp.single r' 1).degree = k := fun r' ↦ by
          rw [map_add, Finsupp.degree_single, he'_deg]
        let d := (T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hiI⟩ (-1))
        have htrans_split :
            (∑ r' : Fin (m + 1), ⟪d, T.normals r'⟫ •
              (MvPolynomial.X r' : MvPolynomial (Fin (m + 1)) ℝ)) =
            -(MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℝ) +
              ∑ r' ∈ Iᶜ, ⟪d, T.normals r'⟫ • MvPolynomial.X r' := by
          rw [← Finset.sum_add_sum_compl I]; congr 1
          rw [Finset.sum_eq_single i]
          · rw [(T.inner_dual_neg_basis hI hiI 0).1 i hiI]; simp
          · intro j hjI hji
            rw [(T.inner_dual_neg_basis hI hiI 0).1 j hjI,
              ite_eq_right_iff.mpr fun h ↦ absurd h hji, zero_smul]
          · intro hi'; exact absurd hiI hi'
        have hdiff_mem : MvPolynomial.monomial e (1 : ℝ) -
            ∑ r' ∈ Iᶜ, ⟪d, T.normals r'⟫ •
              MvPolynomial.monomial (e' + Finsupp.single r' 1) (1 : ℝ) ∈ (polytopeAnnIdeal T) := by
          have hmul := (polytopeAnnIdeal T).mul_mem_left (-MvPolynomial.monomial e' (1 : ℝ))
            ((translationForm_mem_polytopeAnnIdeal T) hn hne d)
          have hmul_eq : -MvPolynomial.monomial e' (1 : ℝ) *
              (∑ r' : Fin (m + 1), ⟪d, T.normals r'⟫ • MvPolynomial.X r') =
              MvPolynomial.monomial e 1 - ∑ r' ∈ Iᶜ, ⟪d, T.normals r'⟫ •
                MvPolynomial.monomial (e' + Finsupp.single r' 1) 1 := by
            rw [htrans_split, mul_add, neg_mul, mul_neg, neg_neg, neg_mul, ← sub_eq_add_neg,
              Finset.mul_sum]
            congr 1
            · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, he_eq]
            · refine Finset.sum_congr rfl fun r' _ ↦ ?_
              rw [mul_smul_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          rwa [hmul_eq] at hmul
        have hmk_eq : mkMon e he =
            ∑ r' ∈ Iᶜ, ⟪d, T.normals r'⟫ • mkMon (e' + Finsupp.single r' 1) (he_r_deg r') := by
          let me : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k :=
            ⟨MvPolynomial.monomial e 1, MvPolynomial.isHomogeneous_monomial 1 he⟩
          let qsum : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k :=
            ∑ r' ∈ Iᶜ, ⟪d, T.normals r'⟫ •
              ⟨MvPolynomial.monomial (e' + Finsupp.single r' 1) 1,
                MvPolynomial.isHomogeneous_monomial 1 (he_r_deg r')⟩
          have hsub_zero : Submodule.mkQ _ me - Submodule.mkQ _ qsum =
              (0 : homogeneousQuotient m (polytopeAnnIdeal T) k) := by
            rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            change MvPolynomial.monomial e 1 - qsum.val ∈ (polytopeAnnIdeal T)
            have hqv : qsum.val = ∑ r' ∈ Iᶜ, ⟪d, T.normals r'⟫ •
                MvPolynomial.monomial (e' + Finsupp.single r' 1) (1 : ℝ) := by
              rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
            rw [hqv]; exact hdiff_mem
          have hq_sum : (Submodule.mkQ _ qsum : homogeneousQuotient m (polytopeAnnIdeal T) k) =
              ∑ r' ∈ Iᶜ, ⟪d, T.normals r'⟫ • mkMon (e' + Finsupp.single r' 1) (he_r_deg r') := by
            simp only [qsum, map_sum, map_smul]; rfl
          exact sub_eq_zero.mp (by rw [← hq_sum]; exact hsub_zero)
        rw [hmk_eq]
        refine Submodule.sum_mem spanX fun r' hr' ↦ Submodule.smul_mem spanX _ ?_
        let er := e' + Finsupp.single r' 1
        by_cases hface : ∃ J ∈ T.vertices, er.support ⊆ J
        · obtain ⟨J, hJV, hJ_min⟩ := (T.vertices.filter fun K ↦ er.support ⊆ K).exists_min_image
            (fun K ↦ ⟪T.vertexPoint K h, c⟫)
            (let ⟨K, hK, hsub⟩ := hface; ⟨K, Finset.mem_filter.mpr ⟨hK, hsub⟩⟩)
          obtain ⟨hJ, herJ⟩ := Finset.mem_filter.mp hJV
          have he'_sub_er : e'.support ⊆ er.support := fun j hj ↦ by
            rw [Finsupp.mem_support_iff] at hj ⊢; simp only [er, add_apply]; omega
          have hle_IJ := inner_vertexPoint_le_of_downFacets_subset T hh hc hI hJ
            ((hdown_e'.trans he'_sub_er).trans herJ)
          have hr'_er : r' ∈ er.support := by
            rw [Finsupp.mem_support_iff]; simp only [er, add_apply, Finsupp.single_eq_same]
            omega
          have hlt_IJ := lt_of_le_of_ne hle_IJ (hc.1 I hI J hJ fun heq ↦
            (Finset.mem_compl.mp hr') (heq.symm ▸ herJ hr'_er))
          have hrank_lt : rankAbove J < r := by
            rw [← hr]
            refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun K hK ↦ ?_) |>.mpr ?_)
            · obtain ⟨hKv, hJK⟩ := Finset.mem_filter.mp hK
              exact Finset.mem_filter.mpr ⟨hKv, hlt_IJ.trans hJK⟩
            · exact ⟨J, Finset.mem_filter.mpr ⟨hJ, hlt_IJ⟩,
                fun hm ↦ lt_irrefl _ (Finset.mem_filter.mp hm).2⟩
          exact ih (rankAbove J) hrank_lt J hJ rfl er (he_r_deg r') herJ
            fun K hK herK ↦ hJ_min K (Finset.mem_filter.mpr ⟨hK, herK⟩)
        · have hzero : mkMon er (he_r_deg r') = 0 := by
            rw [Submodule.Quotient.mk_eq_zero]
            exact monomial_mem_polytopeAnnIdeal_of_not_face T (by omega) hne hface
          rw [hzero]; exact Submodule.zero_mem spanX
      · push Not at hstep
        have he_sum : e = ∑ j ∈ (downFacets T) c hI, Finsupp.single j 1 := by
          ext j; rw [sum_single_one_apply]
          by_cases hjd : j ∈ (downFacets T) c hI
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjd h]
            have hge1 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hdown_sub hjd))
            by_contra hne1
            refine hstep j ((downFacets_subset T) c hI hjd) hge1 fun a ha ↦ ?_
            rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hja
            · subst hja; omega
            · have := Finsupp.mem_support_iff.mp (hdown_sub ha); omega
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjd]
            by_cases hjI : j ∈ I
            · by_contra hne0
              refine hstep j hjI (Nat.one_le_iff_ne_zero.mpr hne0) fun a ha ↦ ?_
              have hja : j ≠ a := fun heq ↦ hjd (heq ▸ ha)
              rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply,
                ite_eq_right_iff.mpr fun h ↦ absurd h hja.symm]
              have := Finsupp.mem_support_iff.mp (hdown_sub ha); omega
            · exact Finsupp.notMem_support_iff.mp fun hj ↦ hjI (heI hj)
        have hdk : ((downFacets T) c hI).card = k := by
          have := congrArg Finsupp.degree he_sum; rw [he, map_sum] at this
          simpa only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one] using this.symm
        have hI_S : ⟨I, hI⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hdk⟩
        have hmk_eq : mkMon e he = xVec ⟨⟨I, hI⟩, hI_S⟩ := by
          dsimp only [mkMon, xVec]; apply congrArg Submodule.Quotient.mk; apply Subtype.ext
          change MvPolynomial.monomial e 1 = ∏ i ∈ (downFacets T) c hI, MvPolynomial.X i
          rw [prod_X_eq_monomial, he_sum]
        rw [hmk_eq]; exact Submodule.subset_span ⟨⟨⟨I, hI⟩, hI_S⟩, rfl⟩
  have hspan : spanX = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨⟨P, hP⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hP_sum : (⟨P, hP⟩ : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k) =
        ∑ e ∈ P.support.attach, P.coeff e.val • (⟨MvPolynomial.monomial e.val 1,
          MvPolynomial.isHomogeneous_monomial 1
            (degree_eq_of_isHomogeneous hP (MvPolynomial.mem_support_iff.mp e.property))⟩ :
            MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k) := by
      apply Subtype.ext; rw [Submodule.coe_sum]
      simp only [SetLike.val_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      conv_lhs => rw [P.as_sum]
      exact (Finset.sum_attach P.support (fun e ↦ MvPolynomial.monomial e (P.coeff e))).symm
    change Submodule.mkQ _ ⟨P, hP⟩ ∈ spanX; rw [hP_sum, map_sum]
    refine Submodule.sum_mem spanX fun ⟨e, he_sup⟩ _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem spanX _ ?_
    have he_deg := degree_eq_of_isHomogeneous hP (MvPolynomial.mem_support_iff.mp he_sup)
    by_cases hface : ∃ I ∈ T.vertices, e.support ⊆ I
    · obtain ⟨I, hIV, hI_min⟩ := (T.vertices.filter fun J ↦ e.support ⊆ J).exists_min_image
        (fun J ↦ ⟪T.vertexPoint J h, c⟫)
        (let ⟨J, hJ, hsub⟩ := hface; ⟨J, Finset.mem_filter.mpr ⟨hJ, hsub⟩⟩)
      obtain ⟨hI, heI⟩ := Finset.mem_filter.mp hIV
      exact hspan_face (rankAbove I) I hI rfl e he_deg heI fun J hJ heJ ↦
        hI_min J (Finset.mem_filter.mpr ⟨hJ, heJ⟩)
    · have hzero : mkMon e he_deg = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact monomial_mem_polytopeAnnIdeal_of_not_face T (by omega) hne hface
      change mkMon e he_deg ∈ spanX; rw [hzero]; exact Submodule.zero_mem spanX
  let B : Module.Basis S ℝ (homogeneousQuotient m (polytopeAnnIdeal T) k) :=
    Module.Basis.mk hli (le_of_eq hspan.symm)
  change Module.finrank ℝ (homogeneousQuotient m (polytopeAnnIdeal T) k) = S.card
  rw [Module.finrank_eq_card_basis B, Fintype.card_coe]

end HilbertBasis

end SimplePolytopeType

end PaperLib.Convex

/-! ### Part 5: Exact Hilbert function = `h`-vector for compact simple `GeomHPolytope` -/

namespace PaperLib.GeomHPolytope
open PaperLib _root_.GeomHPolytope PaperLib.Convex PaperLib.Convex.SimplePolytopeType

section HVectorIdentification

private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℤ k) f s

/-- Morse-theoretic `h`-polynomial decomposition for a compact simple geometric `H`-polytope with
respect to any generic linear functional `c` on `P.toSimplePolytopeType hP`. -/
theorem IsCompactSimpleHPolytope.hPoly_eq_sum_downFacets {n N : ℕ} {P : GeomHPolytope (Fin N) n}
    (hP : P.IsCompactSimpleHPolytope) {c : EuclideanSpace ℝ (Fin n)}
    (hc : (IsGenericFunctional ((toSimplePolytopeType P) hP))
      ((toSimplePolytopeSupport P) hP) c) :
    (CombPolytope.mk n P.geomNerve).hPoly =
      ∑ I ∈ ((toSimplePolytopeType P) hP).vertices.attach,
        Polynomial.X ^ ((downFacets ((toSimplePolytopeType P) hP)) c I.property).card := by
  classical
  let T := (toSimplePolytopeType P) hP; let h := (toSimplePolytopeSupport P) hP
  have hh : h ∈ T.cone := (toSimplePolytopeSupport_mem_cone P) hP
  have hmax_iff : ∀ {σ : Finset (Fin N)} {I : {I // I ∈ T.vertices}}, σ ⊆ I.val →
      ((∀ J ∈ T.vertices, σ ⊆ J → ⟪T.vertexPoint J h, c⟫ ≤ ⟪T.vertexPoint I.val h, c⟫) ↔
        I.val \ σ ⊆ (downFacets T) c I.property) := fun {σ I} hσI ↦ by
    have hiff_sub : I.val \ σ ⊆ (downFacets T) c I.property ↔
      (upFacets T) c I.property ⊆ σ := by
      refine ⟨fun hsub i hi ↦ ?_, fun hsub i hi ↦ ?_⟩
      · by_contra hiσ
        exact Finset.disjoint_left.mp ((disjoint_downFacets_upFacets T) c I.property)
          (hsub (Finset.mem_sdiff.mpr ⟨(upFacets_subset T) c I.property hi, hiσ⟩)) hi
      · obtain ⟨hiI, hiσ⟩ := Finset.mem_sdiff.mp hi
        exact (Finset.mem_union.mp
          (((downFacets_union_upFacets T) hc I.property).symm ▸ hiI)).resolve_right
          fun hiu ↦ hiσ (hsub hiu)
    rw [hiff_sub]
    exact ⟨fun hmax ↦ upFacets_subset_of_isMax T hh I.property hσI hmax,
      fun hup J hJ hσJ ↦ inner_vertexPoint_le_of_upFacets_subset T hh hc
        I.property hJ (hup.trans hσJ)⟩
  have hf_eq : ∀ k ≤ n, (CombPolytope.mk n P.geomNerve).fVector k =
      ∑ I ∈ T.vertices.attach, ((downFacets T) c I.property).card.choose k :=
        fun k hk ↦ by
    rw [CombPolytope.fVector_eq_card_nerve _ hk]
    change (P.geomNerve.filter fun σ ↦ σ.card = n - k).card = _
    have hcard_sigma : ∑ I ∈ T.vertices.attach,
      ((downFacets T) c I.property).card.choose k =
        (T.vertices.attach.sigma fun I ↦ ((downFacets T) c I.property).powersetCard k).card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun I _ ↦ (Finset.card_powersetCard k _).symm
    rw [hcard_sigma]; symm
    refine Finset.card_bij (fun p _ ↦ p.1.val \ p.2) ?_ ?_ ?_
    · rintro ⟨I, τ⟩ hp
      obtain ⟨hτ_sub, hτ_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2
      exact Finset.mem_filter.mpr
        ⟨((mem_geomNerve_iff_exists_subset_toSimplePolytopeType_vertices P) hP _).mpr
          ⟨I.val, I.property, Finset.sdiff_subset⟩,
          by rw [Finset.card_sdiff_of_subset (hτ_sub.trans ((downFacets_subset T) c I.property)),
            T.card_vertex I.val I.property, hτ_card]⟩
    · rintro ⟨I₁, τ₁⟩ hp₁ ⟨I₂, τ₂⟩ hp₂ heq
      dsimp only at heq
      have hτ₁_sub := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).2).1
      have hτ₂_sub := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₂).2).1
      have hτ₁I := hτ₁_sub.trans ((downFacets_subset T) c I₁.property)
      have hτ₂I := hτ₂_sub.trans ((downFacets_subset T) c I₂.property)
      let σ := I₁.val \ τ₁
      have hσI₂ : σ ⊆ I₂.val := by rw [show σ = I₂.val \ τ₂ from heq]; exact Finset.sdiff_subset
      have hmax₁ := (hmax_iff Finset.sdiff_subset).mpr
        (by rw [Finset.sdiff_sdiff_eq_self hτ₁I]; exact hτ₁_sub)
      have hmax₂ := (hmax_iff hσI₂).mpr
        (by rw [show σ = I₂.val \ τ₂ from heq, Finset.sdiff_sdiff_eq_self hτ₂I]; exact hτ₂_sub)
      have hIeq : I₁ = I₂ := Subtype.ext <| by
        by_contra hne
        exact hc.1 I₁.val I₁.property I₂.val I₂.property hne
          (le_antisymm (hmax₂ I₁.val I₁.property Finset.sdiff_subset)
              (hmax₁ I₂.val I₂.property hσI₂))
      subst hIeq
      have hτeq : τ₁ = τ₂ := by
        simpa [Finset.sdiff_sdiff_eq_self hτ₁I, Finset.sdiff_sdiff_eq_self hτ₂I] using
          congrArg (I₁.val \ ·) heq
      subst hτeq; rfl
    · intro σ hσ
      obtain ⟨hσ_nerve, hσ_card⟩ := Finset.mem_filter.mp hσ
      obtain ⟨I₀, hI₀, hσI₀⟩ :=
        ((mem_geomNerve_iff_exists_subset_toSimplePolytopeType_vertices P) hP σ).mp hσ_nerve
      obtain ⟨I, hIV, hI_max⟩ := (T.vertices.filter fun J ↦ σ ⊆ J).exists_max_image
        (fun J ↦ ⟪T.vertexPoint J h, c⟫) ⟨I₀, Finset.mem_filter.mpr ⟨hI₀, hσI₀⟩⟩
      obtain ⟨hI, hσI⟩ := Finset.mem_filter.mp hIV
      have hdownI : I \ σ ⊆ (downFacets T) c hI :=
        (hmax_iff (I := ⟨I, hI⟩) hσI).mp fun J hJ hσJ ↦ hI_max J (Finset.mem_filter.mpr ⟨hJ, hσJ⟩)
      refine ⟨⟨⟨I, hI⟩, I \ σ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_powersetCard.mpr ⟨hdownI, ?_⟩⟩, Finset.sdiff_sdiff_eq_self hσI⟩
      rw [Finset.card_sdiff_of_subset hσI, T.card_vertex I hI, hσ_card]; omega
  rw [CombPolytope.hPoly_eq_sum_fVector]
  calc
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (((CombPolytope.mk n P.geomNerve).fVector k : ℕ) : ℤ) * (Polynomial.X - 1) ^ k
        = ∑ k ∈ Finset.range (n + 1), ∑ I ∈ T.vertices.attach,
            Polynomial.C (((downFacets T c I.property).card.choose k : ℕ) : ℤ) * (Polynomial.X -
                1) ^ k :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hf_eq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Nat.cast_sum, map_sum,
              Finset.sum_mul]
    _ = ∑ I ∈ T.vertices.attach, ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((((downFacets T) c I.property).card.choose k : ℕ) : ℤ) * (Polynomial.X -
              1) ^ k :=
          Finset.sum_comm
    _ = ∑ I ∈ T.vertices.attach, Polynomial.X ^ ((downFacets T) c I.property).card :=
          Finset.sum_congr rfl fun I _ ↦ by
            have hle : ((downFacets T) c I.property).card ≤ n :=
              (Finset.card_le_card ((downFacets_subset T) c I.property)).trans_eq
                  (T.card_vertex I.val I.property)
            rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun k _ hk ↦ by
              rw [Finset.mem_range, not_lt] at hk
              simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk)]]
            have hbin := add_pow (Polynomial.X -
              1 : Polynomial ℤ) 1 ((downFacets T) c I.property).card
            rw [sub_add_cancel] at hbin; rw [hbin]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- For every compact simple geometric `H`-polytope and every generic linear functional `c`, the
`k`-th `h`-vector entry equals the number of vertices of `P.toSimplePolytopeType hP` with
down-degree `k`. -/
theorem IsCompactSimpleHPolytope.hVector_eq_card_downFacets {n N : ℕ} {P : GeomHPolytope (Fin N) n}
    (hP : P.IsCompactSimpleHPolytope) {c : EuclideanSpace ℝ (Fin n)}
    (hc : (IsGenericFunctional ((toSimplePolytopeType P) hP))
      ((toSimplePolytopeSupport P) hP) c)
    (k : ℕ) :
    (CombPolytope.mk n P.geomNerve).hVector k =
      ((((toSimplePolytopeType P) hP).vertices.attach.filter fun I ↦
        ((downFacets ((toSimplePolytopeType P) hP)) c I.property).card =
          k).card : ℤ) := by
  classical
  rw [CombPolytope.hVector_def, (IsCompactSimpleHPolytope.hPoly_eq_sum_downFacets hP) hc,
    finset_sum_coeff]
  simp only [Polynomial.coeff_X_pow]; rw [Finset.sum_boole]
  exact congrArg (Nat.cast : ℕ → ℤ)
    (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ eq_comm))

/-- **Exact Hilbert function equals combinatorial `h`-vector**: for every compact simple geometric
`H`-polytope `P` of dimension `n ≥ 2` with `m + 1` facets, the Hilbert function of McMullen's
polytope algebra `A^*(P.toSimplePolytopeType hP)` equals the combinatorial `h`-vector of `P` in
every degree `k ≤ n`. -/
theorem IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector
    {n m : ℕ} {P : GeomHPolytope (Fin (m + 1)) n} (hP : P.IsCompactSimpleHPolytope)
    (hn : 2 ≤ n) {k : ℕ} (_hk : k ≤ n) :
    ((MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal ((toSimplePolytopeType P) hP)) k : ℕ) : ℤ) =
      (CombPolytope.mk n P.geomNerve).hVector k := by
  obtain ⟨c, hc⟩ :=
    (exists_isGenericFunctional ((toSimplePolytopeType P) hP))
      ((toSimplePolytopeSupport_mem_cone P) hP)
  rw [(hilbertFun_polytopeAnnIdeal_eq_card_downFacets ((toSimplePolytopeType P) hP)) hn
      ((toSimplePolytopeSupport_mem_cone P) hP) hc k,
    (IsCompactSimpleHPolytope.hVector_eq_card_downFacets hP) hc k]

end HVectorIdentification

/-! ### Part 6: Concrete non-degenerate witnesses -/

section ConcreteWitnesses

/-- For every `n ≥ 2` and `k ≤ n`, McMullen's polytope algebra of the standard `n`-simplex has
Hilbert function `H(k) = 1`. -/
theorem hilbertFun_toSimplePolytopeType_stdSimplex {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    MvPolynomial.hilbertFun ℝ n
        (polytopeAnnIdeal ((toSimplePolytopeType (stdSimplex n))
          (isCompactSimpleHPolytope_stdSimplex n (by omega)))) k = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hcast :=
    (IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector
      (isCompactSimpleHPolytope_stdSimplex (r + 1)
      (by omega))) hn hk
  have hhvec : (CombPolytope.mk (r + 1) (GeomHPolytope.stdSimplex (r + 1)).geomNerve).hVector k =
      (CombPolytope.simplexCombPolytope (r + 1)).hVector k := by
    have hEq : (CombPolytope.mk (r + 1) (GeomHPolytope.stdSimplex (r + 1)).geomNerve :
        CombPolytope (Fin (if r + 1 = 0 then 0 else r + 1 + 1))) =
        CombPolytope.simplexCombPolytope (r + 1) := by
      have hnerve := geomNerve_stdSimplex r
      cases hs : CombPolytope.simplexCombPolytope (r + 1) with
      | mk d N =>
        have hd : d = r + 1 := by
          have := CombPolytope.dim_simplexCombPolytope (r + 1); simpa [hs] using this
        subst hd; rw [hnerve, hs]
    exact congrArg (fun C ↦ C.hVector k) hEq
  rw [hhvec, CombPolytope.hVector_simplexCombPolytope,
    ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hcast
  exact Int.ofNat.inj hcast

/-- Degree-`2` Hilbert function of the standard `3`-simplex via `toSimplePolytopeType`:
`H(A^*(Δ_3), 2) = 1`. -/
theorem hilbertFun_toSimplePolytopeType_stdSimplex_three_two :
    MvPolynomial.hilbertFun ℝ 3
        (polytopeAnnIdeal ((toSimplePolytopeType (stdSimplex 3))
          (isCompactSimpleHPolytope_stdSimplex 3 (by omega)))) 2 = 1 :=
  hilbertFun_toSimplePolytopeType_stdSimplex (by omega) (by omega)

end ConcreteWitnesses

end PaperLib.GeomHPolytope

namespace PaperLib.Convex
open PaperLib _root_.Convex

section SquareWitness
open SimplePolytopeType

/-- Strict positivity of the mixed vertex derivative on `squareSimplePolytopeType` at the vertex
`{0, 2}`. -/
theorem constantCoeff_polyDiffOp_prod_X_squareSimplePolytopeType_pos :
    0 < MvPolynomial.constantCoeff
      (polyDiffOp (∏ i ∈ ({0, 2} : Finset (Fin 4)), MvPolynomial.X i)
        (volumePoly squareSimplePolytopeType)) :=
  (constantCoeff_polyDiffOp_prod_X_vertex_pos squareSimplePolytopeType)
    (by omega)
    ⟨_, ones_mem_squareSimplePolytopeType_cone⟩ (by decide)

end SquareWitness

end PaperLib.Convex
