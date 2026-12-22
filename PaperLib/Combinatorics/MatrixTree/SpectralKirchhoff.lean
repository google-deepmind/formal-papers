module

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Spectral Kirchhoff Matrix–Tree Theorem and Cartesian Box-Product Factorization

Develops the unweighted spanning-tree enumerator `SimpleGraph.spanningTreeCount`, proves the
unweighted cofactor and Temperley rank-one perturbation determinant formulas over arbitrary
commutative rings, deduces the real spectral Kirchhoff Matrix–Tree Theorem in an arbitrary
orthonormal Laplacian eigenbasis, and establishes the tensor orthonormal eigenbasis and exact
double-product spanning-tree formula for Cartesian box products `G₁.boxProd G₂`.

## Main declarations

- **Unweighted spanning-tree enumeration**: `SimpleGraph.spanningTreeCount`,
  `SimpleGraph.spanningTreeCount_def`, `SimpleGraph.spanningTreeCount_eq_fintype_card`,
  `SimpleGraph.Iso.spanningTreeEquiv`, `SimpleGraph.Iso.spanningTreeEquiv_def`,
  `SimpleGraph.Iso.spanningTreeEquiv_apply`, `SimpleGraph.Iso.spanningTreeEquiv_symm_apply`,
  `SimpleGraph.Iso.spanningTreeCount_eq`, `SimpleGraph.spanningTreeCount_of_isEmpty`,
  `SimpleGraph.spanningTreeCount_of_not_connected`,
  `SimpleGraph.Connected.spanningTreeCount_pos`, `SimpleGraph.IsTree.spanningTreeCount_eq_one`,
  `SimpleGraph.isTree_pathGraph_of_one_le`, `SimpleGraph.spanningTreeCount_pathGraph`.
- **Unweighted Kirchhoff cofactor, Temperley identity, and spectral Kirchhoff theorem**:
  `SimpleGraph.weightedLapMatrix_one_eq_lapMatrix`,
  `SimpleGraph.adjugate_lapMatrix_eq_spanningTreeCount`,
  `SimpleGraph.det_lapMatrix_add_const`,
  `SimpleGraph.det_lapMatrix_add_const_inv_card`,
  `SimpleGraph.mul_spanningTreeCount_eq_prod_eigenvalues`.
- **Cartesian box-product eigenbasis and spanning-tree formula**:
  `SimpleGraph.boxProdOrthonormalBasis`, `SimpleGraph.boxProdOrthonormalBasis_def`,
  `SimpleGraph.boxProdOrthonormalBasis_apply`,
  `SimpleGraph.lapMatrix_mulVec_boxProdOrthonormalBasis`,
  `SimpleGraph.spanningTreeCount_boxProd_eq_mul_prod`.
- **Concrete witnesses**: `SimpleGraph.spanningTreeCount_bot_fin_two`,
  `SimpleGraph.spanningTreeCount_top_fin_three`,
  `SimpleGraph.spanningTreeCount_boxProd_pathGraph_two`.

## References

* Jiechen Zhang, *A Balancing Theorem for Spanning Trees of Rectangular Grid Graphs*,
  arXiv:2605.23773 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2605.23773):
  https://github.com/novou/spanning-tree-isoperimetry-lean.
-/

public section

open Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace SimpleGraph

/-! ### 1. Unweighted Spanning-Tree Count -/

section SpanningTreeCount

/-- The number of spanning trees $\tau(G) = |\mathcal{T}(G)|$ of a simple graph `G`, defined as
`Nat.card G.SpanningTree` (evaluating to `0` if `G.SpanningTree` is empty or infinite). -/
@[expose]
noncomputable def spanningTreeCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.SpanningTree

/-- Definitional expansion of `SimpleGraph.spanningTreeCount`. -/
theorem spanningTreeCount_def {V : Type*} (G : SimpleGraph V) :
    G.spanningTreeCount = Nat.card G.SpanningTree := rfl

/-- On a finite vertex type `V`, `G.spanningTreeCount` coincides with `Fintype.card G.SpanningTree`.
-/
@[grind =]
theorem spanningTreeCount_eq_fintype_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.spanningTreeCount = Fintype.card G.SpanningTree := by
  rw [spanningTreeCount_def, Nat.card_eq_fintype_card]

/-- Canonical equivalence between the spanning trees of isomorphic simple graphs `e : G ≃g H`,
transporting each spanning tree `T` of `G` to `T.toSimpleGraph.comap e.symm`. -/
@[expose]
def Iso.spanningTreeEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.SpanningTree ≃ H.SpanningTree where
  toFun T :=
    { toSimpleGraph := T.toSimpleGraph.comap e.symm
      le := fun _ _ h ↦ e.symm.map_rel_iff.mp (T.le h)
      isTree := by
        exact (Iso.isTree_iff ({ toEquiv := e.toEquiv, map_rel_iff' := by simp } :
          T.toSimpleGraph ≃g T.toSimpleGraph.comap e.symm)).mp T.isTree }
  invFun T :=
    { toSimpleGraph := T.toSimpleGraph.comap e
      le := fun _ _ h ↦ e.map_rel_iff.mp (T.le h)
      isTree := by
        exact (Iso.isTree_iff ({ toEquiv := e.symm.toEquiv, map_rel_iff' := by simp } :
          T.toSimpleGraph ≃g T.toSimpleGraph.comap e)).mp T.isTree }
  left_inv T := by ext x y; simp
  right_inv T := by ext x y; simp

/-- Definitional characterization of `SimpleGraph.Iso.spanningTreeEquiv`. -/
theorem Iso.spanningTreeEquiv_def {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : G.SpanningTree) :
    (e.spanningTreeEquiv T).toSimpleGraph = T.toSimpleGraph.comap e.symm := rfl

/-- Evaluation of `SimpleGraph.Iso.spanningTreeEquiv` on the underlying `SimpleGraph`. -/
@[simp, grind =]
theorem Iso.spanningTreeEquiv_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : G.SpanningTree) :
    (e.spanningTreeEquiv T).toSimpleGraph = T.toSimpleGraph.comap e.symm := rfl

/-- Evaluation of `(SimpleGraph.Iso.spanningTreeEquiv e).symm` on the underlying `SimpleGraph`. -/
@[simp, grind =]
theorem Iso.spanningTreeEquiv_symm_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : H.SpanningTree) :
    (e.spanningTreeEquiv.symm T).toSimpleGraph = T.toSimpleGraph.comap e := rfl

/-- Isomorphic simple graphs have the same spanning-tree count. -/
theorem Iso.spanningTreeCount_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.spanningTreeCount = H.spanningTreeCount := by
  rw [spanningTreeCount_def, spanningTreeCount_def]
  exact Nat.card_congr e.spanningTreeEquiv

/-- On an empty vertex type, a simple graph has `0` spanning trees. -/
@[simp, grind =]
theorem spanningTreeCount_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.spanningTreeCount = 0 := by
  have : IsEmpty G.SpanningTree := ⟨fun T ↦ isEmpty_iff.mp ‹IsEmpty V› T.nonempty.some⟩
  rw [spanningTreeCount_def, Nat.card_of_isEmpty]

/-- Any disconnected simple graph has `0` spanning trees. -/
theorem spanningTreeCount_of_not_connected {V : Type*} {G : SimpleGraph V} (h : ¬ G.Connected) :
    G.spanningTreeCount = 0 := by
  have : IsEmpty G.SpanningTree := ⟨fun T ↦ h (T.isTree.connected.mono T.le)⟩
  rw [spanningTreeCount_def, Nat.card_of_isEmpty]

/-- Every connected simple graph on a finite vertex type admits at least one spanning tree
(`0 < G.spanningTreeCount`). -/
theorem Connected.spanningTreeCount_pos {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : 0 < G.spanningTreeCount := by
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty G.SpanningTree := hG.nonempty_spanningTree
  rw [spanningTreeCount_def]
  exact Nat.card_pos

/-- Every tree has a unique spanning tree (`G.spanningTreeCount = 1`). -/
theorem IsTree.spanningTreeCount_eq_one {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) :
    G.spanningTreeCount = 1 := by
  have hmin : Minimal Connected G := isTree_iff_minimal_connected.mp hG
  have huniq : Unique G.SpanningTree :=
    { default := ⟨G, le_rfl, hG⟩
      uniq := fun T ↦ SpanningTree.ext <| le_antisymm T.le (hmin.le_of_le T.isTree.connected T.le) }
  rw [spanningTreeCount_def, Nat.card_unique]

/-- For `1 ≤ r`, the path graph `pathGraph r` on `Fin r` is a tree. -/
theorem isTree_pathGraph_of_one_le {r : ℕ} (hr : 1 ≤ r) : (pathGraph r).IsTree :=
  isTree_pathGraph.mpr (by omega)

/-- For `1 ≤ r`, the path graph `pathGraph r` has spanning-tree count `1`. -/
@[simp, grind =]
theorem spanningTreeCount_pathGraph {r : ℕ} (hr : 1 ≤ r) :
    (pathGraph r).spanningTreeCount = 1 :=
  (isTree_pathGraph_of_one_le hr).spanningTreeCount_eq_one

end SpanningTreeCount

/-! ### 2. Unweighted Kirchhoff Cofactor, Temperley's Identity, and Spectral Kirchhoff -/

section SpectralKirchhoff

/-- With constant unit edge weights `1 : R`, `SimpleGraph.weightedLapMatrix` coincides with
Mathlib's unweighted combinatorial Laplacian `SimpleGraph.lapMatrix R`. -/
theorem weightedLapMatrix_one_eq_lapMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.weightedLapMatrix (fun _ _ ↦ (1 : R)) = G.lapMatrix R := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [weightedLapMatrix_apply_same]
    have hdeg : (∑ k : V, if G.Adj k i then (1 : R) else 0) = (G.degree i : R) := by
      rw [G.degree_eq_sum_if_adj]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [adj_comm]
    rw [hdeg, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_eq, adjMatrix_apply]
    simp
  · rw [weightedLapMatrix_apply_of_ne G _ hij, lapMatrix, Matrix.sub_apply, degMatrix,
      diagonal_apply_ne _ hij, adjMatrix_apply, zero_sub]
    split_ifs <;> simp

/-- **Unweighted Kirchhoff Matrix–Tree Theorem**: over any commutative ring `R`, every entry
`(G.lapMatrix R).adjugate x y` of the adjugate of the Laplacian equals `(G.spanningTreeCount : R)`.
-/
theorem adjugate_lapMatrix_eq_spanningTreeCount {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.lapMatrix R).adjugate x y = (G.spanningTreeCount : R) := by
  rw [← G.weightedLapMatrix_one_eq_lapMatrix,
    adjugate_weightedLapMatrix_eq_sum_spanningTree G (fun _ _ ↦ rfl) x y]
  have h1 : ∀ F : G.SpanningTree,
      (∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight (fun _ _ ↦ (1 : R)) e) = 1 :=
    fun F ↦ Finset.prod_eq_one fun e _ ↦ sym2Weight_def _ e
  simp [h1, spanningTreeCount_eq_fintype_card]

/-- **Temperley's Rank-One Perturbation Identity** over any commutative ring `R`: for a finite
simple graph `G` on a nonempty vertex type `V`, adding the constant matrix with all entries `c` to
`G.lapMatrix R` yields determinant `|V|^2 * c * G.spanningTreeCount`. -/
theorem det_lapMatrix_add_const {V R : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (c : R) :
    (G.lapMatrix R + Matrix.of fun _ _ ↦ c).det =
      (Fintype.card V : R) ^ 2 * c * (G.spanningTreeCount : R) := by
  have hvec : (Matrix.of fun _ _ : V ↦ c) = Matrix.vecMulVec (fun _ ↦ c) (fun _ ↦ 1) := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [hvec, Matrix.det_add_vecMulVec, G.det_lapMatrix_eq_zero R, zero_add]
  simp only [dotProduct, mulVec, adjugate_lapMatrix_eq_spanningTreeCount, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Normalized Temperley Identity**: on a nonempty finite vertex type `V`, adding the constant
matrix `(Fintype.card V)⁻¹` to `G.lapMatrix ℝ` yields `(Fintype.card V) * G.spanningTreeCount`. -/
theorem det_lapMatrix_add_const_inv_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ + Matrix.of fun _ _ ↦ (Fintype.card V : ℝ)⁻¹).det =
      (Fintype.card V : ℝ) * (G.spanningTreeCount : ℝ) := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [det_lapMatrix_add_const, sq, mul_assoc ((Fintype.card V : ℝ)), mul_inv_cancel₀ hne, mul_one]

private lemma inner_euclideanSpace_eq_sum {V : Type*} [Fintype V]
    (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫_ℝ = ∑ v : V, x v * y v := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

private lemma norm_sq_euclideanSpace_eq_sum {V : Type*} [Fintype V]
    (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ v : V, (x v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Spectral Kirchhoff Matrix–Tree Theorem**: let `G` be a simple graph on a nonempty finite
vertex type `V`, and let `b` be an orthonormal eigenbasis of `G.lapMatrix ℝ` indexed by `ι` with
eigenvalues `lam : ι → ℝ` such that `b i₀` is constant on `V`. Then
`|V| * G.spanningTreeCount = ∏ i ∈ Finset.univ.erase i₀, lam i`. -/
theorem mul_spanningTreeCount_eq_prod_eigenvalues {V ι : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ) (i₀ : ι) {c : ℝ}
    (hb_eig : ∀ i, G.lapMatrix ℝ *ᵥ ⇑(b i) = lam i • ⇑(b i))
    (hb_const : ∀ x, b i₀ x = c) :
    (Fintype.card V : ℝ) * (G.spanningTreeCount : ℝ) = ∏ i ∈ Finset.univ.erase i₀, lam i := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnorm_i₀ : ∑ _ : V, c ^ 2 = 1 := by
    have h1 : ‖b i₀‖ ^ 2 = 1 := by rw [b.orthonormal.1 i₀, one_pow]
    rw [norm_sq_euclideanSpace_eq_sum] at h1
    simpa [hb_const] using h1
  have hnc2 : n * c ^ 2 = 1 := by
    simpa [n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hnorm_i₀
  have hc2 : c ^ 2 = n⁻¹ := by
    apply mul_left_cancel₀ hn_ne
    rw [hnc2, mul_inv_cancel₀ hn_ne]
  have hL_i₀ : G.lapMatrix ℝ *ᵥ ⇑(b i₀) = 0 := by
    have hfun : (⇑(b i₀) : V → ℝ) = c • (1 : V → ℝ) := by ext x; simp [hb_const x]
    rw [hfun, mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]
  let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ n⁻¹
  let M : Matrix V V ℝ := G.lapMatrix ℝ + J
  let μ : ι → ℝ := fun i ↦ if i = i₀ then 1 else lam i
  have hM_eig : ∀ i : ι, M *ᵥ ⇑(b i) = μ i • ⇑(b i) := fun i ↦ by
    change (G.lapMatrix ℝ + J) *ᵥ ⇑(b i) = μ i • ⇑(b i)
    rw [add_mulVec]
    have hJ_apply : ∀ x : V, (J *ᵥ ⇑(b i)) x = c * ⟪b i₀, b i⟫_ℝ := fun x ↦ by
      rw [inner_euclideanSpace_eq_sum]
      calc
        (J *ᵥ ⇑(b i)) x = ∑ y : V, n⁻¹ * b i y := by simp [J, mulVec, dotProduct]
        _ = n⁻¹ * ∑ y : V, b i y := (Finset.mul_sum _ _ _).symm
        _ = c ^ 2 * ∑ y : V, b i y := by rw [hc2]
        _ = c * ∑ y : V, c * b i y := by
          rw [sq, mul_assoc, Finset.mul_sum]
        _ = c * ∑ y : V, b i₀ y * b i y := by
          congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [hb_const y]
    by_cases hi : i = i₀
    · rw [hi]
      have hin : ⟪b i₀, b i₀⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow]
      ext x
      have hJx : (J *ᵥ ⇑(b i₀)) x = c := by
        have h1 := hJ_apply x
        rw [hi, hin, mul_one] at h1
        exact h1
      simp [hL_i₀, hJx, hb_const x, μ]
    · have hin : ⟪b i₀, b i⟫_ℝ = 0 := b.orthonormal.2 (Ne.symm hi)
      have hJ0 : J *ᵥ ⇑(b i) = 0 := by ext x; simp [hJ_apply x, hin]
      simp [hb_eig i, hJ0, μ, hi]
  let f : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin M
  have hf_eig : ∀ i : ι, f (b.toBasis i) = μ i • b.toBasis i := fun i ↦ by
    apply PiLp.ext
    intro x
    have h := congrFun (hM_eig i) x
    simpa [f, Matrix.toLpLin_apply] using h
  have htoMat : LinearMap.toMatrix b.toBasis b.toBasis f = Matrix.diagonal μ := by
    ext j i
    rw [LinearMap.toMatrix_apply, hf_eig i, map_smul, b.toBasis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Ne.symm hij]
  have hdet_f : LinearMap.det f = M.det := by
    change LinearMap.det (Matrix.toEuclideanLin M) = M.det
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hdet_M : M.det = ∏ i ∈ Finset.univ.erase i₀, lam i := by
    rw [← hdet_f, ← LinearMap.det_toMatrix b.toBasis f, htoMat, Matrix.det_diagonal,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    simp only [μ, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [← G.det_lapMatrix_add_const_inv_card]
  exact hdet_M

end SpectralKirchhoff

/-! ### 3. Cartesian Box Product Eigenbasis and Spanning-Tree Formula -/

section BoxProd

private lemma boxProdVec_orthonormal {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁))
    (b₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)) :
    Orthonormal ℝ
      (fun p : ι₁ × ι₂ ↦
        (WithLp.toLp 2 fun x : V₁ × V₂ ↦ b₁ p.1 x.1 * b₂ p.2 x.2 :
          EuclideanSpace ℝ (V₁ × V₂))) := by
  classical
  let v : ι₁ × ι₂ → EuclideanSpace ℝ (V₁ × V₂) :=
    fun p ↦ WithLp.toLp 2 fun x ↦ b₁ p.1 x.1 * b₂ p.2 x.2
  have hinner : ∀ p q : ι₁ × ι₂, ⟪v p, v q⟫_ℝ = ⟪b₁ p.1, b₁ q.1⟫_ℝ * ⟪b₂ p.2, b₂ q.2⟫_ℝ := by
    intro p q
    rw [inner_euclideanSpace_eq_sum, inner_euclideanSpace_eq_sum, inner_euclideanSpace_eq_sum,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
    simp only [v]
    ring
  rw [orthonormal_iff_ite]
  intro p q
  rw [hinner p q]
  by_cases hpq : p = q
  · subst hpq
    have h1 : ⟪b₁ p.1, b₁ p.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b₁.orthonormal.1 p.1, one_pow]
    have h2 : ⟪b₂ p.2, b₂ p.2⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b₂.orthonormal.1 p.2, one_pow]
    rw [h1, h2, mul_one]
    simp
  · by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
      simp [hpq, b₂.orthonormal.2 h2]
    · simp [hpq, b₁.orthonormal.2 h1]

private lemma boxProdVec_orthogonal_eq_bot {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁))
    (b₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)) :
    (Submodule.span ℝ
      (Set.range fun p : ι₁ × ι₂ ↦
        (WithLp.toLp 2 fun x : V₁ × V₂ ↦ b₁ p.1 x.1 * b₂ p.2 x.2 :
          EuclideanSpace ℝ (V₁ × V₂))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ i : ι₁, ∀ j : ι₂,
      ⟪(WithLp.toLp 2 fun x : V₁ × V₂ ↦ b₁ i x.1 * b₂ j x.2 : EuclideanSpace ℝ (V₁ × V₂)),
        f⟫_ℝ = 0 := fun i j ↦
    (Submodule.mem_orthogonal _ _).mp hf _
      (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hg : ∀ j : ι₂,
      (WithLp.toLp 2 fun x₁ : V₁ ↦ ∑ x₂ : V₂, b₂ j x₂ * f (x₁, x₂) :
        EuclideanSpace ℝ V₁) = 0 := fun j ↦ by
    let gj : EuclideanSpace ℝ V₁ := WithLp.toLp 2 fun x₁ ↦ ∑ x₂ : V₂, b₂ j x₂ * f (x₁, x₂)
    let vij : ι₁ → EuclideanSpace ℝ (V₁ × V₂) :=
      fun i ↦ WithLp.toLp 2 fun x ↦ b₁ i x.1 * b₂ j x.2
    have hgj_inner : ∀ i : ι₁, ⟪b₁ i, gj⟫_ℝ = 0 := fun i ↦ by
      calc
        ⟪b₁ i, gj⟫_ℝ = ∑ x₁ : V₁, b₁ i x₁ * ∑ x₂ : V₂, b₂ j x₂ * f (x₁, x₂) :=
          inner_euclideanSpace_eq_sum _ _
        _ = ∑ x : V₁ × V₂, (vij i) x * f x := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x₂ _ ↦ by simp only [vij]; ring
        _ = ⟪vij i, f⟫_ℝ := (inner_euclideanSpace_eq_sum (vij i) f).symm
        _ = 0 := horth i j
    change gj = 0
    rw [← b₁.sum_repr' gj]
    simp [hgj_inner]
  apply PiLp.ext
  rintro ⟨x₁, x₂⟩
  let fx₁ : EuclideanSpace ℝ V₂ := WithLp.toLp 2 fun y₂ ↦ f (x₁, y₂)
  have hfx₁ : fx₁ = 0 := by
    have hinner₂ : ∀ j : ι₂, ⟪b₂ j, fx₁⟫_ℝ = 0 := fun j ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp (hg j)) x₁
      simpa [fx₁, inner_euclideanSpace_eq_sum] using h0
    rw [← b₂.sum_repr' fx₁]
    simp [hinner₂]
  exact congrFun (congrArg WithLp.ofLp hfx₁) x₂

/-- Tensor-product orthonormal basis on `EuclideanSpace ℝ (V₁ × V₂)` formed from orthonormal bases
`b₁` on `EuclideanSpace ℝ V₁` and `b₂` on `EuclideanSpace ℝ V₂`, sending `p = (i, j)` to
`x ↦ b₁ i x.1 * b₂ j x.2`. -/
noncomputable def boxProdOrthonormalBasis {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁))
    (b₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)) :
    OrthonormalBasis (ι₁ × ι₂) ℝ (EuclideanSpace ℝ (V₁ × V₂)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot
    (boxProdVec_orthonormal b₁ b₂)
    (boxProdVec_orthogonal_eq_bot b₁ b₂)

/-- Vector-level formula for `SimpleGraph.boxProdOrthonormalBasis`. -/
theorem boxProdOrthonormalBasis_def {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁))
    (b₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)) (p : ι₁ × ι₂) :
    boxProdOrthonormalBasis b₁ b₂ p = WithLp.toLp 2 fun x ↦ b₁ p.1 x.1 * b₂ p.2 x.2 := by
  unfold boxProdOrthonormalBasis
  exact congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk _ _) p

/-- Coordinate evaluation of `SimpleGraph.boxProdOrthonormalBasis`. -/
@[simp, grind =]
theorem boxProdOrthonormalBasis_apply {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁))
    (b₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)) (p : ι₁ × ι₂) (x : V₁ × V₂) :
    boxProdOrthonormalBasis b₁ b₂ p x = b₁ p.1 x.1 * b₂ p.2 x.2 := by
  rw [boxProdOrthonormalBasis_def]

/-- Every vector of `boxProdOrthonormalBasis b₁ b₂` is a Laplacian eigenvector of the Cartesian box
product `G₁.boxProd G₂` with eigenvalue `lam₁ p.1 + lam₂ p.2`. -/
theorem lapMatrix_mulVec_boxProdOrthonormalBasis {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {b₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁)} {lam₁ : ι₁ → ℝ}
    {b₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)} {lam₂ : ι₂ → ℝ}
    (hb₁ : ∀ i, G₁.lapMatrix ℝ *ᵥ ⇑(b₁ i) = lam₁ i • ⇑(b₁ i))
    (hb₂ : ∀ j, G₂.lapMatrix ℝ *ᵥ ⇑(b₂ j) = lam₂ j • ⇑(b₂ j))
    (p : ι₁ × ι₂) :
    (G₁.boxProd G₂).lapMatrix ℝ *ᵥ ⇑(boxProdOrthonormalBasis b₁ b₂ p) =
      (lam₁ p.1 + lam₂ p.2) • ⇑(boxProdOrthonormalBasis b₁ b₂ p) := by
  ext ⟨x₁, x₂⟩
  rw [lapMatrix_mulVec_apply', neighborFinset_boxProd, Finset.sum_disjUnion,
    Finset.sum_product, Finset.sum_product]
  simp only [Finset.sum_singleton, boxProdOrthonormalBasis_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ y₁ ∈ G₁.neighborFinset x₁, (b₁ p.1 x₁ * b₂ p.2 x₂ - b₁ p.1 y₁ * b₂ p.2 x₂)) =
      lam₁ p.1 * b₁ p.1 x₁ * b₂ p.2 x₂ := by
    calc
      (∑ y₁ ∈ G₁.neighborFinset x₁, (b₁ p.1 x₁ * b₂ p.2 x₂ - b₁ p.1 y₁ * b₂ p.2 x₂))
          = (∑ y₁ ∈ G₁.neighborFinset x₁, (b₁ p.1 x₁ - b₁ p.1 y₁)) * b₂ p.2 x₂ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (G₁.lapMatrix ℝ *ᵥ ⇑(b₁ p.1)) x₁ * b₂ p.2 x₂ := by rw [← lapMatrix_mulVec_apply']
      _ = lam₁ p.1 * b₁ p.1 x₁ * b₂ p.2 x₂ := by rw [hb₁ p.1]; rfl
  have h2 : (∑ y₂ ∈ G₂.neighborFinset x₂, (b₁ p.1 x₁ * b₂ p.2 x₂ - b₁ p.1 x₁ * b₂ p.2 y₂)) =
      b₁ p.1 x₁ * (lam₂ p.2 * b₂ p.2 x₂) := by
    calc
      (∑ y₂ ∈ G₂.neighborFinset x₂, (b₁ p.1 x₁ * b₂ p.2 x₂ - b₁ p.1 x₁ * b₂ p.2 y₂))
          = b₁ p.1 x₁ * ∑ y₂ ∈ G₂.neighborFinset x₂, (b₂ p.2 x₂ - b₂ p.2 y₂) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = b₁ p.1 x₁ * (G₂.lapMatrix ℝ *ᵥ ⇑(b₂ p.2)) x₂ := by rw [← lapMatrix_mulVec_apply']
      _ = b₁ p.1 x₁ * (lam₂ p.2 * b₂ p.2 x₂) := by rw [hb₂ p.2]; rfl
  rw [h1, h2]
  ring

private lemma eigenvalue_const_eq_zero {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ) (i₀ : ι) {c : ℝ}
    (hb_eig : ∀ i, G.lapMatrix ℝ *ᵥ ⇑(b i) = lam i • ⇑(b i))
    (hb_const : ∀ x, b i₀ x = c) :
    lam i₀ = 0 := by
  have hnorm : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have hne : b i₀ ≠ 0 := by intro h0; simp [h0] at hnorm
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, b i₀ x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (PiLp.ext hall)
  have hL0 : G.lapMatrix ℝ *ᵥ ⇑(b i₀) = 0 := by
    have hfun : (⇑(b i₀) : V → ℝ) = c • (1 : V → ℝ) := by ext x; simp [hb_const x]
    rw [hfun, mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]
  have h := congrFun ((hb_eig i₀).symm.trans hL0) x₀
  simpa [hx₀] using h

/-- **Cartesian Box-Product Spanning-Tree Formula**: for finite simple graphs `G₁` and `G₂` on
nonempty vertex types `V₁` and `V₂` with orthonormal Laplacian eigenbases `(b₁, lam₁, i₁)` and
`(b₂, lam₂, i₂)` whose `i₁`-th and `i₂`-th vectors are constant,
`τ(G₁ □ G₂) = τ(G₁) * τ(G₂) * ∏_{j ≠ i₁} ∏_{k ≠ i₂} (lam₁ j + lam₂ k)`. -/
theorem spanningTreeCount_boxProd_eq_mul_prod {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (b₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁)) (lam₁ : ι₁ → ℝ) (i₁ : ι₁)
    (b₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)) (lam₂ : ι₂ → ℝ) (i₂ : ι₂)
    {c₁ c₂ : ℝ}
    (hb₁_eig : ∀ i, G₁.lapMatrix ℝ *ᵥ ⇑(b₁ i) = lam₁ i • ⇑(b₁ i))
    (hb₁_const : ∀ x, b₁ i₁ x = c₁)
    (hb₂_eig : ∀ j, G₂.lapMatrix ℝ *ᵥ ⇑(b₂ j) = lam₂ j • ⇑(b₂ j))
    (hb₂_const : ∀ y, b₂ i₂ y = c₂) :
    ((G₁.boxProd G₂).spanningTreeCount : ℝ) =
      (G₁.spanningTreeCount : ℝ) * (G₂.spanningTreeCount : ℝ) *
        ∏ j ∈ Finset.univ.erase i₁, ∏ k ∈ Finset.univ.erase i₂, (lam₁ j + lam₂ k) := by
  have hlam₁_zero : lam₁ i₁ = 0 := eigenvalue_const_eq_zero G₁ b₁ lam₁ i₁ hb₁_eig hb₁_const
  have hlam₂_zero : lam₂ i₂ = 0 := eigenvalue_const_eq_zero G₂ b₂ lam₂ i₂ hb₂_eig hb₂_const
  have hsp₁ := mul_spanningTreeCount_eq_prod_eigenvalues G₁ b₁ lam₁ i₁ hb₁_eig hb₁_const
  have hsp₂ := mul_spanningTreeCount_eq_prod_eigenvalues G₂ b₂ lam₂ i₂ hb₂_eig hb₂_const
  have hconst_box : ∀ x : V₁ × V₂, boxProdOrthonormalBasis b₁ b₂ (i₁, i₂) x = c₁ * c₂ :=
    fun x ↦ by rw [boxProdOrthonormalBasis_apply, hb₁_const x.1, hb₂_const x.2]
  have hsp_box := mul_spanningTreeCount_eq_prod_eigenvalues (G₁.boxProd G₂)
    (boxProdOrthonormalBasis b₁ b₂) (fun p ↦ lam₁ p.1 + lam₂ p.2) (i₁, i₂)
    (lapMatrix_mulVec_boxProdOrthonormalBasis hb₁_eig hb₂_eig) hconst_box
  let E₁ : Finset ι₁ := Finset.univ.erase i₁
  let E₂ : Finset ι₂ := Finset.univ.erase i₂
  let S₁ : Finset (ι₁ × ι₂) := E₁ ×ˢ {i₂}
  let S₂ : Finset (ι₁ × ι₂) := {i₁} ×ˢ E₂
  let S₃ : Finset (ι₁ × ι₂) := E₁ ×ˢ E₂
  have hd₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨j, k⟩ h1 h2
    simp only [S₁, S₂, E₁, Finset.mem_product, Finset.mem_erase, Finset.mem_singleton] at h1 h2
    exact h1.1.1 h2.1
  have hd₁₂_₃ : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    rintro ⟨j, k⟩ h12 h3
    simp only [S₁, S₂, S₃, E₁, E₂, Finset.mem_union, Finset.mem_product, Finset.mem_erase,
      Finset.mem_singleton] at h12 h3
    rcases h12 with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact h3.2.1 rfl
    · exact h3.1.1 rfl
  have hpart : (Finset.univ : Finset (ι₁ × ι₂)).erase (i₁, i₂) = (S₁ ∪ S₂) ∪ S₃ := by
    ext ⟨j, k⟩
    simp only [S₁, S₂, S₃, E₁, E₂, Finset.mem_erase, Finset.mem_univ, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, and_true]
    by_cases hj : j = i₁ <;> by_cases hk : k = i₂ <;> simp [hj, hk]
  have hprod₁ : (∏ p ∈ S₁, (lam₁ p.1 + lam₂ p.2)) = ∏ j ∈ E₁, lam₁ j := by
    simp [S₁, hlam₂_zero]
  have hprod₂ : (∏ p ∈ S₂, (lam₁ p.1 + lam₂ p.2)) = ∏ k ∈ E₂, lam₂ k := by
    simp [S₂, hlam₁_zero]
  have hprod₃ : (∏ p ∈ S₃, (lam₁ p.1 + lam₂ p.2)) = ∏ j ∈ E₁, ∏ k ∈ E₂, (lam₁ j + lam₂ k) := by
    simp [S₃, Finset.prod_product]
  rw [hpart, Finset.prod_union hd₁₂_₃, Finset.prod_union hd₁₂, hprod₁, hprod₂, hprod₃,
    ← hsp₁, ← hsp₂, Fintype.card_prod, Nat.cast_mul] at hsp_box
  have hn₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero hn₁ hn₂)
  linear_combination hsp_box

end BoxProd

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- The edgeless graph `⊥` on `Fin 2` is disconnected and has `0` spanning trees. -/
theorem spanningTreeCount_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).spanningTreeCount = 0 := by
  refine spanningTreeCount_of_not_connected fun h ↦ ?_
  have h01 : (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 := h 0 1
  rw [reachable_bot] at h01
  exact absurd h01 (by decide)

/-- The complete graph `⊤` on `Fin 3` ($K_3$) has `3` spanning trees ($3^{3-2} = 3$). -/
theorem spanningTreeCount_top_fin_three : (⊤ : SimpleGraph (Fin 3)).spanningTreeCount = 3 := by
  have hadj := adjugate_lapMatrix_eq_spanningTreeCount (R := ℤ) (⊤ : SimpleGraph (Fin 3)) 0 0
  rw [← weightedLapMatrix_one_eq_lapMatrix] at hadj
  have heval : ((⊤ : SimpleGraph (Fin 3)).weightedLapMatrix (fun _ _ ↦ (1 : ℤ))).adjugate 0 0 =
      3 := by
    rw [Matrix.adjugate_apply, Matrix.det_fin_three]
    simp [Matrix.updateRow_apply, weightedLapMatrix_def, Fin.sum_univ_three]
  exact_mod_cast hadj.symm.trans heval

private noncomputable def pathGraphTwoVec (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun x : Fin 2 ↦
    if i = 0 then (Real.sqrt 2)⁻¹ else if x = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹

private lemma pathGraphTwoVec_orthonormal : Orthonormal ℝ pathGraphTwoVec := by
  rw [orthonormal_iff_ite]
  intro i j
  have hs2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = 1
    nlinarith [hs2]
  · change ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * -(Real.sqrt 2)⁻¹ : ℝ) = 0
    ring
  · change ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + -(Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = 0
    ring
  · change ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + -(Real.sqrt 2)⁻¹ * -(Real.sqrt 2)⁻¹ : ℝ) = 1
    nlinarith [hs2]

private lemma pathGraphTwoVec_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range pathGraphTwoVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have h0 : ⟪pathGraphTwoVec 0, f⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨0, rfl⟩)
  have h1 : ⟪pathGraphTwoVec 1, f⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨1, rfl⟩)
  rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_two] at h0 h1
  change (Real.sqrt 2)⁻¹ * f 0 + (Real.sqrt 2)⁻¹ * f 1 = 0 at h0
  change (Real.sqrt 2)⁻¹ * f 0 + -(Real.sqrt 2)⁻¹ * f 1 = 0 at h1
  have hs_ne : ((Real.sqrt 2)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hf0 : f 0 = 0 := by
    apply mul_left_cancel₀ hs_ne
    linarith
  have hf1 : f 1 = 0 := by
    apply mul_left_cancel₀ hs_ne
    linarith
  apply PiLp.ext
  intro x
  fin_cases x
  · exact hf0
  · exact hf1

private noncomputable def pathGraphTwoEigenbasis :
    OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot pathGraphTwoVec_orthonormal pathGraphTwoVec_orthogonal_eq_bot

private lemma pathGraphTwoEigenbasis_apply (i x : Fin 2) :
    pathGraphTwoEigenbasis i x = pathGraphTwoVec i x := by
  unfold pathGraphTwoEigenbasis
  exact congrFun
    (congrArg WithLp.ofLp (congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk _ _) i)) x

/-- The Cartesian box product `(pathGraph 2).boxProd (pathGraph 2)` (isomorphic to the $4$-cycle
$C_4$) has `4` spanning trees, verified via the spectral box-product formula
`SimpleGraph.spanningTreeCount_boxProd_eq_mul_prod`. -/
theorem spanningTreeCount_boxProd_pathGraph_two :
    ((pathGraph 2).boxProd (pathGraph 2)).spanningTreeCount = 4 := by
  have hnb0 : (pathGraph 2).neighborFinset 0 = {1} := by decide
  have hnb1 : (pathGraph 2).neighborFinset 1 = {0} := by decide
  have heig : ∀ i : Fin 2,
      (pathGraph 2).lapMatrix ℝ *ᵥ ⇑(pathGraphTwoEigenbasis i) =
        (![(0 : ℝ), 2] i) • ⇑(pathGraphTwoEigenbasis i) := by
    intro i
    ext x
    rw [lapMatrix_mulVec_apply']
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl
    · simp [hnb0, pathGraphTwoEigenbasis_apply, pathGraphTwoVec]
    · simp [hnb1, pathGraphTwoEigenbasis_apply, pathGraphTwoVec]
    · simp only [hnb0, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pathGraphTwoEigenbasis_apply,
        pathGraphTwoVec, PiLp.toLp_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      ring
    · simp only [hnb1, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pathGraphTwoEigenbasis_apply,
        pathGraphTwoVec, PiLp.toLp_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      ring
  have hconst : ∀ x : Fin 2, pathGraphTwoEigenbasis 0 x = (Real.sqrt 2)⁻¹ := by
    intro x
    rw [pathGraphTwoEigenbasis_apply]
    rfl
  have hbox := spanningTreeCount_boxProd_eq_mul_prod (pathGraph 2) (pathGraph 2)
    pathGraphTwoEigenbasis ![(0 : ℝ), 2] 0 pathGraphTwoEigenbasis ![(0 : ℝ), 2] 0
    heig hconst heig hconst
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [spanningTreeCount_pathGraph (by decide : 1 ≤ 2), herase, Finset.prod_singleton,
    Finset.prod_singleton] at hbox
  norm_num at hbox
  exact_mod_cast hbox

end Witnesses

end SimpleGraph
