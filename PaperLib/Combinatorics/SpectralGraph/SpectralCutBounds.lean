/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import Mathlib.Combinatorics.SimpleGraph.Density

import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Normalized Adjacency Matrix, Hoffman Equality, and Alon–Milman / Tanner Cheeger Bounds

This module develops the spectral theory of the normalized adjacency matrix
`SimpleGraph.normAdjMatrix`, the Hoffman independence-ratio bound together with its eigenspace
equality characterization, the Alon–Milman / Tanner discrete Cheeger inequality with its eigenspace
equality characterization, and concrete `[Nontrivial]` sharp and non-sharp witnesses on `K_3` and
`C_4`:

1. **Normalized adjacency matrix (`SimpleGraph.normAdjMatrix`)**: `(1 / d) • G.adjMatrix ℝ`,
   symmetry, Hermitian property, eigenspace correspondence with
   `SimpleGraph.adjEuclideanEigenspace`, and positive-scaling eigenvalue correspondence
   `eigenvalues₀_normAdjMatrix_eq`.
2. **Regular and connected spectral basics**: `normAdjMatrix_mulVec_one`, universal spectral
   enclosure `[-1, 1]` (`abs_eigenvalues₀_normAdjMatrix_le_one`), top eigenvalue `1`
   (`eigenvalues₀_zero_normAdjMatrix_eq_one`), connected Perron eigenspace characterization
   `Connected.adjEuclideanEigenspace_degree_eq_span_one`, and strict second-eigenvalue gap
   `Connected.eigenvalues₀_one_normAdjMatrix_lt_one` for `2 ≤ Fintype.card V`.
3. **Hoffman ratio bound & equality characterization**: for `k`-regular graphs (`1 ≤ k`),
   `hoffman_indep_card_le`, `mem_adjEuclideanEigenspace_of_hoffman_eq`,
   `sum_indicator_eq_zero_of_hoffman_eq`, and `sum_compl_indicator_eq_zero_of_hoffman_eq`.
4. **Alon–Milman / Tanner Cheeger bound & equality characterization**: using
   `SimpleGraph.edgeCutCount` (distinct from `BipartiteEditDistance`'s two-argument
   `SimpleGraph.cutEdgeCount` to prevent declaration collisions, agreeing with
   `G.cutEdgeCount W Wᶜ`), `one_sub_second_eig_mul_le_edgeCutCount`,
   `one_sub_second_eig_le_cut_ratio`, `mem_adjEuclideanEigenspace_of_cheeger_eq`,
   `sum_indicator_eq_zero_of_cheeger_eq`, and `sum_compl_indicator_eq_zero_of_cheeger_eq`.
5. **Concrete `[Nontrivial]` witnesses**: sharp Hoffman equality on `K_3`
   (`⊤ : SimpleGraph (Fin 3)`), sharp and non-sharp Hoffman witnesses on `C_4` (`cycleGraph 4`),
   and sharp and non-sharp Cheeger witnesses on `C_4`.

## Main declarations

- `SimpleGraph.normAdjMatrix`, `SimpleGraph.normAdjMatrix_def`, `SimpleGraph.normAdjMatrix_apply`,
  `SimpleGraph.isSymm_normAdjMatrix`, `SimpleGraph.isHermitian_normAdjMatrix`,
  `SimpleGraph.normAdjMatrix_mulVec_eq_smul_iff`,
  `SimpleGraph.toEuclideanLin_normAdjMatrix_eq_smul_iff`,
  `SimpleGraph.ker_normAdjMatrix_sub_eq_adjEuclideanEigenspace`,
  `SimpleGraph.eigenvalues₀_normAdjMatrix_eq`.
- `SimpleGraph.adjMatrix_mulVec_one_of_regular`, `SimpleGraph.normAdjMatrix_mulVec_one`,
  `SimpleGraph.abs_eigenvalues₀_normAdjMatrix_le_one`,
  `SimpleGraph.eigenvalues₀_zero_normAdjMatrix_eq_one`,
  `SimpleGraph.eigenvalues₀_last_normAdjMatrix_lt_zero`,
  `SimpleGraph.Connected.adjEuclideanEigenspace_degree_eq_span_one`,
  `SimpleGraph.Connected.finrank_adjEuclideanEigenspace_degree_eq_one`,
  `SimpleGraph.Connected.eigenvalues₀_one_normAdjMatrix_lt_one`.
- `SimpleGraph.hoffman_indep_card_mul_le`, `SimpleGraph.hoffman_indep_card_le`,
  `SimpleGraph.mem_adjEuclideanEigenspace_of_hoffman_eq`,
  `SimpleGraph.sum_indicator_eq_zero_of_hoffman_eq`,
  `SimpleGraph.sum_compl_indicator_eq_zero_of_hoffman_eq`.
- `SimpleGraph.edgeCutCount`, `SimpleGraph.edgeCutCount_def`,
  `SimpleGraph.edgeCutCount_eq_card_filter`, `SimpleGraph.edgeCutCount_compl`,
  `SimpleGraph.one_sub_second_eig_mul_le_edgeCutCount`,
  `SimpleGraph.one_sub_second_eig_le_cut_ratio`,
  `SimpleGraph.mem_adjEuclideanEigenspace_of_cheeger_mul_eq`,
  `SimpleGraph.mem_adjEuclideanEigenspace_of_cheeger_eq`,
  `SimpleGraph.sum_indicator_eq_zero_of_cheeger_eq`,
  `SimpleGraph.sum_compl_indicator_eq_zero_of_cheeger_eq`.
- Concrete witnesses on `K_3` and `C_4`.

## References

* Catherine Babecki, Rekha R. Thomas, *Graphical Designs and Gale Duality*, arXiv:2204.01873
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Private Spectral Helpers -/

section PrivateHelpers

private lemma eigenvalues₀_eq_of_orthonormalBasis {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext
      intro x
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private lemma eigenvalues₀_smul_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) :
    (hA.smul (IsSelfAdjoint.all c)).eigenvalues₀ = fun i ↦ c * hA.eigenvalues₀ i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  refine eigenvalues₀_eq_of_orthonormalBasis (hA.smul (IsSelfAdjoint.all c)) B
    (fun i ↦ c * hA.eigenvalues₀ i) ?_ ?_
  · intro i j hij
    exact mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc.le
  · intro k
    have hBk : (⇑(B k) : V → ℝ) = ⇑(hA.eigenvectorBasis (e k)) :=
      congrArg WithLp.ofLp (by simp [B] : B k = hA.eigenvectorBasis (e k))
    rw [hBk, Matrix.smul_mulVec, hA.mulVec_eigenvectorBasis (e k)]
    have heig : hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [heig, smul_smul]

private lemma spectral_quad_and_residual_norm_sq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (μ : ℝ) (y : V → ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      hA.eigenvectorBasis.reindex e.symm
    let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (y ⬝ᵥ y = ∑ j : Fin (Fintype.card V), (b.repr yL j) ^ 2) ∧
      (y ⬝ᵥ (A *ᵥ y) = ∑ j : Fin (Fintype.card V), hA.eigenvalues₀ j * (b.repr yL j) ^ 2) ∧
      (‖Matrix.toEuclideanLin A yL - μ • yL‖ ^ 2 =
        ∑ j : Fin (Fintype.card V), (hA.eigenvalues₀ j - μ) ^ 2 * (b.repr yL j) ^ 2) := by
  intro e b yL
  have hnorm_y : y ⬝ᵥ y = ∑ j : Fin (Fintype.card V), (b.repr yL j) ^ 2 := by
    calc y ⬝ᵥ y = ‖yL‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [yL, dotProduct, Real.norm_eq_abs, sq]
      _ = ‖b.repr yL‖ ^ 2 := (LinearIsometryEquiv.norm_map b.repr yL).symm ▸ rfl
      _ = ∑ j : Fin (Fintype.card V), (b.repr yL j) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs, sq_abs]
  have hrepr_A : ∀ j : Fin (Fintype.card V),
      b.repr (Matrix.toEuclideanLin A yL) j = hA.eigenvalues₀ j * b.repr yL j := fun j ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, yL]
    have hsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA
    have hBj : A *ᵥ ⇑(b j) = hA.eigenvalues₀ j • ⇑(b j) := by
      have hev := hA.mulVec_eigenvectorBasis (e j)
      simpa [b, Matrix.IsHermitian.eigenvalues, e] using hev
    rw [dotProduct_comm, ← hsymm.dotProduct_mulVec_comm, hBj, dotProduct_smul, smul_eq_mul]
  have hquad : y ⬝ᵥ (A *ᵥ y) =
      ∑ j : Fin (Fintype.card V), hA.eigenvalues₀ j * (b.repr yL j) ^ 2 := by
    calc y ⬝ᵥ (A *ᵥ y) = ⟪yL, Matrix.toEuclideanLin A yL⟫_ℝ := by
            rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
            rfl
      _ = ⟪b.repr yL, b.repr (Matrix.toEuclideanLin A yL)⟫_ℝ :=
            (b.repr.inner_map_map _ _).symm
      _ = ∑ j : Fin (Fintype.card V), hA.eigenvalues₀ j * (b.repr yL j) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            simp only [dotProduct, hrepr_A]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hres : ‖Matrix.toEuclideanLin A yL - μ • yL‖ ^ 2 =
      ∑ j : Fin (Fintype.card V), (hA.eigenvalues₀ j - μ) ^ 2 * (b.repr yL j) ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map b.repr, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hrepr_A]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hnorm_y, hquad, hres⟩

private lemma min_eig_rayleigh_le_and_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (y : V → ℝ) :
    let μ_min := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    μ_min * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y) ∧
      (y ⬝ᵥ (A *ᵥ y) = μ_min * (y ⬝ᵥ y) → A *ᵥ y = μ_min • y) := by
  intro μ_min
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
  obtain ⟨hnorm, hquad, hres⟩ := spectral_quad_and_residual_norm_sq hA μ_min y
  change y ⬝ᵥ y = ∑ j, (b.repr yL j) ^ 2 at hnorm
  change y ⬝ᵥ (A *ᵥ y) = ∑ j, hA.eigenvalues₀ j * (b.repr yL j) ^ 2 at hquad
  change ‖Matrix.toEuclideanLin A yL - μ_min • yL‖ ^ 2 =
    ∑ j, (hA.eigenvalues₀ j - μ_min) ^ 2 * (b.repr yL j) ^ 2 at hres
  have hle_eig : ∀ j : Fin (Fintype.card V), μ_min ≤ hA.eigenvalues₀ j := fun j ↦
    hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt j.is_lt)
  have hray : μ_min * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y) := by
    rw [hnorm, hquad, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle_eig j) (sq_nonneg _)
  refine ⟨hray, fun heq ↦ ?_⟩
  have hdiff : ∑ j : Fin (Fintype.card V), (hA.eigenvalues₀ j - μ_min) * (b.repr yL j) ^ 2 = 0 := by
    have hsub : y ⬝ᵥ (A *ᵥ y) - μ_min * (y ⬝ᵥ y) = 0 := sub_eq_zero.mpr heq
    rw [hquad, hnorm, Finset.mul_sum, ← Finset.sum_sub_distrib] at hsub
    simpa [sub_mul] using hsub
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (Fintype.card V))),
      (hA.eigenvalues₀ j - μ_min) * (b.repr yL j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hle_eig j)) (sq_nonneg _)).mp hdiff
  have hres0 : ‖Matrix.toEuclideanLin A yL - μ_min • yL‖ ^ 2 = 0 := by
    rw [hres]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 := hterm j hj
    calc (hA.eigenvalues₀ j - μ_min) ^ 2 * (b.repr yL j) ^ 2
        = (hA.eigenvalues₀ j - μ_min) * ((hA.eigenvalues₀ j - μ_min) * (b.repr yL j) ^ 2) := by
            ring
      _ = 0 := by rw [hj0, mul_zero]
  have hlin0 : Matrix.toEuclideanLin A yL - μ_min • yL = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hres0)
  have hlin : Matrix.toEuclideanLin A yL = μ_min • yL := sub_eq_zero.mp hlin0
  exact funext fun v ↦ congrArg (fun z : EuclideanSpace ℝ V ↦ z v) hlin

private lemma centered_indicator_sum_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (S : Finset V) :
    ∑ v : V, ((if v ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (Fintype.card V : ℝ)) = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp [hn]
  ring

private lemma centered_indicator_dot_self {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (S : Finset V) :
    let y : V → ℝ := fun v ↦ (if v ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (Fintype.card V : ℝ)
    y ⬝ᵥ y = (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) / (Fintype.card V : ℝ) := by
  intro y
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c : ℝ := (S.card : ℝ) / (Fintype.card V : ℝ)
  have hexp : ∀ v : V, y v * y v =
      (if v ∈ S then (1 : ℝ) else 0) - 2 * c * (if v ∈ S then (1 : ℝ) else 0) + c * c := fun v ↦ by
    dsimp only [y, c]
    split_ifs <;> ring
  simp only [dotProduct, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  dsimp only [c]
  field_simp [hn]
  ring

private lemma sum_indicator_eq_zero_of_centered_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (W : Finset V) {θ₀ θ : ℝ}
    (hmem : WithLp.toLp 2 (fun v ↦ (if v ∈ W then (1 : ℝ) else 0) -
      (W.card : ℝ) / (Fintype.card V : ℝ)) ∈ G.adjEuclideanEigenspace θ₀)
    (hθk : θ ≠ (k : ℝ)) (hθ₀ : θ ≠ θ₀) {φ : EuclideanSpace ℝ V}
    (hφ : φ ∈ G.adjEuclideanEigenspace θ) :
    ∑ v ∈ W, φ v = 0 := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hones_mem : ones ∈ G.adjEuclideanEigenspace (k : ℝ) := by
    rw [G.mem_adjEuclideanEigenspace_iff]
    ext v
    simpa [ones] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  have horth_ones : ⟪φ, ones⟫_ℝ = 0 :=
    inner_eq_zero_symm.mp (G.isOrtho_adjEuclideanEigenspace hθk hφ ones hones_mem)
  have hsum_φ : ∑ v : V, φ v = 0 := by
    simpa [ones, PiLp.inner_apply] using horth_ones
  let yL : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦
    (if v ∈ W then (1 : ℝ) else 0) - (W.card : ℝ) / (Fintype.card V : ℝ)
  have horth_y : ⟪φ, yL⟫_ℝ = 0 :=
    inner_eq_zero_symm.mp (G.isOrtho_adjEuclideanEigenspace hθ₀ hφ yL hmem)
  have hexp : ⟪φ, yL⟫_ℝ = (∑ v ∈ W, φ v) -
      ((W.card : ℝ) / (Fintype.card V : ℝ)) * (∑ v : V, φ v) := by
    rw [PiLp.inner_apply]
    have h1 : ∑ x : V, ((if x ∈ W then (1 : ℝ) else 0) -
        (W.card : ℝ) / (Fintype.card V : ℝ)) * φ x =
        (∑ x : V, (if x ∈ W then φ x else 0)) -
          ((W.card : ℝ) / (Fintype.card V : ℝ)) * (∑ x : V, φ x) := by
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : (∑ x : V, if x ∈ W then φ x else 0) = ∑ x ∈ W, φ x := by
      simp [Finset.sum_ite_mem]
    simpa [RCLike.inner_apply, conj_trivial, yL, h2] using h1
  rw [hsum_φ, mul_zero, sub_zero] at hexp
  exact hexp.symm.trans horth_y

end PrivateHelpers

/-! ### 2. Normalized Adjacency Matrix and Eigenspace Bridges -/

section NormAdjMatrix

/-- The `d`-normalized real adjacency matrix `(1 / d) • G.adjMatrix ℝ` of a simple graph `G`. -/
noncomputable def normAdjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) :
    Matrix V V ℝ :=
  (1 / d) • G.adjMatrix ℝ

/-- Definitional expansion of `SimpleGraph.normAdjMatrix`. -/
theorem normAdjMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) :
    G.normAdjMatrix d = (1 / d) • G.adjMatrix ℝ :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.normAdjMatrix`. -/
@[simp, grind =]
theorem normAdjMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ)
    (u v : V) :
    G.normAdjMatrix d u v = if G.Adj u v then 1 / d else 0 := by
  simp [normAdjMatrix_def, adjMatrix_apply]

/-- For every scalar `d : ℝ`, `G.normAdjMatrix d` is a symmetric matrix. -/
theorem isSymm_normAdjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) :
    (G.normAdjMatrix d).IsSymm := by
  ext u v
  simp [adj_comm]

/-- For every scalar `d : ℝ`, `G.normAdjMatrix d` is Hermitian over `ℝ`. -/
theorem isHermitian_normAdjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) :
    (G.normAdjMatrix d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_normAdjMatrix d)

/-- Eigenvector correspondence between `G.normAdjMatrix d` and `G.adjMatrix ℝ` when `d ≠ 0`. -/
theorem normAdjMatrix_mulVec_eq_smul_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} (hd : d ≠ 0) (x : V → ℝ) (μ : ℝ) :
    G.normAdjMatrix d *ᵥ x = μ • x ↔ G.adjMatrix ℝ *ᵥ x = (d * μ) • x := by
  rw [normAdjMatrix_def, Matrix.smul_mulVec]
  constructor
  · intro h
    have h' := congrArg (d • ·) h
    simp only [smul_smul, one_div, mul_inv_cancel₀ hd, one_smul] at h'
    exact h'
  · intro h
    rw [h, smul_smul]
    simp [one_div, inv_mul_cancel_left₀ hd]

/-- `EuclideanSpace` eigenvector correspondence between `G.normAdjMatrix d` and
`G.adjEuclideanEigenspace (d * μ)` when `d ≠ 0`. -/
theorem toEuclideanLin_normAdjMatrix_eq_smul_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℝ} (hd : d ≠ 0)
    (x : EuclideanSpace ℝ V) (μ : ℝ) :
    Matrix.toEuclideanLin (G.normAdjMatrix d) x = μ • x ↔
      x ∈ G.adjEuclideanEigenspace (d * μ) := by
  rw [G.mem_adjEuclideanEigenspace_iff, ← G.normAdjMatrix_mulVec_eq_smul_iff hd (⇑x) μ]
  constructor
  · intro h
    ext v
    have hv := congrArg (fun z : EuclideanSpace ℝ V ↦ z v) h
    simpa [Matrix.toLpLin_apply] using hv
  · intro h
    ext v
    have hv := congrFun h v
    simpa [Matrix.toLpLin_apply] using hv

/-- Kernel identification between `Matrix.toEuclideanLin (G.normAdjMatrix d) - μ • LinearMap.id`
and `G.adjEuclideanEigenspace (d * μ)` when `d ≠ 0`. -/
theorem ker_normAdjMatrix_sub_eq_adjEuclideanEigenspace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℝ} (hd : d ≠ 0) (μ : ℝ) :
    LinearMap.ker (Matrix.toEuclideanLin (G.normAdjMatrix d) - μ • LinearMap.id) =
      G.adjEuclideanEigenspace (d * μ) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero, G.toEuclideanLin_normAdjMatrix_eq_smul_iff hd]

/-- When `0 < d`, the sorted eigenvalues of `G.normAdjMatrix d` are obtained by dividing the sorted
adjacency eigenvalues of `G.adjMatrix ℝ` by `d`. -/
theorem eigenvalues₀_normAdjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} (hd : 0 < d) (i : Fin (Fintype.card V)) :
    (G.isHermitian_normAdjMatrix d).eigenvalues₀ i =
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues₀ i / d := by
  have h1d : 0 < (1 / d : ℝ) := one_div_pos.mpr hd
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  change (hA.smul (IsSelfAdjoint.all (1 / d))).eigenvalues₀ i = hA.eigenvalues₀ i / d
  rw [eigenvalues₀_smul_of_pos hA h1d]
  simp [div_eq_inv_mul]

end NormAdjMatrix

/-! ### 3. Regularity and Connectedness Spectral Basics -/

section RegularConnectedBasics

variable {V : Type*} [Fintype V]

/-- For any `k`-regular finite simple graph, the constant-ones vector `1` is an eigenvector of
`G.adjMatrix ℝ` with eigenvalue `k`. -/
theorem adjMatrix_mulVec_one_of_regular (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (k : ℝ) • (1 : V → ℝ) := by
  ext v
  simpa [Pi.one_def] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)

/-- For any `k`-regular finite simple graph with `1 ≤ k`, the constant-ones vector `1` is a
`1`-eigenvector of `G.normAdjMatrix k`. -/
theorem normAdjMatrix_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    G.normAdjMatrix k *ᵥ (1 : V → ℝ) = (1 : V → ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext v
  simp only [normAdjMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    G.adjMatrix_mulVec_one_of_regular hreg, Pi.one_apply, one_div, mul_one]
  exact inv_mul_cancel₀ hk_ne

/-- Every eigenvalue of `G.adjMatrix ℝ` on a `k`-regular graph satisfies `|θ| ≤ k`. -/
private lemma abs_le_degree_of_adjMatrix_mulVec_eq_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) {x : V → ℝ} (hx : x ≠ 0) {θ : ℝ}
    (heig : G.adjMatrix ℝ *ᵥ x = θ • x) :
    |θ| ≤ (k : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
  have hne_univ : (Finset.univ : Finset V).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ |x v|)
    hne_univ
  have hu_pos : 0 < |x u| := (abs_pos.mpr hv₀).trans_le (hu_max v₀ (Finset.mem_univ v₀))
  have hmul : |θ| * |x u| ≤ (k : ℝ) * |x u| := by
    have hrow : θ * x u = ∑ w ∈ G.neighborFinset u, x w := by
      have hu := congrFun heig u
      simpa [SimpleGraph.adjMatrix_mulVec_apply] using hu.symm
    calc |θ| * |x u| = |θ * x u| := (abs_mul θ (x u)).symm
      _ = |∑ w ∈ G.neighborFinset u, x w| := by rw [hrow]
      _ ≤ ∑ w ∈ G.neighborFinset u, |x w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ G.neighborFinset u, |x u| :=
          Finset.sum_le_sum fun w _ ↦ hu_max w (Finset.mem_univ w)
      _ = (k : ℝ) * |x u| := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg.degree_eq u, nsmul_eq_mul]
  exact le_of_mul_le_mul_right hmul hu_pos

/-- All sorted eigenvalues of the normalized adjacency matrix `G.normAdjMatrix k` of a `k`-regular
graph (`1 ≤ k`) lie in `[-1, 1]`. -/
theorem abs_eigenvalues₀_normAdjMatrix_le_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (i : Fin (Fintype.card V)) :
    |(G.isHermitian_normAdjMatrix k).eigenvalues₀ i| ≤ 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hv_ne : (⇑(hA.eigenvectorBasis (e i)) : V → ℝ) ≠ 0 := by
    intro h0
    have hzero : hA.eigenvectorBasis (e i) = 0 := by
      ext v
      exact congrFun h0 v
    exact hA.eigenvectorBasis.orthonormal.ne_zero (e i) hzero
  have hle : |hA.eigenvalues₀ i| ≤ (k : ℝ) := by
    have heig : G.adjMatrix ℝ *ᵥ ⇑(hA.eigenvectorBasis (e i)) =
        hA.eigenvalues₀ i • ⇑(hA.eigenvectorBasis (e i)) := by
      simpa [Matrix.IsHermitian.eigenvalues, e] using hA.mulVec_eigenvectorBasis (e i)
    exact G.abs_le_degree_of_adjMatrix_mulVec_eq_smul hreg hv_ne heig
  rw [G.eigenvalues₀_normAdjMatrix_eq hk_pos, abs_div, abs_of_pos hk_pos]
  exact (div_le_one hk_pos).mpr hle

/-- On a nonempty `k`-regular finite simple graph (`1 ≤ k`), the top eigenvalue of
`G.normAdjMatrix k` equals `1`. -/
theorem eigenvalues₀_zero_normAdjMatrix_eq_one [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    (G.isHermitian_normAdjMatrix k).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  let hnorm := G.isHermitian_normAdjMatrix k
  have hle : hnorm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1 :=
    (abs_le.mp (G.abs_eigenvalues₀_normAdjMatrix_le_one hreg hk ⟨0, Fintype.card_pos⟩)).2
  have hge : 1 ≤ hnorm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    let ones : V → ℝ := 1
    have hones_pos : 0 < ones ⬝ᵥ ones := by
      simp [ones, dotProduct, Fintype.card_pos]
    have hray : ones ⬝ᵥ (G.normAdjMatrix k *ᵥ ones) = 1 * (ones ⬝ᵥ ones) := by
      rw [G.normAdjMatrix_mulVec_one hreg hk, one_mul]
    have hmax : ones ⬝ᵥ (G.normAdjMatrix k *ᵥ ones) ≤
        hnorm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (ones ⬝ᵥ ones) := by
      obtain ⟨hnorm_1, hquad_1, _⟩ := spectral_quad_and_residual_norm_sq hnorm 0 ones
      rw [hnorm_1, hquad_1, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hnorm.eigenvalues₀_antitone (Nat.zero_le j.val)) (sq_nonneg _)
    rw [hray] at hmax
    exact le_of_mul_le_mul_right hmax hones_pos
  exact le_antisymm hle hge

/-- On a nonempty `k`-regular finite simple graph (`1 ≤ k`), the least eigenvalue of
`G.normAdjMatrix k` is strictly negative. -/
theorem eigenvalues₀_last_normAdjMatrix_lt_zero [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    (G.isHermitian_normAdjMatrix k).eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [G.eigenvalues₀_normAdjMatrix_eq hk_pos]
  have hlt := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk
  exact div_neg_of_neg_of_pos hlt hk_pos

/-- If `G` is connected and `k`-regular, then the `k`-eigenspace of `G.adjMatrix ℝ` is spanned
by the constant-ones vector `1`. -/
theorem Connected.adjEuclideanEigenspace_degree_eq_span_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjEuclideanEigenspace (k : ℝ) =
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))} := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  · have heig : G.adjMatrix ℝ *ᵥ ⇑x = (k : ℝ) • ⇑x :=
      (G.mem_adjEuclideanEigenspace_iff (k : ℝ) x).mp hx
    have hL : G.lapMatrix ℝ *ᵥ ⇑x = 0 := by
      ext v
      have hdeg : (G.degMatrix ℝ *ᵥ ⇑x) v = (k : ℝ) * x v := by
        simp [SimpleGraph.degMatrix_mulVec_apply, hreg.degree_eq v]
      have hadj : (G.adjMatrix ℝ *ᵥ ⇑x) v = (k : ℝ) * x v := by
        simpa using congrFun heig v
      simp [SimpleGraph.lapMatrix, Matrix.sub_mulVec, hdeg, hadj]
    have hquad : (⇑x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ ⇑x) = 0 := by rw [hL, dotProduct_zero]
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ (⇑x),
      div_eq_zero_iff] at hquad
    have hsum : ∑ u : V, ∑ v : V, (if G.Adj u v then (x u - x v) ^ 2 else 0) = 0 :=
      hquad.resolve_right (by norm_num)
    have hpair : ∀ u v : V, G.Adj u v → x u = x v := fun u v huv ↦ by
      have hu := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp hsum u (Finset.mem_univ u)
      have hv := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
        split_ifs <;> positivity).mp hu v (Finset.mem_univ v)
      simp only [huv, ↓reduceIte, sq_eq_zero_iff] at hv
      exact sub_eq_zero.mp hv
    have hconst : ∀ u v : V, x u = x v := fun u v ↦ by
      obtain ⟨w⟩ := hconn u v
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hpair _ _ hadj).trans ih
    obtain ⟨v₀⟩ := hconn.nonempty
    have hx_eq : x = x v₀ • ones := by
      ext v
      simp [ones, hconst v v₀]
    rw [hx_eq]
    exact Submodule.smul_mem _ (x v₀) (Submodule.subset_span (Set.mem_singleton ones))
  · rw [G.mem_adjEuclideanEigenspace_iff]
    ext v
    simpa [ones] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)

/-- In a connected `k`-regular graph, the `k`-eigenspace of `G.adjMatrix ℝ` is
one-dimensional. -/
theorem Connected.finrank_adjEuclideanEigenspace_degree_eq_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Module.finrank ℝ (G.adjEuclideanEigenspace (k : ℝ)) = 1 := by
  rw [hconn.adjEuclideanEigenspace_degree_eq_span_one hreg, finrank_span_singleton]
  intro h0
  obtain ⟨v₀⟩ := hconn.nonempty
  have hv₀ := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₀) h0
  simp at hv₀

/-- In a connected `k`-regular graph with `1 ≤ k` and `2 ≤ Fintype.card V`, the second-largest
eigenvalue of `G.normAdjMatrix k` is strictly less than `1`. -/
theorem Connected.eigenvalues₀_one_normAdjMatrix_lt_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) (h2 : 2 ≤ Fintype.card V) :
    (G.isHermitian_normAdjMatrix k).eigenvalues₀ ⟨1, h2⟩ < 1 := by
  have : Nonempty V := hconn.nonempty
  let hnorm := G.isHermitian_normAdjMatrix k
  have hle : hnorm.eigenvalues₀ ⟨1, h2⟩ ≤ 1 :=
    (abs_le.mp (G.abs_eigenvalues₀_normAdjMatrix_le_one hreg hk ⟨1, h2⟩)).2
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h0_eq : hnorm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 :=
    G.eigenvalues₀_zero_normAdjMatrix_eq_one hreg hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  have hadj0 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (k : ℝ) := by
    have h := G.eigenvalues₀_normAdjMatrix_eq hk_pos ⟨0, Fintype.card_pos⟩
    rw [h0_eq, eq_div_iff hk_pos.ne', one_mul] at h
    exact h.symm
  have hadj1 : hA.eigenvalues₀ ⟨1, h2⟩ = (k : ℝ) := by
    have h := G.eigenvalues₀_normAdjMatrix_eq hk_pos ⟨1, h2⟩
    rw [heq, eq_div_iff hk_pos.ne', one_mul] at h
    exact h.symm
  have hcount : 2 ≤ ((G.adjMatrix ℝ).charpoly).roots.count (k : ℝ) := by
    rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
    have hsub : ({⟨0, Fintype.card_pos⟩, ⟨1, h2⟩} : Finset (Fin (Fintype.card V))) ⊆
        Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ (k : ℝ) = hA.eigenvalues₀ i) := by
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi1
      · exact hadj0.symm
      · rw [Finset.mem_singleton.mp hi1]
        exact hadj1.symm
    have hcard : ({⟨0, Fintype.card_pos⟩, ⟨1, h2⟩} : Finset (Fin (Fintype.card V))).card = 2 :=
      Finset.card_pair (by simp [Fin.ext_iff])
    have hle_filter := Finset.card_le_card hsub
    rw [hcard] at hle_filter
    simpa [Finset.card_def, Finset.filter_val] using hle_filter
  rw [← G.finrank_adjEuclideanEigenspace_eq_count_roots,
    hconn.finrank_adjEuclideanEigenspace_degree_eq_one hreg] at hcount
  omega

end RegularConnectedBasics

/-! ### 4. Hoffman Ratio Bound and Eigenspace Equality Characterization -/

section HoffmanEquality

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

private lemma centered_indep_quad (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let n : ℝ := Fintype.card V
    let s : ℝ := S.card
    let y : V → ℝ := fun v ↦ (if v ∈ S then (1 : ℝ) else 0) - s / n
    y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = -s ^ 2 / n := by
  intro n s y
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let f : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  have hf_dot_N : f ⬝ᵥ (G.normAdjMatrix k *ᵥ f) = 0 := by
    simp only [dotProduct, Matrix.mulVec, normAdjMatrix_apply, f]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte, one_mul]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hv : v ∈ S
      · have hnadj : ¬ G.Adj u v := by
          by_cases huv : u = v
          · exact huv ▸ G.loopless.irrefl u
          · exact hS hu hv huv
        simp [hnadj]
      · simp [hv]
    · simp [hu]
  have hy_sum : ∑ v : V, y v = 0 := centered_indicator_sum_zero S
  let c : ℝ := s / n
  have hf_eq : f = y + c • (1 : V → ℝ) := funext fun v ↦ by simp [f, y, c]
  have hN1 : G.normAdjMatrix k *ᵥ (1 : V → ℝ) = 1 := G.normAdjMatrix_mulVec_one hreg hk
  have hy1 : y ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hy_sum
  have h1y : (1 : V → ℝ) ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = 0 := by
    have hcomm : (1 : V → ℝ) ⬝ᵥ (G.normAdjMatrix k *ᵥ y) =
        y ⬝ᵥ (G.normAdjMatrix k *ᵥ (1 : V → ℝ)) :=
      Matrix.IsSymm.dotProduct_mulVec_comm (G.isSymm_normAdjMatrix k)
    rw [hcomm, hN1]
    exact hy1
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = n := by simp [dotProduct, n]
  have h0 : (y + c • (1 : V → ℝ)) ⬝ᵥ (G.normAdjMatrix k *ᵥ (y + c • (1 : V → ℝ))) =
      y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) + c * c * n := by
    have h1 : G.normAdjMatrix k *ᵥ (y + c • (1 : V → ℝ)) =
        G.normAdjMatrix k *ᵥ y + c • (1 : V → ℝ) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hN1]
    simp only [h1, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, hy1, h1y, h11,
      smul_eq_mul]
    ring
  rw [← hf_eq] at h0
  have hy_eq : y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = -(c * (c * n)) := by linarith
  rw [hy_eq]
  dsimp only [c]
  field_simp [hn_ne]

/-- **Hoffman ratio bound (multiplication form)**: for a nonempty `k`-regular graph (`1 ≤ k`) with
least normalized adjacency eigenvalue `μ_min < 0`, every independent set `S : Finset V` satisfies
`S.card * (1 - μ_min) ≤ Fintype.card V * (-μ_min)`. -/
theorem hoffman_indep_card_mul_le (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let hnorm := G.isHermitian_normAdjMatrix k
    let μ_min := hnorm.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (S.card : ℝ) * (1 - μ_min) ≤ (Fintype.card V : ℝ) * (-μ_min) := by
  intro hnorm μ_min
  let n : ℝ := Fintype.card V
  let s : ℝ := S.card
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let y : V → ℝ := fun v ↦ (if v ∈ S then (1 : ℝ) else 0) - s / n
  have hy_dot_y : y ⬝ᵥ y = s * (n - s) / n := centered_indicator_dot_self S
  have hy_quad : y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = -s ^ 2 / n :=
    centered_indep_quad G hreg hk hS
  have hray := (min_eig_rayleigh_le_and_eq hnorm y).1
  rw [hy_quad, hy_dot_y] at hray
  have hmul : μ_min * (s * (n - s)) ≤ -s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hray hn_pos.le
    have h1 : μ_min * (s * (n - s) / n) * n = μ_min * (s * (n - s)) := by
      field_simp [hn_ne]
    have h2 : -s ^ 2 / n * n = -s ^ 2 := by field_simp [hn_ne]
    linarith
  rcases eq_or_lt_of_le (Nat.cast_nonneg S.card : 0 ≤ s) with hs0 | hs_pos
  · have hμ_lt : μ_min < 0 := G.eigenvalues₀_last_normAdjMatrix_lt_zero hreg hk
    rw [← hs0, zero_mul]
    exact mul_nonneg hn_pos.le (neg_pos.mpr hμ_lt).le
  · have hdiv : μ_min * (n - s) ≤ -s := by nlinarith
    linarith

/-- **Hoffman ratio bound**: for a nonempty `k`-regular graph (`1 ≤ k`) with least normalized
adjacency eigenvalue `μ_min < 0`, every independent set `S : Finset V` satisfies
`S.card / Fintype.card V ≤ (-μ_min) / (1 - μ_min)`. -/
theorem hoffman_indep_card_le (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let hnorm := G.isHermitian_normAdjMatrix k
    let μ_min := hnorm.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (S.card : ℝ) / Fintype.card V ≤ (-μ_min) / (1 - μ_min) := by
  intro hnorm μ_min
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_lt : μ_min < 0 := G.eigenvalues₀_last_normAdjMatrix_lt_zero hreg hk
  have hden_pos : 0 < 1 - μ_min := by linarith
  rw [div_le_div_iff₀ hn_pos hden_pos, mul_comm (-μ_min)]
  exact G.hoffman_indep_card_mul_le hreg hk hS

/-- **Hoffman equality eigenspace characterization**: if an independent set `S : Finset V` in a
nonempty `k`-regular graph (`1 ≤ k`) attains equality in Hoffman's ratio bound, then the centered
indicator vector `1_S - (|S| / |V|) 1` lies in `G.adjEuclideanEigenspace (k * μ_min)`. -/
theorem mem_adjEuclideanEigenspace_of_hoffman_eq (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (heq : let hnorm := G.isHermitian_normAdjMatrix k
      let μ_min := hnorm.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      (S.card : ℝ) / Fintype.card V = (-μ_min) / (1 - μ_min)) :
    let hnorm := G.isHermitian_normAdjMatrix k
    let μ_min := hnorm.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    WithLp.toLp 2 (fun v ↦ (if v ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / Fintype.card V) ∈
      G.adjEuclideanEigenspace ((k : ℝ) * μ_min) := by
  intro hnorm μ_min
  let n : ℝ := Fintype.card V
  let s : ℝ := S.card
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμ_lt : μ_min < 0 := G.eigenvalues₀_last_normAdjMatrix_lt_zero hreg hk
  have hden_ne : (1 - μ_min) ≠ 0 := by linarith
  let y : V → ℝ := fun v ↦ (if v ∈ S then (1 : ℝ) else 0) - s / n
  have hy_dot_y : y ⬝ᵥ y = s * (n - s) / n := centered_indicator_dot_self S
  have hy_quad : y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = -s ^ 2 / n :=
    centered_indep_quad G hreg hk hS
  have hs_eq : s = n * (-μ_min) / (1 - μ_min) := by
    have h : s / n = (-μ_min) / (1 - μ_min) := heq
    calc s = (s / n) * n := by field_simp [hn_ne]
      _ = ((-μ_min) / (1 - μ_min)) * n := by rw [h]
      _ = n * (-μ_min) / (1 - μ_min) := by ring
  have hray_eq : y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = μ_min * (y ⬝ᵥ y) := by
    rw [hy_quad, hy_dot_y, hs_eq]
    field_simp [hn_ne, hden_ne]
    ring
  have hNeig : G.normAdjMatrix k *ᵥ y = μ_min • y :=
    (min_eig_rayleigh_le_and_eq hnorm y).2 hray_eq
  rw [G.mem_adjEuclideanEigenspace_iff]
  exact (G.normAdjMatrix_mulVec_eq_smul_iff hk_ne y μ_min).mp hNeig

/-- **Hoffman equality orthogonality (inside `S`)**: if `S : Finset V` attains equality in
Hoffman's ratio bound on a nonempty `k`-regular graph (`1 ≤ k`), then for every eigenvalue
`θ ∉ {k, k * μ_min}` and every `θ`-eigenvector `φ ∈ G.adjEuclideanEigenspace θ`, `∑ v ∈ S, φ v = 0`.
-/
theorem sum_indicator_eq_zero_of_hoffman_eq (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (heq : let hnorm := G.isHermitian_normAdjMatrix k
      let μ_min := hnorm.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      (S.card : ℝ) / Fintype.card V = (-μ_min) / (1 - μ_min))
    {θ : ℝ} (hθk : θ ≠ (k : ℝ))
    (hθμ : let hnorm := G.isHermitian_normAdjMatrix k
      let μ_min := hnorm.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      θ ≠ (k : ℝ) * μ_min)
    {φ : EuclideanSpace ℝ V} (hφ : φ ∈ G.adjEuclideanEigenspace θ) :
    ∑ v ∈ S, φ v = 0 :=
  sum_indicator_eq_zero_of_centered_mem hreg S
    (G.mem_adjEuclideanEigenspace_of_hoffman_eq hreg hk hS heq) hθk hθμ hφ

/-- **Hoffman equality orthogonality (complement `Sᶜ`)**: under the hypotheses of
`SimpleGraph.sum_indicator_eq_zero_of_hoffman_eq`, `∑ v ∈ Sᶜ, φ v = 0` as well. -/
theorem sum_compl_indicator_eq_zero_of_hoffman_eq (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (heq : let hnorm := G.isHermitian_normAdjMatrix k
      let μ_min := hnorm.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      (S.card : ℝ) / Fintype.card V = (-μ_min) / (1 - μ_min))
    {θ : ℝ} (hθk : θ ≠ (k : ℝ))
    (hθμ : let hnorm := G.isHermitian_normAdjMatrix k
      let μ_min := hnorm.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      θ ≠ (k : ℝ) * μ_min)
    {φ : EuclideanSpace ℝ V} (hφ : φ ∈ G.adjEuclideanEigenspace θ) :
    ∑ v ∈ Sᶜ, φ v = 0 := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hones_mem : ones ∈ G.adjEuclideanEigenspace (k : ℝ) := by
    rw [G.mem_adjEuclideanEigenspace_iff]
    ext v
    simpa [ones] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  have hsum_all : ∑ v : V, φ v = 0 := by
    simpa [ones, PiLp.inner_apply] using
      G.isOrtho_adjEuclideanEigenspace hθk hφ ones hones_mem
  have hS_zero := G.sum_indicator_eq_zero_of_hoffman_eq hreg hk hS heq hθk hθμ hφ
  have hsplit := Finset.sum_add_sum_compl S (fun v ↦ φ v)
  rw [hS_zero, zero_add, hsum_all] at hsplit
  exact hsplit

end HoffmanEquality

/-! ### 5. Edge Cut Count and Alon–Milman / Tanner Cheeger Inequality -/

section EdgeCutCount

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of edges of `G` crossing between `W : Finset V` and its complement `Wᶜ`, defined as
`(G.interedges W Wᶜ).card` (agreeing with `BipartiteEditDistance`'s `G.cutEdgeCount W Wᶜ`). -/
def edgeCutCount (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) : ℕ :=
  (G.interedges W Wᶜ).card

/-- Definitional expansion of `SimpleGraph.edgeCutCount`. -/
theorem edgeCutCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    G.edgeCutCount W = (G.interedges W Wᶜ).card :=
  rfl

/-- Filter-cardinality characterization of `SimpleGraph.edgeCutCount`:
`G.edgeCutCount W = #{p : V × V | p.1 ∈ W ∧ p.2 ∉ W ∧ G.Adj p.1 p.2}`. -/
theorem edgeCutCount_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    G.edgeCutCount W = #{p : V × V | p.1 ∈ W ∧ p.2 ∉ W ∧ G.Adj p.1 p.2} := by
  rw [edgeCutCount_def]
  congr 1
  ext ⟨u, v⟩
  simp [mem_interedges_iff]

/-- Symmetry of `SimpleGraph.edgeCutCount` under taking the complement `Wᶜ`. -/
@[simp, grind =]
theorem edgeCutCount_compl (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    G.edgeCutCount Wᶜ = G.edgeCutCount W := by
  rw [edgeCutCount_def, edgeCutCount_def, compl_compl]
  have := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) Wᶜ W

/-- The empty vertex subset has `0` cut edges. -/
@[simp]
theorem edgeCutCount_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeCutCount (∅ : Finset V) = 0 := by
  rw [edgeCutCount_eq_card_filter]
  simp

/-- The full vertex set `Finset.univ` has `0` cut edges. -/
@[simp]
theorem edgeCutCount_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeCutCount (Finset.univ : Finset V) = 0 := by
  rw [edgeCutCount_eq_card_filter]
  simp

end EdgeCutCount

section CheegerEquality

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma normAdjMatrix_centered_rayleigh_le_and_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (h2 : 2 ≤ Fintype.card V) {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    let hnorm := G.isHermitian_normAdjMatrix k
    let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
    y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) ≤ θ₁ * (y ⬝ᵥ y) ∧
      (y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = θ₁ * (y ⬝ᵥ y) → G.normAdjMatrix k *ᵥ y = θ₁ • y) := by
  intro hnorm θ₁
  have : Nonempty V := hconn.nonempty
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
  obtain ⟨hnorm_y, hquad, hres⟩ := spectral_quad_and_residual_norm_sq hnorm θ₁ y
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := hnorm.eigenvectorBasis.reindex e.symm
  change y ⬝ᵥ y = ∑ j, (b.repr yL j) ^ 2 at hnorm_y
  change y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = ∑ j, hnorm.eigenvalues₀ j * (b.repr yL j) ^ 2 at hquad
  change ‖Matrix.toEuclideanLin (G.normAdjMatrix k) yL - θ₁ • yL‖ ^ 2 =
    ∑ j, (hnorm.eigenvalues₀ j - θ₁) ^ 2 * (b.repr yL j) ^ 2 at hres
  let j₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hb0_mem : b j₀ ∈ G.adjEuclideanEigenspace (k : ℝ) := by
    rw [← mul_one (k : ℝ), ← G.toEuclideanLin_normAdjMatrix_eq_smul_iff hk_ne _ 1]
    have h0_eq : hnorm.eigenvalues₀ j₀ = 1 :=
      G.eigenvalues₀_zero_normAdjMatrix_eq_one hreg hk
    ext v
    have hev := congrFun (hnorm.mulVec_eigenvectorBasis (e j₀)) v
    have heig : hnorm.eigenvalues (e j₀) = 1 := by
      simpa [Matrix.IsHermitian.eigenvalues, e] using h0_eq
    simpa [b, Matrix.toLpLin_apply, heig] using hev
  have hb0_repr : b.repr yL j₀ = 0 := by
    rw [b.repr_apply_apply]
    have hspan := hconn.adjEuclideanEigenspace_degree_eq_span_one hreg
    rw [hspan, Submodule.mem_span_singleton] at hb0_mem
    obtain ⟨c, hc⟩ := hb0_mem
    rw [← hc, inner_smul_left, starRingEnd_apply, star_trivial]
    have hones_inner : ⟪WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)), yL⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      simpa [yL] using hy
    rw [hones_inner, mul_zero]
  have hle_tail : ∀ j : Fin (Fintype.card V), j ≠ j₀ → hnorm.eigenvalues₀ j ≤ θ₁ := fun j hj ↦ by
    have h1le : (⟨1, h2⟩ : Fin (Fintype.card V)) ≤ j := by
      change 1 ≤ j.val
      have hjne : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      omega
    exact hnorm.eigenvalues₀_antitone h1le
  have hquad_erase : y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) =
      ∑ j ∈ Finset.univ.erase j₀, hnorm.eigenvalues₀ j * (b.repr yL j) ^ 2 := by
    rw [hquad, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hb0_repr]
    simp
  have hnorm_erase : y ⬝ᵥ y =
      ∑ j ∈ Finset.univ.erase j₀, (b.repr yL j) ^ 2 := by
    rw [hnorm_y, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hb0_repr]
    simp
  have hray : y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) ≤ θ₁ * (y ⬝ᵥ y) := by
    rw [hquad_erase, hnorm_erase, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right (hle_tail j (Finset.mem_erase.mp hj).1) (sq_nonneg _)
  refine ⟨hray, fun heq ↦ ?_⟩
  have hdiff : ∑ j ∈ Finset.univ.erase j₀,
      (θ₁ - hnorm.eigenvalues₀ j) * (b.repr yL j) ^ 2 = 0 := by
    have hsub : θ₁ * (y ⬝ᵥ y) - y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = 0 := sub_eq_zero.mpr heq.symm
    rw [hnorm_erase, hquad_erase, Finset.mul_sum, ← Finset.sum_sub_distrib] at hsub
    simpa [sub_mul] using hsub
  have hterm : ∀ j ∈ Finset.univ.erase j₀,
      (θ₁ - hnorm.eigenvalues₀ j) * (b.repr yL j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      mul_nonneg (sub_nonneg.mpr (hle_tail j (Finset.mem_erase.mp hj).1)) (sq_nonneg _)).mp hdiff
  have hres0 : ‖Matrix.toEuclideanLin (G.normAdjMatrix k) yL - θ₁ • yL‖ ^ 2 = 0 := by
    rw [hres, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hb0_repr]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 := hterm j hj
    calc (hnorm.eigenvalues₀ j - θ₁) ^ 2 * (b.repr yL j) ^ 2
        = (hnorm.eigenvalues₀ j - θ₁) * -((θ₁ - hnorm.eigenvalues₀ j) * (b.repr yL j) ^ 2) := by
            ring
      _ = 0 := by rw [hj0, neg_zero, mul_zero]
  have hlin0 : Matrix.toEuclideanLin (G.normAdjMatrix k) yL - θ₁ • yL = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hres0)
  have hlin : Matrix.toEuclideanLin (G.normAdjMatrix k) yL = θ₁ • yL := sub_eq_zero.mp hlin0
  exact funext fun v ↦ congrArg (fun z : EuclideanSpace ℝ V ↦ z v) hlin

private lemma centered_indicator_one_sub_normAdjMatrix_quad {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (W : Finset V) :
    let y : V → ℝ := fun v ↦ (if v ∈ W then (1 : ℝ) else 0) - (W.card : ℝ) / (Fintype.card V : ℝ)
    y ⬝ᵥ y - y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = (G.edgeCutCount W : ℝ) / (k : ℝ) := by
  intro y
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : V → ℝ := fun v ↦ if v ∈ W then 1 else 0
  let c : ℝ := (W.card : ℝ) / (Fintype.card V : ℝ)
  have hLy : G.lapMatrix ℝ *ᵥ y = G.lapMatrix ℝ *ᵥ f := by
    have hy_eq : y = f - c • (1 : V → ℝ) := funext fun v ↦ by simp [y, f, c]
    rw [hy_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ,
      smul_zero, sub_zero]
  have hyLf : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
    have hy_eq : y = f - c • (1 : V → ℝ) := funext fun v ↦ by simp [y, f, c]
    have h1L : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = 0 := by
      rw [← Matrix.IsSymm.dotProduct_mulVec_comm (G.isSymm_lapMatrix ℝ),
        G.lapMatrix_mulVec_one_eq_zero ℝ, dotProduct_zero]
    rw [hy_eq, sub_dotProduct, smul_dotProduct, smul_eq_mul, h1L, mul_zero, sub_zero]
  have hfLf : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = (G.edgeCutCount W : ℝ) := by
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ f]
    have hsum_adj : ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) =
        2 * (G.edgeCutCount W : ℝ) := by
      have hterm : ∀ u v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) =
          (if u ∈ W ∧ v ∉ W ∧ G.Adj u v then (1 : ℝ) else 0) +
            (if v ∈ W ∧ u ∉ W ∧ G.Adj u v then (1 : ℝ) else 0) := fun u v ↦ by
        dsimp only [f]
        by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> by_cases huv : G.Adj u v <;>
          simp [hu, hv, huv]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ u : V, ∑ v : V, if u ∈ W ∧ v ∉ W ∧ G.Adj u v then (1 : ℝ) else 0) =
          (G.edgeCutCount W : ℝ) := by
        rw [G.edgeCutCount_eq_card_filter, Finset.card_filter,
          ← Fintype.sum_prod_type
            (fun p : V × V ↦ if p.1 ∈ W ∧ p.2 ∉ W ∧ G.Adj p.1 p.2 then 1 else 0)]
        simp
      have h2 : (∑ u : V, ∑ v : V, if v ∈ W ∧ u ∉ W ∧ G.Adj u v then (1 : ℝ) else 0) =
          (G.edgeCutCount W : ℝ) := by
        rw [Finset.sum_comm]
        have hswap : ∀ v u : V,
            (if v ∈ W ∧ u ∉ W ∧ G.Adj u v then (1 : ℝ) else 0) =
              (if v ∈ W ∧ u ∉ W ∧ G.Adj v u then (1 : ℝ) else 0) := fun v u ↦ by
          simp [G.adj_comm]
        simp_rw [hswap]
        rw [G.edgeCutCount_eq_card_filter, Finset.card_filter,
          ← Fintype.sum_prod_type
            (fun p : V × V ↦ if p.1 ∈ W ∧ p.2 ∉ W ∧ G.Adj p.1 p.2 then 1 else 0)]
        simp
      rw [h1, h2, two_mul]
    rw [hsum_adj]
    ring
  have hL_norm : G.lapMatrix ℝ *ᵥ y = (k : ℝ) • (y - G.normAdjMatrix k *ᵥ y) := by
    ext v
    have hdeg : (G.degMatrix ℝ *ᵥ y) v = (k : ℝ) * y v := by
      simp [SimpleGraph.degMatrix_mulVec_apply, hreg.degree_eq v]
    have hN : (G.normAdjMatrix k *ᵥ y) v = (1 / (k : ℝ)) * (G.adjMatrix ℝ *ᵥ y) v := by
      simp [normAdjMatrix_def, Matrix.smul_mulVec]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, hdeg, Pi.smul_apply,
      smul_eq_mul, hN]
    field_simp [hk_ne]
  have hy_sub : y ⬝ᵥ y - y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) =
      (y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y)) / (k : ℝ) := by
    rw [← dotProduct_sub, hL_norm, dotProduct_smul, smul_eq_mul]
    field_simp [hk_ne]
  rw [hy_sub, hLy, hyLf, hfLf]

/-- **Alon–Milman / Tanner Cheeger inequality (multiplication form)**: in a connected `k`-regular
graph (`1 ≤ k`) on at least `2` vertices with second-largest normalized adjacency eigenvalue `θ₁`,
every subset `W : Finset V` satisfies
`(1 - θ₁) * (k * |W| * (|V| - |W|)) ≤ |V| * |E(W, Wᶜ)|`. -/
theorem one_sub_second_eig_mul_le_edgeCutCount {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (h2 : 2 ≤ Fintype.card V) (W : Finset V) :
    let hnorm := G.isHermitian_normAdjMatrix k
    let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
    (1 - θ₁) * ((k : ℝ) * (W.card : ℝ) * ((Fintype.card V : ℝ) - (W.card : ℝ))) ≤
      (Fintype.card V : ℝ) * (G.edgeCutCount W : ℝ) := by
  intro hnorm θ₁
  have : Nonempty V := hconn.nonempty
  let n : ℝ := Fintype.card V
  let w : ℝ := W.card
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let y : V → ℝ := fun v ↦ (if v ∈ W then (1 : ℝ) else 0) - w / n
  have hy_sum : ∑ v : V, y v = 0 := centered_indicator_sum_zero W
  have hy_dot_y : y ⬝ᵥ y = w * (n - w) / n := centered_indicator_dot_self W
  have hquad := centered_indicator_one_sub_normAdjMatrix_quad hreg hk W
  have hray := (normAdjMatrix_centered_rayleigh_le_and_eq hconn hreg hk h2 hy_sum).1
  have hle : (1 - θ₁) * (y ⬝ᵥ y) ≤ (G.edgeCutCount W : ℝ) / (k : ℝ) := by
    linarith [hquad, hray]
  rw [hy_dot_y] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (mul_pos hk_pos hn_pos).le
  have h1 : (1 - θ₁) * (w * (n - w) / n) * ((k : ℝ) * n) =
      (1 - θ₁) * ((k : ℝ) * w * (n - w)) := by
    field_simp [hn_ne]
  have h2' : (G.edgeCutCount W : ℝ) / (k : ℝ) * ((k : ℝ) * n) = n * (G.edgeCutCount W : ℝ) := by
    field_simp [hk_pos.ne']
  linarith

/-- **Alon–Milman / Tanner Cheeger inequality**: in a connected `k`-regular graph (`1 ≤ k`) on at
least `2` vertices with second-largest normalized adjacency eigenvalue `θ₁`, every proper nonempty
subset `W : Finset V` satisfies
`1 - θ₁ ≤ |V| * |E(W, Wᶜ)| / (k * |W| * (|V| - |W|))`. -/
theorem one_sub_second_eig_le_cut_ratio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (h2 : 2 ≤ Fintype.card V) {W : Finset V} (hW_ne : W.Nonempty) (hW_univ : W ≠ Finset.univ) :
    let hnorm := G.isHermitian_normAdjMatrix k
    let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
    1 - θ₁ ≤ (Fintype.card V : ℝ) * (G.edgeCutCount W : ℝ) /
      ((k : ℝ) * (W.card : ℝ) * ((Fintype.card V : ℝ) - (W.card : ℝ))) := by
  intro hnorm θ₁
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hw_pos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW_ne.card_pos
  have hlt : W.card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hW_univ)
  have hcompl_pos : (0 : ℝ) < (Fintype.card V : ℝ) - (W.card : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hden_pos : 0 < (k : ℝ) * (W.card : ℝ) * ((Fintype.card V : ℝ) - (W.card : ℝ)) :=
    mul_pos (mul_pos hk_pos hw_pos) hcompl_pos
  exact (le_div_iff₀ hden_pos).mpr
    (G.one_sub_second_eig_mul_le_edgeCutCount hconn hreg hk h2 W)

/-- **Cheeger equality eigenspace characterization (multiplication form)**: if `W : Finset V`
attains equality in `one_sub_second_eig_mul_le_edgeCutCount`, then the centered indicator vector
`1_W - (|W| / |V|) 1` lies in `G.adjEuclideanEigenspace (k * θ₁)`. -/
theorem mem_adjEuclideanEigenspace_of_cheeger_mul_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (h2 : 2 ≤ Fintype.card V) {W : Finset V}
    (heq : let hnorm := G.isHermitian_normAdjMatrix k
      let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
      (1 - θ₁) * ((k : ℝ) * (W.card : ℝ) * ((Fintype.card V : ℝ) - (W.card : ℝ))) =
        (Fintype.card V : ℝ) * (G.edgeCutCount W : ℝ)) :
    let hnorm := G.isHermitian_normAdjMatrix k
    let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
    WithLp.toLp 2 (fun v ↦ (if v ∈ W then (1 : ℝ) else 0) - (W.card : ℝ) / Fintype.card V) ∈
      G.adjEuclideanEigenspace ((k : ℝ) * θ₁) := by
  intro hnorm θ₁
  have : Nonempty V := hconn.nonempty
  let n : ℝ := Fintype.card V
  let w : ℝ := W.card
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let y : V → ℝ := fun v ↦ (if v ∈ W then (1 : ℝ) else 0) - w / n
  have hy_sum : ∑ v : V, y v = 0 := centered_indicator_sum_zero W
  have hy_dot_y : y ⬝ᵥ y = w * (n - w) / n := centered_indicator_dot_self W
  have hquad := centered_indicator_one_sub_normAdjMatrix_quad hreg hk W
  have hdiv_eq : (1 - θ₁) * (y ⬝ᵥ y) = (G.edgeCutCount W : ℝ) / (k : ℝ) := by
    rw [hy_dot_y]
    have hkn : (k : ℝ) * n ≠ 0 := mul_ne_zero hk_ne hn_ne
    have hscaled : (1 - θ₁) * (w * (n - w) / n) * ((k : ℝ) * n) =
        (G.edgeCutCount W : ℝ) / (k : ℝ) * ((k : ℝ) * n) := by
      have hlhs : (1 - θ₁) * (w * (n - w) / n) * ((k : ℝ) * n) =
          (1 - θ₁) * ((k : ℝ) * w * (n - w)) := by field_simp [hn_ne]
      have hrhs : (G.edgeCutCount W : ℝ) / (k : ℝ) * ((k : ℝ) * n) =
          n * (G.edgeCutCount W : ℝ) := by
        field_simp [hk_ne]
      rw [hlhs, hrhs]
      exact heq
    exact mul_right_cancel₀ hkn hscaled
  have hray_eq : y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = θ₁ * (y ⬝ᵥ y) := by
    change y ⬝ᵥ y - y ⬝ᵥ (G.normAdjMatrix k *ᵥ y) = (G.edgeCutCount W : ℝ) / (k : ℝ) at hquad
    linarith
  have hNeig : G.normAdjMatrix k *ᵥ y = θ₁ • y :=
    (normAdjMatrix_centered_rayleigh_le_and_eq hconn hreg hk h2 hy_sum).2 hray_eq
  rw [G.mem_adjEuclideanEigenspace_iff]
  exact (G.normAdjMatrix_mulVec_eq_smul_iff hk_ne y θ₁).mp hNeig

/-- **Cheeger equality eigenspace characterization**: if a proper nonempty subset `W : Finset V`
attains equality in the Alon–Milman / Tanner Cheeger inequality, then its centered indicator vector
`1_W - (|W| / |V|) 1` lies in `G.adjEuclideanEigenspace (k * θ₁)`. -/
theorem mem_adjEuclideanEigenspace_of_cheeger_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (h2 : 2 ≤ Fintype.card V) {W : Finset V} (hW_ne : W.Nonempty) (hW_univ : W ≠ Finset.univ)
    (heq : let hnorm := G.isHermitian_normAdjMatrix k
      let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
      1 - θ₁ = (Fintype.card V : ℝ) * (G.edgeCutCount W : ℝ) /
        ((k : ℝ) * (W.card : ℝ) * ((Fintype.card V : ℝ) - (W.card : ℝ)))) :
    let hnorm := G.isHermitian_normAdjMatrix k
    let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
    WithLp.toLp 2 (fun v ↦ (if v ∈ W then (1 : ℝ) else 0) - (W.card : ℝ) / Fintype.card V) ∈
      G.adjEuclideanEigenspace ((k : ℝ) * θ₁) := by
  intro hnorm θ₁
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hw_pos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW_ne.card_pos
  have hlt : W.card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hW_univ)
  have hcompl_pos : (0 : ℝ) < (Fintype.card V : ℝ) - (W.card : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hden_ne : (k : ℝ) * (W.card : ℝ) * ((Fintype.card V : ℝ) - (W.card : ℝ)) ≠ 0 :=
    (mul_pos (mul_pos hk_pos hw_pos) hcompl_pos).ne'
  exact G.mem_adjEuclideanEigenspace_of_cheeger_mul_eq hconn hreg hk h2
    ((eq_div_iff hden_ne).mp heq)

/-- **Cheeger equality orthogonality (inside `W`)**: if a proper nonempty subset `W : Finset V`
attains equality in the Cheeger inequality, then for every eigenvalue `θ ∉ {k, k * θ₁}` and every
`φ ∈ G.adjEuclideanEigenspace θ`, `∑ v ∈ W, φ v = 0`. -/
theorem sum_indicator_eq_zero_of_cheeger_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (h2 : 2 ≤ Fintype.card V) {W : Finset V} (hW_ne : W.Nonempty) (hW_univ : W ≠ Finset.univ)
    (heq : let hnorm := G.isHermitian_normAdjMatrix k
      let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
      1 - θ₁ = (Fintype.card V : ℝ) * (G.edgeCutCount W : ℝ) /
        ((k : ℝ) * (W.card : ℝ) * ((Fintype.card V : ℝ) - (W.card : ℝ))))
    {θ : ℝ} (hθk : θ ≠ (k : ℝ))
    (hθ₁ : let hnorm := G.isHermitian_normAdjMatrix k
      let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
      θ ≠ (k : ℝ) * θ₁)
    {φ : EuclideanSpace ℝ V} (hφ : φ ∈ G.adjEuclideanEigenspace θ) :
    ∑ v ∈ W, φ v = 0 :=
  let _ : Nonempty V := hconn.nonempty
  sum_indicator_eq_zero_of_centered_mem hreg W
    (G.mem_adjEuclideanEigenspace_of_cheeger_eq hconn hreg hk h2 hW_ne hW_univ heq) hθk hθ₁ hφ

/-- **Cheeger equality orthogonality (complement `Wᶜ`)**: under the hypotheses of
`SimpleGraph.sum_indicator_eq_zero_of_cheeger_eq`, `∑ v ∈ Wᶜ, φ v = 0` as well. -/
theorem sum_compl_indicator_eq_zero_of_cheeger_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (h2 : 2 ≤ Fintype.card V) {W : Finset V} (hW_ne : W.Nonempty) (hW_univ : W ≠ Finset.univ)
    (heq : let hnorm := G.isHermitian_normAdjMatrix k
      let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
      1 - θ₁ = (Fintype.card V : ℝ) * (G.edgeCutCount W : ℝ) /
        ((k : ℝ) * (W.card : ℝ) * ((Fintype.card V : ℝ) - (W.card : ℝ))))
    {θ : ℝ} (hθk : θ ≠ (k : ℝ))
    (hθ₁ : let hnorm := G.isHermitian_normAdjMatrix k
      let θ₁ := hnorm.eigenvalues₀ ⟨1, h2⟩
      θ ≠ (k : ℝ) * θ₁)
    {φ : EuclideanSpace ℝ V} (hφ : φ ∈ G.adjEuclideanEigenspace θ) :
    ∑ v ∈ Wᶜ, φ v = 0 := by
  let _ : Nonempty V := hconn.nonempty
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hones_mem : ones ∈ G.adjEuclideanEigenspace (k : ℝ) := by
    rw [G.mem_adjEuclideanEigenspace_iff]
    ext v
    simpa [ones] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  have hsum_all : ∑ v : V, φ v = 0 := by
    simpa [ones, PiLp.inner_apply] using G.isOrtho_adjEuclideanEigenspace hθk hφ ones hones_mem
  have hW_zero :=
    G.sum_indicator_eq_zero_of_cheeger_eq hconn hreg hk h2 hW_ne hW_univ heq hθk hθ₁ hφ
  have hsplit := Finset.sum_add_sum_compl W (fun v ↦ φ v)
  rw [hW_zero, zero_add, hsum_all] at hsplit
  exact hsplit

end CheegerEquality

/-! ### 6. Concrete `[Nontrivial]` Sharpness and Non-Sharpness Witnesses on `K_3` and `C_4` -/

section Witnesses

/-- The normalized adjacency spectrum of the triangle `K_3 = ⊤ : SimpleGraph (Fin 3)` is
`(1, -1/2, -1/2)`. -/
theorem eigenvalues₀_normAdjMatrix_completeGraph_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).isHermitian_normAdjMatrix 2).eigenvalues₀ =
      ![1, -1 / 2, -1 / 2] := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hchar : (G.adjMatrix ℝ).charpoly = (Polynomial.X - 2) * (Polynomial.X + 1) ^ 2 := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    dsimp only [G]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.isValue,
      Fin.reduceEq, not_false_eq_true, not_true_eq_false, adjMatrix_apply, top_adj, ↓reduceIte,
      map_zero, map_one]
    ring
  have hroots : (G.adjMatrix ℝ).charpoly.roots = {2, -1, -1} := by
    rw [hchar, Polynomial.roots_mul (by
      apply mul_ne_zero (Polynomial.X_sub_C_ne_zero 2)
      exact pow_ne_zero 2 (Polynomial.X_add_C_ne_zero 1)),
      show (Polynomial.X + 1 : ℝ[X]) ^ 2 = (Polynomial.X - Polynomial.C (-1)) ^ 2 by
        simp [sub_neg_eq_add],
      show (Polynomial.X - 2 : ℝ[X]) = Polynomial.X - Polynomial.C 2 by simp [map_ofNat],
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    rfl
  have hsort : ((G.adjMatrix ℝ).charpoly.roots.map RCLike.re).sort (· ≥ ·) = [2, -1, -1] := by
    rw [hroots]
    have hcoe : (({2, -1, -1} : Multiset ℝ).map RCLike.re) =
        (([2, -1, -1] : List ℝ) : Multiset ℝ) := by
      simp [Multiset.insert_eq_cons]
      rfl
    rw [hcoe, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    norm_num
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  have heig_adj : hA.eigenvalues₀ = ![2, -1, -1] := by
    apply List.ofFn_inj.mp
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, hsort]
    rfl
  ext i
  rw [G.eigenvalues₀_normAdjMatrix_eq (by norm_num : (0 : ℝ) < 2), heig_adj]
  fin_cases i
  · change (2 : ℝ) / 2 = 1; norm_num
  · change (-1 : ℝ) / 2 = -1 / 2; norm_num
  · change (-1 : ℝ) / 2 = -1 / 2; norm_num

/-- Sharp Hoffman witness on `K_3`: the singleton `{0}` is independent, attains equality
`1 / 3 = (-μ_min) / (1 - μ_min)` in Hoffman's ratio bound, and its centered vector lies in the
`(-1)`-eigenspace of `K_3`. -/
theorem hoffman_eq_completeGraph_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let hnorm := G.isHermitian_normAdjMatrix 2
    let μ_min := hnorm.eigenvalues₀ ⟨2, by norm_num⟩
    G.IsIndepSet (({0} : Finset (Fin 3)) : Set (Fin 3)) ∧
      (({0} : Finset (Fin 3)).card : ℝ) / Fintype.card (Fin 3) = (-μ_min) / (1 - μ_min) ∧
      WithLp.toLp 2 (fun v : Fin 3 ↦
        (if v ∈ ({0} : Finset (Fin 3)) then (1 : ℝ) else 0) -
          (({0} : Finset (Fin 3)).card : ℝ) / Fintype.card (Fin 3)) ∈
        G.adjEuclideanEigenspace (-1) := by
  intro G hnorm μ_min
  have hμ : μ_min = -1 / 2 := by
    change ((⊤ : SimpleGraph (Fin 3)).isHermitian_normAdjMatrix 2).eigenvalues₀ ⟨2, by norm_num⟩ = _
    rw [eigenvalues₀_normAdjMatrix_completeGraph_fin_three]
    change (-1 / 2 : ℝ) = -1 / 2
    rfl
  have hS : G.IsIndepSet (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro u hu v hv huv
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact absurd (hu.trans hv.symm) huv
  have heq : (({0} : Finset (Fin 3)).card : ℝ) / Fintype.card (Fin 3) = (-μ_min) / (1 - μ_min) := by
    rw [hμ]
    norm_num
  have hreg : G.IsRegularOfDegree 2 := by simpa using IsRegularOfDegree.top (V := Fin 3)
  have hmem := G.mem_adjEuclideanEigenspace_of_hoffman_eq hreg (by norm_num) hS
    (by simpa [μ_min] using heq)
  change WithLp.toLp 2 (fun v : Fin 3 ↦
      (if v ∈ ({0} : Finset (Fin 3)) then (1 : ℝ) else 0) -
        (({0} : Finset (Fin 3)).card : ℝ) / Fintype.card (Fin 3)) ∈
    G.adjEuclideanEigenspace (((2 : ℕ) : ℝ) * μ_min) at hmem
  rw [show ((2 : ℕ) : ℝ) * μ_min = -1 by rw [hμ]; norm_num] at hmem
  exact ⟨hS, heq, hmem⟩

/-- The normalized adjacency spectrum of the 4-cycle `cycleGraph 4` is `(1, 0, 0, -1)`. -/
theorem eigenvalues₀_normAdjMatrix_cycleGraph_four :
    ((cycleGraph 4).isHermitian_normAdjMatrix 2).eigenvalues₀ = ![1, 0, 0, -1] := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![
    WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2],
    WithLp.toLp 2 ![1 / 2, 1 / 2, -1 / 2, -1 / 2],
    WithLp.toLp 2 ![1 / 2, -1 / 2, -1 / 2, 1 / 2],
    WithLp.toLp 2 ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
  ]
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;> simp [v, Fin.sum_univ_four] <;> norm_num
  let B4 : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    OrthonormalBasis.mk hv_orth
      (hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let B : OrthonormalBasis (Fin (Fintype.card (Fin 4))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    B4.reindex (finCongr (Fintype.card_fin 4).symm)
  let lam : Fin (Fintype.card (Fin 4)) → ℝ :=
    fun i ↦ if i.val = 0 then 1 else if i.val = 3 then -1 else 0
  have hlam : Antitone lam := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    have hi_lt : i.val < 4 := i.isLt.trans_eq (Fintype.card_fin 4)
    have hj_lt : j.val < 4 := j.isLt.trans_eq (Fintype.card_fin 4)
    dsimp only [lam]
    split_ifs <;> norm_num <;> omega
  have hvec : ∀ j : Fin 4,
      (cycleGraph 4).normAdjMatrix 2 *ᵥ ⇑(v j) = (![1, 0, 0, -1] : Fin 4 → ℝ) j • ⇑(v j) := by
    intro j
    fin_cases j <;> ext x <;> fin_cases x <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, normAdjMatrix_apply, v,
        show (cycleGraph 4).Adj 0 1 ↔ True by decide,
        show (cycleGraph 4).Adj 0 2 ↔ False by decide,
        show (cycleGraph 4).Adj 0 3 ↔ True by decide,
        show (cycleGraph 4).Adj 1 0 ↔ True by decide,
        show (cycleGraph 4).Adj 1 2 ↔ True by decide,
        show (cycleGraph 4).Adj 1 3 ↔ False by decide,
        show (cycleGraph 4).Adj 2 0 ↔ False by decide,
        show (cycleGraph 4).Adj 2 1 ↔ True by decide,
        show (cycleGraph 4).Adj 2 3 ↔ True by decide,
        show (cycleGraph 4).Adj 3 0 ↔ True by decide,
        show (cycleGraph 4).Adj 3 1 ↔ False by decide,
        show (cycleGraph 4).Adj 3 2 ↔ True by decide] <;> norm_num
  have hBeig : ∀ i : Fin (Fintype.card (Fin 4)),
      (cycleGraph 4).normAdjMatrix 2 *ᵥ ⇑(B i) = lam i • ⇑(B i) := fun i ↦ by
    let j : Fin 4 := finCongr (Fintype.card_fin 4) i
    have hBi : B i = v j := by
      dsimp only [B, B4, j]
      simp [OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk]
    have hj_eq : (![1, 0, 0, -1] : Fin 4 → ℝ) j = lam i := by
      dsimp only [j, lam]
      fin_cases i <;> rfl
    rw [hBi, ← hj_eq]
    exact hvec j
  have heig_lam := eigenvalues₀_eq_of_orthonormalBasis
    ((cycleGraph 4).isHermitian_normAdjMatrix 2) B lam hlam hBeig
  rw [heig_lam]
  ext i
  fin_cases i <;> rfl

/-- Sharp Cheeger witness on `C_4 = cycleGraph 4`: the cut `W = {0, 1}` achieves equality
`1 - θ₁ = 1 = 4 * |E(W, Wᶜ)| / (2 * 2 * 2)`, and its centered indicator vector is a `0`-eigenvector
of `C_4`. -/
theorem cheeger_eq_cycleGraph_four :
    let G := cycleGraph 4
    let hnorm := G.isHermitian_normAdjMatrix 2
    let θ₁ := hnorm.eigenvalues₀ ⟨1, by norm_num⟩
    let W : Finset (Fin 4) := {0, 1}
    1 - θ₁ = (Fintype.card (Fin 4) : ℝ) * (G.edgeCutCount W : ℝ) /
        ((2 : ℝ) * (W.card : ℝ) * ((Fintype.card (Fin 4) : ℝ) - (W.card : ℝ))) ∧
      WithLp.toLp 2 (fun v : Fin 4 ↦
        (if v ∈ W then (1 : ℝ) else 0) - (W.card : ℝ) / Fintype.card (Fin 4)) ∈
        G.adjEuclideanEigenspace 0 := by
  intro G hnorm θ₁ W
  have hθ : θ₁ = 0 := by
    change ((cycleGraph 4).isHermitian_normAdjMatrix 2).eigenvalues₀ ⟨1, by norm_num⟩ = 0
    rw [eigenvalues₀_normAdjMatrix_cycleGraph_four]
    rfl
  have hcut : G.edgeCutCount W = 2 := by
    rw [G.edgeCutCount_eq_card_filter]
    decide
  have hcard : W.card = 2 := by decide
  have heq : 1 - θ₁ = (Fintype.card (Fin 4) : ℝ) * (G.edgeCutCount W : ℝ) /
      ((2 : ℝ) * (W.card : ℝ) * ((Fintype.card (Fin 4) : ℝ) - (W.card : ℝ))) := by
    rw [hθ, hcut, hcard]
    norm_num
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 1)
  have hW_ne : W.Nonempty := ⟨0, by simp [W]⟩
  have hW_univ : W ≠ Finset.univ := by decide
  have hmem := G.mem_adjEuclideanEigenspace_of_cheeger_eq (connected_cycleGraph_add_one (n := 3))
    hreg (by norm_num) (by norm_num) hW_ne hW_univ (by simpa [θ₁] using heq)
  change WithLp.toLp 2 (fun v : Fin 4 ↦
      (if v ∈ W then (1 : ℝ) else 0) - (W.card : ℝ) / Fintype.card (Fin 4)) ∈
    G.adjEuclideanEigenspace (((2 : ℕ) : ℝ) * θ₁) at hmem
  rw [show ((2 : ℕ) : ℝ) * θ₁ = 0 by rw [hθ]; norm_num] at hmem
  exact ⟨heq, hmem⟩

/-- Non-sharp Cheeger witness on `C_4 = cycleGraph 4`: the singleton `W = {0}` satisfies the strict
inequality `1 - θ₁ < 4 * |E(W, Wᶜ)| / (2 * 1 * 3)` (`1 < 4 / 3`). -/
theorem cheeger_strict_cycleGraph_four :
    let G := cycleGraph 4
    let hnorm := G.isHermitian_normAdjMatrix 2
    let θ₁ := hnorm.eigenvalues₀ ⟨1, by norm_num⟩
    let W : Finset (Fin 4) := {0}
    1 - θ₁ < (Fintype.card (Fin 4) : ℝ) * (G.edgeCutCount W : ℝ) /
      ((2 : ℝ) * (W.card : ℝ) * ((Fintype.card (Fin 4) : ℝ) - (W.card : ℝ))) := by
  intro G hnorm θ₁ W
  have hθ : θ₁ = 0 := by
    change ((cycleGraph 4).isHermitian_normAdjMatrix 2).eigenvalues₀ ⟨1, by norm_num⟩ = 0
    rw [eigenvalues₀_normAdjMatrix_cycleGraph_four]
    rfl
  have hcut : G.edgeCutCount W = 2 := by
    rw [G.edgeCutCount_eq_card_filter]
    decide
  rw [hθ, hcut]
  norm_num [W]

/-- Sharp and non-sharp Hoffman witnesses on `C_4 = cycleGraph 4`: the independent set `{0, 2}`
attains Hoffman equality `2 / 4 = 1 / 2`, whereas `{0}` satisfies the strict inequality
`1 / 4 < 1 / 2`. -/
theorem hoffman_sharp_and_strict_cycleGraph_four :
    let G := cycleGraph 4
    let hnorm := G.isHermitian_normAdjMatrix 2
    let μ_min := hnorm.eigenvalues₀ ⟨3, by norm_num⟩
    G.IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (({0, 2} : Finset (Fin 4)).card : ℝ) / Fintype.card (Fin 4) = (-μ_min) / (1 - μ_min) ∧
      G.IsIndepSet (({0} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (({0} : Finset (Fin 4)).card : ℝ) / Fintype.card (Fin 4) < (-μ_min) / (1 - μ_min) := by
  intro G hnorm μ_min
  have hμ : μ_min = -1 := by
    change ((cycleGraph 4).isHermitian_normAdjMatrix 2).eigenvalues₀ ⟨3, by norm_num⟩ = -1
    rw [eigenvalues₀_normAdjMatrix_cycleGraph_four]
    rfl
  have hS1 : G.IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u hu v hv _ hadj
    fin_cases u <;> fin_cases v <;> simp at hu hv <;> exact absurd hadj (by decide)
  have hS2 : G.IsIndepSet (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u hu v hv huv
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact absurd (hu.trans hv.symm) huv
  refine ⟨hS1, ?_, hS2, ?_⟩
  · rw [hμ]; norm_num
  · rw [hμ]; norm_num

end Witnesses

end SimpleGraph
