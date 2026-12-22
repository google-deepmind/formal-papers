module

public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contrast Spectra, Takeuchi's E-Optimality for Group Divisible Designs, and Complementary Designs

This module develops the Euclidean contrast-subspace spectral theory of symmetric real matrices,
the reduced and generalized information ($C$-) matrices of experimental block designs, the exact
contrast spectrum of group divisible designs (GDDs), Takeuchi's 1961 E-optimality theorem for
GDDs with $\lambda_2 = \lambda_1 + 1$, and complementary group divisible designs.

## Main declarations

- **Contrast subspace and spectral compression (`BlockDesign`)**:
  - `contrastSubspace`, `mem_contrastSubspace_iff`, `contrastSubspace_eq_orthogonal`,
    `finrank_contrastSubspace`: codimension-$1$ mean-zero subspace of `EuclideanSpace ℝ V`.
  - `contrastEnd`, `coe_contrastEnd_apply`, `inner_contrastEnd_left`, `isSymmetric_contrastEnd`,
    `invariant_contrastSubspace_of_mulVec_ones`: self-adjoint contrast compression.
  - `contrastEigenvalues`, `contrastEigenvalues_antitone`, `contrastMinEigenvalue`,
    `contrastMinEigenvalue_mul_norm_sq_le`, `contrastMinEigenvalue_le_rayleigh`,
    `exists_contrastMinEigenvalue_eq_rayleigh`, `le_contrastMinEigenvalue_of_forall_dotProduct`,
    `contrastMinEigenvalue_le_of_eigenvector`, `charpoly_eq_sub_mul_prod_contrastEigenvalues`,
    `contrastMinEigenvalue_eq_eigenvalues₀_of_mulVec_ones_zero`: Rayleigh--Ritz characterization
    and bridge to `Matrix.IsHermitian.eigenvalues`.
- **Information ($C$-) matrices (`BlockDesign`)**:
  - `cMatrix`, `isSymm_cMatrix`, `dotProduct_cMatrix_mulVec`, `cMatrix_mulVec_ones`,
    `dotProduct_cMatrix_mulVec_nonneg`: reduced block-design information matrix.
  - `genCMatrix`, `isSymm_genCMatrix`, `cMatrix_eq_genCMatrix`, `genCMatrix_mulVec_ones`,
    `dotProduct_genCMatrix_mulVec_nonneg`: generalized information matrix.
- **GDD contrast spectrum and Takeuchi's E-optimality (`BlockDesign`)**:
  - `IsGroupDivisibleDesign.cMatrix_transpose_eq`,
    `IsGroupDivisibleDesign.cMatrix_transpose_mulVec_within_group`,
    `IsGroupDivisibleDesign.cMatrix_transpose_mulVec_pullback`,
    `IsGroupDivisibleDesign.contrastMinEigenvalue_cMatrix`,
    `IsSemiregularGDD.contrastMinEigenvalue_cMatrix`: exact contrast spectrum of GDDs.
  - `IsGroupDivisibleDesign.eOptimal_cMatrix`, `IsGroupDivisibleDesign.eOptimal_cMatrix_of_sum_eq`:
    Takeuchi's 1961 E-optimality theorem for GDDs with $\lambda_2 = \lambda_1 + 1$ and $k \ge 2$.
- **Complementary group divisible designs and witnesses (`BlockDesign`)**:
  - `complIncidence`, `isZeroOneMatrix_complIncidence`,
    `IsGroupDivisibleDesign.r_le_card_blocks`, `IsGroupDivisibleDesign.k_le_card_points`,
    `IsGroupDivisibleDesign.two_mul_r_le_card_add_lam₁`,
    `IsGroupDivisibleDesign.two_mul_r_le_card_add_lam₂`, `IsGroupDivisibleDesign.compl`,
    `IsGroupDivisibleDesign.compl_of_two_le`: complementary incidence matrix $J - B$.
  - `contrastMinEigenvalue_cMatrix_kTwoTwoIncidence`, `suboptimalFourByFour`,
    `contrastMinEigenvalue_cMatrix_suboptimalFourByFour`,
    `contrastMinEigenvalue_cMatrix_suboptimalFourByFour_lt`,
    `isGroupDivisibleDesign_compl_kTwoTwoIncidence`, `isSemiregularGDD_compl_kTwoTwoIncidence`:
    concrete realizations on $K_{2, 2}$.

## References

* Shoko Chisaki, Ryoh Fuji-Hara, Nobuko Miyamoto, *GDD type Spanning Bipartite Block Designs*,
  arXiv:2308.16402 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace BlockDesign

/-! ### Section 1: Contrast Subspace and Self-Adjoint Contrast Compression -/

section ContrastSubspace

/-- The treatment-contrast subspace of `EuclideanSpace ℝ V`, consisting of all vectors whose
coordinates sum to zero. -/
def contrastSubspace (V : Type*) [Fintype V] : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {w : EuclideanSpace ℝ V | ∑ v : V, w v = 0}
  add_mem' {w₁ w₂} hw₁ hw₂ := by
    change ∑ v : V, (w₁ v + w₂ v) = 0
    rw [Finset.sum_add_distrib, hw₁, hw₂, add_zero]
  zero_mem' := by simp
  smul_mem' c {w} hw := by
    change ∑ v : V, c * w v = 0
    rw [← Finset.mul_sum, hw, mul_zero]

/-- Definitional unfolding of the carrier of `BlockDesign.contrastSubspace`. -/
lemma contrastSubspace_def (V : Type*) [Fintype V] :
    (contrastSubspace V).carrier = {w : EuclideanSpace ℝ V | ∑ v : V, w v = 0} := rfl

/-- Membership characterization of `BlockDesign.contrastSubspace`: a vector lies in
`contrastSubspace V` if and only if its coordinates sum to `0`. -/
@[simp, grind =]
lemma mem_contrastSubspace_iff {V : Type*} [Fintype V] (w : EuclideanSpace ℝ V) :
    w ∈ contrastSubspace V ↔ ∑ v : V, w v = 0 := Iff.rfl

/-- `BlockDesign.contrastSubspace V` is the orthogonal complement of the all-ones line. -/
theorem contrastSubspace_eq_orthogonal (V : Type*) [Fintype V] :
    contrastSubspace V = (Submodule.span ℝ {WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))})ᗮ := by
  ext w
  rw [mem_contrastSubspace_iff, Submodule.mem_orthogonal_singleton_iff_inner_right,
    PiLp.inner_apply]
  simp

private def contrastSubspaceEquivZeroSum (V : Type*) [Fintype V] :
    contrastSubspace V ≃ₗ[ℝ] Submodule.zeroSum ℝ ℝ V where
  toFun w := ⟨WithLp.ofLp w.val, w.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨WithLp.toLp 2 u.val, u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The dimension of `BlockDesign.contrastSubspace V` is `Fintype.card V - 1`. -/
theorem finrank_contrastSubspace (V : Type*) [Fintype V] :
    Module.finrank ℝ (contrastSubspace V) = Fintype.card V - 1 := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    let e := (contrastSubspaceEquivZeroSum V).trans (Submodule.zeroSumLinearEquivCompl ℝ ℝ v₀)
    rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  · have hemp : IsEmpty V := not_nonempty_iff.mp hV
    have : Subsingleton (EuclideanSpace ℝ V) := ⟨fun a b ↦ PiLp.ext fun v ↦ hemp.elim v⟩
    have : Subsingleton (contrastSubspace V) :=
        ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero]

/-- Orthogonal compression of a real matrix `M : Matrix V V ℝ` onto the treatment-contrast
subspace `BlockDesign.contrastSubspace V`. -/
noncomputable def contrastEnd {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    contrastSubspace V →ₗ[ℝ] contrastSubspace V where
  toFun w := (contrastSubspace V).orthogonalProjectionOnto (WithLp.toLp 2 (M *ᵥ WithLp.ofLp w.val))
  map_add' x y := by
    have hadd : WithLp.toLp 2 (M *ᵥ WithLp.ofLp (x + y).val) =
        WithLp.toLp 2 (M *ᵥ WithLp.ofLp x.val) + WithLp.toLp 2 (M *ᵥ WithLp.ofLp y.val) := by
      ext v; simp [Matrix.mulVec_add]
    rw [hadd, map_add]
  map_smul' c x := by
    have hsmul : WithLp.toLp 2 (M *ᵥ WithLp.ofLp (c • x).val) =
        c • WithLp.toLp 2 (M *ᵥ WithLp.ofLp x.val) := by
      ext v; simp [Matrix.mulVec_smul]
    rw [hsmul, map_smul, RingHom.id_apply]

/-- Definitional evaluation of `BlockDesign.contrastEnd`. -/
lemma contrastEnd_apply {V : Type*} [Fintype V] (M : Matrix V V ℝ) (w : contrastSubspace V) :
    contrastEnd M w =
      (contrastSubspace V).orthogonalProjectionOnto (WithLp.toLp 2 (M *ᵥ WithLp.ofLp w.val)) := rfl

/-- Coercing `contrastEnd M w` to the ambient Euclidean space agrees with orthogonal projection of
`M *ᵥ w` onto `contrastSubspace V`. -/
lemma coe_contrastEnd_apply {V : Type*} [Fintype V] (M : Matrix V V ℝ) (w : contrastSubspace V) :
    ((contrastEnd M w : contrastSubspace V) : EuclideanSpace ℝ V) =
      (contrastSubspace V).starProjection (WithLp.toLp 2 (M *ᵥ WithLp.ofLp w.val)) := rfl

/-- When `[DecidableEq V]` is present, `contrastEnd M w` agrees with the orthogonal projection of
`Matrix.toEuclideanLin M w` onto `contrastSubspace V`. -/
lemma coe_contrastEnd_apply_toEuclideanLin {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (w : contrastSubspace V) :
    ((contrastEnd M w : contrastSubspace V) : EuclideanSpace ℝ V) =
      (contrastSubspace V).starProjection (M.toEuclideanLin w.val) := rfl

/-- Inner product identity for `contrastEnd`: `⟪contrastEnd M w, u⟫ = u ⬝ᵥ (M *ᵥ w)` for all
`w, u ∈ contrastSubspace V`. -/
lemma inner_contrastEnd_left {V : Type*} [Fintype V] (M : Matrix V V ℝ) (w u : contrastSubspace V) :
    ⟪contrastEnd M w, u⟫_ℝ = WithLp.ofLp u.val ⬝ᵥ (M *ᵥ WithLp.ofLp w.val) := by
  rw [contrastEnd_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, PiLp.inner_apply]
  rfl

/-- Quadratic form identity for `contrastEnd`: `⟪contrastEnd M w, w⟫ = w ⬝ᵥ (M *ᵥ w)` for every
`w ∈ contrastSubspace V`. -/
lemma inner_contrastEnd_self {V : Type*} [Fintype V] (M : Matrix V V ℝ) (w : contrastSubspace V) :
    ⟪contrastEnd M w, w⟫_ℝ = WithLp.ofLp w.val ⬝ᵥ (M *ᵥ WithLp.ofLp w.val) :=
  inner_contrastEnd_left M w w

/-- When `M` is symmetric, its contrast compression `BlockDesign.contrastEnd M` is a symmetric
(self-adjoint) linear operator on `contrastSubspace V`. -/
theorem isSymmetric_contrastEnd {V : Type*} [Fintype V] (M : Matrix V V ℝ) (hM : M.IsSymm) :
    (contrastEnd M).IsSymmetric := by
  intro w u
  rw [inner_contrastEnd_left, real_inner_comm, inner_contrastEnd_left]
  exact hM.dotProduct_mulVec_comm

/-- If `M` is symmetric and has the all-ones vector as an eigenvector, then `M` leaves
`BlockDesign.contrastSubspace V` invariant. -/
theorem invariant_contrastSubspace_of_mulVec_ones {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) (hc : ∃ c : ℝ, M *ᵥ (fun _ ↦ 1) = c • (fun _ ↦ 1))
    {w : EuclideanSpace ℝ V} (hw : w ∈ contrastSubspace V) :
    WithLp.toLp 2 (M *ᵥ WithLp.ofLp w) ∈ contrastSubspace V := by
  obtain ⟨c, hc⟩ := hc
  rw [mem_contrastSubspace_iff] at hw ⊢
  calc ∑ v : V, (WithLp.toLp 2 (M *ᵥ WithLp.ofLp w)) v
      = (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ WithLp.ofLp w) := by simp [dotProduct]
    _ = (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (Mᵀ *ᵥ WithLp.ofLp w) := by rw [hM.eq]
    _ = (M *ᵥ (fun _ : V ↦ (1 : ℝ))) ⬝ᵥ WithLp.ofLp w := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = c * ∑ v : V, w v := by simp [hc, dotProduct, Finset.mul_sum]
    _ = 0 := by rw [hw, mul_zero]

/-- When `M *ᵥ w` lies in `contrastSubspace V`, `contrastEnd M w` agrees directly with `M *ᵥ w`. -/
lemma coe_contrastEnd_eq_of_invariant {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    {w : contrastSubspace V} (hinv : WithLp.toLp 2 (M *ᵥ WithLp.ofLp w.val) ∈ contrastSubspace V) :
    ((contrastEnd M w : contrastSubspace V) : EuclideanSpace ℝ V) =
      WithLp.toLp 2 (M *ᵥ WithLp.ofLp w.val) := by
  rw [coe_contrastEnd_apply]
  exact (contrastSubspace V).starProjection_eq_self_iff.mpr hinv

/-- The descending sequence of `Fintype.card V - 1` eigenvalues of the self-adjoint contrast
compression `BlockDesign.contrastEnd M` of a symmetric matrix `M : Matrix V V ℝ`. -/
noncomputable def contrastEigenvalues {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) : Fin (Fintype.card V - 1) → ℝ :=
  (isSymmetric_contrastEnd M hM).eigenvalues (finrank_contrastSubspace V)

/-- Definitional unfolding of `BlockDesign.contrastEigenvalues`. -/
lemma contrastEigenvalues_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) (hM : M.IsSymm) :
    contrastEigenvalues M hM =
      (isSymmetric_contrastEnd M hM).eigenvalues (finrank_contrastSubspace V) := rfl

/-- The contrast eigenvalues `BlockDesign.contrastEigenvalues M hM` are sorted in descending order.
-/
theorem contrastEigenvalues_antitone {V : Type*} [Fintype V] (M : Matrix V V ℝ) (hM : M.IsSymm) :
    Antitone (contrastEigenvalues M hM) :=
  (isSymmetric_contrastEnd M hM).eigenvalues_antitone (finrank_contrastSubspace V)

/-- The minimum contrast eigenvalue $\lambda_{\min}^{\mathrm{contrast}}(M)$ of a symmetric matrix
$M \in \mathrm{Mat}_{V \times V}(\mathbb{R})$, returning `0` when `Fintype.card V ≤ 1`. -/
noncomputable def contrastMinEigenvalue {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) : ℝ :=
  if h : 1 < Fintype.card V then contrastEigenvalues M hM ⟨Fintype.card V - 2, by omega⟩ else 0

/-- Definitional unfolding of `BlockDesign.contrastMinEigenvalue`. -/
lemma contrastMinEigenvalue_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) (hM : M.IsSymm) :
    contrastMinEigenvalue M hM =
      if h : 1 < Fintype.card V then
        contrastEigenvalues M hM ⟨Fintype.card V - 2, by omega⟩
      else 0 := rfl

/-- When `1 < Fintype.card V`, `contrastMinEigenvalue M hM` is at most every contrast eigenvalue. -/
theorem contrastMinEigenvalue_le_contrastEigenvalues {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) (hcard : 1 < Fintype.card V) (i : Fin (Fintype.card V - 1)) :
    contrastMinEigenvalue M hM ≤ contrastEigenvalues M hM i := by
  simp only [contrastMinEigenvalue_def, hcard, ↓reduceDIte]
  exact contrastEigenvalues_antitone M hM (show i ≤ ⟨Fintype.card V - 2, by omega⟩ by
    change i.val ≤ Fintype.card V - 2; omega)

/-- Rayleigh lower bound on `contrastSubspace V`: for every `w : contrastSubspace V`,
`contrastMinEigenvalue M hM * ‖w‖ ^ 2 ≤ w ⬝ᵥ (M *ᵥ w)`. -/
theorem contrastMinEigenvalue_mul_norm_sq_le {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) (w : contrastSubspace V) :
    contrastMinEigenvalue M hM * ‖w‖ ^ 2 ≤ WithLp.ofLp w.val ⬝ᵥ (M *ᵥ WithLp.ofLp w.val) := by
  by_cases hcard : 1 < Fintype.card V
  · let hT := isSymmetric_contrastEnd M hM
    let hd := finrank_contrastSubspace V
    let b := hT.eigenvectorBasis hd
    have hw : w = ∑ i : Fin (Fintype.card V - 1), b.repr w i • b i := (b.sum_repr w).symm
    have hbi : ∀ i : Fin (Fintype.card V - 1),
        contrastEnd M (b i) = contrastEigenvalues M hM i • b i :=
      fun i ↦ hT.apply_eigenvectorBasis hd i
    have hTw : contrastEnd M w =
        ∑ i : Fin (Fintype.card V - 1), (b.repr w i * contrastEigenvalues M hM i) • b i := by
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hbi i, smul_smul]
    have hquad : ⟪contrastEnd M w, w⟫_ℝ =
        ∑ i : Fin (Fintype.card V - 1), contrastEigenvalues M hM i * (b.repr w i) ^ 2 := by
      rw [hTw, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial, b.repr_apply_apply w i]; ring
    have hnorm : ‖w‖ ^ 2 = ∑ i : Fin (Fintype.card V - 1), (b.repr w i) ^ 2 :=
      calc ‖w‖ ^ 2 = ‖b.repr w‖ ^ 2 := (b.repr.norm_map w).symm ▸ rfl
        _ = ∑ i : Fin (Fintype.card V - 1), (b.repr w i) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    rw [← inner_contrastEnd_self, hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (contrastMinEigenvalue_le_contrastEigenvalues M hM hcard i) (sq_nonneg _)
  · have hzero : w = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.not_lt.mp hcard) with hc0 | hc1
      · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hc0
        ext v; exact hemp.elim v
      · obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hc1
        ext v
        have hsum := w.property
        rw [mem_contrastSubspace_iff, Finset.sum_eq_single v₀] at hsum
        · have hv : v = v₀ := hv₀ v; simpa [hv] using hsum
        · intro u _ hu; exact absurd (hv₀ u) hu
        · intro hmem; exact absurd (Finset.mem_univ v₀) hmem
    subst hzero; simp

/-- Rayleigh lower bound on mean-zero coordinate vectors `w : V → ℝ`:
`contrastMinEigenvalue M hM * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w)`. -/
theorem contrastMinEigenvalue_mul_sum_sq_le_dotProduct {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) {w : V → ℝ} (hw : ∑ v : V, w v = 0) :
    contrastMinEigenvalue M hM * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w) := by
  let u : contrastSubspace V := ⟨WithLp.toLp 2 w, hw⟩
  have hnorm : ‖u‖ ^ 2 = w ⬝ᵥ w := by
    change ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hle := contrastMinEigenvalue_mul_norm_sq_le M hM u
  change contrastMinEigenvalue M hM * ‖u‖ ^ 2 ≤ w ⬝ᵥ (M *ᵥ w) at hle
  rwa [hnorm] at hle

/-- Rayleigh quotient lower bound on `contrastSubspace V`. -/
theorem contrastMinEigenvalue_le_rayleigh {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) {w : EuclideanSpace ℝ V} (hw : w ∈ contrastSubspace V) (hw0 : w ≠ 0) :
    contrastMinEigenvalue M hM ≤ (WithLp.ofLp w ⬝ᵥ (M *ᵥ WithLp.ofLp w)) / ‖w‖ ^ 2 := by
  have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  rw [le_div_iff₀ hpos]
  exact contrastMinEigenvalue_mul_norm_sq_le M hM ⟨w, hw⟩

/-- Rayleigh quotient lower bound on nonzero mean-zero coordinate vectors `w : V → ℝ`. -/
theorem contrastMinEigenvalue_le_rayleigh_fun {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) {w : V → ℝ} (hw0 : w ≠ 0) (hw : ∑ v : V, w v = 0) :
    contrastMinEigenvalue M hM ≤ (w ⬝ᵥ (M *ᵥ w)) / (w ⬝ᵥ w) := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hw0
  have hpos : 0 < w ⬝ᵥ w :=
    lt_of_lt_of_le (mul_self_pos.mpr hv₀)
      (Finset.single_le_sum (fun v _ ↦ mul_self_nonneg (w v)) (Finset.mem_univ v₀))
  rw [le_div_iff₀ hpos]
  exact contrastMinEigenvalue_mul_sum_sq_le_dotProduct M hM hw

/-- Attainment of `BlockDesign.contrastMinEigenvalue`: when `1 < Fintype.card V`, there exists a
unit contrast vector whose Rayleigh quotient equals `contrastMinEigenvalue M hM`. -/
theorem exists_contrastMinEigenvalue_eq_rayleigh {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) (hcard : 1 < Fintype.card V) :
    ∃ w : V → ℝ, w ≠ 0 ∧ ∑ v : V, w v = 0 ∧ w ⬝ᵥ w = 1 ∧
      w ⬝ᵥ (M *ᵥ w) = contrastMinEigenvalue M hM := by
  let hT := isSymmetric_contrastEnd M hM
  let hd := finrank_contrastSubspace V
  let b := hT.eigenvectorBasis hd
  let idx : Fin (Fintype.card V - 1) := ⟨Fintype.card V - 2, by omega⟩
  let u : contrastSubspace V := b idx
  let w : V → ℝ := WithLp.ofLp u.val
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx
  have hw_dot : w ⬝ᵥ w = 1 := by
    have hsq : ‖u.val‖ ^ 2 = 1 := by change ‖u‖ ^ 2 = 1; rw [hu_norm, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    simpa [w, dotProduct, sq] using hsq
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_dot
  have hw_eig : w ⬝ᵥ (M *ᵥ w) = contrastMinEigenvalue M hM := by
    rw [← inner_contrastEnd_self M u]
    have hact : contrastEnd M u = contrastMinEigenvalue M hM • u := by
      simp only [contrastMinEigenvalue_def, hcard, ↓reduceDIte, contrastEigenvalues_def]
      exact hT.apply_eigenvectorBasis hd idx
    rw [hact, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
      hu_norm, one_pow, mul_one]
  exact ⟨w, hw_ne, u.property, hw_dot, hw_eig⟩

/-- Variational characterization: if `a * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w)` for all nonzero mean-zero
vectors `w : V → ℝ`, then `a ≤ contrastMinEigenvalue M hM`. -/
theorem le_contrastMinEigenvalue_of_forall_dotProduct {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) (hcard : 1 < Fintype.card V) {a : ℝ}
    (ha : ∀ w : V → ℝ, w ≠ 0 → ∑ v : V, w v = 0 → a * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w)) :
    a ≤ contrastMinEigenvalue M hM := by
  obtain ⟨w, hw0, hsum, hdot, heig⟩ := exists_contrastMinEigenvalue_eq_rayleigh M hM hcard
  have hle := ha w hw0 hsum
  rwa [hdot, mul_one, heig] at hle

/-- Variational characterization via Rayleigh quotients on nonzero mean-zero vectors. -/
theorem le_contrastMinEigenvalue_of_forall_rayleigh {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) (hcard : 1 < Fintype.card V) {a : ℝ}
    (ha : ∀ w : V → ℝ, w ≠ 0 → ∑ v : V, w v = 0 → a ≤ (w ⬝ᵥ (M *ᵥ w)) / (w ⬝ᵥ w)) :
    a ≤ contrastMinEigenvalue M hM := by
  obtain ⟨w, hw0, hsum, hdot, heig⟩ := exists_contrastMinEigenvalue_eq_rayleigh M hM hcard
  have hle := ha w hw0 hsum
  rwa [hdot, div_one, heig] at hle

/-- Any eigenvalue of `M` belonging to a nonzero mean-zero eigenvector is at least
`contrastMinEigenvalue M hM`. -/
theorem contrastMinEigenvalue_le_of_eigenvector {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) {w : V → ℝ} {θ : ℝ} (hw0 : w ≠ 0) (hw : ∑ v : V, w v = 0)
    (heig : M *ᵥ w = θ • w) :
    contrastMinEigenvalue M hM ≤ θ := by
  have hle := contrastMinEigenvalue_le_rayleigh_fun M hM hw0 hw
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hw0
  have hpos : 0 < w ⬝ᵥ w :=
    lt_of_lt_of_le (mul_self_pos.mpr hv₀)
      (Finset.single_le_sum (fun v _ ↦ mul_self_nonneg (w v)) (Finset.mem_univ v₀))
  rwa [heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ θ hpos.ne'] at hle

/-- If `M` has a nonzero mean-zero vector in its kernel, then `contrastMinEigenvalue M hM ≤ 0`. -/
theorem contrastMinEigenvalue_nonpos_of_exists_contrast_ker {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (hM : M.IsSymm)
    (hker : ∃ w : V → ℝ, w ≠ 0 ∧ ∑ v : V, w v = 0 ∧ M *ᵥ w = 0) :
    contrastMinEigenvalue M hM ≤ 0 := by
  obtain ⟨w, hw0, hsum, hMw⟩ := hker
  exact contrastMinEigenvalue_le_of_eigenvector M hM hw0 hsum (by simpa using hMw)

/-- If `M` is positive semidefinite on the contrast subspace, then `0 ≤ contrastMinEigenvalue M hM`.
-/
theorem contrastMinEigenvalue_nonneg_of_posSemidef {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM : M.IsSymm) (hpsd : ∀ w : V → ℝ, ∑ v : V, w v = 0 → 0 ≤ w ⬝ᵥ (M *ᵥ w)) :
    0 ≤ contrastMinEigenvalue M hM := by
  by_cases hcard : 1 < Fintype.card V
  · exact le_contrastMinEigenvalue_of_forall_dotProduct M hM hcard fun w _ hw ↦ by
      simpa using hpsd w hw
  · simp [contrastMinEigenvalue_def, hcard]

section SpectrumBridge

private lemma charpoly_eq_mul_of_isCompl {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (f : Module.End R M) {S T : Submodule R M}
    [Module.Free R S] [Module.Finite R S] [Module.Free R T] [Module.Finite R T]
    (hST : IsCompl S T) (hS : ∀ x ∈ S, f x ∈ S) (hT : ∀ x ∈ T, f x ∈ T) :
    f.charpoly = (f.restrict hS).charpoly * (f.restrict hT).charpoly := by
  let e : (S × T) ≃ₗ[R] M := Submodule.prodEquivOfIsCompl S T hST
  have hconj : e.conj ((f.restrict hS).prodMap (f.restrict hT)) = f := by
    apply LinearMap.ext; intro x
    have hcomp : e (((f.restrict hS).prodMap (f.restrict hT)) (e.symm x)) = f x := by
      rw [Submodule.coe_prodEquivOfIsCompl']
      change (f (e.symm x).1 : M) + (f (e.symm x).2 : M) = f x
      rw [← map_add]
      have hx : ((e.symm x).1 : M) + ((e.symm x).2 : M) = x := e.apply_symm_apply x
      rw [hx]
    simpa [LinearEquiv.conj_apply] using hcomp
  conv_lhs => rw [← hconj]
  rw [e.charpoly_conj, LinearMap.charpoly_prodMap]

private lemma charpoly_smul_one_finrank {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (μ : K) :
    (μ • (1 : Module.End K M)).charpoly = (Polynomial.X - Polynomial.C μ) ^ Module.finrank K M := by
  have h : μ • (1 : Module.End K M) = 0 - (-μ) • 1 := by simp
  rw [h, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, Polynomial.pow_comp,
    Polynomial.X_comp, map_neg, ← sub_eq_add_neg]

/-- When `V` is nonempty and `M` is symmetric with `M *ᵥ 1 = c • 1`, the characteristic polynomial
of `M` factors as `(X - C c) * ∏ i, (X - C (contrastEigenvalues M hM i))`. -/
theorem charpoly_eq_sub_mul_prod_contrastEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsSymm) {c : ℝ}
    (hc : M *ᵥ (fun _ ↦ 1) = c • (fun _ ↦ 1)) :
    M.charpoly =
      (Polynomial.X - Polynomial.C c) *
        ∏ i : Fin (Fintype.card V - 1),
          (Polynomial.X - Polynomial.C (contrastEigenvalues M hM i)) := by
  let S₀ : Submodule ℝ (V → ℝ) := Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)}
  let S₁ : Submodule ℝ (V → ℝ) := Submodule.zeroSum ℝ ℝ V
  have hS₀_mem : ∀ v : V → ℝ, v ∈ S₀ ↔ ∃ α : ℝ, v = fun _ ↦ α := fun v ↦ by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨α, h⟩ ↦ ⟨α, h ▸ by ext; simp⟩, fun ⟨α, h⟩ ↦ ⟨α, by ext; simp [h]⟩⟩
  have hmR : ((Fintype.card V : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcompl : IsCompl S₀ S₁ := by
    rw [isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr fun v hv₀ hv₁ ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · obtain ⟨α, rfl⟩ := (hS₀_mem v).mp hv₀
      have hsum : ∑ _i : V, α = 0 := hv₁
      have hmc : (Fintype.card V : ℝ) * α = 0 := by simpa using hsum
      ext i; exact (mul_eq_zero.mp hmc).resolve_left hmR
    · intro v _
      let avg : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, v i
      rw [show v = (fun _ : V ↦ avg) + (v - fun _ : V ↦ avg) by simp]
      refine Submodule.add_mem_sup ((hS₀_mem _).mpr ⟨avg, rfl⟩) ?_
      rw [Submodule.mem_zeroSum_iff]
      simp only [Pi.sub_apply]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [avg]
  have hS₀_act : ∀ v ∈ S₀, M.mulVecLin v = c • v := fun v hv ↦ by
    obtain ⟨α, rfl⟩ := (hS₀_mem v).mp hv
    have hv_eq : (fun _ : V ↦ α) = α • (fun _ : V ↦ (1 : ℝ)) := by ext; simp
    rw [hv_eq, map_smul, Matrix.mulVecLin_apply, hc, smul_comm]
  have hS₀_inv : ∀ v ∈ S₀, M.mulVecLin v ∈ S₀ := fun v hv ↦ hS₀_act v hv ▸ S₀.smul_mem c hv
  have hS₁_inv : ∀ v ∈ S₁, M.mulVecLin v ∈ S₁ := fun v hv ↦ by
    rw [Submodule.mem_zeroSum_iff] at hv ⊢
    exact invariant_contrastSubspace_of_mulVec_ones hM ⟨c, hc⟩ (w := WithLp.toLp 2 v) hv
  have hne_ones : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    intro h; exact one_ne_zero (congr_fun h v₀)
  have hdim₀ : Module.finrank ℝ S₀ = 1 := finrank_span_singleton hne_ones
  have hres₀ : M.mulVecLin.restrict hS₀_inv = c • (1 : Module.End ℝ S₀) := by
    ext ⟨v, hv⟩; exact congr_fun (hS₀_act v hv) _
  have hconj :
      (contrastSubspaceEquivZeroSum V).conj (contrastEnd M) = M.mulVecLin.restrict hS₁_inv := by
    apply LinearMap.ext; intro ⟨v, hv⟩; apply Subtype.ext; ext i
    have hcoe := coe_contrastEnd_eq_of_invariant (M := M) (w := ⟨WithLp.toLp 2 v, hv⟩)
      (invariant_contrastSubspace_of_mulVec_ones hM ⟨c, hc⟩ hv)
    exact congrFun (congrArg WithLp.ofLp hcoe) i
  rw [← Matrix.charpoly_mulVecLin M, charpoly_eq_mul_of_isCompl M.mulVecLin hcompl hS₀_inv hS₁_inv,
    hres₀, charpoly_smul_one_finrank, hdim₀, pow_one, ← hconj, LinearEquiv.charpoly_conj,
    (isSymmetric_contrastEnd M hM).charpoly_eq (finrank_contrastSubspace V)]
  rfl

/-- Every contrast eigenvalue of a symmetric matrix `M` with `M *ᵥ 1 = c • 1` appears in
`(Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues`. -/
theorem contrastEigenvalues_mem_range_eigenvalues_of_mulVec_ones {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsSymm) {c : ℝ}
    (hc : M *ᵥ (fun _ ↦ 1) = c • (fun _ ↦ 1)) (i : Fin (Fintype.card V - 1)) :
    ∃ v : V, (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues v = contrastEigenvalues M hM i := by
  have : Nonempty V := by
    rcases isEmpty_or_nonempty V with hemp | hne
    · have := Fintype.card_eq_zero (α := V); exact absurd i.isLt (by omega)
    · exact hne
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  have hchar := charpoly_eq_sub_mul_prod_contrastEigenvalues hM hc
  have hmem_roots : contrastEigenvalues M hM i ∈ M.charpoly.roots := by
    rw [hchar, Polynomial.roots_mul, Multiset.mem_add]
    · right; rw [Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)
  rw [hH.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hmem_roots
  obtain ⟨v, _, hv⟩ := hmem_roots
  exact ⟨v, hv⟩

/-- When `1 < Fintype.card V` and `M` is symmetric with `M *ᵥ 1 = c • 1`, `contrastMinEigenvalue`
equals an eigenvalue of `M` in `Matrix.IsHermitian.eigenvalues`. -/
theorem contrastMinEigenvalue_mem_range_eigenvalues_of_mulVec_ones {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : 1 < Fintype.card V) {M : Matrix V V ℝ} (hM : M.IsSymm) {c : ℝ}
    (hc : M *ᵥ (fun _ ↦ 1) = c • (fun _ ↦ 1)) :
    ∃ v : V,
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues v = contrastMinEigenvalue M hM := by
  simp only [contrastMinEigenvalue_def, hcard, ↓reduceDIte]
  exact contrastEigenvalues_mem_range_eigenvalues_of_mulVec_ones hM hc
    ⟨Fintype.card V - 2, by omega⟩

/-- When `1 < Fintype.card V`, `M` is symmetric with `M *ᵥ 1 = 0`, and `M` is positive semidefinite
on the contrast subspace, `contrastMinEigenvalue M hM` equals the second-smallest eigenvalue
`(Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ ⟨Fintype.card V - 2, _⟩`. -/
theorem contrastMinEigenvalue_eq_eigenvalues₀_of_mulVec_ones_zero {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : 1 < Fintype.card V) {M : Matrix V V ℝ} (hM : M.IsSymm)
    (h0 : M *ᵥ (fun _ ↦ 1) = 0)
    (hpsd : ∀ w : V → ℝ, ∑ v : V, w v = 0 → 0 ≤ w ⬝ᵥ (M *ᵥ w)) :
    contrastMinEigenvalue M hM =
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  let lam : Fin (Fintype.card V) → ℝ := fun k ↦
    if hk : k.val < Fintype.card V - 1 then contrastEigenvalues M hM ⟨k.val, hk⟩ else 0
  have hchar := charpoly_eq_sub_mul_prod_contrastEigenvalues hM (c := 0) (by simpa using h0)
  have hchar_lam :
      M.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have hsplit :
        ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) =
          (∏ i : Fin (Fintype.card V - 1),
            (Polynomial.X - Polynomial.C (contrastEigenvalues M hM i))) *
            (Polynomial.X - Polynomial.C 0) := by
      let e : Fin (Fintype.card V - 1 + 1) ≃ Fin (Fintype.card V) := finCongr (by omega)
      rw [← e.prod_comp, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [lam, e]
      · simp [lam, e]
    rw [hsplit, mul_comm]; exact hchar
  have hnn : ∀ i : Fin (Fintype.card V - 1), 0 ≤ contrastEigenvalues M hM i := fun i ↦
    (contrastMinEigenvalue_nonneg_of_posSemidef M hM hpsd).trans
      (contrastMinEigenvalue_le_contrastEigenvalues M hM hcard i)
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < Fintype.card V - 1
    · have hi : i.val < Fintype.card V - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]
      exact contrastEigenvalues_antitone M hM (by exact hij)
    · by_cases hi : i.val < Fintype.card V - 1
      · simp only [lam, hi, hj, ↓reduceDIte]; exact hnn ⟨i.val, hi⟩
      · simp only [lam, hi, hj, ↓reduceDIte, le_rfl]
  have hroots : M.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar_lam, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (M.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam_anti.sortedGE_ofFn
  have heig0 : hH.eigenvalues₀ = lam :=
    List.ofFn_inj.mp (hH.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)
  simp only [heig0, contrastMinEigenvalue_def, hcard, ↓reduceDIte]
  have hk : Fintype.card V - 2 < Fintype.card V - 1 := by omega
  simp [lam, hk]

end SpectrumBridge

end ContrastSubspace

/-! ### Section 2: Reduced and Generalized Information ($C$-) Matrices -/

section CMatrices

private lemma zeroOne_cauchy_schwarz {V : Type*} [Fintype V] {f : V → ℝ} (w : V → ℝ)
    (hf : ∀ v : V, f v = 0 ∨ f v = 1) :
    (∑ v : V, f v * w v) ^ 2 ≤ (∑ v : V, f v) * ∑ v : V, f v * w v ^ 2 := by
  have hsq : ∀ v : V, f v * f v = f v := fun v ↦ by rcases hf v with h0 | h1 <;> simp [*]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun v : V ↦ f v * w v)
  have h1 : ∑ v : V, f v * (f v * w v) = ∑ v : V, f v * w v :=
    Finset.sum_congr rfl fun v _ ↦ by rw [← mul_assoc, hsq v]
  have h2 : ∑ v : V, f v ^ 2 = ∑ v : V, f v :=
    Finset.sum_congr rfl fun v _ ↦ by rw [sq, hsq v]
  have h3 : ∑ v : V, (f v * w v) ^ 2 = ∑ v : V, f v * w v ^ 2 :=
    Finset.sum_congr rfl fun v _ ↦ by
      calc (f v * w v) ^ 2 = (f v * f v) * w v ^ 2 := by ring
        _ = f v * w v ^ 2 := by rw [hsq v]
  rwa [h1, h2, h3] at hcs

/-- The reduced treatment-information ($C$-) matrix of a block-by-treatment incidence matrix
$X \in \mathrm{Mat}_{B \times V}(\mathbb{R})$ with block size $k \in \mathbb{N}$:
$C(X, k) = \mathrm{diag}(X^\top \mathbf{1}) - k^{-1} X^\top X$. -/
noncomputable def cMatrix {B V : Type*} [Fintype B] [DecidableEq V] (X : Matrix B V ℝ) (k : ℕ) :
    Matrix V V ℝ :=
  Matrix.diagonal (fun v ↦ ∑ b : B, X b v) - (k : ℝ)⁻¹ • (Xᵀ * X)

/-- Definitional unfolding of `BlockDesign.cMatrix`. -/
lemma cMatrix_def {B V : Type*} [Fintype B] [DecidableEq V] (X : Matrix B V ℝ) (k : ℕ) :
    cMatrix X k = Matrix.diagonal (fun v ↦ ∑ b : B, X b v) - (k : ℝ)⁻¹ • (Xᵀ * X) := rfl

/-- Entrywise evaluation of `BlockDesign.cMatrix`. -/
@[simp, grind =]
lemma cMatrix_apply {B V : Type*} [Fintype B] [DecidableEq V] (X : Matrix B V ℝ) (k : ℕ)
    (u v : V) :
    cMatrix X k u v =
      (if u = v then ∑ b : B, X b u else 0) - (k : ℝ)⁻¹ * ∑ b : B, X b u * X b v := by
  by_cases huv : u = v
  · subst huv; simp [cMatrix_def, Matrix.mul_apply]
  · simp [cMatrix_def, Matrix.mul_apply, huv]

/-- Every reduced information matrix `BlockDesign.cMatrix X k` is symmetric. -/
lemma isSymm_cMatrix {B V : Type*} [Fintype B] [DecidableEq V] (X : Matrix B V ℝ) (k : ℕ) :
    (cMatrix X k).IsSymm := by
  ext u v; by_cases huv : u = v <;> simp [huv, Ne.symm, mul_comm]

/-- Every reduced information matrix `BlockDesign.cMatrix X k` is Hermitian. -/
lemma isHermitian_cMatrix {B V : Type*} [Fintype B] [DecidableEq V] (X : Matrix B V ℝ) (k : ℕ) :
    (cMatrix X k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_cMatrix X k)

private lemma dotProduct_diag_sub_mulVec {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    (X : Matrix B V ℝ) (d : B → ℝ) (M : Matrix V V ℝ)
    (hM : ∀ u v : V, M u v =
      (if u = v then ∑ b : B, X b u else 0) - ∑ b : B, d b * (X b u * X b v))
    (w : V → ℝ) :
    w ⬝ᵥ (M *ᵥ w) =
      (∑ b : B, ∑ v : V, X b v * w v ^ 2) - ∑ b : B, d b * (∑ v : V, X b v * w v) ^ 2 := by
  have hdiag : ∀ u : V, w u * ((∑ b : B, X b u) * w u) = ∑ b : B, X b u * w u ^ 2 := fun u ↦ by
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hoff : ∀ u : V,
      w u * ∑ v : V, (∑ b : B, d b * (X b u * X b v)) * w v =
        ∑ b : B, d b * ((X b u * w u) * ∑ v : V, X b v * w v) := fun u ↦ by
    have h1 : ∀ v : V, (∑ b : B, d b * (X b u * X b v)) * w v =
        ∑ b : B, d b * (X b u * X b v * w v) := fun v ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  simp only [dotProduct, Matrix.mulVec, hM, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_sub]
  simp_rw [hdiag, hoff]
  congr 1
  · exact Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- Quadratic form expansion of `BlockDesign.cMatrix X k`. -/
lemma dotProduct_cMatrix_mulVec {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    (X : Matrix B V ℝ) (k : ℕ) (w : V → ℝ) :
    w ⬝ᵥ (cMatrix X k *ᵥ w) =
      (∑ b : B, ∑ v : V, X b v * w v ^ 2) - (k : ℝ)⁻¹ * ∑ b : B, (∑ v : V, X b v * w v) ^ 2 := by
  have hM : ∀ u v : V, cMatrix X k u v =
      (if u = v then ∑ b : B, X b u else 0) - ∑ b : B, (k : ℝ)⁻¹ * (X b u * X b v) :=
    fun u v ↦ by simp [cMatrix_apply, Finset.mul_sum]
  rw [dotProduct_diag_sub_mulVec X (fun _ ↦ (k : ℝ)⁻¹) (cMatrix X k) hM w, Finset.mul_sum]

/-- If every block of `X` has constant positive size `k`, then the all-ones vector lies in the
kernel of `BlockDesign.cMatrix X k`. -/
theorem cMatrix_mulVec_ones {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    {X : Matrix B V ℝ} {k : ℕ} (hblock : ∀ b : B, ∑ v : V, X b v = k) (hk : 0 < k) :
    cMatrix X k *ᵥ (fun _ ↦ 1) = 0 := by
  ext u
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [Matrix.mulVec, dotProduct, cMatrix_apply, mul_one, Pi.zero_apply,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum : (k : ℝ)⁻¹ * ∑ v : V, ∑ b : B, X b u * X b v = ∑ b : B, X b u := by
    rw [Finset.sum_comm]
    have hinner : ∑ b : B, ∑ v : V, X b u * X b v = ∑ b : B, X b u * (k : ℝ) :=
      Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.mul_sum, hblock b]
    rw [hinner, ← Finset.sum_mul, mul_comm ((k : ℝ)⁻¹), mul_assoc, mul_inv_cancel₀ hk_ne, mul_one]
  rw [← Finset.mul_sum, hsum, sub_self]

/-- Positive semidefiniteness of `BlockDesign.cMatrix X k`: for every `{0, 1}`-matrix `X` whose
block sizes satisfy `∑ v, X b v ≤ k` with `0 < k`, `0 ≤ w ⬝ᵥ (cMatrix X k *ᵥ w)`. -/
theorem dotProduct_cMatrix_mulVec_nonneg {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    {X : Matrix B V ℝ} (hzo : AssociationScheme.IsZeroOneMatrix X) {k : ℕ}
    (hblock : ∀ b : B, ∑ v : V, X b v ≤ k) (hk : 0 < k) (w : V → ℝ) :
    0 ≤ w ⬝ᵥ (cMatrix X k *ᵥ w) := by
  rw [dotProduct_cMatrix_mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun b _ ↦ ?_
  have hcs := zeroOne_cauchy_schwarz w (fun v ↦ hzo b v)
  have hnn : 0 ≤ ∑ v : V, X b v * w v ^ 2 :=
    Finset.sum_nonneg fun v _ ↦ by rcases hzo b v with h0 | h1 <;> simp [*, sq_nonneg]
  have hbound : (∑ v : V, X b v * w v) ^ 2 ≤ (k : ℝ) * ∑ v : V, X b v * w v ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right (hblock b) hnn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv : (k : ℝ)⁻¹ * (∑ v : V, X b v * w v) ^ 2 ≤ ∑ v : V, X b v * w v ^ 2 := by
    rw [inv_mul_le_iff₀ hk_pos]; exact hbound
  linarith

/-- The generalized treatment-information ($C$-) matrix of a block-by-treatment incidence matrix
$X \in \mathrm{Mat}_{B \times V}(\mathbb{R})$ with possibly unequal block sizes
$k_b = \sum_v X_{b, v}$:
$C_{\mathrm{gen}}(X) = \mathrm{diag}(X^\top \mathbf{1}) - X^\top \mathrm{diag}(k_b^{-1}) X$. -/
noncomputable def genCMatrix {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    (X : Matrix B V ℝ) : Matrix V V ℝ :=
  let _ := Classical.decEq B
  Matrix.diagonal (fun v ↦ ∑ b : B, X b v) -
    Xᵀ * Matrix.diagonal (fun b ↦ (∑ v : V, X b v)⁻¹) * X

/-- Definitional unfolding of `BlockDesign.genCMatrix`. -/
lemma genCMatrix_def {B V : Type*} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]
    (X : Matrix B V ℝ) :
    genCMatrix X =
      Matrix.diagonal (fun v ↦ ∑ b : B, X b v) -
        Xᵀ * Matrix.diagonal (fun b ↦ (∑ v : V, X b v)⁻¹) * X := by
  unfold genCMatrix
  congr!

/-- Entrywise evaluation of `BlockDesign.genCMatrix`. -/
@[simp, grind =]
lemma genCMatrix_apply {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    (X : Matrix B V ℝ) (u v : V) :
    genCMatrix X u v =
      (if u = v then ∑ b : B, X b u else 0) - ∑ b : B, X b u * X b v / ∑ w : V, X b w := by
  classical
  rw [genCMatrix_def]
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_eq_mul_inv]
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ by ring
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_eq_mul_inv, huv]
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Every generalized information matrix `BlockDesign.genCMatrix X` is symmetric. -/
lemma isSymm_genCMatrix {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    (X : Matrix B V ℝ) : (genCMatrix X).IsSymm := by
  ext u v; by_cases huv : u = v <;> simp [huv, Ne.symm, mul_comm]

/-- Every generalized information matrix `BlockDesign.genCMatrix X` is Hermitian. -/
lemma isHermitian_genCMatrix {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    (X : Matrix B V ℝ) : (genCMatrix X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_genCMatrix X)

/-- When all blocks of `X` have constant size `k`, `BlockDesign.cMatrix X k` coincides with
`BlockDesign.genCMatrix X`. -/
theorem cMatrix_eq_genCMatrix {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    {X : Matrix B V ℝ} {k : ℕ} (hblock : ∀ b : B, ∑ v : V, X b v = k) :
    cMatrix X k = genCMatrix X := by
  ext u v
  simp only [cMatrix_apply, genCMatrix_apply, hblock, div_eq_mul_inv, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Quadratic form expansion of `BlockDesign.genCMatrix X`. -/
lemma dotProduct_genCMatrix_mulVec {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    (X : Matrix B V ℝ) (w : V → ℝ) :
    w ⬝ᵥ (genCMatrix X *ᵥ w) =
      ∑ b : B, ((∑ v : V, X b v * w v ^ 2) - (∑ v : V, X b v * w v) ^ 2 / ∑ v : V, X b v) := by
  have hM : ∀ u v : V, genCMatrix X u v =
      (if u = v then ∑ b : B, X b u else 0) -
        ∑ b : B, (∑ t : V, X b t)⁻¹ * (X b u * X b v) := fun u v ↦ by
    simp only [genCMatrix_apply, div_eq_mul_inv]
    congr 1; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [dotProduct_diag_sub_mulVec X (fun b ↦ (∑ t : V, X b t)⁻¹) (genCMatrix X) hM w,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- For every `{0, 1}`-matrix `X`, the all-ones vector lies in the kernel of
`BlockDesign.genCMatrix X` (even when some rows of `X` are all zeros). -/
theorem genCMatrix_mulVec_ones {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    {X : Matrix B V ℝ} (hzo : AssociationScheme.IsZeroOneMatrix X) :
    genCMatrix X *ᵥ (fun _ ↦ 1) = 0 := by
  ext u
  simp only [Matrix.mulVec, dotProduct, genCMatrix_apply, mul_one, Pi.zero_apply,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hsum : ∑ v : V, X b v = 0
  · have hnn : ∀ v : V, 0 ≤ X b v := fun v ↦ by rcases hzo b v with h0 | h1 <;> simp [*]
    have hzero : X b u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hnn v).mp hsum u (Finset.mem_univ u)
    simp [hzero]
  · have hcol : ∑ v : V, X b u * X b v / ∑ w : V, X b w = X b u := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [mul_assoc, mul_inv_cancel₀ hsum, mul_one]
    rw [hcol, sub_self]

/-- Positive semidefiniteness of `BlockDesign.genCMatrix X` for every `{0, 1}`-matrix `X`. -/
theorem dotProduct_genCMatrix_mulVec_nonneg {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    {X : Matrix B V ℝ} (hzo : AssociationScheme.IsZeroOneMatrix X) (w : V → ℝ) :
    0 ≤ w ⬝ᵥ (genCMatrix X *ᵥ w) := by
  rw [dotProduct_genCMatrix_mulVec]
  refine Finset.sum_nonneg fun b _ ↦ ?_
  have hnn_entry : ∀ v : V, 0 ≤ X b v := fun v ↦ by rcases hzo b v with h0 | h1 <;> simp [*]
  have hkb_nn : 0 ≤ ∑ v : V, X b v := Finset.sum_nonneg fun v _ ↦ hnn_entry v
  rcases eq_or_lt_of_le hkb_nn with hzero | hpos
  · have hb_zero : ∀ v : V, X b v = 0 := fun v ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hnn_entry u).mp hzero.symm v (Finset.mem_univ v)
    simp [hb_zero]
  · have hcs := zeroOne_cauchy_schwarz w (fun v ↦ hzo b v)
    have hdiv : (∑ v : V, X b v * w v) ^ 2 / ∑ v : V, X b v ≤ ∑ v : V, X b v * w v ^ 2 := by
      rw [div_le_iff₀ hpos, mul_comm]; exact hcs
    linarith

end CMatrices

/-! ### Section 3: Exact Contrast Spectrum of Group Divisible Designs -/

section GDDContrastSpectrum

private lemma sum_filter_pullback {X ι : Type*} [Fintype X] [DecidableEq ι] (g : X → ι)
    {n : ℕ} (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n) (u : ι → ℝ)
    (i : ι) : ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), u (g x) = (n : ℝ) * u i := by
  calc ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), u (g x)
      = ∑ _x ∈ Finset.univ.filter (fun x : X ↦ g x = i), u i :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    _ = (n : ℝ) * u i := by simp [hfib i]

variable {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b] [DecidableEq ι]
variable {g : X → ι} {B : Matrix X b ℝ} {r k lam₁ lam₂ m n : ℕ}

/-- Incidence expansion of `cMatrix Bᵀ k` for a group divisible design:
$C(B^\top, k) = \frac{r(k - 1) + \lambda_1}{k} I + \frac{\lambda_2 - \lambda_1}{k} H_g -
\frac{\lambda_2}{k} J$. -/
theorem IsGroupDivisibleDesign.cMatrix_transpose_eq [DecidableEq X]
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hk : 1 ≤ k) :
    cMatrix Bᵀ k =
      (((r : ℝ) * ((k : ℝ) - 1) + lam₁) / k) • (1 : Matrix X X ℝ) +
        (((lam₂ : ℝ) - lam₁) / k) • Matrix.groupBlockMatrix g ℝ -
        ((lam₂ : ℝ) / k) • AssociationScheme.allOnes X ℝ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiag : Matrix.diagonal (fun x : X ↦ ∑ j : b, Bᵀ j x) = (r : ℝ) • (1 : Matrix X X ℝ) := by
    ext x y; by_cases hxy : x = y
    · subst hxy; simp [h.row_sum x]
    · simp [hxy]
  rw [cMatrix_def, hdiag, Matrix.transpose_transpose, h.mul_transpose_eq]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hk_ne]; ring

/-- Every within-group contrast vector `w` ($\sum_{g(x) = i} w_x = 0$ for all $i$) is an
eigenvector of `cMatrix Bᵀ k` with eigenvalue $\bigl(r(k - 1) + \lambda_1\bigr) / k$. -/
theorem IsGroupDivisibleDesign.cMatrix_transpose_mulVec_within_group [DecidableEq X]
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hk : 1 ≤ k) {w : X → ℝ}
    (hw : ∀ i : ι, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), w x = 0) :
    cMatrix Bᵀ k *ᵥ w = (((r : ℝ) * ((k : ℝ) - 1) + lam₁) / k) • w := by
  rw [h.cMatrix_transpose_eq hk]
  have htot : ∑ x : X, w x = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (g x)) w]
    exact Finset.sum_eq_zero fun i _ ↦ hw i
  ext x
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.groupBlockMatrix_mulVec,
    hw (g x), mul_zero, add_zero]
  have hall : (AssociationScheme.allOnes X ℝ *ᵥ w) x = 0 := by
    simpa [Matrix.mulVec, dotProduct] using htot
  rw [hall, mul_zero, sub_zero]

/-- Every between-group pullback contrast vector $x \mapsto u(g(x))$ ($\sum_{i \in \iota} u_i = 0$)
is an eigenvector of `cMatrix Bᵀ k` with eigenvalue
$\bigl(r(k - 1) + \lambda_1 + n (\lambda_2 - \lambda_1)\bigr) / k$. -/
theorem IsGroupDivisibleDesign.cMatrix_transpose_mulVec_pullback [DecidableEq X]
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hk : 1 ≤ k) {u : ι → ℝ}
    (hu : ∑ i : ι, u i = 0) :
    cMatrix Bᵀ k *ᵥ (fun x ↦ u (g x)) =
      (((r : ℝ) * ((k : ℝ) - 1) + lam₁ + n * ((lam₂ : ℝ) - lam₁)) / k) • (fun x ↦ u (g x)) := by
  rw [h.cMatrix_transpose_eq hk]
  ext x
  have hfib_sum := sum_filter_pullback g h.card_fiber u (g x)
  have htot : ∑ y : X, u (g y) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun y _ ↦ Finset.mem_univ (g y)) (fun y ↦ u (g y))]
    simp_rw [sum_filter_pullback g h.card_fiber u, ← Finset.mul_sum, hu, mul_zero]
  have hall : (AssociationScheme.allOnes X ℝ *ᵥ (fun y ↦ u (g y))) x = 0 := by
    simpa [Matrix.mulVec, dotProduct] using htot
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.groupBlockMatrix_mulVec,
    hfib_sum, hall, mul_zero, sub_zero]
  ring

/-- Exact minimum contrast eigenvalue of a group divisible design with `1 ≤ m`, `1 ≤ k`, and
`lam₁ ≤ lam₂`:
$\lambda_{\min}^{\mathrm{contrast}}(C(B^\top, k)) = \bigl(r(k - 1) + \lambda_1\bigr) / k$. -/
theorem IsGroupDivisibleDesign.contrastMinEigenvalue_cMatrix [DecidableEq X]
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hlam : lam₁ ≤ lam₂) :
    contrastMinEigenvalue (cMatrix Bᵀ k) (isSymm_cMatrix Bᵀ k) =
      ((r : ℝ) * ((k : ℝ) - 1) + lam₁) / k := by
  let θ₁ : ℝ := ((r : ℝ) * ((k : ℝ) - 1) + lam₁) / k
  let θ₂ : ℝ := ((r : ℝ) * ((k : ℝ) - 1) + lam₁ + n * ((lam₂ : ℝ) - lam₁)) / k
  have hcard : 1 < Fintype.card X := by rw [h.card_points]; have := h.two_le_n; nlinarith
  have hupper : contrastMinEigenvalue (cMatrix Bᵀ k) (isSymm_cMatrix Bᵀ k) ≤ θ₁ := by
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by rw [h.card_groups]; omega : 0 < Fintype.card ι)
    have hfib_gt : 1 < (Finset.univ.filter fun x : X ↦ g x = i₀).card := by
      rw [h.card_fiber i₀]; have := h.two_le_n; omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hfib_gt
    have gx₁ : g x₁ = i₀ := (Finset.mem_filter.mp hx₁).2
    have gx₂ : g x₂ = i₀ := (Finset.mem_filter.mp hx₂).2
    let w : X → ℝ := Pi.single x₁ 1 - Pi.single x₂ 1
    have hw0 : w ≠ 0 := fun h0 ↦ by have hval := congr_fun h0 x₁; simp [w, hne] at hval
    have hsum_w : ∑ x : X, w x = 0 := by simp [w, Finset.sum_sub_distrib]
    have hfib_w : ∀ i : ι, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), w x = 0 := fun i ↦ by
      simp only [w, Pi.sub_apply, Finset.sum_sub_distrib]
      by_cases hi : i = i₀
      · subst hi; simp [gx₁, gx₂, Finset.sum_pi_single']
      · simp [Finset.mem_filter, gx₁, gx₂, Ne.symm hi, Finset.sum_pi_single']
    exact contrastMinEigenvalue_le_of_eigenvector (cMatrix Bᵀ k) (isSymm_cMatrix Bᵀ k) hw0 hsum_w
      (h.cMatrix_transpose_mulVec_within_group hk hfib_w)
  have hlower : θ₁ ≤ contrastMinEigenvalue (cMatrix Bᵀ k) (isSymm_cMatrix Bᵀ k) := by
    refine le_contrastMinEigenvalue_of_forall_dotProduct (cMatrix Bᵀ k) (isSymm_cMatrix Bᵀ k)
      hcard fun w _ hw ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.two_le_n; omega)
    let u : ι → ℝ := fun i ↦ (n : ℝ)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), w x
    have hu : ∑ i : ι, u i = 0 := by
      simp only [u, ← Finset.mul_sum]
      rw [Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (g x)) w, hw, mul_zero]
    let w₁₂ : X → ℝ := fun x ↦ u (g x)
    let w₂ : X → ℝ := w - w₁₂
    have hw₂_fib : ∀ i : ι, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), w₂ x = 0 := fun i ↦ by
      simp only [w₂, w₁₂, Pi.sub_apply, Finset.sum_sub_distrib,
        sum_filter_pullback g h.card_fiber u i]
      simp [u, mul_inv_cancel_left₀ hn_ne]
    have horth : w₁₂ ⬝ᵥ w₂ = 0 := by
      rw [dotProduct, ← Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (g x))
        (fun x ↦ w₁₂ x * w₂ x)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hconst : ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), w₁₂ x * w₂ x =
          u i * ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), w₂ x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx ↦ by simp [w₁₂, (Finset.mem_filter.mp hx).2]
      rw [hconst, hw₂_fib i, mul_zero]
    have hsplit : w = w₁₂ + w₂ := by simp [w₂]
    have hw_sq : w ⬝ᵥ w = w₁₂ ⬝ᵥ w₁₂ + w₂ ⬝ᵥ w₂ := by
      rw [hsplit, dotProduct_add, add_dotProduct, add_dotProduct, horth,
        dotProduct_comm w₂ w₁₂, horth]; ring
    have hquad : w ⬝ᵥ (cMatrix Bᵀ k *ᵥ w) = θ₂ * (w₁₂ ⬝ᵥ w₁₂) + θ₁ * (w₂ ⬝ᵥ w₂) := by
      rw [hsplit, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        h.cMatrix_transpose_mulVec_pullback hk hu,
        h.cMatrix_transpose_mulVec_within_group hk hw₂_fib,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, horth, dotProduct_comm w₂ w₁₂, horth]; ring
    have hθ : θ₁ ≤ θ₂ := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hdiff : 0 ≤ (n : ℝ) * ((lam₂ : ℝ) - lam₁) :=
        mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (Nat.cast_le.mpr hlam))
      exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
    have hnn₁₂ : 0 ≤ w₁₂ ⬝ᵥ w₁₂ := by
      simpa [dotProduct] using Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (w₁₂ x)
    rw [hw_sq, hquad, mul_add]; nlinarith
  exact le_antisymm hupper hlower

/-- Every semiregular GDD with `1 ≤ m` and `1 ≤ k` has minimum contrast eigenvalue
$\bigl(r(k - 1) + \lambda_1\bigr) / k$. -/
theorem IsSemiregularGDD.contrastMinEigenvalue_cMatrix [DecidableEq X]
    (h : IsSemiregularGDD g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    contrastMinEigenvalue (cMatrix Bᵀ k) (isSymm_cMatrix Bᵀ k) =
      ((r : ℝ) * ((k : ℝ) - 1) + lam₁) / k :=
  h.1.contrastMinEigenvalue_cMatrix hm hk (Nat.le_of_lt (h.lam₁_lt_lam₂ hm))

end GDDContrastSpectrum

/-! ### Section 4: Takeuchi's E-Optimality Theorem (1961) -/

section TakeuchiEOptimality

variable {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b] [DecidableEq ι]
variable {g : X → ι} {B : Matrix X b ℝ} {r k lam₁ lam₂ m n : ℕ}

private lemma single_dotProduct_single {V : Type*} [Fintype V] [DecidableEq V] (a b : V) :
    (Pi.single a (1 : ℝ) : V → ℝ) ⬝ᵥ (Pi.single b (1 : ℝ) : V → ℝ) = if a = b then 1 else 0 := by
  rw [dotProduct, Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

private lemma single_dotProduct_mulVec_single {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (a b : V) :
    (Pi.single a (1 : ℝ) : V → ℝ) ⬝ᵥ (M *ᵥ Pi.single b (1 : ℝ)) = M a b := by
  rw [Matrix.mulVec_single_one, dotProduct, Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

/-- **Takeuchi's E-Optimality Theorem (1961)**: among all equiblock-sized $\{0, 1\}$-designs
`X' : Matrix b' X ℝ` of block size `k ≥ 2` and total incidence weight `|b'| * k = |b| * k`, any
group divisible design with `1 ≤ m` and `λ₂ = λ₁ + 1` maximizes the minimum contrast eigenvalue
$\lambda_{\min}^{\mathrm{contrast}}(C(X', k))$. -/
theorem IsGroupDivisibleDesign.eOptimal_cMatrix [DecidableEq X]
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hlam : lam₂ = lam₁ + 1) {b' : Type*} [Fintype b'] (X' : Matrix b' X ℝ)
    (hzo : AssociationScheme.IsZeroOneMatrix X')
    (hblock : ∀ j : b', ∑ x : X, X' j x = k)
    (hcard : Fintype.card b' * k = Fintype.card b * k) :
    contrastMinEigenvalue (cMatrix X' k) (isSymm_cMatrix X' k) ≤
      contrastMinEigenvalue (cMatrix Bᵀ k) (isSymm_cMatrix Bᵀ k) := by
  classical
  let v : ℕ := Fintype.card X
  have hv_eq : v = m * n := h.card_points
  have hv2 : 2 ≤ v := by rw [hv_eq]; have := h.two_le_n; nlinarith
  have hk1 : 1 ≤ k := by omega
  have hlam_le : lam₁ ≤ lam₂ := by omega
  rw [h.contrastMinEigenvalue_cMatrix hm hk1 hlam_le]
  let r' : X → ℕ := fun x ↦ (Finset.univ.filter fun j : b' ↦ X' j x = 1).card
  have hr'_sum_real : ∀ x : X, ∑ j : b', X' j x = (r' x : ℝ) := fun x ↦ by
    have hval : ∀ j : b', X' j x = if X' j x = 1 then (1 : ℝ) else 0 := fun j ↦ by
      rcases hzo j x with h0 | h1 <;> simp [*]
    rw [Finset.sum_congr rfl fun j _ ↦ hval j, ← Finset.sum_filter]; simp [r']
  have hsq_sum : ∀ x : X, ∑ j : b', X' j x * X' j x = (r' x : ℝ) := fun x ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ hzo.mul_self_entry j x, hr'_sum_real x]
  have hsum_r' : ∑ x : X, r' x = v * r := Nat.cast_injective (by
    calc ((∑ x : X, r' x : ℕ) : ℝ) = ∑ x : X, ∑ j : b', X' j x := by
            push_cast; exact Finset.sum_congr rfl fun x _ ↦ (hr'_sum_real x).symm
      _ = ((Fintype.card b' * k : ℕ) : ℝ) := by rw [Finset.sum_comm]; simp [hblock]
      _ = ((v * r : ℕ) : ℝ) := by rw [hcard, h.double_count])
  have hparam : (r : ℝ) * ((k : ℝ) - 1) = ((v : ℝ) - 1) * lam₁ + ((v : ℝ) - n) := by
    have hid := h.param_identity_real hm
    rw [hlam, Nat.cast_add, Nat.cast_one] at hid
    have hv_cast : (v : ℝ) = (m : ℝ) * n := by exact_mod_cast hv_eq
    calc (r : ℝ) * ((k : ℝ) - 1)
        = ((n : ℝ) - 1) * lam₁ + (n : ℝ) * ((m : ℝ) - 1) * ((lam₁ : ℝ) + 1) := hid
      _ = ((v : ℝ) - 1) * lam₁ + ((v : ℝ) - n) := by rw [hv_cast]; ring
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  by_cases hcase : ∃ x₀ : X, r' x₀ < r
  · obtain ⟨x₀, hx₀⟩ := hcase
    let e₀ : X → ℝ := Pi.single x₀ 1
    let ones : X → ℝ := fun _ ↦ 1
    let w : X → ℝ := e₀ - (v : ℝ)⁻¹ • ones
    have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he_ones : e₀ ⬝ᵥ ones = 1 := by
      rw [dotProduct, Finset.sum_eq_single x₀]
      · simp [e₀, ones]
      · intro x _ hx; simp [e₀, Pi.single_eq_of_ne hx]
      · intro hm0; exact absurd (Finset.mem_univ x₀) hm0
    have hsum_w : ∑ x : X, w x = 0 := by
      simp only [w, e₀, ones, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      have hv_card : (Fintype.card X : ℝ) = v := rfl
      rw [hv_card, mul_inv_cancel₀ hv_ne, sub_self]
    have hones_dot : ones ⬝ᵥ ones = v := by simp [ones, dotProduct, v]
    have hw_dot : w ⬝ᵥ w = ((v : ℝ) - 1) / v := by
      rw [show w = e₀ - (v : ℝ)⁻¹ • ones from rfl, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, single_dotProduct_single, he_ones,
        dotProduct_comm ones e₀, he_ones, hones_dot]
      simp only [↓reduceIte]; field_simp [hv_ne]; ring
    have hv_cast2 : (2 : ℝ) ≤ v := by exact_mod_cast hv2
    have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by linarith
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hv1_div : (0 : ℝ) < ((v : ℝ) - 1) / v := div_pos hv1_pos (by positivity)
      rw [h0, dotProduct_zero] at hw_dot; linarith
    have hc_ones : cMatrix X' k *ᵥ ones = 0 := cMatrix_mulVec_ones hblock (by omega)
    have hones_c : ∀ z : X → ℝ, ones ⬝ᵥ (cMatrix X' k *ᵥ z) = 0 := fun z ↦ by
      rw [Matrix.dotProduct_mulVec, ← (isSymm_cMatrix X' k).eq, Matrix.vecMul_transpose,
        hc_ones, zero_dotProduct]
    have hw_quad : w ⬝ᵥ (cMatrix X' k *ᵥ w) = (r' x₀ : ℝ) * ((k : ℝ) - 1) / k := by
      have hcw : cMatrix X' k *ᵥ w = cMatrix X' k *ᵥ e₀ := by
        simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hc_ones]
      rw [hcw, show w = e₀ - (v : ℝ)⁻¹ • ones from rfl, sub_dotProduct, smul_dotProduct,
        smul_eq_mul, hones_c e₀, mul_zero, sub_zero, single_dotProduct_mulVec_single,
        cMatrix_apply]
      simp only [↓reduceIte, hr'_sum_real x₀, hsq_sum x₀]; field_simp [hk_ne]
    have hle := contrastMinEigenvalue_le_rayleigh_fun (cMatrix X' k) (isSymm_cMatrix X' k)
      hw_ne hsum_w
    rw [hw_quad, hw_dot] at hle
    have hr'_le : (r' x₀ : ℝ) ≤ (r : ℝ) - 1 := by
      have hnat : r' x₀ ≤ r - 1 := by omega
      have hr1 : 1 ≤ r := by omega
      have hle_cast := Nat.cast_le (α := ℝ).mpr hnat
      rwa [Nat.cast_sub hr1, Nat.cast_one] at hle_cast
    have hk_cast2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
    have hn_pos : (0 : ℝ) < n := by have : 2 ≤ n := h.two_le_n; exact Nat.cast_pos.mpr (by omega)
    have hnum : (v : ℝ) * ((k : ℝ) - 1) * (r' x₀ : ℝ) ≤
        ((v : ℝ) - 1) * ((r : ℝ) * ((k : ℝ) - 1) + lam₁) := by
      have h1 : (v : ℝ) * ((k : ℝ) - 1) * (r' x₀ : ℝ) ≤
          (v : ℝ) * ((k : ℝ) - 1) * ((r : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hr'_le (mul_nonneg (Nat.cast_nonneg v) (by linarith))
      have hdiff : ((v : ℝ) - 1) * ((r : ℝ) * ((k : ℝ) - 1) + lam₁) -
          (v : ℝ) * ((k : ℝ) - 1) * ((r : ℝ) - 1) = (v : ℝ) * ((k : ℝ) - 2) + n := by
        linear_combination -hparam
      have hpos_diff : 0 ≤ (v : ℝ) * ((k : ℝ) - 2) + n := by positivity
      linarith
    have hrew : (r' x₀ : ℝ) * ((k : ℝ) - 1) / k / (((v : ℝ) - 1) / v) =
        ((v : ℝ) * ((k : ℝ) - 1) * (r' x₀ : ℝ)) / (k * ((v : ℝ) - 1)) := by
      field_simp [hk_ne, hv1_pos.ne']
    rw [hrew] at hle
    exact hle.trans ((div_le_div_iff₀ (mul_pos hk_pos hv1_pos) hk_pos).mpr (by nlinarith))
  · push Not at hcase
    have hr'_eq : ∀ x : X, r' x = r := fun x ↦ by
      by_contra hne
      have hlt_sum : ∑ y : X, r < ∑ y : X, r' y := Finset.sum_lt_sum (fun y _ ↦ hcase y)
        ⟨x, Finset.mem_univ x, lt_of_le_of_ne (hcase x) (Ne.symm hne)⟩
      have hsum_r : ∑ _y : X, r = v * r := by simp [v]
      omega
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < v)
    let p : X → ℕ := fun x ↦ (Finset.univ.filter fun j : b' ↦ X' j x₀ = 1 ∧ X' j x = 1).card
    have hp_real : ∀ x : X, (X'ᵀ * X') x₀ x = (p x : ℝ) := fun x ↦ by
      have hval : ∀ j : b', X' j x₀ * X' j x =
          if X' j x₀ = 1 ∧ X' j x = 1 then (1 : ℝ) else 0 := fun j ↦ by
        rcases hzo j x₀ with h0 | h1 <;> rcases hzo j x with h0' | h1' <;> simp [*]
      calc (X'ᵀ * X') x₀ x = ∑ j : b', X' j x₀ * X' j x := by simp [Matrix.mul_apply]
        _ = ∑ j : b', if X' j x₀ = 1 ∧ X' j x = 1 then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ hval j
        _ = (p x : ℝ) := by rw [← Finset.sum_filter]; simp [p]
    have hp_x₀ : p x₀ = r :=
      (congrArg Finset.card (Finset.ext fun j ↦ by simp)).trans (hr'_eq x₀)
    have hsum_p_all : ∑ x : X, p x = r * k := by
      have hR : ((∑ x : X, p x : ℕ) : ℝ) = ((r * k : ℕ) : ℝ) := by
        calc ((∑ x : X, p x : ℕ) : ℝ) = ∑ x : X, (p x : ℝ) := by push_cast; rfl
          _ = ∑ x : X, ∑ j : b', X' j x₀ * X' j x :=
              Finset.sum_congr rfl fun x _ ↦ by simpa [Matrix.mul_apply] using (hp_real x).symm
          _ = ∑ j : b', X' j x₀ * ∑ x : X, X' j x := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ((r * k : ℕ) : ℝ) := by
              simp only [hblock]; rw [← Finset.sum_mul, hr'_sum_real x₀, hr'_eq x₀]
              push_cast; rfl
      exact Nat.cast_injective hR
    have hsum_p_erase : ∑ x ∈ Finset.univ.erase x₀, p x = r * (k - 1) := by
      have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ x₀)
      rw [hp_x₀, hsum_p_all] at hsplit
      have hmul : r * k = r + r * (k - 1) := by
        calc r * k = r * (1 + (k - 1)) := by rw [Nat.add_sub_of_le hk1]
          _ = r + r * (k - 1) := by ring
      omega
    have hparam_nat : r * (k - 1) = (v - 1) * lam₁ + (v - n) := by
      have h1 : r * (k - 1) = (n - 1) * lam₁ + n * (m - 1) * lam₂ := h.param_identity_sub hm hk1
      rw [hlam] at h1
      have hn1 : 1 ≤ n := by have := h.two_le_n; omega
      have hmn_n : m * n = n + n * (m - 1) := by
        calc m * n = (1 + (m - 1)) * n := by rw [Nat.add_sub_of_le hm]
          _ = n + n * (m - 1) := by ring
      have hv_n : v - n = n * (m - 1) := by omega
      have hv_1 : v - 1 = (n - 1) + (v - n) := by omega
      calc r * (k - 1) = (n - 1) * lam₁ + (v - n) * (lam₁ + 1) := by rw [h1, hv_n]
        _ = (v - 1) * lam₁ + (v - n) := by rw [hv_1]; ring
    have hlt_erase :
        ∑ x ∈ Finset.univ.erase x₀, p x < (Finset.univ.erase x₀).card * (lam₁ + 1) := by
      rw [hsum_p_erase, hparam_nat, Finset.card_erase_of_mem (Finset.mem_univ x₀),
        Finset.card_univ]
      change (v - 1) * lam₁ + (v - n) < (v - 1) * (lam₁ + 1)
      have hvn : v - n < v - 1 := by have := h.two_le_n; omega
      have hmul_eq : (v - 1) * (lam₁ + 1) = (v - 1) * lam₁ + (v - 1) := by ring
      omega
    have hex_small : ∃ x₁ ∈ Finset.univ.erase x₀, p x₁ ≤ lam₁ := by
      by_contra hno; push Not at hno
      have hge : (Finset.univ.erase x₀).card * (lam₁ + 1) ≤
          ∑ x ∈ Finset.univ.erase x₀, p x := by
        simpa [smul_eq_mul] using Finset.card_nsmul_le_sum _ p (lam₁ + 1) fun x hx ↦ hno x hx
      omega
    obtain ⟨x₁, hx₁_mem, hx₁_le⟩ := hex_small
    have hne : x₁ ≠ x₀ := (Finset.mem_erase.mp hx₁_mem).1
    let w : X → ℝ := Pi.single x₀ 1 - Pi.single x₁ 1
    have hw0 : w ≠ 0 := fun h0 ↦ by have hval := congr_fun h0 x₀; simp [w, hne.symm] at hval
    have hsum_w : ∑ x : X, w x = 0 := by simp [w, Finset.sum_sub_distrib]
    have hw_dot : w ⬝ᵥ w = 2 := by
      rw [show w = Pi.single x₀ 1 - Pi.single x₁ 1 from rfl, dotProduct_sub, sub_dotProduct,
        sub_dotProduct, single_dotProduct_single, single_dotProduct_single,
        single_dotProduct_single, single_dotProduct_single]
      simp [hne, hne.symm]; norm_num
    have hc_entry : ∀ x : X, cMatrix X' k x x = (r : ℝ) - (r : ℝ) / k := fun x ↦ by
      rw [cMatrix_apply]; simp only [↓reduceIte, hr'_sum_real x, hsq_sum x, hr'_eq x,
        div_eq_mul_inv, mul_comm]
    have hc_off : cMatrix X' k x₀ x₁ = -(p x₁ : ℝ) / k := by
      simp only [cMatrix_apply, hne.symm, ↓reduceIte, zero_sub]
      have hmul : ∑ j : b', X' j x₀ * X' j x₁ = (p x₁ : ℝ) := by
        simpa [Matrix.mul_apply] using hp_real x₁
      rw [hmul, div_eq_mul_inv, mul_comm, neg_mul_eq_neg_mul]
    have hw_quad : w ⬝ᵥ (cMatrix X' k *ᵥ w) =
        cMatrix X' k x₀ x₀ + cMatrix X' k x₁ x₁ - 2 * cMatrix X' k x₀ x₁ := by
      rw [show w = Pi.single x₀ 1 - Pi.single x₁ 1 from rfl, Matrix.mulVec_sub, dotProduct_sub,
        sub_dotProduct, sub_dotProduct, single_dotProduct_mulVec_single,
        single_dotProduct_mulVec_single, single_dotProduct_mulVec_single,
        single_dotProduct_mulVec_single, (isSymm_cMatrix X' k).apply x₁ x₀]
      ring
    have hp_cast : (p x₁ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr hx₁_le
    have hw_bound : w ⬝ᵥ (cMatrix X' k *ᵥ w) ≤ 2 * (((r : ℝ) * ((k : ℝ) - 1) + lam₁) / k) := by
      rw [hw_quad, hc_entry x₀, hc_entry x₁, hc_off]
      have hrew : (r : ℝ) - r / k + ((r : ℝ) - r / k) - 2 * (-(p x₁ : ℝ) / k) =
          2 * (((r : ℝ) * ((k : ℝ) - 1) + p x₁) / k) := by field_simp [hk_ne]; ring
      rw [hrew]; gcongr
    have hle := contrastMinEigenvalue_le_rayleigh_fun (cMatrix X' k) (isSymm_cMatrix X' k)
      hw0 hsum_w
    rw [hw_dot] at hle; linarith

/-- Sum-equality form of Takeuchi's E-optimality theorem (1961). -/
theorem IsGroupDivisibleDesign.eOptimal_cMatrix_of_sum_eq [DecidableEq X]
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hlam : lam₂ = lam₁ + 1) {b' : Type*} [Fintype b'] (X' : Matrix b' X ℝ)
    (hzo : AssociationScheme.IsZeroOneMatrix X')
    (hblock : ∀ j : b', ∑ x : X, X' j x = k)
    (hsum : ∑ j : b', ∑ x : X, X' j x = (m * n * r : ℝ)) :
    contrastMinEigenvalue (cMatrix X' k) (isSymm_cMatrix X' k) ≤
      contrastMinEigenvalue (cMatrix Bᵀ k) (isSymm_cMatrix Bᵀ k) := by
  have hcard : Fintype.card b' * k = Fintype.card b * k := by
    have hR : ((Fintype.card b' * k : ℕ) : ℝ) = ((Fintype.card b * k : ℕ) : ℝ) := by
      calc ((Fintype.card b' * k : ℕ) : ℝ)
          = ∑ j : b', ∑ x : X, X' j x := by simp [hblock]
        _ = (m : ℝ) * n * r := by simpa [mul_assoc] using hsum
        _ = ((m * n * r : ℕ) : ℝ) := by push_cast; ring
        _ = ((Fintype.card b * k : ℕ) : ℝ) := by rw [h.double_count_mul]
    exact Nat.cast_injective hR
  exact h.eOptimal_cMatrix hm hk hlam X' hzo hblock hcard

end TakeuchiEOptimality

/-! ### Section 5: Complementary Group Divisible Designs -/

section ComplementGDD

/-- The complementary incidence matrix $J_{X, b} - B$ of an incidence matrix $B$. -/
def complIncidence {X b R : Type*} [Sub R] [One R] (B : Matrix X b R) : Matrix X b R :=
  Matrix.rectAllOnes X b R - B

/-- Definitional unfolding of `BlockDesign.complIncidence`. -/
lemma complIncidence_def {X b R : Type*} [Sub R] [One R] (B : Matrix X b R) :
    complIncidence B = Matrix.rectAllOnes X b R - B := rfl

/-- Entrywise evaluation of `BlockDesign.complIncidence`. -/
@[simp, grind =]
lemma complIncidence_apply {X b R : Type*} [Sub R] [One R] (B : Matrix X b R) (x : X) (j : b) :
    complIncidence B x j = 1 - B x j := rfl

/-- The complement of a $\{0, 1\}$-matrix is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_complIncidence {X b R : Type*} [AddGroupWithOne R] {B : Matrix X b R}
    (hB : AssociationScheme.IsZeroOneMatrix B) :
    AssociationScheme.IsZeroOneMatrix (complIncidence B) := fun x j ↦ by
  rcases hB x j with h0 | h1
  · exact Or.inr (by simp [h0])
  · exact Or.inl (by simp [h1])

section ParameterBounds

variable {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b] [DecidableEq ι]
variable {g : X → ι} {B : Matrix X b ℝ} {r k lam₁ lam₂ m n : ℕ}

private lemma sum_compl_pair_eq (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n)
    {x y : X} {lam : ℕ} (hlam : ∑ j : b, B x j * B y j = lam) :
    ∑ j : b, (1 - B x j) * (1 - B y j) = (Fintype.card b : ℝ) - r - r + lam := by
  calc ∑ j : b, (1 - B x j) * (1 - B y j)
      = ∑ j : b, (1 - B x j - B y j + B x j * B y j) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (Fintype.card b : ℝ) - r - r + lam := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one, h.row_sum x, h.row_sum y, hlam]

private lemma sum_compl_pair_nonneg (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (x y : X) :
    0 ≤ ∑ j : b, (1 - B x j) * (1 - B y j) := Finset.sum_nonneg fun j _ ↦ by
  rcases h.isZeroOne x j with h0 | h1 <;> rcases h.isZeroOne y j with h0' | h1' <;> norm_num [*]

/-- In a group divisible design with `1 ≤ m`, the replication number satisfies `r ≤ |b|`. -/
theorem IsGroupDivisibleDesign.r_le_card_blocks
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) : r ≤ Fintype.card b := by
  have hX : 0 < Fintype.card X := by
    rw [h.card_points]; have := h.two_le_n; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hX
  have hle : (r : ℝ) ≤ Fintype.card b := by
    calc (r : ℝ) = ∑ j : b, B x j := (h.row_sum x).symm
      _ ≤ ∑ _j : b, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rcases h.isZeroOne x j with h0 | h1 <;> norm_num [*]
      _ = Fintype.card b := by simp
  exact Nat.cast_le.mp hle

/-- In a group divisible design with a nonempty block set, the block size satisfies `k ≤ |X|`. -/
theorem IsGroupDivisibleDesign.k_le_card_points
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hb : Nonempty b) : k ≤ Fintype.card X := by
  obtain ⟨j⟩ := hb
  have hle : (k : ℝ) ≤ Fintype.card X := by
    calc (k : ℝ) = ∑ x : X, B x j := (h.col_sum j).symm
      _ ≤ ∑ _x : X, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
          rcases h.isZeroOne x j with h0 | h1 <;> norm_num [*]
      _ = Fintype.card X := by simp
  exact Nat.cast_le.mp hle

/-- In a group divisible design with `1 ≤ m`, `2 * r ≤ |b| + lam₁`. -/
theorem IsGroupDivisibleDesign.two_mul_r_le_card_add_lam₁
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    2 * r ≤ Fintype.card b + lam₁ := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by rw [h.card_groups]; omega : 0 < Fintype.card ι)
  have hfib : 1 < (Finset.univ.filter fun x : X ↦ g x = i).card := by
    rw [h.card_fiber i]; have := h.two_le_n; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hfib
  have hg : g x = g y := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have hnonneg := sum_compl_pair_nonneg h x y
  have hexpand :=
    sum_compl_pair_eq h (by simpa [Matrix.mul_apply] using h.same_group_pair x y hxy hg)
  have hcast : ((2 * r : ℕ) : ℝ) ≤ ((Fintype.card b + lam₁ : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.cast_le.mp hcast

/-- In a group divisible design with `2 ≤ m`, `2 * r ≤ |b| + lam₂`. -/
theorem IsGroupDivisibleDesign.two_mul_r_le_card_add_lam₂
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 2 ≤ m) :
    2 * r ≤ Fintype.card b + lam₂ := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by rw [h.card_groups]; omega)
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne ι
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (by rw [h.card_fiber i₁]; have := h.two_le_n; omega :
      0 < (Finset.univ.filter fun x : X ↦ g x = i₁).card)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp
    (by rw [h.card_fiber i₂]; have := h.two_le_n; omega :
      0 < (Finset.univ.filter fun y : X ↦ g y = i₂).card)
  have hg : g x ≠ g y := by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]; exact hi
  have hnonneg := sum_compl_pair_nonneg h x y
  have hexpand := sum_compl_pair_eq h (by simpa [Matrix.mul_apply] using h.diff_group_pair x y hg)
  have hcast : ((2 * r : ℕ) : ℝ) ≤ ((Fintype.card b + lam₂ : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.cast_le.mp hcast

/-- The complementary matrix `complIncidence B = J - B` of a group divisible design is a group
divisible design with parameters
`(|b| - r, |X| - k; |b| + lam₁ - 2 * r, |b| + lam₂ - 2 * r; m, n)`. -/
theorem IsGroupDivisibleDesign.compl
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m)
    (hk : k ≤ Fintype.card X) (hlam₂ : 2 * r ≤ Fintype.card b + lam₂) :
    IsGroupDivisibleDesign g (complIncidence B) (Fintype.card b - r) (Fintype.card X - k)
      (Fintype.card b + lam₁ - 2 * r) (Fintype.card b + lam₂ - 2 * r) m n where
  isZeroOne := isZeroOneMatrix_complIncidence h.isZeroOne
  card_groups := h.card_groups
  two_le_n := h.two_le_n
  card_fiber := h.card_fiber
  row_sum x := by
    simp only [complIncidence_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, h.row_sum x]
    rw [Nat.cast_sub (h.r_le_card_blocks hm)]
  col_sum j := by
    simp only [complIncidence_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, h.col_sum j]
    rw [Nat.cast_sub hk]
  same_group_pair x y hxy hg := by
    have hexp :=
      sum_compl_pair_eq h (by simpa [Matrix.mul_apply] using h.same_group_pair x y hxy hg)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, complIncidence_apply]
    rw [hexp, Nat.cast_sub (h.two_mul_r_le_card_add_lam₁ hm)]; push_cast; ring
  diff_group_pair x y hg := by
    have hexp := sum_compl_pair_eq h (by simpa [Matrix.mul_apply] using h.diff_group_pair x y hg)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, complIncidence_apply]
    rw [hexp, Nat.cast_sub hlam₂]; push_cast; ring

/-- Complement GDD theorem when `2 ≤ m` and `Nonempty b` (all parameter bounds hold automatically).
-/
theorem IsGroupDivisibleDesign.compl_of_two_le
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 2 ≤ m) (hb : Nonempty b) :
    IsGroupDivisibleDesign g (complIncidence B) (Fintype.card b - r) (Fintype.card X - k)
      (Fintype.card b + lam₁ - 2 * r) (Fintype.card b + lam₂ - 2 * r) m n :=
  h.compl (by omega) (h.k_le_card_points hb) (h.two_mul_r_le_card_add_lam₂ hm)

end ParameterBounds

end ComplementGDD

/-! ### Section 6: Nontrivial Witnesses -/

section Witnesses

/-- The $K_{2, 2}$ semiregular GDD has minimum contrast eigenvalue equal to $1$. -/
theorem contrastMinEigenvalue_cMatrix_kTwoTwoIncidence :
    contrastMinEigenvalue (cMatrix kTwoTwoIncidenceᵀ 2)
      (isSymm_cMatrix kTwoTwoIncidenceᵀ 2) = 1 := by
  rw [isSemiregularGDD_kTwoTwoIncidence.contrastMinEigenvalue_cMatrix (by decide) (by decide)]
  norm_num

/-- A disconnected $4 \times 4$ equiblock-sized $\{0, 1\}$-design on `Fin 2 × Fin 2` with block size
$k = 2$ and total incidence weight $8$: blocks `0, 1` repeat `{(0, 0), (1, 0)}` and blocks `2, 3`
repeat `{(0, 1), (1, 1)}`. -/
def suboptimalFourByFour : Matrix (Fin 4) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun j x ↦
    if j.val < 2 then (if x.2 = 0 then 1 else 0) else (if x.2 = 1 then 1 else 0)

/-- Definitional unfolding of `BlockDesign.suboptimalFourByFour`. -/
lemma suboptimalFourByFour_def :
    suboptimalFourByFour =
      Matrix.of fun j x ↦
        if j.val < 2 then (if x.2 = 0 then 1 else 0) else (if x.2 = 1 then 1 else 0) := rfl

/-- Entrywise evaluation of `BlockDesign.suboptimalFourByFour`. -/
@[simp, grind =]
lemma suboptimalFourByFour_apply (j : Fin 4) (x : Fin 2 × Fin 2) :
    suboptimalFourByFour j x =
      if j.val < 2 then (if x.2 = 0 then 1 else 0) else (if x.2 = 1 then 1 else 0) := rfl

/-- `BlockDesign.suboptimalFourByFour` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_suboptimalFourByFour :
    AssociationScheme.IsZeroOneMatrix suboptimalFourByFour := fun j x ↦ by
  fin_cases j <;> fin_cases x <;> simp

/-- Every block of `BlockDesign.suboptimalFourByFour` has size `2`. -/
lemma row_sum_suboptimalFourByFour (j : Fin 4) :
    ∑ x : Fin 2 × Fin 2, suboptimalFourByFour j x = (2 : ℕ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, suboptimalFourByFour_apply]
  fin_cases j <;> norm_num

/-- `BlockDesign.suboptimalFourByFour` has minimum contrast eigenvalue equal to $0$. -/
theorem contrastMinEigenvalue_cMatrix_suboptimalFourByFour :
    contrastMinEigenvalue (cMatrix suboptimalFourByFour 2)
      (isSymm_cMatrix suboptimalFourByFour 2) = 0 := by
  have hge : 0 ≤ contrastMinEigenvalue (cMatrix suboptimalFourByFour 2)
      (isSymm_cMatrix suboptimalFourByFour 2) :=
    contrastMinEigenvalue_nonneg_of_posSemidef _ _ fun w _ ↦
      dotProduct_cMatrix_mulVec_nonneg isZeroOneMatrix_suboptimalFourByFour
        (fun j ↦ (row_sum_suboptimalFourByFour j).le) (by decide) w
  let w : Fin 2 × Fin 2 → ℝ := fun x ↦ if x.2 = 0 then 1 else -1
  have hw0 : w ≠ 0 := fun h ↦ by have h0 := congr_fun h (0, 0); simp [w] at h0
  have hsum : ∑ x : Fin 2 × Fin 2, w x = 0 := by
    rw [Fintype.sum_prod_type]; simp [w, Fin.sum_univ_two]
  have hker : cMatrix suboptimalFourByFour 2 *ᵥ w = 0 := by
    ext x
    rcases x with ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, cMatrix_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, suboptimalFourByFour_apply, Pi.zero_apply]
    fin_cases a <;> fin_cases b <;> simp [w] <;> norm_num
  have hle : contrastMinEigenvalue (cMatrix suboptimalFourByFour 2)
      (isSymm_cMatrix suboptimalFourByFour 2) ≤ 0 :=
    contrastMinEigenvalue_nonpos_of_exists_contrast_ker _ _ ⟨w, hw0, hsum, hker⟩
  exact le_antisymm hle hge

/-- Strict E-optimality witness: `suboptimalFourByFour` has strictly smaller minimum contrast
eigenvalue than the $K_{2, 2}$ group divisible design. -/
theorem contrastMinEigenvalue_cMatrix_suboptimalFourByFour_lt :
    contrastMinEigenvalue (cMatrix suboptimalFourByFour 2)
      (isSymm_cMatrix suboptimalFourByFour 2) <
      contrastMinEigenvalue (cMatrix kTwoTwoIncidenceᵀ 2)
        (isSymm_cMatrix kTwoTwoIncidenceᵀ 2) := by
  rw [contrastMinEigenvalue_cMatrix_suboptimalFourByFour,
    contrastMinEigenvalue_cMatrix_kTwoTwoIncidence]
  norm_num

/-- The complement of `kTwoTwoIncidence` is a $(2, 2; 0, 1; 2, 2)$ group divisible design on
`Fin 2 × Fin 2`. -/
theorem isGroupDivisibleDesign_compl_kTwoTwoIncidence :
    IsGroupDivisibleDesign (Prod.fst : Fin 2 × Fin 2 → Fin 2)
      (complIncidence kTwoTwoIncidence) 2 2 0 1 2 2 := by
  simpa using isSemiregularGDD_kTwoTwoIncidence.1.compl_of_two_le (by decide) ⟨(0, 0)⟩

/-- The complement of `kTwoTwoIncidence` is a semiregular $(2, 2; 0, 1; 2, 2)$ group divisible
design. -/
theorem isSemiregularGDD_compl_kTwoTwoIncidence :
    IsSemiregularGDD (Prod.fst : Fin 2 × Fin 2 → Fin 2)
      (complIncidence kTwoTwoIncidence) 2 2 0 1 2 2 :=
  ⟨isGroupDivisibleDesign_compl_kTwoTwoIncidence, by decide, by decide⟩

/-- The complementary $K_{2, 2}$ group divisible design also achieves minimum contrast eigenvalue
$1$. -/
theorem contrastMinEigenvalue_cMatrix_compl_kTwoTwoIncidence :
    contrastMinEigenvalue (cMatrix (complIncidence kTwoTwoIncidence)ᵀ 2)
      (isSymm_cMatrix (complIncidence kTwoTwoIncidence)ᵀ 2) = 1 := by
  rw [isSemiregularGDD_compl_kTwoTwoIncidence.contrastMinEigenvalue_cMatrix (by decide) (by decide)]
  norm_num

end Witnesses

end BlockDesign
