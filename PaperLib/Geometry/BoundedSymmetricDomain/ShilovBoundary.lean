module

public import PaperLib.Geometry.BoundedSymmetricDomain.RectangularMatrixAutomorphism
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Matrix.OrthogonalRows

/-!
# Shilov Boundary of Type-I Rectangular Matrix Domains

This module develops the topological closure, row-coisometric Shilov boundary, unitary
transitivity, Potapov–Hua fractional-linear boundary extension, and vector-valued Shilov boundary
maximum modulus principle for the classical Type-$\mathrm{I}$ rectangular matrix domain
`Matrix.typeIDomain r s` in `Matrix (Fin r) (Fin s) ℂ` equipped with the Frobenius norm.

## Main declarations

* `Matrix.typeIDomain`, `Matrix.closure_typeIDomain_eq`, `Matrix.isCompact_closure_typeIDomain`,
  `Matrix.norm_toEuclideanLin_le_of_mem_closure_typeIDomain`: open contractive rectangular matrix
  domain `{Z | (1 - Z * Zᴴ).PosDef}` and its compact positive-semidefinite closure
  `{Z | (1 - Z * Zᴴ).PosSemidef}`.
* `Matrix.shilovBoundary`, `Matrix.shilovBasepoint`, `Matrix.nonempty_shilovBoundary_iff`,
  `Matrix.exists_mul_unitary_eq_shilovBasepoint`: compact row-coisometric Shilov boundary
  `{Z | Z * Zᴴ = 1}`, standard partial-isometry basepoint, rank characterization `r ≤ s`,
  two-sided unitary invariance, and right-unitary transitivity.
* `Matrix.typeIMobius`, `Matrix.typeIMobiusDomain`, `Matrix.typeIMobiusDefectFactor`,
  `Matrix.differentiableOn_typeIMobius`, `Matrix.one_sub_typeIMobius_mul_conjTranspose`,
  `Matrix.mapsTo_typeIMobius_shilovBoundary`, `Matrix.typeIMobius_involutive_on_closure`:
  holomorphic extension of Potapov–Hua automorphisms across `closure (Matrix.typeIDomain r s)`,
  row-defect congruence formula, boundary preservation, and involution on the closure.
* `Matrix.norm_le_of_forall_mem_shilovBoundary`,
  `Matrix.norm_le_of_forall_mem_shilovBoundary_of_differentiableOn`: vector-valued Shilov boundary
  maximum modulus principle for `r ≤ s`, together with rank-bound sharpness for `s < r`.

## References

* Yun Gao, *A High-Rank Gap Theorem for Type-I Bounded Symmetric Domains*, arXiv:2609.06348
  (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate ComplexOrder ContDiff Matrix Matrix.Norms.Frobenius MatrixOrder
  Topology

namespace Matrix

/-! ### Part 1: Type-I Rectangular Matrix Domain and Its Closure -/

section TypeIDomain

private noncomputable def toMatrixLI (r s : ℕ) :
    EuclideanSpace ℂ (Fin r × Fin s) ≃ₗᵢ[ℂ] Matrix (Fin r) (Fin s) ℂ where
  toLinearEquiv := Complex.toMatrix r s
  norm_map' X := by
    have hsq : ‖Complex.toMatrix r s X‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.toMatrix_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (Complex.toMatrix r s X), norm_nonneg X]

/-- The classical Type-$\mathrm{I}$ rectangular matrix domain
`D^I_{r, s} = {Z | (1 - Z * Zᴴ).PosDef}` in `Matrix (Fin r) (Fin s) ℂ`. -/
def typeIDomain (r s : ℕ) : Set (Matrix (Fin r) (Fin s) ℂ) :=
  {Z | (1 - Z * Zᴴ).PosDef}

/-- Definitional unfolding of `Matrix.typeIDomain`. -/
theorem typeIDomain_def (r s : ℕ) :
    typeIDomain r s = {Z | (1 - Z * Zᴴ).PosDef} := by rfl

@[simp, grind =]
theorem mem_typeIDomain_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    Z ∈ typeIDomain r s ↔ (1 - Z * Zᴴ).PosDef := by rfl

/-- Equivalence between `Matrix.typeIDomain r s` and `Complex.matrixBall r s` via
`Complex.toMatrix r s`. -/
theorem mem_typeIDomain_iff_mem_matrixBall {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    Z ∈ typeIDomain r s ↔ (Complex.toMatrix r s).symm Z ∈ Complex.matrixBall r s := by
  rw [Complex.mem_matrixBall_iff, Complex.toMatrix_toMatrix_symm, mem_typeIDomain_iff]

/-- `Matrix.typeIDomain r s` is open in `Matrix (Fin r) (Fin s) ℂ`. -/
theorem isOpen_typeIDomain (r s : ℕ) : IsOpen (typeIDomain r s) := by
  have heq : typeIDomain r s = (toMatrixLI r s).symm ⁻¹' Complex.matrixBall r s :=
    Set.ext fun _ ↦ mem_typeIDomain_iff_mem_matrixBall
  rw [heq]
  exact (Complex.isOpen_matrixBall r s).preimage (toMatrixLI r s).symm.continuous

/-- `Matrix.typeIDomain r s` is bounded in `Matrix (Fin r) (Fin s) ℂ`. -/
theorem isBounded_typeIDomain (r s : ℕ) : Bornology.IsBounded (typeIDomain r s) := by
  have heq : typeIDomain r s = toMatrixLI r s '' Complex.matrixBall r s := by
    ext Z
    simp only [Set.mem_image, mem_typeIDomain_iff_mem_matrixBall]
    exact ⟨fun h ↦ ⟨(Complex.toMatrix r s).symm Z, h, Complex.toMatrix_toMatrix_symm r s Z⟩,
      fun ⟨W, hW, hWZ⟩ ↦ hWZ ▸ (Complex.toMatrix_symm_toMatrix r s W).symm ▸ hW⟩
  rw [heq]
  exact (toMatrixLI r s).lipschitzWith.isBounded_image (Complex.isBounded_matrixBall r s)

/-- `Matrix.typeIDomain r s` is convex over `ℝ`. -/
theorem convex_typeIDomain (r s : ℕ) : Convex ℝ (typeIDomain r s) := by
  have heq : typeIDomain r s =
      ((Complex.toMatrix r s).symm.toLinearMap.restrictScalars ℝ) ⁻¹' Complex.matrixBall r s :=
    Set.ext fun _ ↦ mem_typeIDomain_iff_mem_matrixBall
  rw [heq]
  exact (Complex.convex_matrixBall r s).linear_preimage _

/-- The zero matrix belongs to `Matrix.typeIDomain r s` for all `r, s : ℕ`. -/
theorem zero_mem_typeIDomain (r s : ℕ) : (0 : Matrix (Fin r) (Fin s) ℂ) ∈ typeIDomain r s := by
  simp [Matrix.PosDef.one]

/-- `Matrix.typeIDomain r s` is nonempty for all `r, s : ℕ`. -/
theorem nonempty_typeIDomain (r s : ℕ) : (typeIDomain r s).Nonempty :=
  ⟨0, zero_mem_typeIDomain r s⟩

/-- `Matrix.typeIDomain r s` is connected for all `r, s : ℕ`. -/
theorem isConnected_typeIDomain (r s : ℕ) : IsConnected (typeIDomain r s) :=
  ⟨nonempty_typeIDomain r s, (convex_typeIDomain r s).isPreconnected⟩

/-- Right defect positivity: if `Z ∈ typeIDomain r s`, then `1 - Zᴴ * Z` is positive definite. -/
theorem posDef_one_sub_conjTranspose_mul_of_mem_typeIDomain {r s : ℕ}
    {Z : Matrix (Fin r) (Fin s) ℂ} (hZ : Z ∈ typeIDomain r s) : (1 - Zᴴ * Z).PosDef := by
  simpa [Complex.toMatrix_toMatrix_symm] using
    Complex.mem_matrixBall_iff_posDef_conjTranspose_mul.mp
      (mem_typeIDomain_iff_mem_matrixBall.mp hZ)

private lemma real_smul_mem_typeIDomain_of_posSemidef {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ}
    (hZ : (1 - Z * Zᴴ).PosSemidef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (t : ℝ) • Z ∈ typeIDomain r s := by
  rw [mem_typeIDomain_iff]
  have hsmul : ((t : ℝ) • Z) * ((t : ℝ) • Z)ᴴ = (t ^ 2 : ℝ) • (Z * Zᴴ) := by
    have hc : (t : ℝ) • Z = ((t : ℝ) : ℂ) • Z := rfl
    rw [hc, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← sq]
    rfl
  have hsplit : 1 - ((t : ℝ) • Z) * ((t : ℝ) • Z)ᴴ =
      (1 - t ^ 2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℂ) + (t ^ 2 : ℝ) • (1 - Z * Zᴴ) := by
    rw [hsmul, smul_sub, sub_smul, one_smul]
    abel
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith
  rw [hsplit]
  exact (Matrix.PosDef.one.smul ht2).add_posSemidef (hZ.smul (sq_nonneg t))

private lemma radialSeq_tendsto :
    Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
  have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hadd)

private lemma radialSeq_bounds (n : ℕ) :
    0 ≤ 1 - ((n : ℝ) + 2)⁻¹ ∧ 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
  have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- The topological closure of `Matrix.typeIDomain r s` is the positive-semidefinite defect locus
`{Z | (1 - Z * Zᴴ).PosSemidef}` for all `r, s : ℕ`. -/
theorem closure_typeIDomain_eq (r s : ℕ) :
    closure (typeIDomain r s) = {Z | (1 - Z * Zᴴ).PosSemidef} := by
  refine Subset.antisymm ?_ fun Z hZ ↦ ?_
  · refine closure_minimal (fun _ hW ↦ hW.posSemidef) ?_
    exact isClosed_setOfPred_posSemidef.preimage
      (continuous_const.sub (continuous_id.matrix_mul continuous_id.matrix_conjTranspose))
  · have hlim : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹ : ℝ) • Z) atTop (𝓝 Z) := by
      simpa using radialSeq_tendsto.smul_const Z
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨h0, h1⟩ := radialSeq_bounds n
    exact real_smul_mem_typeIDomain_of_posSemidef hZ h0 h1

@[simp, grind =]
theorem mem_closure_typeIDomain_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    Z ∈ closure (typeIDomain r s) ↔ (1 - Z * Zᴴ).PosSemidef := by
  rw [closure_typeIDomain_eq]; rfl

/-- `closure (Matrix.typeIDomain r s)` is compact for all `r, s : ℕ`. -/
theorem isCompact_closure_typeIDomain (r s : ℕ) : IsCompact (closure (typeIDomain r s)) := by
  have hK : IsCompact (toMatrixLI r s '' closure (Complex.matrixBall r s)) :=
    (Complex.isBounded_matrixBall r s).isCompact_closure.image (toMatrixLI r s).continuous
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal (fun Z hZ ↦ ?_) hK.isClosed)
  exact ⟨(Complex.toMatrix r s).symm Z, subset_closure (mem_typeIDomain_iff_mem_matrixBall.mp hZ),
    Complex.toMatrix_toMatrix_symm r s Z⟩

/-- `closure (Matrix.typeIDomain r s)` is connected for all `r, s : ℕ`. -/
theorem isConnected_closure_typeIDomain (r s : ℕ) : IsConnected (closure (typeIDomain r s)) :=
  (isConnected_typeIDomain r s).closure

/-- Operator-norm contraction on `closure (Matrix.typeIDomain r s)`: every `Z` in the closure
satisfies `‖Z.toEuclideanLin x‖ ≤ ‖x‖` for all `x : EuclideanSpace ℂ (Fin s)`. -/
theorem norm_toEuclideanLin_le_of_mem_closure_typeIDomain {r s : ℕ}
    {Z : Matrix (Fin r) (Fin s) ℂ} (hZ : Z ∈ closure (typeIDomain r s))
    (x : EuclideanSpace ℂ (Fin s)) : ‖Z.toEuclideanLin x‖ ≤ ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hcont : Continuous (fun W : Matrix (Fin r) (Fin s) ℂ ↦ ‖W.toEuclideanLin x‖) := by
      have hlp : Continuous (fun W : Matrix (Fin r) (Fin s) ℂ ↦ W.toEuclideanLin x) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)
      exact continuous_norm.comp hlp
    have hcl : IsClosed {W : Matrix (Fin r) (Fin s) ℂ | ‖W.toEuclideanLin x‖ ≤ ‖x‖} :=
      isClosed_le hcont continuous_const
    refine closure_minimal (fun W hW ↦ ?_) hcl hZ
    have hball := mem_typeIDomain_iff_mem_matrixBall.mp hW
    have hlt := Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt.mp hball x hx
    rw [Complex.toMatrix_toMatrix_symm] at hlt
    exact hlt.le

end TypeIDomain

/-! ### Part 2: Row-Coisometric Shilov Boundary, Basepoint, and Unitary Normalization -/

section ShilovBoundary

/-- The Shilov boundary `{Z | Z * Zᴴ = 1}` of row-coisometric matrices for
`Matrix.typeIDomain r s`. -/
def shilovBoundary (r s : ℕ) : Set (Matrix (Fin r) (Fin s) ℂ) :=
  {Z | Z * Zᴴ = 1}

/-- Definitional unfolding of `Matrix.shilovBoundary`. -/
theorem shilovBoundary_def (r s : ℕ) :
    shilovBoundary r s = {Z | Z * Zᴴ = 1} := by rfl

@[simp, grind =]
theorem mem_shilovBoundary_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    Z ∈ shilovBoundary r s ↔ Z * Zᴴ = 1 := by rfl

/-- `Matrix.shilovBoundary r s` is closed in `Matrix (Fin r) (Fin s) ℂ`. -/
theorem isClosed_shilovBoundary (r s : ℕ) : IsClosed (shilovBoundary r s) :=
  isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const

/-- `Matrix.shilovBoundary r s` is contained in `closure (Matrix.typeIDomain r s)`. -/
theorem shilovBoundary_subset_closure_typeIDomain (r s : ℕ) :
    shilovBoundary r s ⊆ closure (typeIDomain r s) := by
  intro Z hZ
  rw [mem_closure_typeIDomain_iff, mem_shilovBoundary_iff.mp hZ, sub_self]
  exact Matrix.PosSemidef.zero

/-- `Matrix.shilovBoundary r s` is compact for all `r, s : ℕ`. -/
theorem isCompact_shilovBoundary (r s : ℕ) : IsCompact (shilovBoundary r s) :=
  (isCompact_closure_typeIDomain r s).of_isClosed_subset (isClosed_shilovBoundary r s)
    (shilovBoundary_subset_closure_typeIDomain r s)

/-- When `1 ≤ r`, no point of `Matrix.shilovBoundary r s` lies in the open domain
`Matrix.typeIDomain r s`. -/
theorem notMem_typeIDomain_of_mem_shilovBoundary {r s : ℕ} (hr : 1 ≤ r)
    {Z : Matrix (Fin r) (Fin s) ℂ} (hZ : Z ∈ shilovBoundary r s) : Z ∉ typeIDomain r s := by
  intro hZd
  rw [mem_typeIDomain_iff, mem_shilovBoundary_iff.mp hZ, sub_self] at hZd
  let i₀ : Fin r := ⟨0, hr⟩
  let v : Fin r → ℂ := fun _ ↦ 1
  have hv : v ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congrFun h0 i₀)
  have hpos := hZd.re_dotProduct_pos hv
  simp [Matrix.zero_mulVec] at hpos

/-- When `1 ≤ r`, `Matrix.typeIDomain r s` and `Matrix.shilovBoundary r s` are disjoint. -/
theorem disjoint_typeIDomain_shilovBoundary {r s : ℕ} (hr : 1 ≤ r) :
    Disjoint (typeIDomain r s) (shilovBoundary r s) :=
  Set.disjoint_right.mpr fun _ hZ ↦ notMem_typeIDomain_of_mem_shilovBoundary hr hZ

/-- When `1 ≤ r`, `Matrix.shilovBoundary r s` lies in `frontier (Matrix.typeIDomain r s)`. -/
theorem shilovBoundary_subset_frontier_typeIDomain {r s : ℕ} (hr : 1 ≤ r) :
    shilovBoundary r s ⊆ frontier (typeIDomain r s) := by
  rw [(isOpen_typeIDomain r s).frontier_eq]
  exact fun _ hZ ↦ ⟨shilovBoundary_subset_closure_typeIDomain r s hZ,
    notMem_typeIDomain_of_mem_shilovBoundary hr hZ⟩

/-- Standard partial-isometry basepoint `[I_r | 0]` on `Matrix.shilovBoundary r s` for `r ≤ s`. -/
def shilovBasepoint (r s : ℕ) (hrs : r ≤ s) : Matrix (Fin r) (Fin s) ℂ :=
  (1 : Matrix (Fin s) (Fin s) ℂ).submatrix (Fin.castLE hrs) id

/-- Definitional unfolding of `Matrix.shilovBasepoint`. -/
theorem shilovBasepoint_def (r s : ℕ) (hrs : r ≤ s) :
    shilovBasepoint r s hrs = (1 : Matrix (Fin s) (Fin s) ℂ).submatrix (Fin.castLE hrs) id := by
  rfl

@[simp, grind =]
theorem shilovBasepoint_apply (r s : ℕ) (hrs : r ≤ s) (i : Fin r) (j : Fin s) :
    shilovBasepoint r s hrs i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  simp [shilovBasepoint_def, Matrix.one_apply, Fin.ext_iff]

/-- For `r ≤ s`, `Matrix.shilovBasepoint r s hrs` lies in `Matrix.shilovBoundary r s`. -/
theorem shilovBasepoint_mem_shilovBoundary {r s : ℕ} (hrs : r ≤ s) :
    shilovBasepoint r s hrs ∈ shilovBoundary r s := by
  rw [mem_shilovBoundary_iff, shilovBasepoint_def]
  ext i k
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hrs i)]
  · by_cases hik : i = k
    · subst hik; simp
    · have hne : Fin.castLE hrs k ≠ Fin.castLE hrs i :=
        fun h ↦ hik ((Fin.castLE_injective hrs h).symm)
      simp [hik, hne]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- `Matrix.shilovBoundary r s` is nonempty if and only if `r ≤ s`. -/
theorem nonempty_shilovBoundary_iff {r s : ℕ} :
    (shilovBoundary r s).Nonempty ↔ r ≤ s := by
  refine ⟨fun ⟨Z, hZ⟩ ↦ ?_,
    fun hrs ↦ ⟨shilovBasepoint r s hrs, shilovBasepoint_mem_shilovBoundary hrs⟩⟩
  rw [mem_shilovBoundary_iff] at hZ
  have hinj : Function.Injective (Matrix.mulVecLin Zᴴ) := by
    intro u v huv
    have h1 : (Z * Zᴴ) *ᵥ u = (Z * Zᴴ) *ᵥ v := by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact congrArg (Z *ᵥ ·) huv
    simpa [hZ] using h1
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

private lemma one_sub_unitary_mul_conjTranspose {r s : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    (Z : Matrix (Fin r) (Fin s) ℂ) :
    1 - ((U : Matrix (Fin r) (Fin r) ℂ) * Z) * ((U : Matrix (Fin r) (Fin r) ℂ) * Z)ᴴ =
      ((U : Matrix (Fin r) (Fin r) ℂ)ᴴ)ᴴ * (1 - Z * Zᴴ) * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
  have hU : (U : Matrix (Fin r) (Fin r) ℂ) * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hU, Matrix.mul_assoc]

private lemma mul_unitary_mul_conjTranspose {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ)
    (V : Matrix.unitaryGroup (Fin s) ℂ) :
    (Z * (V : Matrix (Fin s) (Fin s) ℂ)) * (Z * (V : Matrix (Fin s) (Fin s) ℂ))ᴴ = Z * Zᴴ := by
  have hV : (V : Matrix (Fin s) (Fin s) ℂ) * (V : Matrix (Fin s) (Fin s) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self V
  calc (Z * (V : Matrix (Fin s) (Fin s) ℂ)) * (Z * (V : Matrix (Fin s) (Fin s) ℂ))ᴴ
      = Z * ((V : Matrix (Fin s) (Fin s) ℂ) * (V : Matrix (Fin s) (Fin s) ℂ)ᴴ) * Zᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Z * Zᴴ := by rw [hV, Matrix.mul_one]

/-- Left unitary invariance of `Matrix.typeIDomain r s`. -/
theorem unitary_mul_mem_typeIDomain_iff {r s : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    {Z : Matrix (Fin r) (Fin s) ℂ} :
    (U : Matrix (Fin r) (Fin r) ℂ) * Z ∈ typeIDomain r s ↔ Z ∈ typeIDomain r s := by
  have hUH : IsUnit (U : Matrix (Fin r) (Fin r) ℂ)ᴴ :=
    IsUnit.of_mul_eq_one (U : Matrix (Fin r) (Fin r) ℂ)
      (by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U)
  rw [mem_typeIDomain_iff, mem_typeIDomain_iff, one_sub_unitary_mul_conjTranspose,
    ← Matrix.star_eq_conjTranspose, Matrix.IsUnit.posDef_star_left_conjugate_iff hUH]

/-- Right unitary invariance of `Matrix.typeIDomain r s`. -/
theorem mul_unitary_mem_typeIDomain_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ}
    (V : Matrix.unitaryGroup (Fin s) ℂ) :
    Z * (V : Matrix (Fin s) (Fin s) ℂ) ∈ typeIDomain r s ↔ Z ∈ typeIDomain r s := by
  rw [mem_typeIDomain_iff, mem_typeIDomain_iff, mul_unitary_mul_conjTranspose]

/-- Left unitary invariance of `closure (Matrix.typeIDomain r s)`. -/
theorem unitary_mul_mem_closure_typeIDomain_iff {r s : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    {Z : Matrix (Fin r) (Fin s) ℂ} :
    (U : Matrix (Fin r) (Fin r) ℂ) * Z ∈ closure (typeIDomain r s) ↔
      Z ∈ closure (typeIDomain r s) := by
  have hfwd (W : Matrix.unitaryGroup (Fin r) ℂ) {X : Matrix (Fin r) (Fin s) ℂ}
      (hX : X ∈ closure (typeIDomain r s)) :
      (W : Matrix (Fin r) (Fin r) ℂ) * X ∈ closure (typeIDomain r s) := by
    rw [mem_closure_typeIDomain_iff] at hX ⊢
    rw [one_sub_unitary_mul_conjTranspose]
    exact hX.conjTranspose_mul_mul_same _
  refine ⟨fun h ↦ ?_, hfwd U⟩
  have hinv := hfwd (star U) h
  have hU : (star U : Matrix (Fin r) (Fin r) ℂ) * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  simpa [← Matrix.mul_assoc, hU] using hinv

/-- Right unitary invariance of `closure (Matrix.typeIDomain r s)`. -/
theorem mul_unitary_mem_closure_typeIDomain_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ}
    (V : Matrix.unitaryGroup (Fin s) ℂ) :
    Z * (V : Matrix (Fin s) (Fin s) ℂ) ∈ closure (typeIDomain r s) ↔
      Z ∈ closure (typeIDomain r s) := by
  rw [mem_closure_typeIDomain_iff, mem_closure_typeIDomain_iff, mul_unitary_mul_conjTranspose]

/-- Left unitary invariance of `Matrix.shilovBoundary r s`. -/
theorem unitary_mul_mem_shilovBoundary_iff {r s : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    {Z : Matrix (Fin r) (Fin s) ℂ} :
    (U : Matrix (Fin r) (Fin r) ℂ) * Z ∈ shilovBoundary r s ↔ Z ∈ shilovBoundary r s := by
  have hfwd (W : Matrix.unitaryGroup (Fin r) ℂ) {X : Matrix (Fin r) (Fin s) ℂ}
      (hX : X ∈ shilovBoundary r s) :
      (W : Matrix (Fin r) (Fin r) ℂ) * X ∈ shilovBoundary r s := by
    rw [mem_shilovBoundary_iff] at hX ⊢
    calc ((W : Matrix (Fin r) (Fin r) ℂ) * X) * ((W : Matrix (Fin r) (Fin r) ℂ) * X)ᴴ
        = (W : Matrix (Fin r) (Fin r) ℂ) * (X * Xᴴ) * (W : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [hX, Matrix.mul_one]
          simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self W
  refine ⟨fun h ↦ ?_, hfwd U⟩
  have hinv := hfwd (star U) h
  have hU : (star U : Matrix (Fin r) (Fin r) ℂ) * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  simpa [← Matrix.mul_assoc, hU] using hinv

/-- Right unitary invariance of `Matrix.shilovBoundary r s`. -/
theorem mul_unitary_mem_shilovBoundary_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ}
    (V : Matrix.unitaryGroup (Fin s) ℂ) :
    Z * (V : Matrix (Fin s) (Fin s) ℂ) ∈ shilovBoundary r s ↔ Z ∈ shilovBoundary r s := by
  rw [mem_shilovBoundary_iff, mem_shilovBoundary_iff, mul_unitary_mul_conjTranspose]

/-- Right-unitary normalization on `Matrix.shilovBoundary r s`: for `r ≤ s` and any
`Z₀ ∈ shilovBoundary r s`, there exists `Q ∈ unitaryGroup (Fin s) ℂ` such that
`Z₀ * Q = shilovBasepoint r s hrs`. -/
theorem exists_mul_unitary_eq_shilovBasepoint {r s : ℕ} (hrs : r ≤ s)
    {Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s) :
    ∃ Q : Matrix.unitaryGroup (Fin s) ℂ,
      Z₀ * (Q : Matrix (Fin s) (Fin s) ℂ) = shilovBasepoint r s hrs := by
  obtain ⟨Q₀, hQ₀, hsub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq Z₀
    (Fin.castLE_injective hrs) (mem_shilovBoundary_iff.mp hZ₀)
  have hunit : Q₀ᴴ ∈ Matrix.unitaryGroup (Fin s) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hQ₀
  refine ⟨⟨Q₀ᴴ, hunit⟩, ?_⟩
  have hsel : shilovBasepoint r s hrs * Q₀ = Q₀.submatrix (Fin.castLE hrs) id := by
    rw [shilovBasepoint_def]
    simpa using Matrix.one_submatrix_mul (Fin.castLE hrs) (Equiv.refl (Fin s)) Q₀
  calc Z₀ * Q₀ᴴ = (shilovBasepoint r s hrs * Q₀) * Q₀ᴴ := by rw [hsel, hsub]
    _ = shilovBasepoint r s hrs * (Q₀ * Q₀ᴴ) := by rw [Matrix.mul_assoc]
    _ = shilovBasepoint r s hrs := by rw [hQ₀, Matrix.mul_one]

end ShilovBoundary

/-! ### Part 3: Potapov–Hua Automorphism Extension Across the Closure -/

section PotapovHuaExtension

/-- Potapov–Hua fractional-linear transformation on `Matrix (Fin r) (Fin s) ℂ` sending
`A ↦ 0` and `0 ↦ A` (for `A ∈ typeIDomain r s`), defined via row-defect on the left. -/
noncomputable def typeIMobius (r s : ℕ) (A Z : Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin r) (Fin s) ℂ :=
  CFC.sqrt (1 - A * Aᴴ) * (1 - Z * Aᴴ)⁻¹ * (A - Z) * (CFC.sqrt (1 - Aᴴ * A))⁻¹

/-- Definitional unfolding of `Matrix.typeIMobius`. -/
theorem typeIMobius_def (r s : ℕ) (A Z : Matrix (Fin r) (Fin s) ℂ) :
    typeIMobius r s A Z =
      CFC.sqrt (1 - A * Aᴴ) * (1 - Z * Aᴴ)⁻¹ * (A - Z) * (CFC.sqrt (1 - Aᴴ * A))⁻¹ := by rfl

/-- Natural regular domain `{Z | IsUnit (1 - Z * Aᴴ).det}` of `Matrix.typeIMobius r s A`. -/
def typeIMobiusDomain (r s : ℕ) (A : Matrix (Fin r) (Fin s) ℂ) :
    Set (Matrix (Fin r) (Fin s) ℂ) :=
  {Z | IsUnit (1 - Z * Aᴴ).det}

/-- Definitional unfolding of `Matrix.typeIMobiusDomain`. -/
theorem typeIMobiusDomain_def (r s : ℕ) (A : Matrix (Fin r) (Fin s) ℂ) :
    typeIMobiusDomain r s A = {Z | IsUnit (1 - Z * Aᴴ).det} := by rfl

@[simp, grind =]
theorem mem_typeIMobiusDomain_iff {r s : ℕ} {A Z : Matrix (Fin r) (Fin s) ℂ} :
    Z ∈ typeIMobiusDomain r s A ↔ IsUnit (1 - Z * Aᴴ).det := by rfl

/-- Left row-defect congruence factor `CFC.sqrt (1 - A * Aᴴ) * (1 - Z * Aᴴ)⁻¹` for
`Matrix.typeIMobius`. -/
noncomputable def typeIMobiusDefectFactor (r s : ℕ) (A Z : Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  CFC.sqrt (1 - A * Aᴴ) * (1 - Z * Aᴴ)⁻¹

/-- Definitional unfolding of `Matrix.typeIMobiusDefectFactor`. -/
theorem typeIMobiusDefectFactor_def (r s : ℕ) (A Z : Matrix (Fin r) (Fin s) ℂ) :
    typeIMobiusDefectFactor r s A Z = CFC.sqrt (1 - A * Aᴴ) * (1 - Z * Aᴴ)⁻¹ := by rfl

private lemma conjTranspose_cfc_sqrt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) :
    (CFC.sqrt P)ᴴ = CFC.sqrt P :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq

private lemma typeIMobius_eq_conjTranspose_matrixMobius (r s : ℕ)
    (A Z : Matrix (Fin r) (Fin s) ℂ) :
    typeIMobius r s A Z =
      (Complex.toMatrix s r
        (Complex.matrixMobius s r ((Complex.toMatrix s r).symm Aᴴ)
          ((Complex.toMatrix s r).symm Zᴴ)))ᴴ := by
  rw [Complex.matrixMobius_def, Complex.toMatrix_toMatrix_symm, Complex.toMatrix_toMatrix_symm,
    Complex.toMatrix_toMatrix_symm]
  simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_nonsing_inv,
    conjTranspose_conjTranspose, conjTranspose_cfc_sqrt, typeIMobius_def, Matrix.mul_assoc]

@[simp]
theorem typeIMobius_self (r s : ℕ) (A : Matrix (Fin r) (Fin s) ℂ) :
    typeIMobius r s A A = 0 := by
  simp [typeIMobius_def]

/-- For `A ∈ typeIDomain r s`, `Matrix.typeIMobius r s A` maps `0` to `A`. -/
@[simp]
theorem typeIMobius_zero_right {r s : ℕ} {A : Matrix (Fin r) (Fin s) ℂ}
    (hA : A ∈ typeIDomain r s) : typeIMobius r s A 0 = A := by
  have hAH : (Complex.toMatrix s r).symm Aᴴ ∈ Complex.matrixBall s r := by
    rw [Complex.mem_matrixBall_iff, Complex.toMatrix_toMatrix_symm, conjTranspose_conjTranspose]
    exact posDef_one_sub_conjTranspose_mul_of_mem_typeIDomain hA
  rw [typeIMobius_eq_conjTranspose_matrixMobius, Matrix.conjTranspose_zero, map_zero,
    Complex.matrixMobius_zero_right hAH, Complex.toMatrix_toMatrix_symm,
    conjTranspose_conjTranspose]

/-- `Matrix.typeIMobiusDomain r s A` is open in `Matrix (Fin r) (Fin s) ℂ`. -/
theorem isOpen_typeIMobiusDomain (r s : ℕ) (A : Matrix (Fin r) (Fin s) ℂ) :
    IsOpen (typeIMobiusDomain r s A) := by
  have heq : typeIMobiusDomain r s A = {Z | (1 - Z * Aᴴ).det ≠ 0} :=
    Set.ext fun _ ↦ isUnit_iff_ne_zero
  rw [heq]
  exact isOpen_ne.preimage
    ((continuous_const.sub (continuous_id.matrix_mul continuous_const)).matrix_det)

/-- For `A ∈ typeIDomain r s`, `closure (typeIDomain r s)` is contained in the open regular domain
`Matrix.typeIMobiusDomain r s A`. -/
theorem closure_typeIDomain_subset_typeIMobiusDomain {r s : ℕ} {A : Matrix (Fin r) (Fin s) ℂ}
    (hA : A ∈ typeIDomain r s) :
    closure (typeIDomain r s) ⊆ typeIMobiusDomain r s A := by
  intro Z hZ
  rw [mem_typeIMobiusDomain_iff]
  refine Ne.isUnit fun hdet ↦ ?_
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 v
  let y : EuclideanSpace ℂ (Fin s) := Aᴴ.toEuclideanLin x
  have hx_ne : x ≠ 0 := fun hx ↦ hv_ne (congrArg WithLp.ofLp hx)
  have hv_eq : x = Z.toEuclideanLin y := by
    ext i
    have hi := congrFun hv0 i
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
    simpa [x, y, toLpLin_apply, mulVec_mulVec] using hi
  have hAH_ball : (Complex.toMatrix s r).symm Aᴴ ∈ Complex.matrixBall s r := by
    rw [Complex.mem_matrixBall_iff, Complex.toMatrix_toMatrix_symm, conjTranspose_conjTranspose]
    exact posDef_one_sub_conjTranspose_mul_of_mem_typeIDomain hA
  have hy_lt : ‖y‖ < ‖x‖ := by
    simpa [y, Complex.toMatrix_toMatrix_symm] using
      Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt.mp hAH_ball x hx_ne
  have hx_le : ‖x‖ ≤ ‖y‖ := by
    rw [hv_eq]
    exact norm_toEuclideanLin_le_of_mem_closure_typeIDomain hZ y
  linarith

private noncomputable def matrixEvalCLM (m n : ℕ) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j)

private lemma contDiff_matrix_eval {m n : ℕ} (i : Fin m) (j : Fin n) :
    ContDiff ℂ ⊤ (fun M : Matrix (Fin m) (Fin n) ℂ ↦ M i j) :=
  (matrixEvalCLM m n i j).contDiff

private lemma differentiableAt_matrix_of_contDiffAt_entry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {m n : ℕ} {F : X → Matrix (Fin m) (Fin n) ℂ} {x₀ : X}
    (hF : ∀ i j, ContDiffAt ℂ ⊤ (fun x ↦ F x i j) x₀) :
    DifferentiableAt ℂ F x₀ := by
  have hsum : F = fun x ↦ ∑ idx : Fin m × Fin n,
      (F x idx.1 idx.2) • Matrix.single idx.1 idx.2 (1 : ℂ) := by
    ext x i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (i, j)]
    · simp [Matrix.single]
    · rintro ⟨a, b⟩ _ hab
      have hne : ¬(a = i ∧ b = j) := fun h ↦ hab (Prod.ext h.1 h.2)
      simp [Matrix.single, hne]
    · simp
  have hcd : ContDiffAt ℂ ⊤ F x₀ := by
    rw [hsum]
    exact ContDiffAt.sum fun (idx : Fin m × Fin n) _ ↦ (hF idx.1 idx.2).smul contDiffAt_const
  exact (hcd.of_le (by simp)).differentiableAt one_ne_zero

private lemma contDiffAt_det_matrix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {F : X → Matrix (Fin m) (Fin m) ℂ} {x₀ : X}
    (hF : ∀ i j, ContDiffAt ℂ ⊤ (fun x ↦ F x i j) x₀) :
    ContDiffAt ℂ ⊤ (fun x ↦ (F x).det) x₀ := by
  have heq : (fun x ↦ (F x).det) = fun x ↦
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, F x (σ i) i := by
    ext x; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hF (σ i) i)

private lemma contDiffAt_mul_entry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m n k : ℕ} {F : X → Matrix (Fin m) (Fin n) ℂ} {G : X → Matrix (Fin n) (Fin k) ℂ} {x₀ : X}
    (hF : ∀ i j, ContDiffAt ℂ ⊤ (fun x ↦ F x i j) x₀)
    (hG : ∀ j l, ContDiffAt ℂ ⊤ (fun x ↦ G x j l) x₀) (i : Fin m) (l : Fin k) :
    ContDiffAt ℂ ⊤ (fun x ↦ (F x * G x) i l) x₀ := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun j _ ↦ (hF i j).mul (hG j l)

private lemma contDiffAt_inv_entry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {F : X → Matrix (Fin m) (Fin m) ℂ} {x₀ : X}
    (hF : ∀ i j, ContDiffAt ℂ ⊤ (fun x ↦ F x i j) x₀) (hu : IsUnit (F x₀).det)
    (i j : Fin m) :
    ContDiffAt ℂ ⊤ (fun x ↦ (F x)⁻¹ i j) x₀ := by
  have heq : (fun x ↦ (F x)⁻¹ i j) = fun x ↦
      ((F x).det)⁻¹ * ((F x).updateRow j (Pi.single i 1)).det := by
    ext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  rw [heq]
  refine ((contDiffAt_det_matrix hF).inv hu.ne_zero).mul
    (contDiffAt_det_matrix fun a b ↦ ?_)
  by_cases ha : a = j <;> simp [contDiffAt_const, ha, hF]

private lemma contDiffAt_typeIMobiusDefectFactor_entry {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℂ)
    {Z : Matrix (Fin r) (Fin s) ℂ} (hZ : Z ∈ typeIMobiusDomain r s A) (i j : Fin r) :
    ContDiffAt ℂ ⊤ (fun W ↦ typeIMobiusDefectFactor r s A W i j) Z := by
  let M (W : Matrix (Fin r) (Fin s) ℂ) : Matrix (Fin r) (Fin r) ℂ := 1 - W * Aᴴ
  have hM (a b : Fin r) : ContDiffAt ℂ ⊤ (fun W ↦ M W a b) Z := by
    simp only [M, Matrix.sub_apply, Matrix.mul_apply]
    exact contDiffAt_const.sub (ContDiffAt.sum fun k _ ↦
      (contDiff_matrix_eval a k).contDiffAt.mul contDiffAt_const)
  have hMinv := contDiffAt_inv_entry hM (mem_typeIMobiusDomain_iff.mp hZ)
  exact contDiffAt_mul_entry
    (F := fun _ : Matrix (Fin r) (Fin s) ℂ ↦ CFC.sqrt (1 - A * Aᴴ))
    (fun _ _ ↦ contDiffAt_const) hMinv i j

/-- `Matrix.typeIMobiusDefectFactor r s A` is complex differentiable on
`Matrix.typeIMobiusDomain r s A`. -/
theorem differentiableOn_typeIMobiusDefectFactor (r s : ℕ) (A : Matrix (Fin r) (Fin s) ℂ) :
    DifferentiableOn ℂ (typeIMobiusDefectFactor r s A) (typeIMobiusDomain r s A) :=
  fun _ hZ ↦ (differentiableAt_matrix_of_contDiffAt_entry
    (contDiffAt_typeIMobiusDefectFactor_entry A hZ)).differentiableWithinAt

/-- `Matrix.typeIMobiusDefectFactor r s A` is continuous on `Matrix.typeIMobiusDomain r s A`. -/
theorem continuousOn_typeIMobiusDefectFactor (r s : ℕ) (A : Matrix (Fin r) (Fin s) ℂ) :
    ContinuousOn (typeIMobiusDefectFactor r s A) (typeIMobiusDomain r s A) :=
  (differentiableOn_typeIMobiusDefectFactor r s A).continuousOn

/-- `Matrix.typeIMobius r s A` is complex differentiable on `Matrix.typeIMobiusDomain r s A`. -/
theorem differentiableOn_typeIMobius (r s : ℕ) (A : Matrix (Fin r) (Fin s) ℂ) :
    DifferentiableOn ℂ (typeIMobius r s A) (typeIMobiusDomain r s A) := by
  intro Z hZ
  have hAZ (i : Fin r) (j : Fin s) :
      ContDiffAt ℂ ⊤ (fun W : Matrix (Fin r) (Fin s) ℂ ↦ (A - W) i j) Z := by
    simp only [Matrix.sub_apply]
    exact contDiffAt_const.sub (contDiff_matrix_eval i j).contDiffAt
  have h1 := contDiffAt_mul_entry (contDiffAt_typeIMobiusDefectFactor_entry A hZ) hAZ
  have h2 := contDiffAt_mul_entry (G := fun _ ↦ (CFC.sqrt (1 - Aᴴ * A))⁻¹)
    h1 (fun _ _ ↦ contDiffAt_const)
  exact (differentiableAt_matrix_of_contDiffAt_entry h2).differentiableWithinAt

private lemma cfc_sqrt_posDef_props {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef) :
    (CFC.sqrt P).IsHermitian ∧ CFC.sqrt P * CFC.sqrt P = P ∧
      IsUnit (CFC.sqrt P).det ∧ IsUnit P.det := by
  have hH : (CFC.sqrt P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hdet_pos : 0 < P.det.re := (RCLike.pos_iff.mp hP.det_pos).1
  have huP : IsUnit P.det := Ne.isUnit fun h0 ↦ by
    rw [h0, Complex.zero_re] at hdet_pos; exact lt_irrefl 0 hdet_pos
  have huS : IsUnit (CFC.sqrt P).det := Ne.isUnit fun h0 ↦ by
    have hd : P.det = 0 := by rw [← hsq, det_mul, h0, zero_mul]
    exact huP.ne_zero hd
  exact ⟨hH, hsq, huS, huP⟩

/-- For `A ∈ typeIDomain r s` and `Z ∈ typeIMobiusDomain r s A`, the row-defect factor
`Matrix.typeIMobiusDefectFactor r s A Z` has unit determinant. -/
theorem isUnit_det_typeIMobiusDefectFactor {r s : ℕ} {A : Matrix (Fin r) (Fin s) ℂ}
    (hA : A ∈ typeIDomain r s) {Z : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ typeIMobiusDomain r s A) :
    IsUnit (typeIMobiusDefectFactor r s A Z).det := by
  obtain ⟨-, -, hDL_u, -⟩ := cfc_sqrt_posDef_props (mem_typeIDomain_iff.mp hA)
  have hMinv_u : IsUnit ((1 - Z * Aᴴ)⁻¹).det := by
    rw [det_nonsing_inv, isUnit_ringInverse]
    exact mem_typeIMobiusDomain_iff.mp hZ
  rw [typeIMobiusDefectFactor_def, det_mul]
  exact hDL_u.mul hMinv_u

/-- For `A ∈ typeIDomain r s` and `Z ∈ typeIMobiusDomain r s A`,
`L * Lᴴ` is positive definite for `L = typeIMobiusDefectFactor r s A Z`. -/
theorem posDef_typeIMobiusDefectFactor_mul_conjTranspose {r s : ℕ}
    {A : Matrix (Fin r) (Fin s) ℂ} (hA : A ∈ typeIDomain r s) {Z : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ typeIMobiusDomain r s A) :
    (typeIMobiusDefectFactor r s A Z * (typeIMobiusDefectFactor r s A Z)ᴴ).PosDef := by
  let L := typeIMobiusDefectFactor r s A Z
  have hLH : IsUnit Lᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det L).mpr
      (isUnit_det_typeIMobiusDefectFactor hA hZ)).star
  have heq : L * Lᴴ = (Lᴴ)ᴴ * (1 : Matrix (Fin r) (Fin r) ℂ) * Lᴴ := by
    rw [conjTranspose_conjTranspose, Matrix.mul_one]
  rw [heq, ← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hLH).mpr Matrix.PosDef.one

/-- Row-defect congruence formula on `Matrix.typeIMobiusDomain r s A`:
`1 - Φ_A(Z) * Φ_A(Z)ᴴ = L_A(Z) * (1 - Z * Zᴴ) * L_A(Z)ᴴ`. -/
theorem one_sub_typeIMobius_mul_conjTranspose {r s : ℕ} {A : Matrix (Fin r) (Fin s) ℂ}
    (hA : A ∈ typeIDomain r s) {Z : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ typeIMobiusDomain r s A) :
    1 - typeIMobius r s A Z * (typeIMobius r s A Z)ᴴ =
      typeIMobiusDefectFactor r s A Z * (1 - Z * Zᴴ) *
        (typeIMobiusDefectFactor r s A Z)ᴴ := by
  have hPL_pos : (1 - A * Aᴴ).PosDef := mem_typeIDomain_iff.mp hA
  have hPR_pos : (1 - Aᴴ * A).PosDef := posDef_one_sub_conjTranspose_mul_of_mem_typeIDomain hA
  set PL : Matrix (Fin r) (Fin r) ℂ := 1 - A * Aᴴ
  set PR : Matrix (Fin s) (Fin s) ℂ := 1 - Aᴴ * A
  set DL := CFC.sqrt PL
  set DR := CFC.sqrt PR
  obtain ⟨hDL_H, hDL_sq, hDL_u, hPL_u⟩ :
      DL.IsHermitian ∧ DL * DL = PL ∧ IsUnit DL.det ∧ IsUnit PL.det :=
    cfc_sqrt_posDef_props hPL_pos
  obtain ⟨hDR_H, hDR_sq, -, hPR_u⟩ :
      DR.IsHermitian ∧ DR * DR = PR ∧ IsUnit DR.det ∧ IsUnit PR.det :=
    cfc_sqrt_posDef_props hPR_pos
  set M : Matrix (Fin r) (Fin r) ℂ := 1 - Z * Aᴴ
  set L : Matrix (Fin r) (Fin r) ℂ := typeIMobiusDefectFactor r s A Z
  have hM_u : IsUnit M.det := mem_typeIMobiusDomain_iff.mp hZ
  have hMH_u : IsUnit Mᴴ.det := by rw [det_conjTranspose]; exact hM_u.star
  have hDR_inv_H : DR⁻¹ᴴ = DR⁻¹ := by rw [conjTranspose_nonsing_inv, hDR_H.eq]
  have hDR_inv_sq : DR⁻¹ * DR⁻¹ = PR⁻¹ := by rw [← hDR_sq, Matrix.mul_inv_rev]
  have hPL_inv_sq : DL * PL⁻¹ * DL = 1 := by
    rw [← hDL_sq, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hDL_u, Matrix.one_mul,
      nonsing_inv_mul _ hDL_u]
  have hP_inter : A * PR⁻¹ = PL⁻¹ * A := by
    have hPa : PL * A = A * PR := by
      dsimp only [PL, PR]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    calc A * PR⁻¹ = PL⁻¹ * (PL * A) * PR⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hPL_u, Matrix.one_mul]
      _ = PL⁻¹ * A := by
          rw [hPa, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hPR_u, Matrix.mul_one]
  have hP_inter_H : PR⁻¹ * Aᴴ = Aᴴ * PL⁻¹ := by
    have hPL_H : PL.IsHermitian := isHermitian_one.sub (isHermitian_mul_conjTranspose_self A)
    have hPR_H : PR.IsHermitian := isHermitian_one.sub (isHermitian_conjTranspose_mul_self A)
    simpa [conjTranspose_mul, conjTranspose_nonsing_inv, hPL_H.eq, hPR_H.eq] using
      congrArg Matrix.conjTranspose hP_inter
  have hmid : M * PL⁻¹ * Mᴴ - (A - Z) * PR⁻¹ * (Aᴴ - Zᴴ) = 1 - Z * Zᴴ := by
    have h1 : PL⁻¹ - A * PR⁻¹ * Aᴴ = 1 := by
      rw [hP_inter, show PL⁻¹ - PL⁻¹ * A * Aᴴ = PL⁻¹ * PL by
        dsimp only [PL]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc],
        nonsing_inv_mul _ hPL_u]
    have haP : Aᴴ * PL⁻¹ * A - PR⁻¹ = -1 := by
      rw [← hP_inter_H, show PR⁻¹ * Aᴴ * A - PR⁻¹ = -(PR⁻¹ * PR) by
        dsimp only [PR]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel,
        nonsing_inv_mul _ hPR_u]
    have h2 : Z * Aᴴ * PL⁻¹ * A * Zᴴ - Z * PR⁻¹ * Zᴴ = -(Z * Zᴴ) := by
      rw [show Z * Aᴴ * PL⁻¹ * A * Zᴴ - Z * PR⁻¹ * Zᴴ = Z * (Aᴴ * PL⁻¹ * A - PR⁻¹) * Zᴴ by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc], haP]
      simp [Matrix.mul_neg, Matrix.neg_mul]
    rw [show Mᴴ = 1 - A * Zᴴ by simp [M], show M = 1 - Z * Aᴴ from rfl]
    calc (1 - Z * Aᴴ) * PL⁻¹ * (1 - A * Zᴴ) - (A - Z) * PR⁻¹ * (Aᴴ - Zᴴ)
        = (PL⁻¹ - A * PR⁻¹ * Aᴴ) - (Z * (Aᴴ * PL⁻¹) - Z * (PR⁻¹ * Aᴴ)) -
            ((PL⁻¹ * A) * Zᴴ - (A * PR⁻¹) * Zᴴ) +
              (Z * Aᴴ * PL⁻¹ * A * Zᴴ - Z * PR⁻¹ * Zᴴ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = 1 - Z * Zᴴ := by
          rw [h1, hP_inter, hP_inter_H, h2]
          simp only [Matrix.mul_assoc, sub_self, sub_zero]; abel
  have hLH : Lᴴ = Mᴴ⁻¹ * DL := by
    rw [show L = DL * M⁻¹ from rfl, conjTranspose_mul, conjTranspose_nonsing_inv, hDL_H.eq]
  have h1_eq : (1 : Matrix (Fin r) (Fin r) ℂ) = L * (M * PL⁻¹ * Mᴴ) * Lᴴ := by
    calc (1 : Matrix (Fin r) (Fin r) ℂ)
        = DL * (M⁻¹ * M) * PL⁻¹ * (Mᴴ * Mᴴ⁻¹) * DL := by
          rw [nonsing_inv_mul _ hM_u, mul_nonsing_inv _ hMH_u, Matrix.mul_one, Matrix.mul_one,
            hPL_inv_sq]
      _ = L * (M * PL⁻¹ * Mᴴ) * Lᴴ := by
          rw [hLH, show L = DL * M⁻¹ from rfl]; simp only [Matrix.mul_assoc]
  have hW : typeIMobius r s A Z = L * (A - Z) * DR⁻¹ := rfl
  have hWH : (typeIMobius r s A Z)ᴴ = DR⁻¹ * (Aᴴ - Zᴴ) * Lᴴ := by
    rw [hW]; simp only [conjTranspose_mul, conjTranspose_sub, hDR_inv_H, Matrix.mul_assoc]
  have hmul : (L * (A - Z) * DR⁻¹) * (DR⁻¹ * (Aᴴ - Zᴴ) * Lᴴ) =
      L * ((A - Z) * PR⁻¹ * (Aᴴ - Zᴴ)) * Lᴴ := by
    calc (L * (A - Z) * DR⁻¹) * (DR⁻¹ * (Aᴴ - Zᴴ) * Lᴴ)
        = L * (A - Z) * (DR⁻¹ * DR⁻¹) * (Aᴴ - Zᴴ) * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = L * ((A - Z) * PR⁻¹ * (Aᴴ - Zᴴ)) * Lᴴ := by
          rw [hDR_inv_sq]; simp only [Matrix.mul_assoc]
  calc 1 - typeIMobius r s A Z * (typeIMobius r s A Z)ᴴ
      = L * (M * PL⁻¹ * Mᴴ) * Lᴴ - (L * (A - Z) * DR⁻¹) * (DR⁻¹ * (Aᴴ - Zᴴ) * Lᴴ) := by
        rw [← h1_eq, hWH, hW]
    _ = L * (1 - Z * Zᴴ) * Lᴴ := by
        rw [hmul, ← Matrix.sub_mul, ← Matrix.mul_sub, hmid]

/-- For `A ∈ typeIDomain r s`, `Matrix.typeIMobius r s A` maps `Matrix.typeIDomain r s` into
itself. -/
theorem mapsTo_typeIMobius_typeIDomain {r s : ℕ} {A : Matrix (Fin r) (Fin s) ℂ}
    (hA : A ∈ typeIDomain r s) :
    MapsTo (typeIMobius r s A) (typeIDomain r s) (typeIDomain r s) := by
  intro Z hZ
  have hZ_dom : Z ∈ typeIMobiusDomain r s A :=
    closure_typeIDomain_subset_typeIMobiusDomain hA (subset_closure hZ)
  let L := typeIMobiusDefectFactor r s A Z
  have hLH : IsUnit Lᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det L).mpr
      (isUnit_det_typeIMobiusDefectFactor hA hZ_dom)).star
  rw [mem_typeIDomain_iff, one_sub_typeIMobius_mul_conjTranspose hA hZ_dom]
  have heq : L * (1 - Z * Zᴴ) * Lᴴ = (Lᴴ)ᴴ * (1 - Z * Zᴴ) * Lᴴ := by
    rw [conjTranspose_conjTranspose]
  rw [heq, ← Matrix.star_eq_conjTranspose, Matrix.IsUnit.posDef_star_left_conjugate_iff hLH]
  exact mem_typeIDomain_iff.mp hZ

/-- For `A ∈ typeIDomain r s`, `Matrix.typeIMobius r s A` maps `closure (Matrix.typeIDomain r s)`
into itself. -/
theorem mapsTo_typeIMobius_closure_typeIDomain {r s : ℕ} {A : Matrix (Fin r) (Fin s) ℂ}
    (hA : A ∈ typeIDomain r s) :
    MapsTo (typeIMobius r s A) (closure (typeIDomain r s)) (closure (typeIDomain r s)) := by
  intro Z hZ
  have hZ_dom : Z ∈ typeIMobiusDomain r s A :=
    closure_typeIDomain_subset_typeIMobiusDomain hA hZ
  rw [mem_closure_typeIDomain_iff, one_sub_typeIMobius_mul_conjTranspose hA hZ_dom]
  have heq : typeIMobiusDefectFactor r s A Z * (1 - Z * Zᴴ) *
      (typeIMobiusDefectFactor r s A Z)ᴴ =
        ((typeIMobiusDefectFactor r s A Z)ᴴ)ᴴ * (1 - Z * Zᴴ) *
          (typeIMobiusDefectFactor r s A Z)ᴴ := by
    rw [conjTranspose_conjTranspose]
  rw [heq]
  exact (mem_closure_typeIDomain_iff.mp hZ).conjTranspose_mul_mul_same _

/-- For `A ∈ typeIDomain r s`, `Matrix.typeIMobius r s A` maps `Matrix.shilovBoundary r s` into
itself. -/
theorem mapsTo_typeIMobius_shilovBoundary {r s : ℕ} {A : Matrix (Fin r) (Fin s) ℂ}
    (hA : A ∈ typeIDomain r s) :
    MapsTo (typeIMobius r s A) (shilovBoundary r s) (shilovBoundary r s) := by
  intro Z hZ
  have hZ_dom : Z ∈ typeIMobiusDomain r s A :=
    closure_typeIDomain_subset_typeIMobiusDomain hA
      (shilovBoundary_subset_closure_typeIDomain r s hZ)
  have h0 : 1 - typeIMobius r s A Z * (typeIMobius r s A Z)ᴴ = 0 := by
    rw [one_sub_typeIMobius_mul_conjTranspose hA hZ_dom, mem_shilovBoundary_iff.mp hZ, sub_self,
      Matrix.mul_zero, Matrix.zero_mul]
  exact mem_shilovBoundary_iff.mpr (sub_eq_zero.mp h0).symm

/-- For `A ∈ typeIDomain r s`, `Matrix.typeIMobius r s A` is involutive on all of
`closure (Matrix.typeIDomain r s)`. -/
theorem typeIMobius_involutive_on_closure {r s : ℕ} {A : Matrix (Fin r) (Fin s) ℂ}
    (hA : A ∈ typeIDomain r s) {Z : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ closure (typeIDomain r s)) :
    typeIMobius r s A (typeIMobius r s A Z) = Z := by
  have hAH : (Complex.toMatrix s r).symm Aᴴ ∈ Complex.matrixBall s r := by
    rw [Complex.mem_matrixBall_iff, Complex.toMatrix_toMatrix_symm, conjTranspose_conjTranspose]
    exact posDef_one_sub_conjTranspose_mul_of_mem_typeIDomain hA
  have hEq : EqOn (typeIMobius r s A ∘ typeIMobius r s A) id (typeIDomain r s) := by
    intro W hW
    have hWH : (Complex.toMatrix s r).symm Wᴴ ∈ Complex.matrixBall s r := by
      rw [Complex.mem_matrixBall_iff, Complex.toMatrix_toMatrix_symm, conjTranspose_conjTranspose]
      exact posDef_one_sub_conjTranspose_mul_of_mem_typeIDomain hW
    simp only [Function.comp_apply, id_eq]
    rw [typeIMobius_eq_conjTranspose_matrixMobius r s A (typeIMobius r s A W),
      typeIMobius_eq_conjTranspose_matrixMobius r s A W, conjTranspose_conjTranspose,
      Complex.toMatrix_symm_toMatrix, Complex.matrixMobius_matrixMobius hAH hWH,
      Complex.toMatrix_toMatrix_symm, conjTranspose_conjTranspose]
  have hcont : ContinuousOn (typeIMobius r s A) (closure (typeIDomain r s)) :=
    (differentiableOn_typeIMobius r s A).continuousOn.mono
      (closure_typeIDomain_subset_typeIMobiusDomain hA)
  exact hEq.of_subset_closure
    (hcont.comp hcont (mapsTo_typeIMobius_closure_typeIDomain hA))
    continuousOn_id subset_closure Subset.rfl hZ

end PotapovHuaExtension

/-! ### Part 4: Shilov Boundary Maximum Modulus Principle -/

section ShilovMaximumPrinciple

private lemma one_sub_smul_shilovBasepoint_mul_conjTranspose {r s : ℕ} (hrs : r ≤ s) (ζ : ℂ) :
    1 - (ζ • shilovBasepoint r s hrs) * (ζ • shilovBasepoint r s hrs)ᴴ =
      (1 - ‖ζ‖ ^ 2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  have hE : shilovBasepoint r s hrs * (shilovBasepoint r s hrs)ᴴ = 1 :=
    mem_shilovBoundary_iff.mp (shilovBasepoint_mem_shilovBoundary hrs)
  have hmul : (ζ • shilovBasepoint r s hrs) * (ζ • shilovBasepoint r s hrs)ᴴ =
      (‖ζ‖ ^ 2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hE, smul_smul, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  rw [hmul, sub_smul, one_smul]

/-- **Shilov boundary maximum modulus principle** on `Matrix.typeIDomain r s`: for `r ≤ s` and any
complex normed space `E`, if `f : Matrix (Fin r) (Fin s) ℂ → E` is complex differentiable on
`Matrix.typeIDomain r s` and continuous on its closure, and `‖f W‖ ≤ M` for all
`W ∈ Matrix.shilovBoundary r s`, then `‖f Z‖ ≤ M` for all `Z ∈ closure (Matrix.typeIDomain r s)`. -/
theorem norm_le_of_forall_mem_shilovBoundary {r s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hrs : r ≤ s) {f : Matrix (Fin r) (Fin s) ℂ → E}
    (hf : DiffContOnCl ℂ f (typeIDomain r s)) {M : ℝ}
    (hM : ∀ W ∈ shilovBoundary r s, ‖f W‖ ≤ M) {Z : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ closure (typeIDomain r s)) : ‖f Z‖ ≤ M := by
  have hint : ∀ A ∈ typeIDomain r s, ‖f A‖ ≤ M := by
    intro A hA
    let E₀ := shilovBasepoint r s hrs
    let γ : ℂ → Matrix (Fin r) (Fin s) ℂ := fun ζ ↦ typeIMobius r s A (ζ • E₀)
    have hE_ball : ∀ ζ ∈ ball (0 : ℂ) 1, ζ • E₀ ∈ typeIDomain r s := by
      intro ζ hζ
      have hlt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      rw [mem_typeIDomain_iff, one_sub_smul_shilovBasepoint_mul_conjTranspose]
      exact Matrix.PosDef.one.smul (by nlinarith [norm_nonneg ζ])
    have hE_cl : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ • E₀ ∈ closure (typeIDomain r s) := by
      intro ζ hζ
      have hle : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
      rw [mem_closure_typeIDomain_iff, one_sub_smul_shilovBasepoint_mul_conjTranspose]
      exact Matrix.PosSemidef.one.smul (by nlinarith [norm_nonneg ζ])
    have hE_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ζ • E₀ ∈ shilovBoundary r s := by
      intro ζ hζ
      have heq : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have h0 : 1 - (ζ • E₀) * (ζ • E₀)ᴴ = 0 := by
        rw [one_sub_smul_shilovBasepoint_mul_conjTranspose, heq]; simp
      exact mem_shilovBoundary_iff.mpr (sub_eq_zero.mp h0).symm
    have hγ_diff : DifferentiableOn ℂ γ (closedBall (0 : ℂ) 1) :=
      (differentiableOn_typeIMobius r s A).comp
        (differentiable_id.smul_const E₀).differentiableOn
        (fun ζ hζ ↦ closure_typeIDomain_subset_typeIMobiusDomain hA (hE_cl ζ hζ))
    have hfg : DiffContOnCl ℂ (f ∘ γ) (ball (0 : ℂ) 1) := by
      refine ⟨hf.differentiableOn.comp (hγ_diff.mono ball_subset_closedBall)
        (fun ζ hζ ↦ mapsTo_typeIMobius_typeIDomain hA (hE_ball ζ hζ)), ?_⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hf.continuousOn.comp hγ_diff.continuousOn
        (fun ζ hζ ↦ mapsTo_typeIMobius_closure_typeIDomain hA (hE_cl ζ hζ))
    have hbd : ∀ ζ ∈ frontier (ball (0 : ℂ) 1), ‖(f ∘ γ) ζ‖ ≤ M := by
      rw [frontier_ball (0 : ℂ) one_ne_zero]
      exact fun ζ hζ ↦ hM (γ ζ) (mapsTo_typeIMobius_shilovBoundary hA (hE_sph ζ hζ))
    have h0 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hfg hbd
      (subset_closure (mem_ball_self zero_lt_one))
    simpa [γ, typeIMobius_zero_right hA] using h0
  let u : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hu_mem : ∀ n, (u n : ℝ) • Z ∈ typeIDomain r s := fun n ↦ by
    obtain ⟨h0, h1⟩ := radialSeq_bounds n
    exact real_smul_mem_typeIDomain_of_posSemidef (mem_closure_typeIDomain_iff.mp hZ) h0 h1
  have hu_lim : Tendsto (fun n ↦ (u n : ℝ) • Z) atTop (𝓝 Z) := by
    simpa [u] using radialSeq_tendsto.smul_const Z
  have hnorm_lim : Tendsto (fun n ↦ ‖f ((u n : ℝ) • Z)‖) atTop (𝓝 ‖f Z‖) :=
    continuous_norm.continuousAt.tendsto.comp
      ((hf.continuousOn Z hZ).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun n ↦
          subset_closure (hu_mem n)⟩))
  exact le_of_tendsto' hnorm_lim fun n ↦ hint _ (hu_mem n)

/-- **Shilov boundary maximum modulus principle** for maps complex differentiable on a neighborhood
containing `closure (Matrix.typeIDomain r s)`. -/
theorem norm_le_of_forall_mem_shilovBoundary_of_differentiableOn {r s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hrs : r ≤ s) {f : Matrix (Fin r) (Fin s) ℂ → E}
    {U : Set (Matrix (Fin r) (Fin s) ℂ)} (hU : closure (typeIDomain r s) ⊆ U)
    (hf : DifferentiableOn ℂ f U) {M : ℝ} (hM : ∀ W ∈ shilovBoundary r s, ‖f W‖ ≤ M)
    {Z : Matrix (Fin r) (Fin s) ℂ} (hZ : Z ∈ closure (typeIDomain r s)) : ‖f Z‖ ≤ M :=
  norm_le_of_forall_mem_shilovBoundary hrs
    ⟨hf.mono (subset_closure.trans hU), hf.continuousOn.mono hU⟩ hM hZ

/-- Sharpness of the rank bound `r ≤ s`: whenever `s < r`, `Matrix.shilovBoundary r s` is empty and
a constant function refutes the Shilov boundary maximum principle at `0`. -/
theorem not_forall_norm_le_of_forall_mem_shilovBoundary_of_lt {r s : ℕ} (hsr : s < r) :
    ∃ (f : Matrix (Fin r) (Fin s) ℂ → ℂ) (Z : Matrix (Fin r) (Fin s) ℂ),
      Differentiable ℂ f ∧ (∀ W ∈ shilovBoundary r s, ‖f W‖ ≤ 0) ∧
        Z ∈ closure (typeIDomain r s) ∧ ¬ ‖f Z‖ ≤ 0 := by
  refine ⟨fun _ ↦ 1, 0, differentiable_const 1, fun W hW ↦ ?_,
    subset_closure (zero_mem_typeIDomain r s), by norm_num⟩
  exact False.elim ((not_le_of_gt hsr) (nonempty_shilovBoundary_iff.mp ⟨W, hW⟩))

end ShilovMaximumPrinciple

end Matrix
