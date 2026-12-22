module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.Topology.Homotopy.Extension.NDRPair
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Matrix.Normed

/-!
# Homotopy extension property for matrix stabilization

This module proves that for every `n : ℕ` and `[RCLike 𝕜]`, the single-step stabilization
inclusion `TauCeti.stabilizeGL 𝕜 (Nat.le_succ n) : GL (Fin n) 𝕜 → GL (Fin (n + 1)) 𝕜`
is a closed embedding whose range has the homotopy extension property.

The closed embedding property is deduced from the fact that block stabilization on matrices is
a closed embedding of topological rings with a continuous projection left inverse, via
`Topology.IsClosedEmbedding.units_map`. The homotopy extension property is proved using
`TauCeti.NDRPair.ofHomotopyRel` and the `L∞` operator norm on matrices: any invertible matrix `M`
close enough to its truncated stabilization can be linearly deformed along `M - t • rem M`
while remaining invertible by the Neumann series `Units.oneSub`.

All results are proved under the standard Lean axioms.

## Main results

* `PaperLib.Matrix.GeneralLinearGroup.isClosedEmbedding_stabilizeGL_succ`: single-step
  stabilization on `GL` is a closed embedding.
* `PaperLib.Matrix.GeneralLinearGroup.hasHomotopyExtensionProperty_stabilizeGL_succ`: the range of
  single-step stabilization has the homotopy extension property.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0.
* R. S. Palais, *On the homotopy type of certain groups of operators*, Topology **3** (1965),
  271–279.
* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

open _root_.Matrix _root_.Matrix.GeneralLinearGroup Set unitInterval

namespace PaperLib.Matrix.GeneralLinearGroup

section MatrixHelpers

private def stabilizeMatrix (n : ℕ) (𝕜 : Type*) [Ring 𝕜] :
    Matrix (Fin n) (Fin n) 𝕜 →* Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 where
  toFun A := Matrix.of fun i j ↦
    if hij : (i : ℕ) < n ∧ (j : ℕ) < n then A ⟨i, hij.1⟩ ⟨j, hij.2⟩
    else (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) i j
  map_one' := by
    ext i j
    simp only [of_apply, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> rfl
  map_mul' A B := by
    ext i j
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply, Fin.ext_iff,
        fun x : Fin n ↦ Nat.ne_of_lt x.isLt]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply, Fin.ext_iff,
        fun x : Fin n ↦ Nat.ne_of_gt x.isLt]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply, Fin.ext_iff,
        fun x : Fin n ↦ Nat.ne_of_lt x.isLt]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

private theorem stabilizeMatrix_apply {n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin (n + 1)) :
    stabilizeMatrix n 𝕜 A i j =
      if hij : (i : ℕ) < n ∧ (j : ℕ) < n then A ⟨i, hij.1⟩ ⟨j, hij.2⟩
      else (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) i j :=
  rfl

private theorem stabilizeGL_eq_unitsMap (n : ℕ) (𝕜 : Type*) [Ring 𝕜] :
    (TauCeti.stabilizeGL 𝕜 (Nat.le_succ n) : GL (Fin n) 𝕜 → GL (Fin (n + 1)) 𝕜) =
      Units.map (stabilizeMatrix n 𝕜) := by
  funext u
  ext i j
  simp [TauCeti.coe_stabilizeGL_apply, stabilizeMatrix_apply]

private def truncMatrix {n : ℕ} {𝕜 : Type*} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  B.submatrix Fin.castSucc Fin.castSucc

private theorem truncMatrix_stabilizeMatrix {n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) : truncMatrix (stabilizeMatrix n 𝕜 A) = A := by
  ext i j
  simp [truncMatrix, stabilizeMatrix_apply]

private theorem continuous_truncMatrix (n : ℕ) (𝕜 : Type*) [TopologicalSpace 𝕜] :
    Continuous (truncMatrix (n := n) (𝕜 := 𝕜)) :=
  Continuous.matrix_submatrix continuous_id Fin.castSucc Fin.castSucc

private theorem continuous_stabilizeMatrix (n : ℕ) (𝕜 : Type*) [Ring 𝕜] [TopologicalSpace 𝕜] :
    Continuous (stabilizeMatrix n 𝕜) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [stabilizeMatrix_apply]
  by_cases hij : (i : ℕ) < n ∧ (j : ℕ) < n
  · simp only [hij]
    exact (continuous_apply _).comp (continuous_apply _)
  · simp only [hij]
    exact continuous_const

private theorem isClosedEmbedding_stabilizeMatrix (n : ℕ) (𝕜 : Type*)
    [Ring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜] :
    Topology.IsClosedEmbedding (stabilizeMatrix n 𝕜) where
  toIsEmbedding := by
    refine .of_comp (continuous_stabilizeMatrix n 𝕜) (continuous_truncMatrix n 𝕜) ?_
    have hcomp : truncMatrix ∘ stabilizeMatrix n 𝕜 = id := by
      funext A
      exact truncMatrix_stabilizeMatrix A
    simpa [hcomp] using Topology.IsEmbedding.id
  isClosed_range := by
    have hrange :
        Set.range (stabilizeMatrix n 𝕜) = {B | stabilizeMatrix n 𝕜 (truncMatrix B) = B} := by
      ext B
      constructor
      · rintro ⟨A, rfl⟩
        simp [truncMatrix_stabilizeMatrix]
      · intro hB
        exact ⟨truncMatrix B, hB⟩
    rw [hrange]
    exact isClosed_eq
      ((continuous_stabilizeMatrix n 𝕜).comp (continuous_truncMatrix n 𝕜)) continuous_id

end MatrixHelpers

/-- Single-step matrix stabilization `GL (Fin n) 𝕜 → GL (Fin (n + 1)) 𝕜` is a closed embedding
for every `n : ℕ` and `[RCLike 𝕜]`. -/
theorem isClosedEmbedding_stabilizeGL_succ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Topology.IsClosedEmbedding (TauCeti.stabilizeGL 𝕜 (Nat.le_succ n)) := by
  rw [stabilizeGL_eq_unitsMap]
  exact (isClosedEmbedding_stabilizeMatrix n 𝕜).units_map

section BorderHelpers

private def killBorder {n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  stabilizeMatrix n 𝕜 (truncMatrix B)

private def borderRem {n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  B - killBorder B

private theorem continuous_killBorder (n : ℕ) (𝕜 : Type*) [Ring 𝕜] [TopologicalSpace 𝕜] :
    Continuous (killBorder (n := n) (𝕜 := 𝕜)) :=
  (continuous_stabilizeMatrix n 𝕜).comp (continuous_truncMatrix n 𝕜)

private theorem continuous_borderRem (n : ℕ) (𝕜 : Type*) [Ring 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] :
    Continuous (borderRem (n := n) (𝕜 := 𝕜)) :=
  continuous_id.sub (continuous_killBorder n 𝕜)

private theorem truncMatrix_borderRem {n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) : truncMatrix (borderRem B) = 0 := by
  ext i j
  simp [truncMatrix, borderRem, killBorder, stabilizeMatrix_apply]

private theorem killBorder_sub_smul_borderRem {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (t : ℝ) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :
    killBorder (B - t • borderRem B) = killBorder B := by
  simp only [killBorder]
  congr 1
  ext i j
  have h : borderRem B i.castSucc j.castSucc = 0 :=
    congrArg (fun X : Matrix (Fin n) (Fin n) 𝕜 ↦ X i j) (truncMatrix_borderRem B)
  simp [truncMatrix, h]

private theorem borderRem_sub_smul_borderRem {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (t : ℝ) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :
    borderRem (B - t • borderRem B) = (1 - t) • borderRem B := by
  rw [borderRem, killBorder_sub_smul_borderRem, sub_right_comm, ← borderRem, sub_smul, one_smul]

private theorem mem_range_stabilizeGL_iff_borderRem_eq_zero {n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (M : GL (Fin (n + 1)) 𝕜) :
    M ∈ Set.range (TauCeti.stabilizeGL 𝕜 (Nat.le_succ n)) ↔
      borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = 0 := by
  rw [stabilizeGL_eq_unitsMap]
  constructor
  · rintro ⟨u, rfl⟩
    simp [borderRem, killBorder, truncMatrix_stabilizeMatrix]
  · intro hrem
    have hkill : killBorder (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = M :=
      (sub_eq_zero.mp hrem).symm
    have hright : ∀ i : Fin n, (M : Matrix _ _ 𝕜) i.castSucc (Fin.last n) = 0 := fun i ↦ by
      rw [← hkill]
      simp [killBorder, stabilizeMatrix_apply, Fin.ext_iff, Nat.ne_of_lt i.isLt]
    have hbot : ∀ j : Fin n, (M : Matrix _ _ 𝕜) (Fin.last n) j.castSucc = 0 := fun j ↦ by
      rw [← hkill]
      simp [killBorder, stabilizeMatrix_apply, Fin.ext_iff, Nat.ne_of_gt j.isLt]
    let A : Matrix (Fin n) (Fin n) 𝕜 := truncMatrix (M : Matrix _ _ 𝕜)
    let B : Matrix (Fin n) (Fin n) 𝕜 := truncMatrix ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix _ _ 𝕜)
    have hAB : A * B = 1 := by
      ext i k
      have hmul := congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 ↦
        X i.castSucc k.castSucc) M.mul_inv
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hright i, zero_mul, add_zero,
        Matrix.one_apply, Fin.castSucc_inj] at hmul
      simpa [A, B, truncMatrix, Matrix.mul_apply, Matrix.one_apply] using hmul
    have hBA : B * A = 1 := by
      ext i k
      have hmul := congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 ↦
        X i.castSucc k.castSucc) M.inv_mul
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hbot k, mul_zero, add_zero,
        Matrix.one_apply, Fin.castSucc_inj] at hmul
      simpa [A, B, truncMatrix, Matrix.mul_apply, Matrix.one_apply] using hmul
    refine ⟨⟨A, B, hAB, hBA⟩, Units.ext ?_⟩
    simpa [killBorder, A] using hkill

end BorderHelpers

section NormHelpers

private noncomputable def opNorm {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) : ℝ :=
  @norm _ (Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))).toNorm B

private theorem continuous_opNorm (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Continuous (opNorm (n := n) (𝕜 := 𝕜)) := by
  let _ := Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))
  exact continuous_norm

private theorem opNorm_nonneg {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) : 0 ≤ opNorm B := by
  let _ := Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))
  exact norm_nonneg B

private theorem opNorm_eq_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} : opNorm B = 0 ↔ B = 0 := by
  let _ := Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))
  exact norm_eq_zero

private theorem opNorm_mul_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  let _ := Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))
  exact norm_mul_le A B

private theorem opNorm_smul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (r : ℝ) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) : opNorm (r • B) = |r| * opNorm B := by
  let _ := Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))
  let _ := Matrix.linftyOpNormedSpace (R := ℝ) (α := 𝕜) (m := Fin (n + 1)) (n := Fin (n + 1))
  exact norm_smul r B

private theorem opNorm_inv_pos {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (M : GL (Fin (n + 1)) 𝕜) :
    0 < opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) := by
  let _ := Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))
  exact Units.norm_pos M⁻¹

private theorem hasSummableGeomSeries_linfty (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    @HasSummableGeomSeries (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
      (Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))).toNonUnitalNormedRing := by
  let _ := Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))
  refine HasSummableGeomSeries.of_summable_pow fun x hx ↦ ?_
  have h1 : Summable fun k : ℕ ↦ ‖x‖ ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hx)
  have h2 : Summable fun k : ℕ ↦ x ^ (k + 1) :=
    @Summable.of_norm_bounded (ι := ℕ) (E := Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
      Matrix.linftyOpSeminormedAddCommGroup
      (inferInstanceAs (CompleteSpace (Fin (n + 1) → Fin (n + 1) → 𝕜)))
      (fun k ↦ x ^ (k + 1)) (fun k ↦ ‖x‖ ^ (k + 1)) h1
      fun k ↦ norm_pow_le' x (Nat.succ_pos k)
  exact (summable_nat_add_iff 1).mp h2

private theorem isOpenEmbedding_val_GL (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Topology.IsOpenEmbedding
      (Units.val : GL (Fin (n + 1)) 𝕜 → Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :=
  @Units.isOpenEmbedding_val (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
    Matrix.linftyOpNormedRing (hasSummableGeomSeries_linfty n 𝕜)

private noncomputable def oneSubGL {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (hP : opNorm P < 1) :
    GL (Fin (n + 1)) 𝕜 :=
  let u := @Units.oneSub (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
    Matrix.linftyOpNormedRing (hasSummableGeomSeries_linfty n 𝕜) P hP
  ⟨u.val, u.inv, u.val_inv, u.inv_val⟩

private theorem coe_oneSubGL {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (hP : opNorm P < 1) :
    (oneSubGL P hP : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = 1 - P :=
  rfl

private theorem opNorm_inv_oneSubGL_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (hP : opNorm P < 1) :
    opNorm (((oneSubGL P hP)⁻¹ : GL (Fin (n + 1)) 𝕜) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ≤ (1 - opNorm P)⁻¹ := by
  let _ := Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))
  have hgeo := @tsum_geometric_le_of_norm_lt_one (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
    Matrix.linftyOpNormedRing P hP
  rw [norm_one, sub_self, zero_add] at hgeo
  exact hgeo

end NormHelpers

section HEPHomHelpers

private noncomputable def hepControl (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    C(GL (Fin (n + 1)) 𝕜, I) where
  toFun M :=
    projIcc 0 1 zero_le_one
      (2 * opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
        opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)))
  continuous_toFun := by
    refine continuous_projIcc.comp (Continuous.mul (continuous_const.mul ?_) ?_)
    · exact (continuous_opNorm n 𝕜).comp Units.continuous_coe_inv
    · exact (continuous_opNorm n 𝕜).comp
        ((continuous_borderRem n 𝕜).comp Units.continuous_val)

private theorem hepControl_eq_zero_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : GL (Fin (n + 1)) 𝕜) :
    hepControl n 𝕜 M = 0 ↔ M ∈ Set.range (TauCeti.stabilizeGL 𝕜 (Nat.le_succ n)) := by
  have hnn :
      0 ≤ 2 * opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
        opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) :=
    mul_nonneg (mul_nonneg zero_le_two (opNorm_nonneg _)) (opNorm_nonneg _)
  rw [← Subtype.coe_inj, Icc.coe_zero]
  dsimp only [hepControl, ContinuousMap.coe_mk]
  rw [coe_projIcc, max_eq_right (le_min zero_le_one hnn)]
  constructor
  · intro hmin
    rcases min_eq_iff.1 hmin with h | h
    · linarith [h.1]
    · have hnorm : opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) = 0 := by
        have hp := opNorm_inv_pos M
        nlinarith
      exact (mem_range_stabilizeGL_iff_borderRem_eq_zero M).2 (opNorm_eq_zero.mp hnorm)
  · intro hM
    have hrem : borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = 0 :=
      (mem_range_stabilizeGL_iff_borderRem_eq_zero M).1 hM
    have hz : opNorm (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = 0 := opNorm_eq_zero.mpr rfl
    simp [hrem, hz]

private theorem opNorm_mul_borderRem_lt_half {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : GL (Fin (n + 1)) 𝕜} (hM : hepControl n 𝕜 M < 1) :
    2 * opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
      opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) < 1 := by
  by_contra hge
  push Not at hge
  have h1 : hepControl n 𝕜 M = 1 := projIcc_eq_one.2 hge
  rw [h1] at hM
  exact lt_irrefl 1 hM

private noncomputable def hepPert {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (t : I)
    (M : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  (t : ℝ) • (((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
    borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))

private theorem opNorm_hepPert_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (t : I)
    (M : GL (Fin (n + 1)) 𝕜) :
    opNorm (hepPert t M) ≤ (t : ℝ) *
      (opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
        opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))) := by
  rw [hepPert, opNorm_smul, abs_of_nonneg t.property.1]
  exact mul_le_mul_of_nonneg_left (opNorm_mul_le _ _) t.property.1

private theorem opNorm_hepPert_lt_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (t : I)
    {M : GL (Fin (n + 1)) 𝕜} (hM : hepControl n 𝕜 M < 1) : opNorm (hepPert t M) < 1 := by
  have hδ : opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
      opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) < 1 / 2 := by
    linarith [opNorm_mul_borderRem_lt_half hM]
  have hle : (t : ℝ) *
      (opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
        opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))) ≤
      1 * (opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
        opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))) :=
    mul_le_mul_of_nonneg_right t.property.2 (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
  linarith [opNorm_hepPert_le t M]

private noncomputable def hepRawD {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (t : I)
    {M : GL (Fin (n + 1)) 𝕜} (hM : hepControl n 𝕜 M < 1) : GL (Fin (n + 1)) 𝕜 :=
  M * oneSubGL (hepPert t M) (opNorm_hepPert_lt_one t hM)

private theorem inv_hepRawD {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (t : I)
    {M : GL (Fin (n + 1)) 𝕜} (hM : hepControl n 𝕜 M < 1) :
    (hepRawD t hM)⁻¹ = (oneSubGL (hepPert t M) (opNorm_hepPert_lt_one t hM))⁻¹ * M⁻¹ := by
  dsimp only [hepRawD]
  exact _root_.mul_inv_rev M (oneSubGL (hepPert t M) (opNorm_hepPert_lt_one t hM))

private theorem coe_hepRawD {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (t : I)
    {M : GL (Fin (n + 1)) 𝕜} (hM : hepControl n 𝕜 M < 1) :
    (hepRawD t hM : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) =
      (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) -
        (t : ℝ) • borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) := by
  dsimp only [hepRawD]
  rw [Units.val_mul, coe_oneSubGL]
  dsimp only [hepPert]
  rw [mul_sub, mul_one, mul_smul_comm, ← mul_assoc, Units.mul_inv, one_mul]

private theorem hepRawD_lt_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (t : I)
    {M : GL (Fin (n + 1)) 𝕜} (hM : hepControl n 𝕜 M < 1) :
    hepControl n 𝕜 (hepRawD t hM) < 1 := by
  let δ : ℝ :=
    opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
      opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))
  have hδ_lt : δ < 1 / 2 := by
    dsimp only [δ]
    linarith [opNorm_mul_borderRem_lt_half hM]
  have hδ_nn : 0 ≤ δ := mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _)
  have htδ_lt : (t : ℝ) * δ < 1 := by
    have h1 : (t : ℝ) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right t.property.2 hδ_nn
    linarith
  have honeSub_inv :
      opNorm (((oneSubGL (hepPert t M) (opNorm_hepPert_lt_one t hM))⁻¹ : GL (Fin (n + 1)) 𝕜) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ≤ (1 - (t : ℝ) * δ)⁻¹ := by
    have hden : 0 < 1 - (t : ℝ) * δ := sub_pos.mpr htδ_lt
    have hle_den : 1 - (t : ℝ) * δ ≤ 1 - opNorm (hepPert t M) := by
      linarith [opNorm_hepPert_le t M]
    exact (opNorm_inv_oneSubGL_le _ _).trans (inv_anti₀ hden hle_den)
  have hinv_rawD :
      opNorm (((hepRawD t hM)⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ≤
        (1 - (t : ℝ) * δ)⁻¹ *
          opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) := by
    rw [inv_hepRawD, Units.val_mul]
    exact (opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right honeSub_inv (opNorm_nonneg _))
  have hrem_rawD :
      opNorm (borderRem (hepRawD t hM : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) =
        (1 - (t : ℝ)) * opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) := by
    rw [coe_hepRawD, borderRem_sub_smul_borderRem, opNorm_smul,
      abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  have hfrac_le : (1 - (t : ℝ)) * (1 - (t : ℝ) * δ)⁻¹ ≤ 1 := by
    have hnum : 1 - (t : ℝ) ≤ 1 - (t : ℝ) * δ := by
      have htδ : (t : ℝ) * δ ≤ (t : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) t.property.1
      linarith
    exact mul_inv_le_one_of_le₀ hnum (sub_nonneg.mpr htδ_lt.le)
  have hrem_nn :
      0 ≤ (1 - (t : ℝ)) * opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) :=
    mul_nonneg (sub_nonneg.mpr t.property.2) (opNorm_nonneg _)
  have hbound :
      2 * opNorm (((hepRawD t hM)⁻¹ : GL (Fin (n + 1)) 𝕜) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
        opNorm (borderRem (hepRawD t hM : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) < 1 := by
    calc
      2 * opNorm (((hepRawD t hM)⁻¹ : GL (Fin (n + 1)) 𝕜) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) *
          opNorm (borderRem (hepRawD t hM : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))
        ≤ 2 * ((1 - (t : ℝ) * δ)⁻¹ *
            opNorm ((M⁻¹ : GL (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) *
            ((1 - (t : ℝ)) * opNorm (borderRem (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))) := by
          rw [hrem_rawD]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv_rawD zero_le_two) hrem_nn
      _ = 2 * ((1 - (t : ℝ)) * (1 - (t : ℝ) * δ)⁻¹) * δ := by
          dsimp only [δ]
          ring
      _ ≤ 2 * 1 * δ := by gcongr
      _ < 1 := by linarith
  rw [← Subtype.coe_lt_coe, Icc.coe_one]
  dsimp only [hepControl, ContinuousMap.coe_mk]
  rw [coe_projIcc, max_lt_iff]
  exact ⟨zero_lt_one, min_lt_iff.mpr (Or.inr hbound)⟩

end HEPHomHelpers

/-- The range of single-step stabilization `TauCeti.stabilizeGL 𝕜 (Nat.le_succ n)` has the
homotopy extension property for every `n : ℕ` and `[RCLike 𝕜]`. -/
theorem hasHomotopyExtensionProperty_stabilizeGL_succ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    TauCeti.HasHomotopyExtensionProperty (Set.range (TauCeti.stabilizeGL 𝕜 (Nat.le_succ n))) := by
  let A : Set (GL (Fin (n + 1)) 𝕜) := Set.range (TauCeti.stabilizeGL 𝕜 (Nat.le_succ n))
  let f : C(GL (Fin (n + 1)) 𝕜, I) := hepControl n 𝕜
  let U : Set (GL (Fin (n + 1)) 𝕜) := {M | f M < 1}
  have hf : ∀ M, f M = 0 ↔ M ∈ A := hepControl_eq_zero_iff
  have hfU : ∀ M, f M < 1 → M ∈ U := fun _ h ↦ h
  have hAU : A ⊆ U := fun M hM ↦ by
    change f M < 1
    rw [(hf M).2 hM]
    exact zero_lt_one
  have hrawD_cont : Continuous fun p : I × U ↦ hepRawD p.1 p.2.property := by
    rw [(isOpenEmbedding_val_GL n 𝕜).isInducing.continuous_iff]
    have heq : (Units.val ∘ fun p : I × U ↦ hepRawD p.1 p.2.property) = fun p : I × U ↦
        ((p.2.val : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) -
          (p.1 : ℝ) • borderRem (p.2.val : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) := by
      funext p
      exact coe_hepRawD p.1 p.2.property
    rw [heq]
    refine (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_snd)).sub ?_
    exact (continuous_subtypeVal.comp continuous_fst).smul
      ((continuous_borderRem n 𝕜).comp
        (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_snd)))
  have hrawD_mem_A (M : U) : hepRawD 1 M.property ∈ A := by
    rw [mem_range_stabilizeGL_iff_borderRem_eq_zero, coe_hepRawD, Icc.coe_one,
      borderRem_sub_smul_borderRem, sub_self, zero_smul]
  let r : C(U, A) :=
    ⟨fun M ↦ ⟨hepRawD 1 M.property, hrawD_mem_A M⟩,
      Continuous.subtype_mk (hrawD_cont.comp (continuous_const.prodMk continuous_id)) _⟩
  let D : (ContinuousMap.id U).HomotopyRel ((ContinuousMap.inclusion hAU).comp r)
      {M : U | ↑M ∈ A} :=
    { toFun := fun p ↦ ⟨hepRawD p.1 p.2.property, hepRawD_lt_one p.1 p.2.property⟩
      continuous_toFun := hrawD_cont.subtype_mk _
      map_zero_left := fun M ↦ Subtype.ext <| Units.ext <| by
        simp [coe_hepRawD]
      map_one_left := fun _ ↦ rfl
      prop' := fun t M hM ↦ Subtype.ext <| Units.ext <| by
        have hrem : borderRem (M.val : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = 0 :=
          (mem_range_stabilizeGL_iff_borderRem_eq_zero M.val).1 hM
        simp [coe_hepRawD, hrem] }
  exact (TauCeti.NDRPair.ofHomotopyRel hAU D f hf hfU).hasHomotopyExtensionProperty

/-- Concrete non-degenerate witness for the homotopy extension property of `stabilizeGL` at `n = 1`
over `ℝ`. -/
private theorem hasHomotopyExtensionProperty_stabilizeGL_one_real_witness :
    Nonempty (GL (Fin 1) ℝ) ∧
    (1 : GL (Fin 2) ℝ) ∈ Set.range (TauCeti.stabilizeGL ℝ (Nat.le_succ 1)) ∧
    _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℝ) two_ne_zero) ∉
      Set.range (TauCeti.stabilizeGL ℝ (Nat.le_succ 1)) ∧
    TauCeti.HasHomotopyExtensionProperty (Set.range (TauCeti.stabilizeGL ℝ (Nat.le_succ 1))) := by
  refine ⟨⟨1⟩, ⟨1, map_one (TauCeti.stabilizeGL ℝ (Nat.le_succ 1))⟩, ?_,
    hasHomotopyExtensionProperty_stabilizeGL_succ 1 ℝ⟩
  rintro ⟨u, hu⟩
  have h := congrArg (fun g : GL (Fin 2) ℝ ↦
    (g : Matrix (Fin 2) (Fin 2) ℝ) (Fin.last 1) (Fin.last 1)) hu
  simp [TauCeti.coe_stabilizeGL_apply] at h

end PaperLib.Matrix.GeneralLinearGroup
