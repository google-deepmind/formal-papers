module

public import PaperLib.Analysis.InnerProductSpace.VecSubspaceAngle
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES

/-!
# Hessenberg Givens QR Sweeps and FGMRES Principal-Sine Residual Formulas

Develops the sequential Givens QR reduction on rectangular `(m + 1) × m` matrices together with
exact residual-norm and principal-sine identifications for GMRES and Flexible GMRES:

1. **GMRES principal-sine recurrence (`Matrix.gmresResidual_eq_sub_starProjection`,
   `Matrix.norm_gmresResidual_succ_eq_vecSubspaceSin_mul`,
   `Matrix.norm_gmresResidual_eq_prod_vecSubspaceSin`)**: Eiermann–Ernst sine recurrence along
   `W j = A (K_j(A, r₀))` for `Matrix.gmresIterate`.
2. **Sequential Hessenberg Givens QR sweep (`Matrix.hessenbergGivensMat`,
   `Matrix.hessenbergGivensRot`, `Matrix.hessenbergGivensQ`, `Matrix.hessenbergGivensR`,
   `Matrix.hessenbergGivensCos`, `Matrix.hessenbergGivensSin`)**: unitarity and unit determinant,
   ordered product formula `Q = G_{m-1} * ... * G_0`, unconditional untouched-row invariance
   `M^(s) i l = H i l` for `s < i`, upper-trapezoidal reduction of `IsRectUpperHessenberg`
   matrices with real nonnegative diagonal `‖H_{j+1, j}‖ ≤ R_{j, j}`, nonsingularity equivalence
   `IsUnit R.topSquare ↔ Function.Injective H.mulVec`, prefix stability, exact first-column
   product `Q (Fin.last m) 0 = ∏ (-star s_j)` and QR entry ratio identity, general unitary-QR
   least-squares residual formula, and skew-Hermitian / real skew-symmetric extraction of Givens
   sines.
3. **FGMRES residual product and principal-sine bridge**: exact projection characterization of
   `Matrix.fgmresUpdate`, Givens-sine product residual formula, and exact equality
   `‖hessenbergGivensSin H (Fin.last k)‖ =`
   `(LinearMap.range (A * Z).toEuclideanLin).vecSubspaceSin r_k`.

## Main declarations

* `Matrix.gmresResidual_eq_sub_starProjection`,
  `Matrix.norm_gmresResidual_succ_eq_vecSubspaceSin_mul`,
  `Matrix.norm_gmresResidual_eq_prod_vecSubspaceSin`.
* `Matrix.hessenbergGivensMat`, `Matrix.hessenbergGivensRot`, `Matrix.hessenbergGivensQ`,
  `Matrix.hessenbergGivensR`, `Matrix.hessenbergGivensCos`, `Matrix.hessenbergGivensSin`,
  `Matrix.hessenbergGivensRot_mem_unitaryGroup`, `Matrix.det_hessenbergGivensRot`,
  `Matrix.hessenbergGivensQ_mem_unitaryGroup`, `Matrix.det_hessenbergGivensQ`,
  `Matrix.hessenbergGivensQ_eq_finProd`, `Matrix.hessenbergGivensQ_mul_eq`,
  `Matrix.hessenbergGivensMat_of_gt`, `Matrix.hessenbergGivensR_isUpperTrapezoidal`,
  `Matrix.hessenbergGivensR_last_row_eq_zero`,
  `Matrix.hessenbergGivensR_topSquare_isUpperTriangular`, `Matrix.hessenbergGivensR_diag_eq`,
  `Matrix.hessenbergGivensR_diag_nonneg`, `Matrix.norm_subdiag_le_hessenbergGivensR_diag`,
  `Matrix.isUnit_hessenbergGivensR_topSquare_iff_mulVec_injective`,
  `Matrix.isUnit_hessenbergGivensR_topSquare_of_subdiag_ne_zero`,
  `Matrix.hessenbergGivensMat_prefix`, `Matrix.hessenbergGivensCos_prefix`,
  `Matrix.hessenbergGivensSin_prefix`, `Matrix.hessenbergGivensQ_last_zero_eq_prod`,
  `Matrix.norm_hessenbergGivensQ_last_zero_eq_prod`, `Matrix.hessenbergGivensQ_last_zero_succ`,
  `Matrix.norm_hessenbergGivensQ_last_zero_div`,
  `Matrix.norm_smul_single_sub_fgmresCoeff_eq_of_isUpperTrapezoidal`,
  `Matrix.skewHermitian_givensMatrix_apply_pq`, `Matrix.skewSymmetric_givensMatrix_apply_pq`.
* `Matrix.IsFlexibleArnoldi.linearResidual_fgmresUpdate_eq_sub_starProjection`,
  `Matrix.IsFlexibleArnoldi.norm_linearResidual_fgmresUpdate_eq_prod`,
  `Matrix.IsFlexibleArnoldi.norm_hessenbergGivensSin_last_eq_vecSubspaceSin`.

## References

* Nunzio Dimola, Alessandro Coclite, Paolo Zunino, *Neural Preconditioning via Krylov Subspace
  Geometry*, arXiv:2507.15452 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexOrder

namespace Matrix

/-! ### 1. GMRES principal-sine recurrence -/

section GMRESRecurrence

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma inv_toEuclideanLin_apply_right {A : Matrix I I 𝕜} (hA : IsUnit A)
    (v : EuclideanSpace 𝕜 I) : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]

/-- GMRES residual as orthogonal projection residual: for nonsingular `A`, setting
`r₀ := b - A.toEuclideanLin x₀` and
`W j := (krylovSubspace A.toEuclideanLin r₀ j).map A.toEuclideanLin`,
the `j`-th GMRES residual equals `r₀ - (W j).starProjection r₀`. -/
theorem gmresResidual_eq_sub_starProjection {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    let W := (Module.End.krylovSubspace A.toEuclideanLin r₀ j).map A.toEuclideanLin
    b - A.toEuclideanLin (A.gmresIterate b x₀ j) = r₀ - W.starProjection r₀ := by
  intro r₀ W
  rw [gmresIterate_def, map_add, inv_toEuclideanLin_apply_right hA]
  simp only [r₀, W]
  abel

/-- **GMRES one-step principal-sine residual recurrence**: for nonsingular `A`, setting
`W j := (krylovSubspace A.toEuclideanLin (b - A x₀) j).map A` and
`r j := b - A (gmresIterate b x₀ j)`, one has
`‖r (j + 1)‖ = (W (j + 1)).vecSubspaceSin (r j) * ‖r j‖`. -/
theorem norm_gmresResidual_succ_eq_vecSubspaceSin_mul {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    let W : ℕ → Submodule 𝕜 (EuclideanSpace 𝕜 I) :=
      fun k ↦ (Module.End.krylovSubspace A.toEuclideanLin r₀ k).map A.toEuclideanLin
    let r : ℕ → EuclideanSpace 𝕜 I := fun k ↦ b - A.toEuclideanLin (A.gmresIterate b x₀ k)
    ‖r (j + 1)‖ = (W (j + 1)).vecSubspaceSin (r j) * ‖r j‖ := by
  intro r₀ W r
  have hW : Monotone W := fun k m hkm ↦
    Submodule.map_mono (Module.End.krylovSubspace_mono A.toEuclideanLin r₀ hkm)
  have hrj : r j = r₀ - (W j).starProjection r₀ := gmresResidual_eq_sub_starProjection hA b x₀ j
  have hrj1 : r (j + 1) = r₀ - (W (j + 1)).starProjection r₀ :=
    gmresResidual_eq_sub_starProjection hA b x₀ (j + 1)
  rw [hrj1, hrj]
  exact Submodule.norm_sub_starProjection_succ_eq_vecSubspaceSin_mul W hW r₀ j

/-- **GMRES principal-sine product formula**:
`‖r j‖ = (∏ i : Fin j, (W (i.1 + 1)).vecSubspaceSin (r i.1)) * ‖r₀‖`. -/
theorem norm_gmresResidual_eq_prod_vecSubspaceSin {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    let W : ℕ → Submodule 𝕜 (EuclideanSpace 𝕜 I) :=
      fun k ↦ (Module.End.krylovSubspace A.toEuclideanLin r₀ k).map A.toEuclideanLin
    let r : ℕ → EuclideanSpace 𝕜 I := fun k ↦ b - A.toEuclideanLin (A.gmresIterate b x₀ k)
    ‖r j‖ = (∏ i : Fin j, (W (i.val + 1)).vecSubspaceSin (r i.val)) * ‖r₀‖ := by
  intro r₀ W r
  have hW : Monotone W := fun k m hkm ↦
    Submodule.map_mono (Module.End.krylovSubspace_mono A.toEuclideanLin r₀ hkm)
  have hW0 : W 0 = ⊥ := by simp [W]
  have hr : ∀ k, r k = r₀ - (W k).starProjection r₀ :=
    fun k ↦ gmresResidual_eq_sub_starProjection hA b x₀ k
  simpa only [hr] using
    Submodule.norm_sub_starProjection_eq_prod_vecSubspaceSin W hW hW0 r₀ j

end GMRESRecurrence

/-! ### 2. Sequential Hessenberg Givens QR sweep, residual formula, and skew recovery -/

section HessenbergGivensSweep

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Pair of intermediate matrix and unitary factor `(M^(s), Q^(s))` after `s ≤ m` steps of the
sequential Givens QR sweep on `H : Matrix (Fin (m + 1)) (Fin m) 𝕜`. -/
noncomputable def hessenbergGivensState {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    ∀ s : ℕ, s ≤ m →
      Matrix (Fin (m + 1)) (Fin m) 𝕜 × Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜
  | 0, _ => (H, 1)
  | s + 1, hs =>
    let j : Fin m := ⟨s, hs⟩
    let st := hessenbergGivensState H s (Nat.le_of_lt hs)
    let a := st.1 j.castSucc j
    let b := st.1 j.succ j
    let G := givensMatrix j.castSucc j.succ (givensCos a b) (givensSin a b)
    (G * st.1, G * st.2)

/-- Intermediate reduced matrix `M^(s)` (`0 ≤ s ≤ m`) in the sequential Givens QR sweep of
`H : Matrix (Fin (m + 1)) (Fin m) 𝕜`. -/
noncomputable def hessenbergGivensMat {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜)
    (s : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin m) 𝕜 :=
  (hessenbergGivensState H s.val (Nat.lt_succ_iff.mp s.isLt)).1

/-- Intermediate unitary factor `Q^(s)` (`0 ≤ s ≤ m`) in the sequential Givens QR sweep of
`H : Matrix (Fin (m + 1)) (Fin m) 𝕜`. -/
noncomputable def hessenbergGivensQStage {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜)
    (s : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  (hessenbergGivensState H s.val (Nat.lt_succ_iff.mp s.isLt)).2

/-- Givens cosine parameter `c_j` at step `j : Fin m` of the sequential Givens QR sweep of `H`. -/
noncomputable def hessenbergGivensCos {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜)
    (j : Fin m) : 𝕜 :=
  givensCos (hessenbergGivensMat H j.castSucc j.castSucc j)
    (hessenbergGivensMat H j.castSucc j.succ j)

/-- Givens sine parameter `s_j` at step `j : Fin m` of the sequential Givens QR sweep of `H`. -/
noncomputable def hessenbergGivensSin {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜)
    (j : Fin m) : 𝕜 :=
  givensSin (hessenbergGivensMat H j.castSucc j.castSucc j)
    (hessenbergGivensMat H j.castSucc j.succ j)

/-- Step Givens rotation matrix `G_j` at step `j : Fin m` of the sequential Givens QR sweep of
`H`. -/
noncomputable def hessenbergGivensRot {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜)
    (j : Fin m) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  givensMatrix j.castSucc j.succ (hessenbergGivensCos H j) (hessenbergGivensSin H j)

/-- Final unitary factor `Q(H) = G_{m-1} * ... * G_0` produced by the sequential Givens QR sweep
of `H : Matrix (Fin (m + 1)) (Fin m) 𝕜`. -/
noncomputable def hessenbergGivensQ {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  hessenbergGivensQStage H (Fin.last m)

/-- Final upper-trapezoidal factor `R(H) = Q(H) * H` produced by the sequential Givens QR sweep
of `H : Matrix (Fin (m + 1)) (Fin m) 𝕜`. -/
noncomputable def hessenbergGivensR {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    Matrix (Fin (m + 1)) (Fin m) 𝕜 :=
  hessenbergGivensMat H (Fin.last m)

/-- Definitional formula for `Matrix.hessenbergGivensCos`. -/
theorem hessenbergGivensCos_def {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (j : Fin m) :
    hessenbergGivensCos H j =
      givensCos (hessenbergGivensMat H j.castSucc j.castSucc j)
        (hessenbergGivensMat H j.castSucc j.succ j) := rfl

/-- Definitional formula for `Matrix.hessenbergGivensSin`. -/
theorem hessenbergGivensSin_def {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (j : Fin m) :
    hessenbergGivensSin H j =
      givensSin (hessenbergGivensMat H j.castSucc j.castSucc j)
        (hessenbergGivensMat H j.castSucc j.succ j) := rfl

/-- Definitional formula for `Matrix.hessenbergGivensRot`. -/
theorem hessenbergGivensRot_def {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (j : Fin m) :
    hessenbergGivensRot H j =
      givensMatrix j.castSucc j.succ (hessenbergGivensCos H j) (hessenbergGivensSin H j) := rfl

/-- Definitional formula for `Matrix.hessenbergGivensQ`. -/
theorem hessenbergGivensQ_def {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    hessenbergGivensQ H = hessenbergGivensQStage H (Fin.last m) := rfl

/-- Definitional formula for `Matrix.hessenbergGivensR`. -/
theorem hessenbergGivensR_def {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    hessenbergGivensR H = hessenbergGivensMat H (Fin.last m) := rfl

/-- Stage `0` of `Matrix.hessenbergGivensMat` equals `H`. -/
@[simp, grind =]
theorem hessenbergGivensMat_zero {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    hessenbergGivensMat H 0 = H := rfl

/-- Step `j + 1` of `Matrix.hessenbergGivensMat` left-multiplies stage `j` by
`hessenbergGivensRot H j`. -/
@[simp, grind =]
theorem hessenbergGivensMat_succ {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (j : Fin m) :
    hessenbergGivensMat H j.succ =
      hessenbergGivensRot H j * hessenbergGivensMat H j.castSucc := rfl

/-- Stage `0` of `Matrix.hessenbergGivensQStage` is the identity matrix. -/
@[simp]
theorem hessenbergGivensQStage_zero {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    hessenbergGivensQStage H 0 = 1 := rfl

/-- Step `j + 1` of `Matrix.hessenbergGivensQStage` left-multiplies stage `j` by
`hessenbergGivensRot H j`. -/
@[simp]
theorem hessenbergGivensQStage_succ {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (j : Fin m) :
    hessenbergGivensQStage H j.succ =
      hessenbergGivensRot H j * hessenbergGivensQStage H j.castSucc := rfl

/-- Each step Givens rotation belongs to `unitaryGroup (Fin (m + 1)) 𝕜`. -/
theorem hessenbergGivensRot_mem_unitaryGroup {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜)
    (j : Fin m) : hessenbergGivensRot H j ∈ unitaryGroup (Fin (m + 1)) 𝕜 :=
  givensMatrix_mem_unitaryGroup (Fin.castSucc_lt_succ (i := j)).ne
    (norm_sq_givensCos_add_norm_sq_givensSin _ _)

/-- Each step Givens rotation has determinant `1`. -/
@[simp]
theorem det_hessenbergGivensRot {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (j : Fin m) :
    (hessenbergGivensRot H j).det = 1 :=
  det_givensMatrix (Fin.castSucc_lt_succ (i := j)).ne
    (norm_sq_givensCos_add_norm_sq_givensSin _ _)

private lemma hessenbergGivensQStage_props {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜)
    (s : Fin (m + 1)) :
    hessenbergGivensQStage H s ∈ unitaryGroup (Fin (m + 1)) 𝕜 ∧
      (hessenbergGivensQStage H s).det = 1 ∧
      hessenbergGivensQStage H s * H = hessenbergGivensMat H s := by
  induction s using Fin.induction with
  | zero => exact ⟨Submonoid.one_mem _, det_one, Matrix.one_mul H⟩
  | succ j ih =>
    rcases ih with ⟨hQ, hdet, hmul⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hessenbergGivensQStage_succ]
      exact Submonoid.mul_mem _ (hessenbergGivensRot_mem_unitaryGroup H j) hQ
    · rw [hessenbergGivensQStage_succ, Matrix.det_mul, det_hessenbergGivensRot, hdet, mul_one]
    · rw [hessenbergGivensQStage_succ, Matrix.mul_assoc, hmul, hessenbergGivensMat_succ]

/-- The accumulated Givens unitary factor `hessenbergGivensQ H` lies in
`unitaryGroup (Fin (m + 1)) 𝕜`. -/
theorem hessenbergGivensQ_mem_unitaryGroup {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    hessenbergGivensQ H ∈ unitaryGroup (Fin (m + 1)) 𝕜 :=
  (hessenbergGivensQStage_props H (Fin.last m)).1

/-- The accumulated Givens unitary factor `hessenbergGivensQ H` has determinant `1`. -/
@[simp]
theorem det_hessenbergGivensQ {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    (hessenbergGivensQ H).det = 1 :=
  (hessenbergGivensQStage_props H (Fin.last m)).2.1

/-- Fundamental Hessenberg Givens QR identity: `hessenbergGivensQ H * H = hessenbergGivensR H`. -/
theorem hessenbergGivensQ_mul_eq {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    hessenbergGivensQ H * H = hessenbergGivensR H :=
  (hessenbergGivensQStage_props H (Fin.last m)).2.2

private lemma hessenbergGivensQStage_eq_foldl {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜)
    (s : ℕ) (hs : s ≤ m) :
    hessenbergGivensQStage H ⟨s, Nat.lt_succ_of_le hs⟩ =
      (List.ofFn fun j : Fin s ↦
        hessenbergGivensRot H ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩).reverse.prod := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : s ≤ m := Nat.le_of_lt hs
    have hsucc : (⟨s + 1, Nat.lt_succ_of_le hs⟩ : Fin (m + 1)) =
        (⟨s, hs⟩ : Fin m).succ := rfl
    rw [hsucc, hessenbergGivensQStage_succ]
    have hcast : (⟨s, hs⟩ : Fin m).castSucc = ⟨s, Nat.lt_succ_of_le hs'⟩ := rfl
    rw [hcast, ih hs', List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.prod_cons]
    rfl

/-- `hessenbergGivensQ H` equals the ordered matrix product `G_{m-1} * ... * G_0`. -/
theorem hessenbergGivensQ_eq_finProd {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    hessenbergGivensQ H = (List.ofFn (hessenbergGivensRot H)).reverse.prod := by
  have h := hessenbergGivensQStage_eq_foldl H m le_rfl
  simpa only [hessenbergGivensQ_def, Fin.last, Fin.eta] using h

/-- **Unconditional untouched-row invariance**: at stage `s`, every row `i > s` of
`hessenbergGivensMat H s` equals the corresponding row of `H` without any Hessenberg assumption. -/
theorem hessenbergGivensMat_of_gt {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜)
    {s i : Fin (m + 1)} (hsi : (s : ℕ) < (i : ℕ)) (l : Fin m) :
    hessenbergGivensMat H s i l = H i l := by
  induction s using Fin.induction generalizing i with
  | zero => rfl
  | succ j ih =>
    have hj_lt : (j : ℕ) < (i : ℕ) := by simp at hsi; omega
    have hne1 : i ≠ j.castSucc := fun h ↦ by subst h; simp at hsi
    have hne2 : i ≠ j.succ := fun h ↦ by subst h; simp at hsi
    rw [hessenbergGivensMat_succ, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hessenbergGivensRot, givensMatrix_apply_of_ne_row hne1 hne2, ite_eq_left rfl, one_mul]
      exact ih hj_lt
    · intro k _ hki
      rw [hessenbergGivensRot, givensMatrix_apply_of_ne_row hne1 hne2, ite_eq_right hki.symm,
        zero_mul]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem

/-- **Subdiagonal invariance at step `j`**: at step `j`, the lower Givens input
`hessenbergGivensMat H j.castSucc j.succ j` equals `H j.succ j` unconditionally. -/
@[simp, grind =]
theorem hessenbergGivensMat_castSucc_succ {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜)
    (j : Fin m) (l : Fin m) :
    hessenbergGivensMat H j.castSucc j.succ l = H j.succ l :=
  hessenbergGivensMat_of_gt H (by simp) l

/-- Left-multiplication formula for `givensMatrix p q cs sn * M`. -/
theorem givensMatrix_mul_apply {r c : ℕ} (p q : Fin r) (hpq : p ≠ q) (cs sn : 𝕜)
    (M : Matrix (Fin r) (Fin c) 𝕜) (i : Fin r) (l : Fin c) :
    (givensMatrix p q cs sn * M) i l =
      if i = p then cs * M p l + sn * M q l
      else if i = q then -star sn * M p l + star cs * M q l
      else M i l := by
  rw [Matrix.mul_apply]
  by_cases hip : i = p
  · subst hip
    have hsum : ∑ k : Fin r, givensMatrix i q cs sn i k * M k l =
        cs * M i l + sn * M q l := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
        (fun k ↦ k = i ∨ k = q)]
      have hsub1 : (Finset.univ.filter fun k : Fin r ↦ k = i ∨ k = q) = {i, q} := by
        ext k; simp
      have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬(k = i ∨ k = q)),
          givensMatrix i q cs sn i k * M k l = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnot : ¬(k = i ∨ k = q) := (Finset.mem_filter.mp hk).2
        push Not at hnot
        rw [givensMatrix_apply_of_ne_col hnot.1 hnot.2, ite_eq_right hnot.1.symm, zero_mul]
      rw [hsub1, Finset.sum_pair hpq, h2, add_zero, givensMatrix_apply_pp,
        givensMatrix_apply_pq hpq]
    simp only [hsum, ↓reduceIte]
  · by_cases hiq : i = q
    · subst hiq
      have hsum : ∑ k : Fin r, givensMatrix p i cs sn i k * M k l =
          -star sn * M p l + star cs * M i l := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
          (fun k ↦ k = p ∨ k = i)]
        have hsub1 : (Finset.univ.filter fun k : Fin r ↦ k = p ∨ k = i) = {p, i} := by
          ext k; simp
        have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬(k = p ∨ k = i)),
            givensMatrix p i cs sn i k * M k l = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hnot : ¬(k = p ∨ k = i) := (Finset.mem_filter.mp hk).2
          push Not at hnot
          rw [givensMatrix_apply_of_ne_col hnot.1 hnot.2, ite_eq_right hnot.2.symm, zero_mul]
        rw [hsub1, Finset.sum_pair hpq, h2, add_zero, givensMatrix_apply_qp hpq,
          givensMatrix_apply_qq hpq]
      simp only [hip, ↓reduceIte, hsum]
    · simp only [hip, ↓reduceIte, hiq]
      rw [Finset.sum_eq_single i]
      · rw [givensMatrix_apply_of_ne_row hip hiq, ite_eq_left rfl, one_mul]
      · intro k _ hki
        rw [givensMatrix_apply_of_ne_row hip hiq, ite_eq_right hki.symm, zero_mul]
      · intro hi_mem
        exact absurd (Finset.mem_univ i) hi_mem

private lemma hessenbergGivensMat_stage_invariant {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (hH : H.IsRectUpperHessenberg) (s : Fin (m + 1)) :
    (hessenbergGivensMat H s).IsRectUpperHessenberg ∧
      (∀ (i : Fin (m + 1)) (l : Fin m), (l : ℕ) < (s : ℕ) → (l : ℕ) < (i : ℕ) →
        hessenbergGivensMat H s i l = 0) ∧
      (∀ (l : Fin m), (l : ℕ) < (s : ℕ) →
        hessenbergGivensMat H s l.castSucc l =
          (Real.sqrt (‖hessenbergGivensMat H l.castSucc l.castSucc l‖ ^ 2 + ‖H l.succ l‖ ^ 2) :
            𝕜)) := by
  induction s using Fin.induction with
  | zero =>
    exact ⟨by simpa only [hessenbergGivensMat_zero] using hH,
      fun _ _ hl _ ↦ absurd hl (Nat.not_lt_zero _),
      fun _ hl ↦ absurd hl (Nat.not_lt_zero _)⟩
  | succ j ih =>
    rcases ih with ⟨ihH, ih_zero, ih_diag⟩
    have hmul := fun (i : Fin (m + 1)) (l : Fin m) ↦
      givensMatrix_mul_apply j.castSucc j.succ (Fin.castSucc_lt_succ (i := j)).ne
        (hessenbergGivensCos H j) (hessenbergGivensSin H j) (hessenbergGivensMat H j.castSucc) i l
    have heq_apply : ∀ (i : Fin (m + 1)) (l : Fin m),
        hessenbergGivensMat H j.succ i l =
          if i = j.castSucc then
            hessenbergGivensCos H j * hessenbergGivensMat H j.castSucc j.castSucc l +
              hessenbergGivensSin H j * hessenbergGivensMat H j.castSucc j.succ l
          else if i = j.succ then
            -star (hessenbergGivensSin H j) * hessenbergGivensMat H j.castSucc j.castSucc l +
              star (hessenbergGivensCos H j) * hessenbergGivensMat H j.castSucc j.succ l
          else hessenbergGivensMat H j.castSucc i l := fun i l ↦ by
      rw [hessenbergGivensMat_succ]
      exact hmul i l
    have hcol_lt : ∀ (i : Fin (m + 1)) (l : Fin m), (l : ℕ) < (j : ℕ) →
        hessenbergGivensMat H j.succ i l = hessenbergGivensMat H j.castSucc i l := by
      intro i l hlj
      rw [heq_apply]
      have h0 : hessenbergGivensMat H j.castSucc j.castSucc l = 0 :=
        ih_zero j.castSucc l hlj (by simpa using hlj)
      have h1 : hessenbergGivensMat H j.castSucc j.succ l = 0 :=
        ih_zero j.succ l hlj (by simp; omega)
      split_ifs with h1' h2'
      · rw [h0, h1, mul_zero, mul_zero, add_zero, h1', h0]
      · rw [h0, h1, mul_zero, mul_zero, add_zero, h2', h1]
      · rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [isRectUpperHessenberg_iff]
      intro i l hil
      rcases lt_trichotomy (l : ℕ) (j : ℕ) with hlj | hlj | hlj
      · rw [hcol_lt i l hlj]
        exact isRectUpperHessenberg_iff.mp ihH i l hil
      · have hlj' : l = j := Fin.ext hlj
        subst hlj'
        have hi_gt : (l : ℕ) + 1 < (i : ℕ) := hil
        have hne1 : i ≠ l.castSucc := fun h ↦ by subst h; simp at hi_gt
        have hne2 : i ≠ l.succ := fun h ↦ by subst h; simp at hi_gt
        rw [heq_apply, ite_eq_right hne1, ite_eq_right hne2]
        exact isRectUpperHessenberg_iff.mp ihH i l hil
      · have hi_gt : (j : ℕ) + 1 < (i : ℕ) := by omega
        have hne1 : i ≠ j.castSucc := fun h ↦ by subst h; simp at hi_gt
        have hne2 : i ≠ j.succ := fun h ↦ by subst h; simp at hi_gt
        rw [heq_apply, ite_eq_right hne1, ite_eq_right hne2]
        exact isRectUpperHessenberg_iff.mp ihH i l hil
    · intro i l hls hli
      have hl_le : (l : ℕ) ≤ (j : ℕ) := Nat.lt_succ_iff.mp (by simpa using hls)
      rcases lt_or_eq_of_le hl_le with hlj | hlj
      · rw [hcol_lt i l hlj]
        exact ih_zero i l hlj hli
      · have hlj' : l = j := Fin.ext hlj
        subst hlj'
        by_cases hij : i = l.succ
        · subst hij
          rw [heq_apply, ite_eq_right (Fin.castSucc_lt_succ (i := l)).ne', ite_eq_left rfl,
            hessenbergGivensCos_def, hessenbergGivensSin_def,
            neg_star_givensSin_mul_add_star_givensCos_mul]
        · have hne1 : i ≠ l.castSucc := fun h ↦ by subst h; simp at hli
          have hne_val : (i : ℕ) ≠ (l : ℕ) + 1 := fun h ↦ hij (Fin.ext h)
          rw [heq_apply, ite_eq_right hne1, ite_eq_right hij]
          exact isRectUpperHessenberg_iff.mp ihH i l (by omega)
    · intro l hls
      have hl_le : (l : ℕ) ≤ (j : ℕ) := Nat.lt_succ_iff.mp (by simpa using hls)
      rcases lt_or_eq_of_le hl_le with hlj | hlj
      · rw [hcol_lt l.castSucc l hlj]
        exact ih_diag l hlj
      · have hlj' : l = j := Fin.ext hlj
        subst hlj'
        rw [heq_apply, ite_eq_left rfl, hessenbergGivensCos_def, hessenbergGivensSin_def,
          givensCos_mul_add_givensSin_mul, hessenbergGivensMat_castSucc_succ]

/-- When `H` is rectangular upper Hessenberg, `hessenbergGivensR H` is upper trapezoidal. -/
theorem hessenbergGivensR_isUpperTrapezoidal {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (hH : H.IsRectUpperHessenberg) : (hessenbergGivensR H).IsUpperTrapezoidal :=
  isUpperTrapezoidal_iff.mpr fun i l hil ↦
    (hessenbergGivensMat_stage_invariant hH (Fin.last m)).2.1 i l l.isLt hil

/-- When `H` is rectangular upper Hessenberg, the bottom row of `hessenbergGivensR H` is zero. -/
theorem hessenbergGivensR_last_row_eq_zero {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (hH : H.IsRectUpperHessenberg) (j : Fin m) :
    hessenbergGivensR H (Fin.last m) j = 0 :=
  isUpperTrapezoidal_iff.mp (hessenbergGivensR_isUpperTrapezoidal hH) (Fin.last m) j j.isLt

/-- When `H` is rectangular upper Hessenberg, `(hessenbergGivensR H).topSquare` is upper
triangular. -/
theorem hessenbergGivensR_topSquare_isUpperTriangular {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (hH : H.IsRectUpperHessenberg) : (hessenbergGivensR H).topSquare.IsUpperTriangular := by
  intro i j hij
  rw [topSquare_apply]
  exact isUpperTrapezoidal_iff.mp (hessenbergGivensR_isUpperTrapezoidal hH) i.castSucc j
    (by simpa using hij)

/-- Explicit real nonnegative formula for the diagonal entries of
`(hessenbergGivensR H).topSquare`. -/
theorem hessenbergGivensR_diag_eq {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (hH : H.IsRectUpperHessenberg) (j : Fin m) :
    (hessenbergGivensR H).topSquare j j =
      (Real.sqrt (‖hessenbergGivensMat H j.castSucc j.castSucc j‖ ^ 2 + ‖H j.succ j‖ ^ 2) :
        𝕜) := by
  rw [topSquare_apply, hessenbergGivensR_def]
  exact (hessenbergGivensMat_stage_invariant hH (Fin.last m)).2.2 j j.isLt

/-- Every diagonal entry of `hessenbergGivensR H` is real nonnegative (`0 ≤ R_{j, j}`). -/
theorem hessenbergGivensR_diag_nonneg {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (hH : H.IsRectUpperHessenberg) (j : Fin m) :
    0 ≤ (hessenbergGivensR H).topSquare j j := by
  rw [hessenbergGivensR_diag_eq hH j]
  exact RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _)

/-- Lower bound `‖H j.succ j‖ ≤ R_{j, j}` on the diagonal entries of `hessenbergGivensR H`. -/
theorem norm_subdiag_le_hessenbergGivensR_diag {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (hH : H.IsRectUpperHessenberg) (j : Fin m) :
    (‖H j.succ j‖ : 𝕜) ≤ (hessenbergGivensR H).topSquare j j := by
  rw [hessenbergGivensR_diag_eq hH j]
  refine RCLike.ofReal_le_ofReal.mpr ?_
  calc ‖H j.succ j‖ = Real.sqrt (‖H j.succ j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖hessenbergGivensMat H j.castSucc j.castSucc j‖ ^ 2 + ‖H j.succ j‖ ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Equivalence between `IsUnit (hessenbergGivensR H).topSquare` and full column rank
`Function.Injective H.mulVec` for rectangular upper-Hessenberg `H`. -/
theorem isUnit_hessenbergGivensR_topSquare_iff_mulVec_injective {m : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (hH : H.IsRectUpperHessenberg) :
    IsUnit (hessenbergGivensR H).topSquare ↔ Function.Injective H.mulVec := by
  have hQunit : IsUnit (hessenbergGivensQ H) :=
    Unitary.isUnit_coe (U := (⟨hessenbergGivensQ H, hessenbergGivensQ_mem_unitaryGroup H⟩ :
      unitaryGroup (Fin (m + 1)) 𝕜))
  have hdetQ : IsUnit (hessenbergGivensQ H).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQunit
  have hR_eq : ∀ y : Fin m → 𝕜,
      (hessenbergGivensR H *ᵥ y = 0) ↔ ((hessenbergGivensR H).topSquare *ᵥ y = 0) := by
    intro y
    constructor
    · intro hy; ext i
      simpa [topSquare_apply, mulVec, dotProduct] using congr_fun hy i.castSucc
    · intro hy; ext i
      cases i using Fin.lastCases with
      | last =>
        simp [mulVec, dotProduct, hessenbergGivensR_last_row_eq_zero hH]
      | cast i' =>
        simpa [topSquare_apply, mulVec, dotProduct] using congr_fun hy i'
  have htop_inj : IsUnit (hessenbergGivensR H).topSquare ↔
      ∀ y : Fin m → 𝕜, (hessenbergGivensR H).topSquare *ᵥ y = 0 → y = 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    constructor
    · intro hdet y hy
      by_contra hy0
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy0, hy⟩)
    · intro h hdet
      obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      exact hy0 (h y hy)
  have hinj_eq : Function.Injective H.mulVec ↔ ∀ y : Fin m → 𝕜, H *ᵥ y = 0 → y = 0 := by
    change Function.Injective H.mulVecLin ↔ _
    rw [injective_iff_map_eq_zero]
    rfl
  rw [htop_inj, hinj_eq]
  constructor
  · intro h y hy
    apply h y
    rw [← hR_eq, ← hessenbergGivensQ_mul_eq, ← mulVec_mulVec, hy, mulVec_zero]
  · intro h y hy
    apply h y
    have hy' : (hessenbergGivensQ H * H) *ᵥ y = 0 := by
      rwa [hessenbergGivensQ_mul_eq, hR_eq]
    rw [← mulVec_mulVec] at hy'
    have hmul := congr_arg (fun v ↦ (hessenbergGivensQ H)⁻¹ *ᵥ v) hy'
    rwa [mulVec_mulVec, nonsing_inv_mul _ hdetQ, one_mulVec, mulVec_zero] at hmul

/-- If every subdiagonal entry `H j.succ j ≠ 0` (unreduced Hessenberg), then
`(hessenbergGivensR H).topSquare` is invertible and `Function.Injective H.mulVec`. -/
theorem isUnit_hessenbergGivensR_topSquare_of_subdiag_ne_zero {m : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (hH : H.IsRectUpperHessenberg)
    (hunred : ∀ j : Fin m, H j.succ j ≠ 0) :
    IsUnit (hessenbergGivensR H).topSquare := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isUpperTriangular (hessenbergGivensR_topSquare_isUpperTriangular hH),
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro j _
  rw [hessenbergGivensR_diag_eq hH j, RCLike.ofReal_ne_zero]
  refine (Real.sqrt_pos.mpr ?_).ne'
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr (hunred j)))

/-- **Prefix stability of sequential Givens QR**: for `k ≤ m` and `H_k` the leading `(k + 1) × k`
submatrix of `H`, all intermediate matrices, Givens cosines, and Givens sines agree on the
prefix. -/
theorem hessenbergGivensMat_prefix {k m : ℕ} (hkm : k ≤ m) (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    let Hk := H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)
    ∀ (s : Fin (k + 1)) (i : Fin (k + 1)) (l : Fin k),
      hessenbergGivensMat Hk s i l =
        hessenbergGivensMat H (Fin.castLE (Nat.succ_le_succ hkm) s)
          (Fin.castLE (Nat.succ_le_succ hkm) i) (Fin.castLE hkm l) := by
  intro Hk s
  induction s using Fin.induction with
  | zero =>
    intro i l
    have h0 : Fin.castLE (Nat.succ_le_succ hkm) (0 : Fin (k + 1)) = 0 := rfl
    rw [h0, hessenbergGivensMat_zero, hessenbergGivensMat_zero]
    rfl
  | succ j ih =>
    intro i l
    have hsucc_s : Fin.castLE (Nat.succ_le_succ hkm) j.succ = (Fin.castLE hkm j).succ := rfl
    rw [hessenbergGivensMat_succ, hsucc_s, hessenbergGivensMat_succ]
    have hmul_k := givensMatrix_mul_apply j.castSucc j.succ (Fin.castSucc_lt_succ (i := j)).ne
      (hessenbergGivensCos Hk j) (hessenbergGivensSin Hk j) (hessenbergGivensMat Hk j.castSucc) i l
    have hmul_m := givensMatrix_mul_apply (Fin.castLE hkm j).castSucc (Fin.castLE hkm j).succ
      (Fin.castSucc_lt_succ (i := Fin.castLE hkm j)).ne (hessenbergGivensCos H (Fin.castLE hkm j))
      (hessenbergGivensSin H (Fin.castLE hkm j))
      (hessenbergGivensMat H (Fin.castLE hkm j).castSucc)
      (Fin.castLE (Nat.succ_le_succ hkm) i) (Fin.castLE hkm l)
    change (hessenbergGivensRot Hk j * hessenbergGivensMat Hk j.castSucc) i l =
      (hessenbergGivensRot H (Fin.castLE hkm j) *
        hessenbergGivensMat H (Fin.castLE hkm j).castSucc)
        (Fin.castLE (Nat.succ_le_succ hkm) i) (Fin.castLE hkm l)
    rw [hessenbergGivensRot, hessenbergGivensRot, hmul_k, hmul_m]
    have ha : hessenbergGivensMat Hk j.castSucc j.castSucc j =
        hessenbergGivensMat H (Fin.castLE hkm j).castSucc (Fin.castLE hkm j).castSucc
          (Fin.castLE hkm j) := ih j.castSucc j
    have hb : hessenbergGivensMat Hk j.castSucc j.succ j =
        hessenbergGivensMat H (Fin.castLE hkm j).castSucc (Fin.castLE hkm j).succ
          (Fin.castLE hkm j) := ih j.succ j
    have hc : hessenbergGivensCos Hk j = hessenbergGivensCos H (Fin.castLE hkm j) := by
      rw [hessenbergGivensCos_def, hessenbergGivensCos_def, ha, hb]
    have hs : hessenbergGivensSin Hk j = hessenbergGivensSin H (Fin.castLE hkm j) := by
      rw [hessenbergGivensSin_def, hessenbergGivensSin_def, ha, hb]
    have hcast_eq1 : (Fin.castLE (Nat.succ_le_succ hkm) i = (Fin.castLE hkm j).castSucc) ↔
        (i = j.castSucc) := by simp [Fin.ext_iff]
    have hcast_eq2 : (Fin.castLE (Nat.succ_le_succ hkm) i = (Fin.castLE hkm j).succ) ↔
        (i = j.succ) := by simp [Fin.ext_iff]
    simp only [hcast_eq1, hcast_eq2, hc, hs]
    split_ifs
    · rw [ih j.castSucc l, ih j.succ l]; rfl
    · rw [ih j.castSucc l, ih j.succ l]; rfl
    · exact ih i l

/-- Prefix invariance of Givens cosines. -/
@[simp]
theorem hessenbergGivensCos_prefix {k m : ℕ} (hkm : k ≤ m)
    (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (j : Fin k) :
    hessenbergGivensCos (H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)) j =
      hessenbergGivensCos H (Fin.castLE hkm j) := by
  rw [hessenbergGivensCos_def, hessenbergGivensCos_def,
    hessenbergGivensMat_prefix hkm H j.castSucc j.castSucc j,
    hessenbergGivensMat_prefix hkm H j.castSucc j.succ j]
  rfl

/-- Prefix invariance of Givens sines. -/
@[simp]
theorem hessenbergGivensSin_prefix {k m : ℕ} (hkm : k ≤ m)
    (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (j : Fin k) :
    hessenbergGivensSin (H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)) j =
      hessenbergGivensSin H (Fin.castLE hkm j) := by
  rw [hessenbergGivensSin_def, hessenbergGivensSin_def,
    hessenbergGivensMat_prefix hkm H j.castSucc j.castSucc j,
    hessenbergGivensMat_prefix hkm H j.castSucc j.succ j]
  rfl

private lemma hessenbergGivensQStage_col0_invariant {m : ℕ}
    (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (s : Fin (m + 1)) :
    (∀ i : Fin (m + 1), (s : ℕ) < (i : ℕ) → hessenbergGivensQStage H s i 0 = 0) ∧
      hessenbergGivensQStage H s s 0 =
        ∏ j : Fin m, if (j : ℕ) < (s : ℕ) then -star (hessenbergGivensSin H j) else 1 := by
  induction s using Fin.induction with
  | zero =>
    refine ⟨fun i hi ↦ ?_, by simp⟩
    have hne : i ≠ 0 := fun h ↦ by subst h; simp at hi
    simp [hne]
  | succ j ih =>
    rcases ih with ⟨ih_zero, ih_diag⟩
    have hmul := fun i : Fin (m + 1) ↦
      givensMatrix_mul_apply j.castSucc j.succ (Fin.castSucc_lt_succ (i := j)).ne
        (hessenbergGivensCos H j) (hessenbergGivensSin H j)
        (hessenbergGivensQStage H j.castSucc) i 0
    have hq_succ : ∀ i : Fin (m + 1),
        hessenbergGivensQStage H j.succ i 0 =
          if i = j.castSucc then
            hessenbergGivensCos H j * hessenbergGivensQStage H j.castSucc j.castSucc 0 +
              hessenbergGivensSin H j * hessenbergGivensQStage H j.castSucc j.succ 0
          else if i = j.succ then
            -star (hessenbergGivensSin H j) * hessenbergGivensQStage H j.castSucc j.castSucc 0 +
              star (hessenbergGivensCos H j) * hessenbergGivensQStage H j.castSucc j.succ 0
          else hessenbergGivensQStage H j.castSucc i 0 := fun i ↦ by
      rw [hessenbergGivensQStage_succ]
      exact hmul i
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi_gt : (j : ℕ) + 1 < (i : ℕ) := by simpa using hi
      have hne1 : i ≠ j.castSucc := fun h ↦ by subst h; simp at hi_gt
      have hne2 : i ≠ j.succ := fun h ↦ by subst h; simp at hi_gt
      rw [hq_succ i, ite_eq_right hne1, ite_eq_right hne2]
      exact ih_zero i (by simp; omega)
    · have hj_zero : hessenbergGivensQStage H j.castSucc j.succ 0 = 0 :=
        ih_zero j.succ (by simp)
      rw [hq_succ j.succ, ite_eq_right (Fin.castSucc_lt_succ (i := j)).ne', ite_eq_left rfl,
        hj_zero, mul_zero, add_zero, ih_diag]
      have hsplit : (∏ l : Fin m, if (l : ℕ) < (j.succ : ℕ) then
          -star (hessenbergGivensSin H l) else 1) =
          (-star (hessenbergGivensSin H j)) *
            (∏ l : Fin m, if (l : ℕ) < (j : ℕ) then
              -star (hessenbergGivensSin H l) else 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j) (a := j)]
        simp only [Fin.val_succ, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hval : (l : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hlj
        by_cases hlt : (l : ℕ) < (j : ℕ)
        · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
        · have hnot : ¬ (l : ℕ) < (j : ℕ) + 1 := by omega
          rw [ite_eq_right hnot, ite_eq_right hlt]
      rw [hsplit]
      rfl

/-- **Exact first-column bottom-entry product formula**:
`hessenbergGivensQ H (Fin.last m) 0 = ∏ j : Fin m, (-star (hessenbergGivensSin H j))`. -/
theorem hessenbergGivensQ_last_zero_eq_prod {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    hessenbergGivensQ H (Fin.last m) 0 = ∏ j : Fin m, (-star (hessenbergGivensSin H j)) := by
  have h := (hessenbergGivensQStage_col0_invariant H (Fin.last m)).2
  rw [hessenbergGivensQ_def, h]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [j.isLt]

/-- **Norm of bottom-first-column entry of `hessenbergGivensQ H`**:
`‖(hessenbergGivensQ H) (Fin.last m) 0‖ = ∏ j : Fin m, ‖hessenbergGivensSin H j‖`. -/
theorem norm_hessenbergGivensQ_last_zero_eq_prod {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    ‖hessenbergGivensQ H (Fin.last m) 0‖ = ∏ j : Fin m, ‖hessenbergGivensSin H j‖ := by
  rw [hessenbergGivensQ_last_zero_eq_prod, norm_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_neg, norm_star]

/-- **One-step QR bottom-first-column recurrence**: for `H : Matrix (Fin (k + 2)) (Fin (k + 1)) 𝕜`
with `(k + 1) × k` prefix `Hk`, `Q(H)_{k+1, 0} = -star (s_k(H)) * Q(Hk)_{k, 0}`. -/
theorem hessenbergGivensQ_last_zero_succ {k : ℕ}
    (H : Matrix (Fin (k + 2)) (Fin (k + 1)) 𝕜) :
    let Hk := H.submatrix (Fin.castLE (Nat.succ_le_succ (Nat.le_succ k)))
      (Fin.castLE (Nat.le_succ k))
    hessenbergGivensQ H (Fin.last (k + 1)) 0 =
      -star (hessenbergGivensSin H (Fin.last k)) * hessenbergGivensQ Hk (Fin.last k) 0 := by
  intro Hk
  rw [hessenbergGivensQ_last_zero_eq_prod, hessenbergGivensQ_last_zero_eq_prod,
    Fin.prod_univ_castSucc, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [hessenbergGivensSin_prefix (Nat.le_succ k) H j]
    rfl

/-- **QR entry ratio identity**: whenever the prefix bottom-first-column entry
`hessenbergGivensQ Hk (Fin.last k) 0 ≠ 0`, dividing `(k + 1, 0)` by `(k, 0)` recovers
`‖hessenbergGivensSin H (Fin.last k)‖`. -/
theorem norm_hessenbergGivensQ_last_zero_div {k : ℕ}
    (H : Matrix (Fin (k + 2)) (Fin (k + 1)) 𝕜)
    (hprefix : hessenbergGivensQ
      (H.submatrix (Fin.castLE (Nat.succ_le_succ (Nat.le_succ k)))
        (Fin.castLE (Nat.le_succ k))) (Fin.last k) 0 ≠ 0) :
    let Hk := H.submatrix (Fin.castLE (Nat.succ_le_succ (Nat.le_succ k)))
      (Fin.castLE (Nat.le_succ k))
    ‖hessenbergGivensQ H (Fin.last (k + 1)) 0 / hessenbergGivensQ Hk (Fin.last k) 0‖ =
      ‖hessenbergGivensSin H (Fin.last k)‖ := by
  intro Hk
  rw [hessenbergGivensQ_last_zero_succ H, mul_div_cancel_right₀ _ hprefix, norm_neg, norm_star]

/-- **General unitary-QR least-squares residual formula**: for ANY unitary
`Q ∈ unitaryGroup (Fin (m + 1)) 𝕜` such that `R := Q * H` is upper trapezoidal and
`IsUnit R.topSquare`,
`‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin (fgmresCoeff H β)‖ =`
`‖β‖ * ‖Q (Fin.last m) 0‖`. -/
theorem norm_smul_single_sub_fgmresCoeff_eq_of_isUpperTrapezoidal {m : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin (m + 1)) 𝕜) (hR : (Q * H).IsUpperTrapezoidal)
    (hRtop : IsUnit (Q * H).topSquare) (β : 𝕜) :
    ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin (fgmresCoeff H β)‖ =
      ‖β‖ * ‖Q (Fin.last m) 0‖ := by
  have hQunit : Q.IsUnitaryCols := IsUnitaryCols.of_mem_unitaryGroup hQ
  set R := Q * H
  let q₀ : EuclideanSpace 𝕜 (Fin (m + 1)) := Q.toEuclideanLin (EuclideanSpace.single 0 1)
  have hq₀_apply : ∀ i, q₀.ofLp i = Q i 0 := fun i ↦ by
    simp [q₀, toLpLin_apply, EuclideanSpace.single]
  have hnorm_formula : ∀ y : EuclideanSpace 𝕜 (Fin m),
      ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 =
        (∑ i : Fin m, ‖β * Q i.castSucc 0 - (R.topSquare.toEuclideanLin y).ofLp i‖ ^ 2) +
          ‖β * Q (Fin.last m) 0‖ ^ 2 := by
    intro y
    have hQnorm : ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ =
        ‖Q.toEuclideanLin (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y)‖ :=
      (hQunit.norm_toEuclideanLin _).symm
    have hQR : Q.toEuclideanLin (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y) =
        β • q₀ - R.toEuclideanLin y := by
      rw [map_sub, map_smul, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    rw [hQnorm, hQR, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq₀_apply]
      congr 2
      simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, R, topSquare_apply]
    · have hRlast : (R.toEuclideanLin y).ofLp (Fin.last m) = 0 := by
        simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [isUpperTrapezoidal_iff.mp hR (Fin.last m) j j.isLt, zero_mul]
      simp [hq₀_apply, hRlast]
  have hge : ‖β‖ * ‖Q (Fin.last m) 0‖ ≤
      ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin (fgmresCoeff H β)‖ := by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [hnorm_formula, ← norm_mul]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let rhs : EuclideanSpace 𝕜 (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ β * Q i.castSucc 0
  have hdet : IsUnit R.topSquare.det := R.topSquare.isUnit_iff_isUnit_det.mp hRtop
  let y_opt : EuclideanSpace 𝕜 (Fin m) := R.topSquare⁻¹.toEuclideanLin rhs
  have hy_opt : R.topSquare.toEuclideanLin y_opt = rhs := by
    simp only [y_opt, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv R.topSquare hdet, toLpLin_one, LinearMap.id_apply]
  have hopt_val : ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y_opt‖ =
      ‖β‖ * ‖Q (Fin.last m) 0‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hnorm_formula y_opt, hy_opt]
    have hzero : ∑ i : Fin m, ‖β * Q i.castSucc 0 - rhs.ofLp i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [rhs]
    rw [hzero, zero_add, norm_mul]
  have hle : ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin (fgmresCoeff H β)‖ ≤
      ‖β‖ * ‖Q (Fin.last m) 0‖ := by
    have hmin := (isLeastSquaresSol_iff.mp (isLeastSquaresSol_fgmresCoeff H β)) y_opt
    rw [norm_sub_rev (H.toEuclideanLin (fgmresCoeff H β)) _,
      norm_sub_rev (H.toEuclideanLin y_opt) _] at hmin
    exact hmin.trans_eq hopt_val
  exact le_antisymm hle hge

/-- **Skew-Hermitian off-diagonal recovery of Givens sine**: for `p ≠ q`, `(G - Gᴴ) / 2` has
`(p, q)` entry equal to `s` and `(q, p)` entry equal to `-star s`. -/
theorem skewHermitian_givensMatrix_apply_pq {I : Type*} [DecidableEq I] {p q : I} (hpq : p ≠ q)
    (c s : 𝕜) :
    ((1 / 2 : 𝕜) • (givensMatrix p q c s - (givensMatrix p q c s)ᴴ)) p q = s ∧
      ((1 / 2 : 𝕜) • (givensMatrix p q c s - (givensMatrix p q c s)ᴴ)) q p = -star s := by
  simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul]
  rw [givensMatrix_apply_pq hpq, givensMatrix_apply_qp hpq, star_neg, star_star, sub_neg_eq_add]
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  constructor
  · rw [← two_mul, one_div, inv_mul_cancel_left₀ htwo]
  · have hsub : -star s - star s = -(2 * star s) := by ring
    rw [hsub, one_div, mul_neg, inv_mul_cancel_left₀ htwo]

/-- **Real skew-symmetric recovery of Givens sine**: over `ℝ`, `((1 / 2 : ℝ) • (G - Gᵀ)) p q = s`
and `((1 / 2 : ℝ) • (G - Gᵀ)) q p = -s` for `p ≠ q`. -/
theorem skewSymmetric_givensMatrix_apply_pq {I : Type*} [DecidableEq I] {p q : I} (hpq : p ≠ q)
    (c s : ℝ) :
    ((1 / 2 : ℝ) • (givensMatrix p q c s - (givensMatrix p q c s)ᵀ)) p q = s ∧
      ((1 / 2 : ℝ) • (givensMatrix p q c s - (givensMatrix p q c s)ᵀ)) q p = -s := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    skewHermitian_givensMatrix_apply_pq (𝕜 := ℝ) hpq c s

end HessenbergGivensSweep

section FGMRESResidualBridge

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **FGMRES residual as orthogonal projection residual onto `range (A * Z)`**: for any
`m`-step flexible Arnoldi decomposition `A * Z = V * H` with `r₀ := b - A x₀ = β • V e₀`, the
FGMRES residual equals `r₀ - W.starProjection r₀` where
`W := LinearMap.range (A * Z).toEuclideanLin`. -/
theorem IsFlexibleArnoldi.linearResidual_fgmresUpdate_eq_sub_starProjection {A : Matrix I I 𝕜}
    {m : ℕ} {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    let r₀ := b - A.toEuclideanLin x₀
    let W := LinearMap.range (A * Z).toEuclideanLin
    A.linearResidual b (fgmresUpdate x₀ Z H β) = r₀ - W.starProjection r₀ := by
  intro r₀ W
  have hflex := isFlexibleArnoldi_iff.mp h
  let y := fgmresCoeff H β
  let w := (A * Z).toEuclideanLin y
  let r_m := A.linearResidual b (fgmresUpdate x₀ Z H β)
  have hw_mem : w ∈ W := ⟨y, rfl⟩
  have hr_split : r₀ = w + r_m := by
    simp only [r₀, w, r_m, fgmresUpdate_def, linearResidual_def, map_add, toEuclideanLin,
      ← LinearMap.comp_apply, ← toLpLin_mul_same]
    abel
  have hnorm_H : (Hᴴ * H).toEuclideanLin y = Hᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1) :=
    isLeastSquaresSol_iff_normal_eq.mp (isLeastSquaresSol_fgmresCoeff H β)
  have hres_orth : ∀ z ∈ W, ⟪z, r_m⟫_𝕜 = 0 := by
    rintro _ ⟨u, rfl⟩
    have hr_fac : r_m = V.toEuclideanLin (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y) := by
      simpa [r_m, fgmresUpdate_def, y] using h.linearResidual_eq hres₀ y
    have hAu : (A * Z).toEuclideanLin u = V.toEuclideanLin (H.toEuclideanLin u) := by
      rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hflex.2.2,
        toLpLin_mul_same, LinearMap.comp_apply]
    have hV_inner : ⟪V.toEuclideanLin (H.toEuclideanLin u),
        V.toEuclideanLin (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y)⟫_𝕜 =
        ⟪H.toEuclideanLin u, β • EuclideanSpace.single 0 1 - H.toEuclideanLin y⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
        toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        isUnitaryCols_iff.mp hflex.1, toLpLin_one, LinearMap.id_apply]
    have hH_orth :
        (Hᴴ).toEuclideanLin (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y) = 0 := by
      rw [map_sub, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← toEuclideanLin,
        hnorm_H, sub_self]
    rw [hr_fac, hAu, hV_inner, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, hH_orth, inner_zero_right]
  have hproj : W.starProjection r₀ = w := by
    rw [hr_split, map_add, Submodule.starProjection_eq_self_iff.2 hw_mem,
      (Submodule.starProjection_apply_eq_zero_iff W).2 hres_orth, add_zero]
  rw [hproj, hr_split, add_sub_cancel_left]

/-- **Exact FGMRES Givens-sine product residual formula**: under a flexible Arnoldi decomposition
`A * Z = V * H` with `r₀ := b - A x₀ = β • V e₀` and `IsUnit (hessenbergGivensR H).topSquare`,
`‖A.linearResidual b (fgmresUpdate x₀ Z H β)‖ = ‖β‖ * ∏ j : Fin m, ‖hessenbergGivensSin H j‖`. -/
theorem IsFlexibleArnoldi.norm_linearResidual_fgmresUpdate_eq_prod {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hRtop : IsUnit (hessenbergGivensR H).topSquare) :
    ‖A.linearResidual b (fgmresUpdate x₀ Z H β)‖ =
      ‖β‖ * ∏ j : Fin m, ‖hessenbergGivensSin H j‖ := by
  have hflex := isFlexibleArnoldi_iff.mp h
  rw [fgmresUpdate_def, h.norm_linearResidual_eq hres₀ (fgmresCoeff H β),
    norm_smul_single_sub_fgmresCoeff_eq_of_isUpperTrapezoidal
      (hessenbergGivensQ_mem_unitaryGroup H)
      (hessenbergGivensQ_mul_eq H ▸ hessenbergGivensR_isUpperTrapezoidal hflex.2.1)
      (hessenbergGivensQ_mul_eq H ▸ hRtop) β,
    norm_hessenbergGivensQ_last_zero_eq_prod]

/-- **Exact identification of the trailing Givens sine with `Submodule.vecSubspaceSin`**: for a
`(k + 1)`-step flexible Arnoldi decomposition `A * Z = V * H` with invertible
`(hessenbergGivensR H).topSquare` and nonzero `k`-th prefix residual `r_k ≠ 0`,
`‖hessenbergGivensSin H (Fin.last k)‖ =`
`(LinearMap.range (A * Z).toEuclideanLin).vecSubspaceSin r_k`. -/
theorem IsFlexibleArnoldi.norm_hessenbergGivensSin_last_eq_vecSubspaceSin {A : Matrix I I 𝕜}
    {k : ℕ} {Z : Matrix I (Fin (k + 1)) 𝕜} {V : Matrix I (Fin (k + 2)) 𝕜}
    {H : Matrix (Fin (k + 1 + 1)) (Fin (k + 1)) 𝕜} (h : A.IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hRtop : IsUnit (hessenbergGivensR H).topSquare)
    (hrk :
      A.linearResidual b
        (fgmresUpdate x₀ (Z.submatrix id (Fin.castLE (Nat.le_succ k)))
          (H.submatrix (Fin.castLE (Nat.succ_le_succ (Nat.le_succ k)))
            (Fin.castLE (Nat.le_succ k))) β) ≠ 0) :
    let Zk := Z.submatrix id (Fin.castLE (Nat.le_succ k))
    let Hk := H.submatrix (Fin.castLE (Nat.succ_le_succ (Nat.le_succ k)))
      (Fin.castLE (Nat.le_succ k))
    let rk := A.linearResidual b (fgmresUpdate x₀ Zk Hk β)
    ‖hessenbergGivensSin H (Fin.last k)‖ =
      Submodule.vecSubspaceSin (LinearMap.range (A * Z).toEuclideanLin) rk := by
  intro Zk Hk rk
  have hflex := isFlexibleArnoldi_iff.mp h
  have hkm : k ≤ k + 1 := Nat.le_succ k
  have hk_flex : A.IsFlexibleArnoldi Zk
      (V.submatrix id (Fin.castLE (Nat.succ_le_succ hkm))) Hk := h.prefix hkm
  have hk_flex' := isFlexibleArnoldi_iff.mp hk_flex
  have hres₀_k : b - A.toEuclideanLin x₀ =
      β • (V.submatrix id (Fin.castLE (Nat.succ_le_succ hkm))).toEuclideanLin
        (EuclideanSpace.single 0 1) := by
    have hV0 : (V.submatrix id (Fin.castLE (Nat.succ_le_succ hkm))).toEuclideanLin
        (EuclideanSpace.single 0 1) = V.toEuclideanLin (EuclideanSpace.single 0 1) := by
      apply WithLp.ofLp_injective 2; ext i
      simp [toLpLin_apply, EuclideanSpace.single]
    rwa [hV0]
  have hRk_diag_ne : ∀ j : Fin k, (hessenbergGivensR Hk).topSquare j j ≠ 0 := by
    intro j
    have hdet : IsUnit (hessenbergGivensR H).topSquare.det :=
      (hessenbergGivensR H).topSquare.isUnit_iff_isUnit_det.mp hRtop
    rw [Matrix.det_of_isUpperTriangular (hessenbergGivensR_topSquare_isUpperTriangular hflex.2.1),
      isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hdet
    have hne := hdet (Fin.castLE hkm j) (Finset.mem_univ _)
    have hdiag_eq : (hessenbergGivensR Hk).topSquare j j =
        (hessenbergGivensR H).topSquare (Fin.castLE hkm j) (Fin.castLE hkm j) := by
      simp only [topSquare_apply, hessenbergGivensR_def]
      have hpref := hessenbergGivensMat_prefix hkm H (Fin.last k) j.castSucc j
      let lk : Fin (k + 1) := Fin.last k
      have hlk_succ : lk.succ = Fin.last (k + 1) := Fin.ext (by simp [lk])
      have hlk_cast : lk.castSucc = Fin.castLE (Nat.succ_le_succ hkm) (Fin.last k) :=
        Fin.ext (by simp [lk])
      have hrow : (Fin.castLE hkm j).castSucc = Fin.castLE (Nat.succ_le_succ hkm) j.castSucc := rfl
      have hne1 : (Fin.castLE hkm j).castSucc ≠ lk.castSucc := by
        intro h; have hval := congr_arg Fin.val h; simp [lk] at hval; omega
      have hne2 : (Fin.castLE hkm j).castSucc ≠ lk.succ := by
        intro h; have hval := congr_arg Fin.val h; simp [lk] at hval; omega
      rw [← hlk_succ, hessenbergGivensMat_succ, hessenbergGivensRot,
        givensMatrix_mul_apply lk.castSucc lk.succ (Fin.castSucc_lt_succ (i := lk)).ne
          (hessenbergGivensCos H lk) (hessenbergGivensSin H lk)
          (hessenbergGivensMat H lk.castSucc) (Fin.castLE hkm j).castSucc (Fin.castLE hkm j),
        ite_eq_right hne1, ite_eq_right hne2, hlk_cast, hrow]
      exact hpref
    rwa [hdiag_eq]
  have hRk_top : IsUnit (hessenbergGivensR Hk).topSquare := by
    rw [Matrix.isUnit_iff_isUnit_det,
      Matrix.det_of_isUpperTriangular
        (hessenbergGivensR_topSquare_isUpperTriangular hk_flex'.2.1),
      isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun j _ ↦ hRk_diag_ne j
  have hnorm_k : ‖rk‖ = ‖β‖ * ∏ j : Fin k, ‖hessenbergGivensSin H j.castSucc‖ := by
    rw [hk_flex.norm_linearResidual_fgmresUpdate_eq_prod hres₀_k hRk_top]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [hessenbergGivensSin_prefix hkm H j]
      rfl
  have hnorm_succ : ‖A.linearResidual b (fgmresUpdate x₀ Z H β)‖ =
      ‖hessenbergGivensSin H (Fin.last k)‖ * ‖rk‖ := by
    rw [h.norm_linearResidual_fgmresUpdate_eq_prod hres₀ hRtop, Fin.prod_univ_castSucc, hnorm_k]
    ring
  have hW_le :
      LinearMap.range (A * Zk).toEuclideanLin ≤ LinearMap.range (A * Z).toEuclideanLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨WithLp.toLp 2 (fun j : Fin (k + 1) ↦
      if hj : (j : ℕ) < k then u.ofLp ⟨j.val, hj⟩ else 0), ?_⟩
    apply WithLp.ofLp_injective 2; ext i
    simp only [toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_toLp, Matrix.mul_apply, Zk,
      Matrix.submatrix_apply, id_eq]
    rw [Fin.sum_univ_castSucc]
    have hlast_zero : (∑ j : I, A i j * Z j (Fin.last k)) *
        (if hj : ((Fin.last k : Fin (k + 1)) : ℕ) < k then
          u.ofLp ⟨(Fin.last k : Fin (k + 1)).val, hj⟩ else 0) = 0 := by simp
    rw [hlast_zero, add_zero]
    exact (Finset.sum_congr rfl fun r _ ↦ by
      have hr : ((r.castSucc : Fin (k + 1)) : ℕ) < k := r.isLt
      rw [dite_eq_left hr]
      rfl).symm
  have hproj_k : rk = (b - A.toEuclideanLin x₀) -
      (LinearMap.range (A * Zk).toEuclideanLin).starProjection (b - A.toEuclideanLin x₀) :=
    hk_flex.linearResidual_fgmresUpdate_eq_sub_starProjection hres₀_k
  have hproj_succ : A.linearResidual b (fgmresUpdate x₀ Z H β) = (b - A.toEuclideanLin x₀) -
      (LinearMap.range (A * Z).toEuclideanLin).starProjection (b - A.toEuclideanLin x₀) :=
    h.linearResidual_fgmresUpdate_eq_sub_starProjection hres₀
  have hnorm_angle : ‖A.linearResidual b (fgmresUpdate x₀ Z H β)‖ =
      Submodule.vecSubspaceSin (LinearMap.range (A * Z).toEuclideanLin) rk * ‖rk‖ := by
    rw [hproj_succ, hproj_k,
      ← Submodule.sub_starProjection_sub_starProjection_eq_sub hW_le (b - A.toEuclideanLin x₀),
      Submodule.norm_sub_starProjection_eq_vecSubspaceSin_mul_norm]
  have hrk_pos : 0 < ‖rk‖ := norm_pos_iff.mpr hrk
  exact mul_right_cancel₀ hrk_pos.ne' (hnorm_succ.symm.trans hnorm_angle)

end FGMRESResidualBridge

end Matrix
