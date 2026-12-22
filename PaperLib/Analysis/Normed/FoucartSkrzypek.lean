module

public import PaperLib.Analysis.Normed.ComplexMaximalProjection
public import PaperLib.Analysis.BanachLocalTheory.WeightedSeidel

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Foucart–Skrzypek Variational Characterization over `ℝ` and `ℂ` (`RCLike`)

This module generalizes the Chalmers–Lewicki / Foucart–Skrzypek variational characterization of the
maximal relative projection constant `NormedSpace.maxRelProjConstOf 𝕜 m N` (`λ_𝕜(m, N)`) from `ℝ`
to any scalar field `𝕜` with `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), proved entirely under
standard Lean axioms.

## Main declarations

- `Matrix.parsevalGramAbsSum`, `Matrix.parsevalGramAbsSum_def`,
  `Matrix.parsevalGramAbsSum_zero_left`, `Matrix.parsevalGramAbsSum_zero_right`,
  `Matrix.parsevalGramAbsSum_neg_left`, `Matrix.parsevalGramAbsSum_neg_right`,
  `Matrix.parsevalGramAbsSum_nonneg`, `Matrix.parsevalGramAbsSum_real_eq_gramAbsSum_transpose`:
  the Parseval-frame Gram absolute sum `∑ i, ∑ j, t i * t j * ‖(Uᴴ * U) i j‖` for
  `U : Matrix m N 𝕜` and `t : N → ℝ`, its basic algebraic properties, and its exact identification
  with `Matrix.gramAbsSum Uᵀ t` over `ℝ`.
- `Matrix.parsevalGramAbsSum_le_maxRelProjConstOf`: upper bound
  `Matrix.parsevalGramAbsSum U t ≤ NormedSpace.maxRelProjConstOf 𝕜 m N` for every row-orthonormal
  matrix `U * Uᴴ = 1` and feasible weight `t`.
- `NormedSpace.exists_parseval_feasibleWeight_attaining_maxRelProjConstOf`,
  `NormedSpace.isGreatest_parsevalGramAbsSum_maxRelProjConstOf`,
  `NormedSpace.maxRelProjConstOf_eq_sSup_parsevalGramAbsSum`: attainment, greatest-element
  characterization, and supremum identity equating `maxRelProjConstOf 𝕜 m N` to the maximum of
  `Matrix.parsevalGramAbsSum U t` over `U * Uᴴ = 1` and `Matrix.IsFeasibleWeight t`.
- `Matrix.parsevalGramAbsSum_one`, `NormedSpace.maxRelProjConstOf_complex_one_two_witness`,
  `NormedSpace.parsevalGramAbsSum_two_three_four_thirds_witness`: concrete evaluations and
  non-degenerate witnesses over `ℂ` and general `[RCLike 𝕜]`.

## References

* Beata Deregowska, Barbara Lewandowska, *From Sidelnikov-Welch bounds to projection constants*,
  arXiv:2609.29422 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

universe u

/-! ### 1. Parseval Gram absolute sum and basic properties -/

namespace Matrix

/-- The **Parseval Gram absolute sum** `∑ i, ∑ j, t i * t j * ‖(Uᴴ * U) i j‖` associated with a
matrix `U : Matrix m N 𝕜` over `[RCLike 𝕜]` and a real weight vector `t : N → ℝ`. -/
noncomputable def parsevalGramAbsSum {𝕜 : Type u} [RCLike 𝕜] {m N : Type*} [Fintype m] [Fintype N]
    (U : Matrix m N 𝕜) (t : N → ℝ) : ℝ :=
  ∑ i : N, ∑ j : N, t i * t j * ‖(Uᴴ * U) i j‖

/-- Definitional expansion of `Matrix.parsevalGramAbsSum`. -/
theorem parsevalGramAbsSum_def {𝕜 : Type u} [RCLike 𝕜] {m N : Type*} [Fintype m] [Fintype N]
    (U : Matrix m N 𝕜) (t : N → ℝ) :
    parsevalGramAbsSum U t = ∑ i : N, ∑ j : N, t i * t j * ‖(Uᴴ * U) i j‖ := by
  rfl

/-- Evaluating `Matrix.parsevalGramAbsSum` at the zero matrix yields `0`. -/
@[simp]
theorem parsevalGramAbsSum_zero_left {𝕜 : Type u} [RCLike 𝕜] {m N : Type*} [Fintype m] [Fintype N]
    (t : N → ℝ) : parsevalGramAbsSum (0 : Matrix m N 𝕜) t = 0 := by
  simp [parsevalGramAbsSum_def]

/-- Evaluating `Matrix.parsevalGramAbsSum` at the zero weight vector yields `0`. -/
@[simp]
theorem parsevalGramAbsSum_zero_right {𝕜 : Type u} [RCLike 𝕜] {m N : Type*} [Fintype m]
    [Fintype N] (U : Matrix m N 𝕜) : parsevalGramAbsSum U 0 = 0 := by
  simp [parsevalGramAbsSum_def]

/-- Sign invariance of `Matrix.parsevalGramAbsSum` under negation of `U`. -/
@[simp]
theorem parsevalGramAbsSum_neg_left {𝕜 : Type u} [RCLike 𝕜] {m N : Type*} [Fintype m] [Fintype N]
    (U : Matrix m N 𝕜) (t : N → ℝ) : parsevalGramAbsSum (-U) t = parsevalGramAbsSum U t := by
  simp [parsevalGramAbsSum_def]

/-- Sign invariance of `Matrix.parsevalGramAbsSum` under negation of `t`. -/
@[simp]
theorem parsevalGramAbsSum_neg_right {𝕜 : Type u} [RCLike 𝕜] {m N : Type*} [Fintype m] [Fintype N]
    (U : Matrix m N 𝕜) (t : N → ℝ) : parsevalGramAbsSum U (-t) = parsevalGramAbsSum U t := by
  simp [parsevalGramAbsSum_def]

/-- Nonnegativity of `Matrix.parsevalGramAbsSum` for nonnegative weight vectors. -/
theorem parsevalGramAbsSum_nonneg {𝕜 : Type u} [RCLike 𝕜] {m N : Type*} [Fintype m] [Fintype N]
    (U : Matrix m N 𝕜) {t : N → ℝ} (ht : ∀ i, 0 ≤ t i) : 0 ≤ parsevalGramAbsSum U t :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (ht i) (ht j)) (norm_nonneg _)

/-- Bridge lemma: over `ℝ`, `Matrix.parsevalGramAbsSum U t` agrees with
`Matrix.gramAbsSum Uᵀ t`. -/
theorem parsevalGramAbsSum_real_eq_gramAbsSum_transpose {m N : Type*} [Fintype m] [Fintype N]
    (U : Matrix m N ℝ) (t : N → ℝ) : parsevalGramAbsSum U t = gramAbsSum Uᵀ t := by
  rw [parsevalGramAbsSum_def, gramAbsSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mul_apply]; rfl

/-- Concrete identity evaluation: for the identity matrix `1 : Matrix (Fin m) (Fin m) 𝕜` and any
feasible weight `t`, `Matrix.parsevalGramAbsSum 1 t = 1`. -/
theorem parsevalGramAbsSum_one {𝕜 : Type u} [RCLike 𝕜] {m : ℕ} {t : Fin m → ℝ}
    (ht : IsFeasibleWeight t) : parsevalGramAbsSum (1 : Matrix (Fin m) (Fin m) 𝕜) t = 1 := by
  rw [parsevalGramAbsSum_def, Matrix.conjTranspose_one, Matrix.one_mul]
  calc ∑ i : Fin m, ∑ j : Fin m, t i * t j * ‖(1 : Matrix (Fin m) (Fin m) 𝕜) i j‖
      = ∑ i : Fin m, t i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [sq]
    _ = 1 := ht.sum_sq

end Matrix

/-! ### 2. Private helpers for `[RCLike 𝕜]` linear algebra, Ky Fan, and Hahn–Banach -/

section FoucartSkrzypekHelpers

private lemma isHermitian_diagonal_ofReal {𝕜 : Type u} [RCLike 𝕜] {ι : Type*} [DecidableEq ι]
    (w : ι → ℝ) : (Matrix.diagonal fun i ↦ (w i : 𝕜)).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma isHermitian_weighted_phase {𝕜 : Type u} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Φ : Matrix ι ι 𝕜} (hΦ : Φ.IsHermitian) (w : ι → ℝ) :
    (Matrix.diagonal (fun i ↦ (w i : 𝕜)) * Φ *
      Matrix.diagonal (fun i ↦ (w i : 𝕜))).IsHermitian := by
  have hD := isHermitian_diagonal_ofReal (𝕜 := 𝕜) w
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, hD.eq, hΦ.eq, Matrix.mul_assoc]

private lemma piLp_top_norm_le_iff_rclike {𝕜 : Type u} [RCLike 𝕜] {N : ℕ}
    {x : PiLp ∞ (fun _ : Fin N ↦ 𝕜)} {c : ℝ} (hc : 0 ≤ c) :
    ‖x‖ ≤ c ↔ ∀ i : Fin N, ‖x.ofLp i‖ ≤ c := by
  refine ⟨fun hx i ↦ (PiLp.norm_apply_le x i).trans hx, fun h ↦ ?_⟩
  rw [PiLp.norm_eq_ciSup]
  rcases isEmpty_or_nonempty (Fin N) with _ | _
  · simp [hc]
  · exact ciSup_le h

private lemma mulVec_injective_of_conjTranspose_mul_eq_one {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    {A : Matrix (Fin N) (Fin m) 𝕜} (hA : Aᴴ * A = 1) : Function.Injective A.mulVec := by
  intro c₁ c₂ hc
  calc c₁ = (Aᴴ * A) *ᵥ c₁ := by rw [hA, Matrix.one_mulVec]
    _ = Aᴴ *ᵥ (A *ᵥ c₁) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = Aᴴ *ᵥ (A *ᵥ c₂) := by rw [hc]
    _ = (Aᴴ * A) *ᵥ c₂ := Matrix.mulVec_mulVec _ _ _
    _ = c₂ := by rw [hA, Matrix.one_mulVec]

private def subspaceOfMatrixRCLike {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    (A : Matrix (Fin N) (Fin m) 𝕜) : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)) :=
  LinearMap.range ((WithLp.linearEquiv ∞ 𝕜 (Fin N → 𝕜)).symm.toLinearMap ∘ₗ A.mulVecLin)

private lemma mem_subspaceOfMatrixRCLike_iff {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    {A : Matrix (Fin N) (Fin m) 𝕜} {y : PiLp ∞ (fun _ : Fin N ↦ 𝕜)} :
    y ∈ subspaceOfMatrixRCLike A ↔ ∃ c : Fin m → 𝕜, WithLp.toLp ∞ (A *ᵥ c) = y :=
  Iff.rfl

private lemma finrank_subspaceOfMatrixRCLike {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    {A : Matrix (Fin N) (Fin m) 𝕜} (hA : Function.Injective A.mulVec) :
    Module.finrank 𝕜 (subspaceOfMatrixRCLike A) = m := by
  let T_lin : (Fin m → 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜) :=
    (WithLp.linearEquiv ∞ 𝕜 (Fin N → 𝕜)).symm.toLinearMap ∘ₗ A.mulVecLin
  have hT_inj : Function.Injective T_lin :=
    (WithLp.linearEquiv ∞ 𝕜 (Fin N → 𝕜)).symm.injective.comp hA
  rw [show subspaceOfMatrixRCLike A = LinearMap.range T_lin from rfl,
    (LinearEquiv.ofInjective T_lin hT_inj).symm.finrank_eq, Module.finrank_fin_fun]

private lemma exists_orthonormal_subspaceOfMatrixRCLike_eq {𝕜 : Type u} [RCLike 𝕜] {m N : ℕ}
    (Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜))) (hY : Module.finrank 𝕜 Y = m) :
    ∃ A : Matrix (Fin N) (Fin m) 𝕜, Aᴴ * A = 1 ∧ subspaceOfMatrixRCLike A = Y := by
  let e : PiLp ∞ (fun _ : Fin N ↦ 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    (WithLp.linearEquiv ∞ 𝕜 (Fin N → 𝕜)).trans (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm
  let Y₂ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N)) := Y.map e.toLinearMap
  have hdim₂ : Module.finrank 𝕜 Y₂ = m := by
    rw [← hY]; exact (e.submoduleMap Y).symm.finrank_eq
  let b := (stdOrthonormalBasis 𝕜 Y₂).reindex (finCongr hdim₂)
  let A : Matrix (Fin N) (Fin m) 𝕜 := Matrix.of fun i k ↦ (b k : EuclideanSpace 𝕜 (Fin N)).ofLp i
  have hA : Aᴴ * A = 1 := by
    ext a b'
    have h := (orthonormal_iff_ite.mp b.orthonormal) a b'
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
    rw [RCLike.inner_apply, mul_comm]; rfl
  refine ⟨A, hA, ?_⟩
  ext y
  rw [mem_subspaceOfMatrixRCLike_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases Submodule.sum_mem Y₂ (fun k _ ↦ Submodule.smul_mem Y₂ (c k)
        (b k).property) with ⟨z, hz, hz_eq⟩
    have hez : e z = ∑ k : Fin m, c k • (b k : EuclideanSpace 𝕜 (Fin N)) := hz_eq
    have hz_val : z = WithLp.toLp ∞ (A *ᵥ c) := e.injective <| by
      rw [hez]; ext i
      change (∑ k : Fin m, c k • (b k : EuclideanSpace 𝕜 (Fin N))).ofLp i = (A *ᵥ c) i
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, A,
        Matrix.of_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rwa [← hz_val]
  · intro hy
    let y₂ : Y₂ := ⟨e y, Submodule.mem_map_of_mem hy⟩
    refine ⟨fun k ↦ b.repr y₂ k, e.injective ?_⟩
    have hsum : (∑ k : Fin m, b.repr y₂ k • (b k : EuclideanSpace 𝕜 (Fin N))) = e y := by
      have h0 := congrArg Subtype.val (b.sum_repr' y₂)
      simpa only [Submodule.coe_sum, SetLike.val_smul, ← OrthonormalBasis.repr_apply_apply] using h0
    rw [← hsum]; ext i
    change (A *ᵥ fun k ↦ b.repr y₂ k) i =
      (∑ k : Fin m, b.repr y₂ k • (b k : EuclideanSpace 𝕜 (Fin N))).ofLp i
    rw [WithLp.ofLp_sum, Matrix.mulVec, dotProduct]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma retraction_opNorm_le_sup_rowNorm_rclike {𝕜 : Type u} [RCLike 𝕜] {N : ℕ}
    (hN : 1 ≤ N) {Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜))} (P : Matrix (Fin N) (Fin N) 𝕜)
    (P_op : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] Y)
    (hPop : ∀ x, (P_op x : PiLp ∞ (fun _ : Fin N ↦ 𝕜)) = WithLp.toLp ∞ (P *ᵥ x.ofLp)) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    ‖P_op‖ ≤ Finset.univ.sup' hne fun i : Fin N ↦ ∑ j : Fin N, ‖P i j‖ := by
  intro hne
  have hsup_nn : 0 ≤ Finset.univ.sup' hne (fun i : Fin N ↦ ∑ j : Fin N, ‖P i j‖) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hN⟩) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hsup_nn fun x ↦ ?_
  rw [show ‖P_op x‖ = ‖(P_op x : PiLp ∞ (fun _ : Fin N ↦ 𝕜))‖ from rfl, hPop x,
    piLp_top_norm_le_iff_rclike (mul_nonneg hsup_nn (norm_nonneg x))]
  intro i
  calc ‖(P *ᵥ x.ofLp) i‖ = ‖∑ j : Fin N, P i j * x.ofLp j‖ := rfl
    _ ≤ ∑ j : Fin N, ‖P i j * x.ofLp j‖ := norm_sum_le _ _
    _ = ∑ j : Fin N, ‖P i j‖ * ‖x.ofLp j‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    _ ≤ (∑ j : Fin N, ‖P i j‖) * ‖x‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
    _ ≤ (Finset.univ.sup' hne fun k : Fin N ↦ ∑ j : Fin N, ‖P k j‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun k : Fin N ↦ ∑ j : Fin N, ‖P k j‖) (Finset.mem_univ i))
          (norm_nonneg x)

private lemma retraction_matrix_of_injective_rclike {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    {A : Matrix (Fin N) (Fin m) 𝕜} (hA : Function.Injective A.mulVec)
    (P : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] subspaceOfMatrixRCLike A)
    (hP : ∀ y : subspaceOfMatrixRCLike A, P y = y) :
    ∃ B : Matrix (Fin N) (Fin m) 𝕜,
      Bᴴ * A = 1 ∧ (∀ i : Fin N, ∑ j : Fin N, ‖(A * Bᴴ) i j‖ ≤ ‖P‖) := by
  let T_lin : (Fin m → 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜) :=
    (WithLp.linearEquiv ∞ 𝕜 (Fin N → 𝕜)).symm.toLinearMap ∘ₗ A.mulVecLin
  have hT_inj : Function.Injective T_lin :=
    (WithLp.linearEquiv ∞ 𝕜 (Fin N → 𝕜)).symm.injective.comp hA
  let eY : (Fin m → 𝕜) ≃ₗ[𝕜] subspaceOfMatrixRCLike A := LinearEquiv.ofInjective T_lin hT_inj
  let eVec : Fin N → PiLp ∞ (fun _ : Fin N ↦ 𝕜) := fun j ↦ WithLp.toLp ∞ (Pi.single j 1)
  let B : Matrix (Fin N) (Fin m) 𝕜 := Matrix.of fun j k ↦ star ((eY.symm (P (eVec j))) k)
  have hBH_apply (k : Fin m) (j : Fin N) : Bᴴ k j = (eY.symm (P (eVec j))) k := by
    simp [B, Matrix.conjTranspose_apply]
  have heY_B (j : Fin N) :
      (eY (fun k ↦ Bᴴ k j) : PiLp ∞ (fun _ : Fin N ↦ 𝕜)) = P (eVec j) := by
    have hcol : (fun k ↦ Bᴴ k j) = eY.symm (P (eVec j)) := funext fun k ↦ hBH_apply k j
    rw [hcol, eY.apply_symm_apply]
  have hP_entry (i j : Fin N) :
      ((P (eVec j) : subspaceOfMatrixRCLike A) : PiLp ∞ (fun _ : Fin N ↦ 𝕜)).ofLp i =
        (A * Bᴴ) i j := by
    have hrow := congrArg (fun z : PiLp ∞ (fun _ : Fin N ↦ 𝕜) ↦ z.ofLp i) (heY_B j)
    change (A *ᵥ fun k ↦ Bᴴ k j) i = _ at hrow
    rw [← hrow]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine ⟨B, ?_, fun i ↦ ?_⟩
  · ext k a
    have hc : ∀ c : Fin m → 𝕜, ∑ j : Fin N, (A *ᵥ c) j • (fun r ↦ Bᴴ r j) = c := by
      intro c
      have hec : (eY c : PiLp ∞ (fun _ : Fin N ↦ 𝕜)) = ∑ j : Fin N, (A *ᵥ c) j • eVec j := by
        ext i
        change (A *ᵥ c) i = (∑ j : Fin N, (A *ᵥ c) j • eVec j).ofLp i
        rw [WithLp.ofLp_sum]; simp [eVec, Finset.sum_apply, Pi.single_apply]
      calc ∑ j : Fin N, (A *ᵥ c) j • (fun r ↦ Bᴴ r j)
          = ∑ j : Fin N, (A *ᵥ c) j • eY.symm (P (eVec j)) :=
            Finset.sum_congr rfl fun j _ ↦ by congr 1; exact funext fun r ↦ hBH_apply r j
        _ = eY.symm (P (∑ j : Fin N, (A *ᵥ c) j • eVec j)) := by simp only [map_sum, map_smul]
        _ = c := by rw [← hec, hP (eY c), eY.symm_apply_apply]
    have hca := congrFun (hc (Pi.single a 1)) k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hca
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc ∑ j : Fin N, Bᴴ k j * A j a = ∑ j : Fin N, A j a * Bᴴ k j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = if k = a then 1 else 0 := by rw [hca]
  · classical
    let s : Fin N → 𝕜 := fun j ↦
      if (A * Bᴴ) i j = 0 then 0 else ((‖(A * Bᴴ) i j‖ : ℝ) : 𝕜)⁻¹ * star ((A * Bᴴ) i j)
    let v : PiLp ∞ (fun _ : Fin N ↦ 𝕜) := WithLp.toLp ∞ s
    have hv_norm : ‖v‖ ≤ 1 := (piLp_top_norm_le_iff_rclike zero_le_one).mpr fun j ↦ by
      dsimp [v, s]; split_ifs with h0
      · simp
      · have hpos : 0 < ‖(A * Bᴴ) i j‖ := norm_pos_iff.mpr h0
        rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, RCLike.norm_conj,
          inv_mul_cancel₀ hpos.ne']
    have hv_sum : v = ∑ j : Fin N, s j • eVec j := by
      ext j; change s j = (∑ l : Fin N, s l • eVec l).ofLp j
      rw [WithLp.ofLp_sum]; simp [eVec, Finset.sum_apply, Pi.single_apply]
    have hPv_entry :
        ((P v : subspaceOfMatrixRCLike A) : PiLp ∞ (fun _ : Fin N ↦ 𝕜)).ofLp i =
          ((∑ j : Fin N, ‖(A * Bᴴ) i j‖ : ℝ) : 𝕜) := by
      have h1 : ((P v : subspaceOfMatrixRCLike A) : PiLp ∞ (fun _ : Fin N ↦ 𝕜)) =
          ∑ j : Fin N, s j •
            ((P (eVec j) : subspaceOfMatrixRCLike A) : PiLp ∞ (fun _ : Fin N ↦ 𝕜)) := by
        rw [hv_sum, map_sum]; simp only [map_smul, Submodule.coe_sum, SetLike.val_smul]
      have h2 : ((P v : subspaceOfMatrixRCLike A) : PiLp ∞ (fun _ : Fin N ↦ 𝕜)).ofLp i =
          ∑ j : Fin N, s j * (A * Bᴴ) i j := by
        rw [congrArg (fun z : PiLp ∞ (fun _ : Fin N ↦ 𝕜) ↦ z.ofLp i) h1, WithLp.ofLp_sum,
          Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hP_entry]
      rw [h2, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [s]; split_ifs with h0
      · simp [h0]
      · have hpos : 0 < ‖(A * Bᴴ) i j‖ := norm_pos_iff.mpr h0
        rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_inv,
          ← RCLike.ofReal_mul]
        congr 1; field_simp [hpos.ne']
    have hle_Pv :
        ‖((P v : subspaceOfMatrixRCLike A) : PiLp ∞ (fun _ : Fin N ↦ 𝕜)).ofLp i‖ ≤ ‖P‖ :=
      calc ‖((P v : subspaceOfMatrixRCLike A) : PiLp ∞ (fun _ : Fin N ↦ 𝕜)).ofLp i‖
          ≤ ‖P v‖ := PiLp.norm_apply_le _ i
        _ ≤ ‖P‖ * ‖v‖ := P.le_opNorm v
        _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg P)
        _ = ‖P‖ := mul_one _
    rw [hPv_entry, RCLike.norm_ofReal,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hle_Pv
    exact hle_Pv

private lemma sum_filter_lt_eq_sum_fin_rclike {N m : ℕ} (hmN : m ≤ N) (f : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m), f j =
      ∑ i : Fin m, f (Fin.castLE hmN i) :=
  (Finset.sum_bij (fun (i : Fin m) _ ↦ Fin.castLE hmN i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hmN h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma trace_row_orthonormal_mul_le_sum_eigenvalues₀ {𝕜 : Type u} [RCLike 𝕜] {m N : ℕ}
    (hmN : m ≤ N) {M : Matrix (Fin N) (Fin N) 𝕜} (hM : M.IsHermitian)
    {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1) :
    RCLike.re (U * M * Uᴴ).trace ≤
      ∑ i : Fin m, hM.eigenvalues₀ (Fin.castLE (by simpa only [Fintype.card_fin] using hmN) i) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  let v : Fin m → EuclideanSpace 𝕜 (Fin N) := fun k ↦ WithLp.toLp 2 (Uᴴ.col k)
  have hv : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]; intro a b; rw [PiLp.inner_apply]
    have hab := congrFun (congrFun hU a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at hab
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hab
    rw [RCLike.inner_apply, mul_comm]; simp [v, Matrix.col_apply, Matrix.conjTranspose_apply]
  have hle := hT.sum_re_inner_apply_self_le_sum_eigenvalues finrank_euclideanSpace hv
  have hlhs : RCLike.re (U * M * Uᴴ).trace =
      ∑ k : Fin m, RCLike.re ⟪M.toEuclideanLin (v k), v k⟫_𝕜 := by
    rw [Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hT (v k) (v k), PiLp.inner_apply]; congr 1
    have hMv (a : Fin N) : (M.toEuclideanLin (v k)).ofLp a = ∑ b : Fin N, M a b * star (U k b) := by
      change (M *ᵥ Uᴴ.col k) a = _
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.conjTranspose_apply]
    simp only [Matrix.diag_apply, Matrix.mul_apply, RCLike.inner_apply, hMv, v, Matrix.col_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← RCLike.star_def, star_star]; ring
  have hrhs :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin N)) ↦
          (j : ℕ) < Fintype.card (Fin m)),
        hT.eigenvalues finrank_euclideanSpace j =
      ∑ i : Fin m, hM.eigenvalues₀ (Fin.castLE (by simpa only [Fintype.card_fin] using hmN) i) := by
    have hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
    simp_rw [hcard]
    exact sum_filter_lt_eq_sum_fin_rclike (by simpa only [Fintype.card_fin] using hmN)
      (hT.eigenvalues finrank_euclideanSpace)
  rw [hlhs, ← hrhs]; exact hle

private lemma weighted_hermitian_sum_eigenvalues₀_le_maxRelProjConstOf_of_pos {𝕜 : Type u}
    [RCLike 𝕜] {m N : ℕ} (hmN : m ≤ N) {Φ : Matrix (Fin N) (Fin N) 𝕜} (hΦ : Φ.IsHermitian)
    (hΦ_le : ∀ i j : Fin N, ‖Φ i j‖ ≤ 1) {w : Fin N → ℝ} (hw : IsFeasibleWeight w)
    (hw_pos : ∀ i : Fin N, 0 < w i) :
    ∑ i : Fin m, (isHermitian_weighted_phase hΦ w).eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hmN) i) ≤
      NormedSpace.maxRelProjConstOf 𝕜 m N := by
  let M : Matrix (Fin N) (Fin N) 𝕜 :=
    Matrix.diagonal (fun i ↦ (w i : 𝕜)) * Φ * Matrix.diagonal (fun i ↦ (w i : 𝕜))
  have hM : M.IsHermitian := isHermitian_weighted_phase hΦ w
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  let eb := hT.eigenvectorBasis finrank_euclideanSpace
  let hmN' : m ≤ Fintype.card (Fin N) := by simpa only [Fintype.card_fin] using hmN
  let V₀ : Matrix (Fin N) (Fin m) 𝕜 := Matrix.of fun a i ↦ (eb (Fin.castLE hmN' i)).ofLp a
  let H : Matrix (Fin m) (Fin m) 𝕜 :=
    Matrix.diagonal fun i : Fin m ↦ (hM.eigenvalues₀ (Fin.castLE hmN' i) : 𝕜)
  have hV₀_orth : V₀ᴴ * V₀ = 1 := by
    ext a b
    have h := (orthonormal_iff_ite.mp eb.orthonormal) (Fin.castLE hmN' a) (Fin.castLE hmN' b)
    rw [PiLp.inner_apply] at h
    simp only [(Fin.castLE_injective hmN').eq_iff] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
    rw [RCLike.inner_apply, mul_comm]; rfl
  have hMV₀ : M * V₀ = V₀ * H := by
    ext a i
    have heig := congrArg (fun z : EuclideanSpace 𝕜 (Fin N) ↦ z.ofLp a)
      (hT.apply_eigenvectorBasis finrank_euclideanSpace (Fin.castLE hmN' i))
    change (M *ᵥ fun b ↦ (eb (Fin.castLE hmN' i)).ofLp b) a =
      (hM.eigenvalues₀ (Fin.castLE hmN' i) : 𝕜) * (eb (Fin.castLE hmN' i)).ofLp a at heig
    rw [Matrix.mul_diagonal]
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, V₀, H, Matrix.of_apply,
      Matrix.diagonal_apply_eq, mul_comm] using heig
  let D : Matrix (Fin N) (Fin N) 𝕜 := Matrix.diagonal fun i ↦ (w i : 𝕜)
  let Dinv : Matrix (Fin N) (Fin N) 𝕜 := Matrix.diagonal fun i ↦ (((w i)⁻¹ : ℝ) : 𝕜)
  have hD_Dinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ (hw_pos i).ne', RCLike.ofReal_one]
    · simp [hij]
  have hDinv_D : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ (hw_pos i).ne', RCLike.ofReal_one]
    · simp [hij]
  let A : Matrix (Fin N) (Fin m) 𝕜 := Dinv * V₀
  have hDA : D * A = V₀ := by rw [← Matrix.mul_assoc, hD_Dinv, Matrix.one_mul]
  have hA_inj : Function.Injective A.mulVec := fun c₁ c₂ hc ↦
    mulVec_injective_of_conjTranspose_mul_eq_one hV₀_orth
      (by rw [← hDA, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_mulVec])
  let Y := subspaceOfMatrixRCLike A
  have hdimY : Module.finrank 𝕜 Y = m := finrank_subspaceOfMatrixRCLike hA_inj
  have hH_tr_val : RCLike.re H.trace = ∑ i : Fin m, hM.eigenvalues₀ (Fin.castLE hmN' i) := by
    simp [H, Matrix.trace]
  have hH_le : ∀ P : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] Y,
      (∀ y : Y, P y = y) → RCLike.re H.trace ≤ ‖P‖ := by
    intro P hP
    obtain ⟨B, hBA, hrow_norm⟩ := retraction_matrix_of_injective_rclike hA_inj P hP
    have hH_eq :
        H = Bᴴ * (Φ * Matrix.diagonal (fun i : Fin N ↦ ((w i ^ 2 : ℝ) : 𝕜)) * A) := by
      have h1 : Dinv * (M * V₀) =
          Φ * Matrix.diagonal (fun i : Fin N ↦ ((w i ^ 2 : ℝ) : 𝕜)) * A := by
        dsimp only [M]; rw [← hDA]
        calc Dinv * (D * Φ * D * (D * A))
            = (Dinv * D) * Φ * (D * D) * A := by simp only [Matrix.mul_assoc]
          _ = Φ * Matrix.diagonal (fun i : Fin N ↦ ((w i ^ 2 : ℝ) : 𝕜)) * A := by
              rw [hDinv_D, Matrix.one_mul]; congr 2; rw [Matrix.diagonal_mul_diagonal]
              ext i j; by_cases hij : i = j
              · subst hij; simp [sq, RCLike.ofReal_mul]
              · simp [hij]
      rw [hMV₀, ← Matrix.mul_assoc] at h1
      calc H = (Bᴴ * A) * H := by rw [hBA, Matrix.one_mul]
        _ = Bᴴ * (A * H) := Matrix.mul_assoc _ _ _
        _ = Bᴴ * (Φ * Matrix.diagonal (fun i : Fin N ↦ ((w i ^ 2 : ℝ) : 𝕜)) * A) := by rw [h1]
    have hH_tr : H.trace =
        ∑ j : Fin N, ((w j ^ 2 : ℝ) : 𝕜) * ∑ i : Fin N, Φ i j * (A * Bᴴ) j i := by
      rw [hH_eq, Matrix.trace_mul_comm Bᴴ, Matrix.mul_assoc (Φ * _)]
      calc ((Φ * Matrix.diagonal fun i : Fin N ↦ ((w i ^ 2 : ℝ) : 𝕜)) * (A * Bᴴ)).trace
          = ∑ i : Fin N, ∑ j : Fin N,
              (Φ * Matrix.diagonal fun k : Fin N ↦ ((w k ^ 2 : ℝ) : 𝕜)) i j * (A * Bᴴ) j i := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        _ = ∑ j : Fin N, ((w j ^ 2 : ℝ) : 𝕜) * ∑ i : Fin N, Φ i j * (A * Bᴴ) j i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_diagonal]; ring
    rw [hH_tr, map_sum]
    calc ∑ j : Fin N, RCLike.re (((w j ^ 2 : ℝ) : 𝕜) * ∑ i : Fin N, Φ i j * (A * Bᴴ) j i)
        = ∑ j : Fin N, w j ^ 2 * ∑ i : Fin N, RCLike.re (Φ i j * (A * Bᴴ) j i) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.re_ofReal_mul, map_sum]
      _ ≤ ∑ j : Fin N, w j ^ 2 * ∑ i : Fin N, ‖(A * Bᴴ) j i‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦
              (RCLike.re_le_norm _).trans <| by
                rw [norm_mul]
                exact (mul_le_mul_of_nonneg_right (hΦ_le i j) (norm_nonneg _)).trans_eq (one_mul _))
            (sq_nonneg _)
      _ ≤ ∑ j : Fin N, w j ^ 2 * ‖P‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hrow_norm j) (sq_nonneg _)
      _ = ‖P‖ := by rw [← Finset.sum_mul, hw.sum_sq, one_mul]
  have hH_rel : ENNReal.ofReal (RCLike.re H.trace) ≤ Y.relativeProjectionConstant := by
    rw [Submodule.le_relativeProjectionConstant_iff]
    intro P hP; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hH_le P hP)
  have hY_fin : Y.relativeProjectionConstant ≠ ⊤ :=
    (Y.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top).ne
  have hH_real : RCLike.re H.trace ≤ Y.relativeProjectionConstant.toReal := by
    rcases le_or_gt (RCLike.re H.trace) 0 with hle0 | hgt0
    · exact hle0.trans ENNReal.toReal_nonneg
    · have h := ENNReal.toReal_mono hY_fin hH_rel
      rwa [ENNReal.toReal_ofReal hgt0.le] at h
  exact hH_tr_val ▸ hH_real.trans (Y.relativeProjectionConstant_toReal_le_maxRelProjConstOf hdimY)

private lemma continuous_weighted_hermitian_sum_eigenvalues₀ {𝕜 : Type u} [RCLike 𝕜] {m N : ℕ}
    (hmN : m ≤ N) {Φ : Matrix (Fin N) (Fin N) 𝕜} (hΦ : Φ.IsHermitian)
    (hΦ_le : ∀ i j : Fin N, ‖Φ i j‖ ≤ 1) :
    Continuous fun w : Fin N → ℝ ↦
      ∑ i : Fin m, (isHermitian_weighted_phase hΦ w).eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hmN) i) := by
  refine continuous_finsetSum Finset.univ fun k _ ↦ Metric.continuous_iff.mpr fun w ε hε ↦ ?_
  set B : ℝ := ‖w‖ + 1
  have hB_pos : 0 < B := by positivity
  set δ : ℝ := min 1 (ε / (2 * ((N : ℝ) + 1) * B))
  refine ⟨δ, lt_min one_pos (div_pos hε (by positivity)), fun w' hw' ↦ ?_⟩
  rw [dist_eq_norm] at hw'; rw [Real.dist_eq]
  have hdiff : ∀ i j : Fin N,
      ‖(Matrix.diagonal (fun l ↦ (w' l : 𝕜)) * Φ * Matrix.diagonal (fun l ↦ (w' l : 𝕜))) i j -
        (Matrix.diagonal (fun l ↦ (w l : 𝕜)) * Φ * Matrix.diagonal (fun l ↦ (w l : 𝕜))) i j‖ ≤
        (2 * B) * δ := fun i j ↦ by
    have hwi : |w i| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i
    have hw'j : |w' j| ≤ B := by
      have hj1 : |w' j - w j| ≤ 1 :=
        (norm_le_pi_norm (w' - w) j).trans (hw'.le.trans (min_le_left _ _))
      have hj2 : |w j| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j
      have hj3 : |w' j| ≤ |w' j - w j| + |w j| := by simpa using abs_add_le (w' j - w j) (w j)
      linarith
    have hdi : |w' i - w i| < δ := (norm_le_pi_norm (w' - w) i).trans_lt hw'
    have hdj : |w' j - w j| < δ := (norm_le_pi_norm (w' - w) j).trans_lt hw'
    have hentry :
        (Matrix.diagonal (fun l ↦ (w' l : 𝕜)) * Φ * Matrix.diagonal (fun l ↦ (w' l : 𝕜))) i j -
          (Matrix.diagonal (fun l ↦ (w l : 𝕜)) * Φ * Matrix.diagonal (fun l ↦ (w l : 𝕜))) i j =
        (((w' i * w' j - w i * w j : ℝ) : 𝕜)) * Φ i j := by
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, RCLike.ofReal_sub, RCLike.ofReal_mul]
      ring
    rw [hentry, norm_mul, RCLike.norm_ofReal]
    have hprod : |w' i * w' j - w i * w j| ≤ 2 * B * δ := by
      rw [show w' i * w' j - w i * w j = (w' i - w i) * w' j + w i * (w' j - w j) by ring]
      calc |(w' i - w i) * w' j + w i * (w' j - w j)|
          ≤ |w' i - w i| * |w' j| + |w i| * |w' j - w j| := by
            simpa only [abs_mul] using abs_add_le ((w' i - w i) * w' j) (w i * (w' j - w j))
        _ ≤ δ * B + B * δ := by gcongr; exact hwi.trans (by linarith)
        _ = 2 * B * δ := by ring
    exact (mul_le_mul hprod (hΦ_le i j) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hweyl := (isHermitian_weighted_phase hΦ w').abs_eigenvalues₀_sub_le_of_entry_le
    (isHermitian_weighted_phase hΦ w) hdiff
    (Fin.castLE (by simpa only [Fintype.card_fin] using hmN) k)
  have hδ_le : δ ≤ ε / (2 * ((N : ℝ) + 1) * B) := min_le_right _ _
  have hpos_rhs : 0 < 2 * B * (ε / (2 * ((N : ℝ) + 1) * B)) := by positivity
  calc |(isHermitian_weighted_phase hΦ w').eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using hmN) k) -
        (isHermitian_weighted_phase hΦ w).eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using hmN) k)|
      ≤ (N : ℝ) * (2 * B * δ) := by simpa only [Fintype.card_fin] using hweyl
    _ < ((N : ℝ) + 1) * (2 * B * (ε / (2 * ((N : ℝ) + 1) * B))) := by
        nlinarith [mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ 2 * B)]
    _ = ε := by field_simp

private lemma weighted_hermitian_sum_eigenvalues₀_le_maxRelProjConstOf {𝕜 : Type u} [RCLike 𝕜]
    {m N : ℕ} (hmN : m ≤ N) {Φ : Matrix (Fin N) (Fin N) 𝕜} (hΦ : Φ.IsHermitian)
    (hΦ_le : ∀ i j : Fin N, ‖Φ i j‖ ≤ 1) {w : Fin N → ℝ} (hw : IsFeasibleWeight w) :
    ∑ i : Fin m, (isHermitian_weighted_phase hΦ w).eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using hmN) i) ≤
      NormedSpace.maxRelProjConstOf 𝕜 m N := by
  let u : ℕ → Fin N → ℝ := fun k i ↦ w i + 1 / ((k : ℝ) + 1)
  let nu : ℕ → ℝ := fun k ↦ √(u k ⬝ᵥ u k)
  let wk : ℕ → Fin N → ℝ := fun k i ↦ (nu k)⁻¹ * u k i
  have hnu_pos : ∀ k : ℕ, 0 < nu k := fun k ↦ Real.sqrt_pos.mpr <| zero_lt_one.trans_le <| by
    rw [← hw.dotProduct_self]
    exact Finset.sum_le_sum fun i _ ↦ by
      have := hw.nonneg i; have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      dsimp [u]; nlinarith
  have hwk_feas : ∀ k : ℕ, IsFeasibleWeight (wk k) := fun k ↦ by
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr (hnu_pos k).le)
      (add_nonneg (hw.nonneg i) (by positivity)), ?_⟩
    simp only [wk, dotProduct]
    have hsq : ∑ i : Fin N, u k i * u k i = nu k * nu k :=
      (Real.mul_self_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)).symm
    have hmul : ∑ i : Fin N, (nu k)⁻¹ * u k i * ((nu k)⁻¹ * u k i) =
        (nu k)⁻¹ * (nu k)⁻¹ * ∑ i : Fin N, u k i * u k i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, hsq]; have hne : nu k ≠ 0 := (hnu_pos k).ne'; field_simp
  have hwk_pos : ∀ k : ℕ, ∀ i : Fin N, 0 < wk k i := fun k i ↦ by
    have hinv : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact mul_pos (inv_pos.mpr (hnu_pos k)) (by linarith [hw.nonneg i])
  have hu_tend : Tendsto u atTop (𝓝 w) := tendsto_pi_nhds.mpr fun i ↦ by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := w i)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hnu_tend : Tendsto nu atTop (𝓝 1) := by
    have hdot_cont : Continuous fun v : Fin N → ℝ ↦ v ⬝ᵥ v := by simp only [dotProduct]; fun_prop
    have hdot : Tendsto (fun k ↦ u k ⬝ᵥ u k) atTop (𝓝 (w ⬝ᵥ w)) :=
      hdot_cont.continuousAt.tendsto.comp hu_tend
    rw [hw.dotProduct_self] at hdot
    simpa only [nu, Real.sqrt_one] using hdot.sqrt
  have hwk_tend : Tendsto wk atTop (𝓝 w) := tendsto_pi_nhds.mpr fun i ↦ by
    simpa only [inv_one, one_mul] using
      (hnu_tend.inv₀ one_ne_zero).mul (tendsto_pi_nhds.mp hu_tend i)
  have hcont := (continuous_weighted_hermitian_sum_eigenvalues₀ hmN hΦ hΦ_le).continuousAt (x := w)
  exact le_of_tendsto (hcont.tendsto.comp hwk_tend) (Eventually.of_forall fun k ↦
    weighted_hermitian_sum_eigenvalues₀_le_maxRelProjConstOf_of_pos hmN hΦ hΦ_le
      (hwk_feas k) (hwk_pos k))

private lemma isCompact_parsevalSet {𝕜 : Type u} [RCLike 𝕜] (m N : ℕ) :
    IsCompact {U : Matrix (Fin m) (Fin N) 𝕜 | U * Uᴴ = 1} := by
  have hsub : {U : Matrix (Fin m) (Fin N) 𝕜 | U * Uᴴ = 1} ⊆
      Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin N ↦
        Metric.closedBall (0 : 𝕜) 1 := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hii : (U * Uᴴ) i i = 1 := by rw [hU]; simp
    have hsum_sq : ∑ k : Fin N, ‖U i k‖ ^ 2 = 1 := by
      have hre := congrArg (RCLike.re (K := 𝕜)) hii
      rw [Matrix.mul_apply, map_sum, RCLike.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
        RCLike.ofReal_re]
    have hsq_le : ‖U i j‖ ^ 2 ≤ 1 :=
      hsum_sq ▸ Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U i k‖) (Finset.mem_univ j)
    nlinarith [norm_nonneg (U i j)]
  have hclosed : IsClosed {U : Matrix (Fin m) (Fin N) 𝕜 | U * Uᴴ = 1} := by
    rw [show {U : Matrix (Fin m) (Fin N) 𝕜 | U * Uᴴ = 1} =
        ⋂ i : Fin m, ⋂ j : Fin m,
          (fun U : Matrix (Fin m) (Fin N) 𝕜 ↦ ∑ k : Fin N, U i k * star (U j k)) ⁻¹'
            {(1 : Matrix (Fin m) (Fin m) 𝕜) i j} by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h i j ↦ by
          simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun h i) j,
        fun h ↦ by ext i j; simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h i j⟩]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_singleton.preimage ?_
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    have hci : Continuous fun U : Matrix (Fin m) (Fin N) 𝕜 ↦ U i k :=
      (continuous_apply k).comp (continuous_apply i)
    have hcj : Continuous fun U : Matrix (Fin m) (Fin N) 𝕜 ↦ star (U j k) :=
      continuous_star.comp ((continuous_apply k).comp (continuous_apply j))
    exact hci.mul hcj
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_closedBall (0 : 𝕜) 1).of_isClosed_subset hclosed hsub

private lemma exists_parsevalMatrix {𝕜 : Type u} [RCLike 𝕜] {m N : ℕ} (hmN : m ≤ N) :
    ∃ U : Matrix (Fin m) (Fin N) 𝕜, U * Uᴴ = 1 := by
  let U : Matrix (Fin m) (Fin N) 𝕜 := Matrix.of fun i j ↦ if Fin.castLE hmN i = j then 1 else 0
  refine ⟨U, ?_⟩
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Fin.castLE hmN a)
    (fun j _ hj ↦ by simp [U, Ne.symm hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases hab : a = b
  · subst hab; simp [U]
  · have hne : Fin.castLE hmN b ≠ Fin.castLE hmN a :=
      fun h ↦ hab ((Fin.castLE_injective hmN h).symm)
    simp [U, hab, hne]

private lemma continuous_parsevalGramAbsSum {𝕜 : Type u} [RCLike 𝕜] (m N : ℕ) :
    Continuous fun p : Matrix (Fin m) (Fin N) 𝕜 × (Fin N → ℝ) ↦
      Matrix.parsevalGramAbsSum p.1 p.2 := by
  simp_rw [Matrix.parsevalGramAbsSum_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have ht1 : Continuous fun p : Matrix (Fin m) (Fin N) 𝕜 × (Fin N → ℝ) ↦ p.2 i :=
    (continuous_apply i).comp continuous_snd
  have ht2 : Continuous fun p : Matrix (Fin m) (Fin N) 𝕜 × (Fin N → ℝ) ↦ p.2 j :=
    (continuous_apply j).comp continuous_snd
  have hgram : Continuous fun p : Matrix (Fin m) (Fin N) 𝕜 × (Fin N → ℝ) ↦
      ‖(p.1ᴴ * p.1) i j‖ :=
    (continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_star.comp ((continuous_apply i).comp
        ((continuous_apply k).comp continuous_fst))).mul
        ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst))).norm
  exact (ht1.mul ht2).mul hgram

private lemma exists_max_parsevalGramAbsSum_aux {𝕜 : Type u} [RCLike 𝕜] {m N : ℕ}
    (hN : 1 ≤ N) (hmN : m ≤ N) :
    ∃ (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ),
      U * Uᴴ = 1 ∧ IsFeasibleWeight t ∧
      ∀ (U' : Matrix (Fin m) (Fin N) 𝕜) (t' : Fin N → ℝ),
        U' * U'ᴴ = 1 → IsFeasibleWeight t' →
        parsevalGramAbsSum U' t' ≤ parsevalGramAbsSum U t := by
  let S : Set (Matrix (Fin m) (Fin N) 𝕜 × (Fin N → ℝ)) :=
    {U : Matrix (Fin m) (Fin N) 𝕜 | U * Uᴴ = 1} ×ˢ {t : Fin N → ℝ | IsFeasibleWeight t}
  have hS_comp : IsCompact S :=
    (isCompact_parsevalSet m N).prod (isCompact_isFeasibleWeight (Fin N))
  obtain ⟨U₀, hU₀⟩ := exists_parsevalMatrix (𝕜 := 𝕜) hmN
  have hS_ne : S.Nonempty :=
    ⟨(U₀, Pi.single (⟨0, hN⟩ : Fin N) 1), ⟨hU₀, isFeasibleWeight_single (⟨0, hN⟩ : Fin N)⟩⟩
  obtain ⟨⟨U, t⟩, ⟨hU, ht⟩, hmax⟩ :=
    hS_comp.exists_isMaxOn hS_ne (continuous_parsevalGramAbsSum m N).continuousOn
  exact ⟨U, t, hU, ht, fun U' t' hU' ht' ↦ @hmax (U', t') ⟨hU', ht'⟩⟩

private lemma exists_cholesky_like_rclike_of_injective {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    {D : Matrix (Fin N) (Fin N) 𝕜} {A : Matrix (Fin N) (Fin m) 𝕜}
    (hDA_inj : Function.Injective (D * A).mulVec) :
    ∃ (U' : Matrix (Fin N) (Fin m) 𝕜) (R Rinv : Matrix (Fin m) (Fin m) 𝕜),
      U'ᴴ * U' = 1 ∧ R * Rinv = 1 ∧ Rinv * R = 1 ∧ D * A = U' * R ∧ U' = D * A * Rinv := by
  let S : Matrix (Fin m) (Fin m) 𝕜 := (D * A)ᴴ * (D * A)
  have hH : S.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self (D * A)
  have heig_pos_val : ∀ i : Fin m, 0 < hH.eigenvalues i := fun i ↦ by
    let v : EuclideanSpace 𝕜 (Fin m) := hH.eigenvectorBasis i
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have h1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      simp [h0] at h1
    have hDAv_ne : (D * A) *ᵥ v.ofLp ≠ 0 := fun h0 ↦ hv_ne <| by
      have hinj := hDA_inj (h0.trans (Matrix.mulVec_zero _).symm)
      ext j; exact congrFun hinj j
    have hinner : ((hH.eigenvalues i : ℝ) : 𝕜) =
        ((∑ a : Fin N, ‖((D * A) *ᵥ v.ofLp) a‖ ^ 2 : ℝ) : 𝕜) := by
      have h1 : ⟪v, S.toEuclideanLin v⟫_𝕜 = ((hH.eigenvalues i : ℝ) : 𝕜) := by
        have heig : S *ᵥ v.ofLp = (hH.eigenvalues i : 𝕜) • v.ofLp := by
          simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hH.mulVec_eigenvectorBasis i
        have h2 : S.toEuclideanLin v = (hH.eigenvalues i : 𝕜) • v := by
          ext j; exact congrFun heig j
        rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 i]
        simp
      rw [← h1, PiLp.inner_apply, RCLike.ofReal_sum]
      have hSv (j : Fin m) : (S.toEuclideanLin v).ofLp j =
          ∑ a : Fin N, star ((D * A) a j) * ((D * A) *ᵥ v.ofLp) a := by
        change (((D * A)ᴴ * (D * A)) *ᵥ v.ofLp) j = _
        rw [← Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      calc ∑ j : Fin m, ⟪v.ofLp j, (S.toEuclideanLin v).ofLp j⟫_𝕜
          = ∑ j : Fin m, ∑ a : Fin N,
              star (v.ofLp j) * star ((D * A) a j) * ((D * A) *ᵥ v.ofLp) a :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hSv j, RCLike.inner_apply, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ by rw [RCLike.star_def]; ring
        _ = ∑ a : Fin N, star (((D * A) *ᵥ v.ofLp) a) * ((D * A) *ᵥ v.ofLp) a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_mul]; congr 1
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
            exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
        _ = ∑ a : Fin N, ((‖((D * A) *ᵥ v.ofLp) a‖ ^ 2 : ℝ) : 𝕜) :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
    have heq : hH.eigenvalues i = ∑ a : Fin N, ‖((D * A) *ᵥ v.ofLp) a‖ ^ 2 := by
      exact_mod_cast hinner
    rw [heq]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hDAv_ne
    exact Finset.sum_pos' (fun b _ ↦ sq_nonneg _)
      ⟨a, Finset.mem_univ a, sq_pos_of_pos (norm_pos_iff.mpr ha)⟩
  let Q : Matrix (Fin m) (Fin m) 𝕜 := hH.eigenvectorUnitary
  have hstar : (↑(star hH.eigenvectorUnitary) : Matrix (Fin m) (Fin m) 𝕜) = Qᴴ := by
    simp [Q, star_eq_conjTranspose]
  have hQ_mul : Q * Qᴴ = 1 := hstar ▸ Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hQ_hmul : Qᴴ * Q = 1 := hstar ▸ Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : S = Q * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : 𝕜)) * Qᴴ := by
    simpa only [Q, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hH.spectral_theorem
  have heig_pos : ∀ i : Fin m, 0 < Real.sqrt (hH.eigenvalues i) :=
    fun i ↦ Real.sqrt_pos.mpr (heig_pos_val i)
  let R : Matrix (Fin m) (Fin m) 𝕜 :=
    Q * Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : 𝕜)) * Qᴴ
  let Rinv : Matrix (Fin m) (Fin m) 𝕜 :=
    Q * Matrix.diagonal (fun i ↦ (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : 𝕜)) * Qᴴ
  have hconj_mul (f g : Fin m → 𝕜) :
      (Q * Matrix.diagonal f * Qᴴ) * (Q * Matrix.diagonal g * Qᴴ) =
        Q * Matrix.diagonal (fun i ↦ f i * g i) * Qᴴ := by
    calc (Q * Matrix.diagonal f * Qᴴ) * (Q * Matrix.diagonal g * Qᴴ)
        = Q * (Matrix.diagonal f * (Qᴴ * Q) * Matrix.diagonal g) * Qᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i ↦ f i * g i) * Qᴴ := by
          rw [hQ_hmul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have hRRinv : R * Rinv = 1 := by
    rw [hconj_mul]
    have hd : Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : 𝕜) *
        (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : 𝕜)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ (heig_pos i).ne', RCLike.ofReal_one]
      · simp [hij]
    rw [hd, Matrix.mul_one, hQ_mul]
  have hRinvR : Rinv * R = 1 := by
    rw [hconj_mul]
    have hd : Matrix.diagonal (fun i ↦ (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : 𝕜) *
        (Real.sqrt (hH.eigenvalues i) : 𝕜)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ (heig_pos i).ne', RCLike.ofReal_one]
      · simp [hij]
    rw [hd, Matrix.mul_one, hQ_mul]
  have hRsq : R * R = S := by
    rw [hconj_mul]
    refine Eq.trans ?_ hspec.symm
    congr 2; ext i j; by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← RCLike.ofReal_mul,
        Real.mul_self_sqrt (heig_pos_val i).le]
    · simp [hij]
  have hRinvH : Rinvᴴ = Rinv := by
    have hdiagH := isHermitian_diagonal_ofReal (𝕜 := 𝕜) fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹
    simp only [Rinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiagH.eq,
      Matrix.mul_assoc]
  let U' : Matrix (Fin N) (Fin m) 𝕜 := D * A * Rinv
  have hU' : U'ᴴ * U' = 1 := by
    calc U'ᴴ * U' = Rinvᴴ * S * Rinv := by
          simp only [U', S, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Rinv * R) * (R * Rinv) := by rw [hRinvH, ← hRsq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRinvR, hRRinv, Matrix.one_mul]
  have hDA_eq : D * A = U' * R := by
    rw [show U' * R = (D * A) * (Rinv * R) from Matrix.mul_assoc _ _ _, hRinvR, Matrix.mul_one]
  exact ⟨U', R, Rinv, hU', hRRinv, hRinvR, hDA_eq, rfl⟩

private lemma exists_positive_dual_factorization_rclike {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin m) 𝕜} (hA : Aᴴ * A = 1)
    {ε α : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hα : α < (1 - ε) * (subspaceOfMatrixRCLike A).relativeProjectionConstant.toReal) :
    ∃ (p : Fin N → ℝ) (Q : Matrix (Fin N) (Fin N) 𝕜) (H : Matrix (Fin m) (Fin m) 𝕜),
      (∀ i : Fin N, ε / N ≤ p i) ∧ (∑ i : Fin N, p i = 1) ∧
      (∀ i j : Fin N, ‖Q i j‖ ≤ p i) ∧ Qᴴ * A = A * H ∧ α ≤ RCLike.re H.trace := by
  let Sε : Set ((Fin N → ℝ) × (Fin N × Fin N → 𝕜)) :=
    {pQ | (∀ i : Fin N, ε / N ≤ pQ.1 i) ∧ ∑ i : Fin N, pQ.1 i = 1 ∧
      ∀ i j : Fin N, ‖pQ.2 (i, j)‖ ≤ pQ.1 i}
  have hSε_comp : IsCompact Sε := by
    have hsub : Sε ⊆ Metric.closedBall (0 : (Fin N → ℝ) × (Fin N × Fin N → 𝕜)) 1 := by
      rintro ⟨p, Q⟩ ⟨hp_ge, hp_sum, hQ_le⟩
      have hp_nn : ∀ i : Fin N, 0 ≤ p i :=
        fun i ↦ (div_nonneg hε_pos.le (by positivity)).trans (hp_ge i)
      have hp_le1 : ∀ i : Fin N, p i ≤ 1 := fun i ↦
        hp_sum ▸ Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_univ i)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hp_nn i)]; exact hp_le1 i,
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ij ↦ (hQ_le ij.1 ij.2).trans (hp_le1 ij.1)⟩
    have hclosed : IsClosed Sε := by
      rw [show Sε = (⋂ i : Fin N, (fun pQ : (Fin N → ℝ) × (Fin N × Fin N → 𝕜) ↦ pQ.1 i) ⁻¹'
            Set.Ici (ε / N)) ∩
          ((fun pQ : (Fin N → ℝ) × (Fin N × Fin N → 𝕜) ↦ ∑ i : Fin N, pQ.1 i) ⁻¹' {1}) ∩
          (⋂ i : Fin N, ⋂ j : Fin N, {pQ : (Fin N → ℝ) × (Fin N × Fin N → 𝕜) |
            ‖pQ.2 (i, j)‖ ≤ pQ.1 i}) by ext ⟨p, Q⟩; simp [Sε, Set.mem_iInter, and_assoc]]
      exact ((isClosed_iInter fun i ↦ isClosed_Ici.preimage (by fun_prop)).inter
        (isClosed_singleton.preimage (by fun_prop))).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le (by fun_prop) (by fun_prop))
    have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
    exact isCompact_closedBall _ 1 |>.of_isClosed_subset hclosed hsub
  have hSε_conv : Convex ℝ Sε := by
    rintro ⟨p₁, Q₁⟩ ⟨h1p, h1s, h1q⟩ ⟨p₂, Q₂⟩ ⟨h2p, h2s, h2q⟩ a b ha hb hab
    refine ⟨fun i ↦ ?_, ?_, fun i j ↦ ?_⟩
    · calc ε / N = a * (ε / N) + b * (ε / N) := by rw [← add_mul, hab, one_mul]
        _ ≤ a * p₁ i + b * p₂ i := add_le_add (mul_le_mul_of_nonneg_left (h1p i) ha)
            (mul_le_mul_of_nonneg_left (h2p i) hb)
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, h1s, h2s, mul_one, hab]
    · calc ‖a • Q₁ (i, j) + b • Q₂ (i, j)‖
          ≤ a * ‖Q₁ (i, j)‖ + b * ‖Q₂ (i, j)‖ := (norm_add_le _ _).trans_eq <| by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * p₁ i + b * p₂ i := add_le_add (mul_le_mul_of_nonneg_left (h1q i j) ha)
            (mul_le_mul_of_nonneg_left (h2q i j) hb)
  let matOf : (Fin N × Fin N → 𝕜) → Matrix (Fin N) (Fin N) 𝕜 :=
    fun q ↦ Matrix.of (Function.curry q)
  have matOf_add (q₁ q₂ : Fin N × Fin N → 𝕜) : matOf (q₁ + q₂) = matOf q₁ + matOf q₂ := by
    ext i j; rfl
  have matOf_rsmul (r : ℝ) (q : Fin N × Fin N → 𝕜) : matOf (r • q) = (r : 𝕜) • matOf q := by
    ext i j; exact RCLike.real_smul_eq_coe_mul r (q (i, j))
  let fMap : ((Fin N → ℝ) × (Fin N × Fin N → 𝕜)) →ₗ[ℝ] (Fin N × Fin m → 𝕜) × ℝ :=
    { toFun := fun pQ ↦
        (Function.uncurry ((matOf pQ.2)ᴴ * A), RCLike.re (Aᴴ * (matOf pQ.2)ᴴ * A).trace)
      map_add' := fun x y ↦ by
        ext p
        · change Function.uncurry ((matOf (x.2 + y.2))ᴴ * A) p =
            Function.uncurry ((matOf x.2)ᴴ * A) p + Function.uncurry ((matOf y.2)ᴴ * A) p
          rw [matOf_add, Matrix.conjTranspose_add, Matrix.add_mul]; rfl
        · change RCLike.re (Aᴴ * (matOf (x.2 + y.2))ᴴ * A).trace =
            RCLike.re (Aᴴ * (matOf x.2)ᴴ * A).trace + RCLike.re (Aᴴ * (matOf y.2)ᴴ * A).trace
          rw [matOf_add, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul,
            Matrix.trace_add, map_add]
      map_smul' := fun r x ↦ by
        ext p
        · change Function.uncurry ((matOf (r • x.2))ᴴ * A) p =
            r • Function.uncurry ((matOf x.2)ᴴ * A) p
          rw [matOf_rsmul, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
            Matrix.smul_mul]
          exact (RCLike.real_smul_eq_coe_mul r _).symm
        · change RCLike.re (Aᴴ * (matOf (r • x.2))ᴴ * A).trace =
            r * RCLike.re (Aᴴ * (matOf x.2)ᴴ * A).trace
          rw [matOf_rsmul, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            RCLike.re_ofReal_mul] }
  let K : Set ((Fin N × Fin m → 𝕜) × ℝ) := fMap '' Sε
  have hK_conv : Convex ℝ K := hSε_conv.linear_image fMap
  have hK_comp : IsCompact K := hSε_comp.image fMap.continuous_of_finiteDimensional
  let R_lin : Matrix (Fin m) (Fin m) 𝕜 →ₗ[ℝ] (Fin N × Fin m → 𝕜) :=
    { toFun := fun H ↦ Function.uncurry (A * H)
      map_add' := fun H₁ H₂ ↦ by ext ⟨i, k⟩; simp [Function.uncurry, Matrix.mul_add]
      map_smul' := fun r H ↦ by
        ext ⟨i, k⟩
        have hrH : r • H = (r : 𝕜) • H := by ext a b; exact RCLike.real_smul_eq_coe_mul r (H a b)
        change (A * (r • H)) i k = r • (A * H) i k
        rw [hrH, Matrix.mul_smul]; exact (RCLike.real_smul_eq_coe_mul r _).symm }
  let R_sub : Submodule ℝ (Fin N × Fin m → 𝕜) := LinearMap.range R_lin
  let C : Set ((Fin N × Fin m → 𝕜) × ℝ) := (R_sub : Set _) ×ˢ Set.Ici α
  have hC_conv : Convex ℝ C := R_sub.convex.prod (convex_Ici α)
  have hC_closed : IsClosed C := R_sub.isClosed_of_finiteDimensional.prod isClosed_Ici
  have hp0_mem : ((fun _ : Fin N ↦ (N : ℝ)⁻¹), (0 : Fin N × Fin N → 𝕜)) ∈ Sε := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    refine ⟨fun _ ↦ ?_, by simp [hN_pos.ne'], fun _ _ ↦ by simp [inv_nonneg.mpr hN_pos.le]⟩
    rw [div_le_iff₀ hN_pos, inv_mul_cancel₀ hN_pos.ne']; exact hε_lt.le
  have hzero_K : (0 : (Fin N × Fin m → 𝕜) × ℝ) ∈ K := by
    refine ⟨_, hp0_mem, ?_⟩
    have hmat0 : matOf 0 = 0 := by ext i j; rfl
    change (Function.uncurry ((matOf 0)ᴴ * A), RCLike.re (Aᴴ * (matOf 0)ᴴ * A).trace) = 0
    rw [hmat0]; simp; rfl
  have hKC_inter : (K ∩ C).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h_empty
    obtain ⟨φ, u, v, hu, huv, hv⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_closed h_empty
    have h0_lt_v : 0 < v := by have h0 := hu 0 hzero_K; rw [map_zero] at h0; linarith
    let ψ : (Fin N × Fin m → 𝕜) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ φ (z, 0)
        map_add' := fun z₁ z₂ ↦ by rw [← φ.map_add]; congr 1; ext <;> simp
        map_smul' := fun r z ↦ by rw [← φ.map_smul]; congr 1; ext <;> simp }
    let c : ℝ := φ (0, 1)
    have hφ_eq (z : Fin N × Fin m → 𝕜) (t : ℝ) : φ (z, t) = ψ z + c * t := by
      have hde : (z, t) = (z, 0) + t • (0, 1) := by ext <;> simp
      rw [hde, map_add, map_smul, smul_eq_mul]; dsimp [ψ, c]; ring
    have hc_pos : 0 < c := by
      have h1 := hv (0, max α 1) ⟨R_sub.zero_mem, Set.mem_Ici.mpr (le_max_left α 1)⟩
      rw [hφ_eq, map_zero, zero_add] at h1
      exact pos_of_mul_pos_left (h0_lt_v.trans h1) (zero_lt_one.trans_le (le_max_right α 1)).le
    have hψ_vanish : ∀ H : Matrix (Fin m) (Fin m) 𝕜, ψ (Function.uncurry (A * H)) = 0 := by
      intro H; by_contra hne
      let t : ℝ := (v - c * α - 1) / ψ (Function.uncurry (A * H))
      have h1 := hv (Function.uncurry (A * (t • H)), α) ⟨⟨t • H, rfl⟩, Set.mem_Ici.mpr le_rfl⟩
      have hsmul_u : Function.uncurry (A * (t • H)) = t • Function.uncurry (A * H) := by
        have htH : t • H = (t : 𝕜) • H := by ext a b; exact RCLike.real_smul_eq_coe_mul t (H a b)
        rw [htH, Matrix.mul_smul]; ext ⟨i, k⟩; exact (RCLike.real_smul_eq_coe_mul t _).symm
      rw [hφ_eq, hsmul_u, map_smul, smul_eq_mul] at h1
      have hval : t * ψ (Function.uncurry (A * H)) = v - c * α - 1 := by
        dsimp [t]; field_simp [hne]
      linarith
    let M : Matrix (Fin N) (Fin m) 𝕜 :=
      Matrix.of fun i k ↦
        (c⁻¹ * ψ (Pi.single (i, k) (1 : 𝕜)) : 𝕜) +
          (c⁻¹ * ψ (Pi.single (i, k) (RCLike.I : 𝕜)) : 𝕜) * (RCLike.I : 𝕜)
    have hψ_repr (Z : Matrix (Fin N) (Fin m) 𝕜) :
        c⁻¹ * ψ (Function.uncurry Z) = RCLike.re (Mᴴ * Z).trace := by
      have hZ : Function.uncurry Z =
          ∑ p : Fin N × Fin m,
            (RCLike.re (Z p.1 p.2) • (Pi.single p (1 : 𝕜) : Fin N × Fin m → 𝕜) +
              RCLike.im (Z p.1 p.2) • (Pi.single p (RCLike.I : 𝕜) : Fin N × Fin m → 𝕜)) := by
        ext ⟨i, k⟩
        simp only [Function.uncurry, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          Pi.single_apply, Finset.sum_add_distrib, RCLike.real_smul_eq_coe_mul]
        rw [Finset.sum_eq_single (i, k) (fun p _ hp ↦ by simp [hp.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single (i, k) (fun p _ hp ↦ by simp [hp.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [RCLike.re_add_im]
      rw [hZ, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
      simp only [map_add, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      set x : ℝ := c⁻¹ * ψ (Pi.single (i, k) (1 : 𝕜))
      set y : ℝ := c⁻¹ * ψ (Pi.single (i, k) (RCLike.I : 𝕜))
      set a : ℝ := RCLike.re (Z i k)
      set b : ℝ := RCLike.im (Z i k)
      have hMik : M i k = (x : 𝕜) + (y : 𝕜) * RCLike.I := by
        simp only [M, Matrix.of_apply, x, y, RCLike.ofReal_mul]
      have hZik : Z i k = (a : 𝕜) + (b : 𝕜) * RCLike.I := (RCLike.re_add_im (Z i k)).symm
      rw [hMik, hZik]
      rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
      · have hy0 : y = 0 := by simp [y, hI]
        simp only [hI, hy0, Pi.single_zero, map_zero, mul_zero, add_zero, RCLike.star_def,
          RCLike.conj_ofReal, ← RCLike.ofReal_mul, RCLike.ofReal_re]
        dsimp [x, a]; ring
      · have hprod : star ((x : 𝕜) + (y : 𝕜) * RCLike.I) * ((a : 𝕜) + (b : 𝕜) * RCLike.I) =
            ((x * a + y * b : ℝ) : 𝕜) + ((x * b - y * a : ℝ) : 𝕜) * RCLike.I := by
          simp only [star_add, star_mul, RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_I,
            RCLike.ofReal_add, RCLike.ofReal_sub, RCLike.ofReal_mul]
          linear_combination -(y : 𝕜) * (b : 𝕜) * hI
        rw [hprod, map_add, RCLike.ofReal_re, RCLike.re_ofReal_mul, RCLike.I_re, mul_zero,
          add_zero]
        dsimp [x, y, a, b]; ring
    have htr_single (k l : Fin m) (z : 𝕜) :
        (Mᴴ * (A * Matrix.single l k z)).trace = (Mᴴ * A) k l * z := by
      rw [← Matrix.mul_assoc, Matrix.trace, Finset.sum_eq_single k]
      · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single l
          (fun j _ hj ↦ by simp [hj.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · intro i _ hi
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hMA : Mᴴ * A = 0 := by
      ext k l
      refine RCLike.ext ?_ ?_
      · rw [Matrix.zero_apply, map_zero]
        have h1 := hψ_repr (A * Matrix.single l k (1 : 𝕜))
        rw [hψ_vanish, mul_zero, htr_single, mul_one] at h1
        exact h1.symm
      · rw [Matrix.zero_apply, map_zero]
        rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
        · have hz := (RCLike.re_add_im ((Mᴴ * A) k l)).symm
          rw [hI, mul_zero, add_zero] at hz; rw [hz, RCLike.ofReal_im]
        · have h1 := hψ_repr (A * Matrix.single l k (RCLike.I : 𝕜))
          rw [hψ_vanish, mul_zero, htr_single] at h1
          have hreI : RCLike.re ((Mᴴ * A) k l * RCLike.I) = -RCLike.im ((Mᴴ * A) k l) := by
            conv_lhs => rw [← RCLike.re_add_im ((Mᴴ * A) k l)]
            rw [add_mul, mul_assoc, hI, mul_neg_one, map_add, map_neg, RCLike.ofReal_re,
              RCLike.re_ofReal_mul, RCLike.I_re, mul_zero, zero_add]
          linarith
    let D_L : Matrix (Fin N) (Fin m) 𝕜 := M + A
    have hDLA : D_Lᴴ * A = 1 := by rw [Matrix.conjTranspose_add, Matrix.add_mul, hMA, zero_add, hA]
    let P_mat : Matrix (Fin N) (Fin N) 𝕜 := A * D_Lᴴ
    have hP_proj : P_mat * A = A := by
      rw [show P_mat * A = A * (D_Lᴴ * A) from Matrix.mul_assoc _ _ _, hDLA, Matrix.mul_one]
    let P_lin : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →ₗ[𝕜] subspaceOfMatrixRCLike A :=
      { toFun := fun x ↦ ⟨WithLp.toLp ∞ (P_mat *ᵥ x.ofLp),
          ⟨D_Lᴴ *ᵥ x.ofLp, by
            change WithLp.toLp ∞ (A *ᵥ (D_Lᴴ *ᵥ x.ofLp)) = WithLp.toLp ∞ (P_mat *ᵥ x.ofLp)
            rw [Matrix.mulVec_mulVec]⟩⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (by ext i; simp [Matrix.mulVec_add])
        map_smul' := fun r₁ x ↦ Subtype.ext (by ext i; simp [Matrix.mulVec_smul]) }
    let P_op : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] subspaceOfMatrixRCLike A :=
      ⟨P_lin, P_lin.continuous_of_finiteDimensional⟩
    have hP_ret : ∀ y : subspaceOfMatrixRCLike A, P_op y = y := fun ⟨y, c₀, hc₀⟩ ↦ by
      subst hc₀; apply Subtype.ext
      change WithLp.toLp ∞ (P_mat *ᵥ (A *ᵥ c₀)) = WithLp.toLp ∞ (A *ᵥ c₀)
      rw [Matrix.mulVec_mulVec, hP_proj]
    let rowSum : Fin N → ℝ := fun i ↦ ∑ j : Fin N, ‖P_mat i j‖
    obtain ⟨i₀, -, hi₀_max⟩ :=
      Finset.univ.exists_max_image rowSum ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hP_row : ‖P_op‖ ≤ rowSum i₀ :=
      (retraction_opNorm_le_sup_rowNorm_rclike hN P_mat P_op fun _ ↦ rfl).trans
        (Finset.sup'_le _ _ fun i hi ↦ hi₀_max i hi)
    classical
    let p : Fin N → ℝ := fun i ↦ if i = i₀ then 1 - ε + ε / N else ε / N
    let Qfn : Fin N × Fin N → 𝕜 := fun ij ↦
      if P_mat ij.1 ij.2 = 0 then 0 else ((p ij.1 / ‖P_mat ij.1 ij.2‖ : ℝ) : 𝕜) * P_mat ij.1 ij.2
    let Q : Matrix (Fin N) (Fin N) 𝕜 := matOf Qfn
    have hpQ_mem : (p, Qfn) ∈ Sε := by
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have hp_ge : ∀ i : Fin N, ε / N ≤ p i := fun i ↦ by dsimp [p]; split_ifs <;> linarith
      have hp_sum : ∑ i : Fin N, p i = 1 := by
        have hsplit : p = fun i ↦ (if i = i₀ then (1 - ε : ℝ) else 0) + ε / N := by
          ext i; dsimp [p]; split_ifs <;> ring
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hN_pos.ne']; ring
      refine ⟨hp_ge, hp_sum, fun i j ↦ ?_⟩
      have hpi_nn : 0 ≤ p i := (div_nonneg hε_pos.le hN_pos.le).trans (hp_ge i)
      dsimp [Qfn]; split_ifs with h0
      · simpa using hpi_nn
      · have hpos : 0 < ‖P_mat i j‖ := norm_pos_iff.mpr h0
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg hpi_nn hpos.le),
          div_mul_cancel₀ _ hpos.ne']
    have hupper : RCLike.re (D_Lᴴ * (Qᴴ * A)).trace < α := by
      have hK' : ψ (Function.uncurry (Qᴴ * A)) + c * RCLike.re (Aᴴ * Qᴴ * A).trace < u := by
        simpa only [Q, hφ_eq, fMap, LinearMap.coe_mk, AddHom.coe_mk] using
          hu _ ⟨(p, Qfn), hpQ_mem, rfl⟩
      have h_lhs : c⁻¹ * (ψ (Function.uncurry (Qᴴ * A)) + c * RCLike.re (Aᴴ * Qᴴ * A).trace) =
          RCLike.re (D_Lᴴ * (Qᴴ * A)).trace := by
        rw [mul_add, hψ_repr (Qᴴ * A), ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul,
          Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, map_add, Matrix.mul_assoc Aᴴ]
      have hv_alpha := hv (0, α) ⟨R_sub.zero_mem, Set.mem_Ici.mpr le_rfl⟩
      rw [hφ_eq, map_zero, zero_add] at hv_alpha
      have hdiv := mul_lt_mul_of_pos_left hK' (inv_pos.mpr hc_pos)
      have hu_div : c⁻¹ * u < α :=
        (mul_lt_mul_of_pos_left (huv.trans hv_alpha) (inv_pos.mpr hc_pos)).trans_eq
          (by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul])
      linarith
    have hlower : α < RCLike.re (D_Lᴴ * (Qᴴ * A)).trace := by
      have htr_P : (D_Lᴴ * (Qᴴ * A)).trace =
          ∑ i : Fin N, ∑ j : Fin N, (starRingEnd 𝕜) (Q i j) * P_mat i j := by
        calc (D_Lᴴ * (Qᴴ * A)).trace = (Qᴴ * P_mat).trace := by
              rw [Matrix.trace_mul_comm]; simp only [P_mat, Matrix.mul_assoc]
          _ = ∑ i : Fin N, ∑ j : Fin N, (starRingEnd 𝕜) (Q i j) * P_mat i j := by
              rw [Finset.sum_comm]
              simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hpair (i j : Fin N) :
          (starRingEnd 𝕜) (Q i j) * P_mat i j = ((p i * ‖P_mat i j‖ : ℝ) : 𝕜) := by
        dsimp [Q, matOf, Qfn]; split_ifs with h0
        · simp [h0]
        · have hpos : 0 < ‖P_mat i j‖ := norm_pos_iff.mpr h0
          rw [map_mul, RCLike.conj_ofReal, mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow,
            ← RCLike.ofReal_mul]
          congr 1; field_simp [hpos.ne']
      have htr_re : RCLike.re (D_Lᴴ * (Qᴴ * A)).trace = ∑ i : Fin N, p i * rowSum i := by
        rw [htr_P, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hpair i j, RCLike.ofReal_re]
      have hge_row : p i₀ * rowSum i₀ ≤ RCLike.re (D_Lᴴ * (Qᴴ * A)).trace := by
        rw [htr_re]
        exact Finset.single_le_sum (fun i _ ↦ mul_nonneg
          ((div_nonneg hε_pos.le (by positivity)).trans (hpQ_mem.1 i))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (Finset.mem_univ i₀)
      have hrel_le : (subspaceOfMatrixRCLike A).relativeProjectionConstant.toReal ≤ ‖P_op‖ := by
        have h1 := Submodule.relativeProjectionConstant_le_of_retraction P_op hP_ret
        rw [← ofReal_norm] at h1
        simpa only [ENNReal.toReal_ofReal (norm_nonneg P_op)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      have hpi₀_ge : 1 - ε ≤ p i₀ := by
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
        simp only [p, ↓reduceIte]; linarith [div_nonneg hε_pos.le hN_pos.le]
      have hmul_le : (1 - ε) * (subspaceOfMatrixRCLike A).relativeProjectionConstant.toReal ≤
          p i₀ * rowSum i₀ :=
        mul_le_mul hpi₀_ge (hrel_le.trans hP_row) ENNReal.toReal_nonneg
          ((div_nonneg hε_pos.le (by positivity)).trans (hpQ_mem.1 i₀))
      linarith
    linarith
  obtain ⟨_, ⟨⟨p, Qfn⟩, hpQ, rfl⟩, ⟨⟨H, hH_eq⟩, hH_alpha⟩⟩ := hKC_inter
  have hQA : (matOf Qfn)ᴴ * A = A * H := by ext i k; exact (congrFun hH_eq (i, k)).symm
  have htr : (Aᴴ * (matOf Qfn)ᴴ * A).trace = H.trace := by
    rw [Matrix.mul_assoc Aᴴ, hQA, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  exact ⟨p, matOf Qfn, H, hpQ.1, hpQ.2.1, hpQ.2.2, hQA, htr ▸ hH_alpha⟩

private lemma parsevalGramAbsSum_lower_of_factorization {𝕜 : Type u} [RCLike 𝕜] {N m : ℕ}
    (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin m) 𝕜} (hA : Aᴴ * A = 1)
    {ε : ℝ} (hε_pos : 0 < ε) {p : Fin N → ℝ} (hp_ge : ∀ i : Fin N, ε / N ≤ p i)
    (hp_sum : ∑ i : Fin N, p i = 1) {Q : Matrix (Fin N) (Fin N) 𝕜}
    (hQ_le : ∀ i j : Fin N, ‖Q i j‖ ≤ p i) {H : Matrix (Fin m) (Fin m) 𝕜}
    (hQA : Qᴴ * A = A * H) :
    ∃ (U : Matrix (Fin m) (Fin N) 𝕜) (w : Fin N → ℝ),
      U * Uᴴ = 1 ∧ IsFeasibleWeight w ∧ RCLike.re H.trace ≤ parsevalGramAbsSum U w := by
  have hp_pos : ∀ i : Fin N, 0 < p i := fun i ↦
    lt_of_lt_of_le (div_pos hε_pos (by exact_mod_cast hN)) (hp_ge i)
  let w : Fin N → ℝ := fun i ↦ Real.sqrt (p i)
  have hw_feas : IsFeasibleWeight w := ⟨fun _ ↦ Real.sqrt_nonneg _, by
    simp only [dotProduct, w]
    rw [Finset.sum_congr rfl fun i _ ↦ Real.mul_self_sqrt (hp_pos i).le]; exact hp_sum⟩
  let D : Matrix (Fin N) (Fin N) 𝕜 := Matrix.diagonal fun i ↦ (w i : 𝕜)
  have hDH : Dᴴ = D := (isHermitian_diagonal_ofReal (𝕜 := 𝕜) w).eq
  have hDA_inj : Function.Injective (D * A).mulVec := fun c₁ c₂ hc ↦
    mulVec_injective_of_conjTranspose_mul_eq_one hA <| funext fun i ↦ by
      have hi := congrFun hc i
      simp only [D, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hi
      exact mul_left_cancel₀ (RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp_pos i)).ne') hi
  obtain ⟨U', R, Rinv, hU'_orth, _hRRinv, hRinvR, hDA_eq, rfl⟩ :=
    exists_cholesky_like_rclike_of_injective hDA_inj
  let Cmat : Matrix (Fin N) (Fin N) 𝕜 := Matrix.of fun i j ↦ (((p i)⁻¹ : ℝ) : 𝕜) * Q i j
  have hC_bound : ∀ i j : Fin N, ‖Cmat i j‖ ≤ 1 := fun i j ↦ by
    dsimp [Cmat]
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hp_pos i)),
      inv_mul_le_iff₀ (hp_pos i), mul_one]
    exact hQ_le i j
  have hQ_eq : Q = D * D * Cmat := by
    ext i j
    simp only [D, Cmat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, w,
      ← mul_assoc, ← RCLike.ofReal_mul]
    rw [Real.mul_self_sqrt (hp_pos i).le, mul_inv_cancel₀ (hp_pos i).ne', RCLike.ofReal_one,
      one_mul]
  have hQH : Qᴴ = Cmatᴴ * D * D := by
    rw [hQ_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDH, Matrix.mul_assoc]
  let U : Matrix (Fin m) (Fin N) 𝕜 := (D * A * Rinv)ᴴ
  have hU_parseval : U * Uᴴ = 1 := by
    simpa only [U, Matrix.conjTranspose_conjTranspose] using hU'_orth
  let B : Matrix (Fin N) (Fin N) 𝕜 := D * Cmatᴴ * D
  have htrace_eq : H.trace = (B * (Uᴴ * U)).trace := by
    have h1 : (R * H * Rinv).trace = H.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRinvR, Matrix.one_mul]
    have h2 : (D * A * Rinv)ᴴ * B * (D * A * Rinv) = R * H * Rinv := by
      have hmid : B * (D * A * Rinv) = (D * A * Rinv) * (R * H * Rinv) := by
        calc B * (D * A * Rinv)
            = D * (Cmatᴴ * D * D * A) * Rinv := by simp only [B, Matrix.mul_assoc]
          _ = D * (Qᴴ * A) * Rinv := by rw [← hQH]
          _ = (D * A) * H * Rinv := by rw [hQA]; simp only [Matrix.mul_assoc]
          _ = ((D * A * Rinv) * R) * H * Rinv := by rw [← hDA_eq]
          _ = (D * A * Rinv) * (R * H * Rinv) := by simp only [Matrix.mul_assoc]
      calc (D * A * Rinv)ᴴ * B * (D * A * Rinv)
          = (D * A * Rinv)ᴴ * (B * (D * A * Rinv)) := Matrix.mul_assoc _ _ _
        _ = ((D * A * Rinv)ᴴ * (D * A * Rinv)) * (R * H * Rinv) := by
            rw [hmid, ← Matrix.mul_assoc]
        _ = R * H * Rinv := by rw [hU'_orth, Matrix.one_mul]
    rw [← h1, ← h2, Matrix.mul_assoc (D * A * Rinv)ᴴ, Matrix.trace_mul_comm (D * A * Rinv)ᴴ,
      Matrix.mul_assoc B]
    simp only [U, Matrix.conjTranspose_conjTranspose]
  refine ⟨U, w, hU_parseval, hw_feas, ?_⟩
  rw [htrace_eq, parsevalGramAbsSum_def]
  have hB_entry (i j : Fin N) : B i j = ((w i * w j : ℝ) : 𝕜) * star (Cmat j i) := by
    simp only [B, D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
      RCLike.ofReal_mul]; ring
  have htr_re : RCLike.re (B * (Uᴴ * U)).trace =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * RCLike.re (star (Cmat j i) * (Uᴴ * U) j i) := by
    rw [Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hB_entry i j, mul_assoc, RCLike.re_ofReal_mul]
  rw [htr_re]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hwnn : 0 ≤ w i * w j := mul_nonneg (hw_feas.nonneg i) (hw_feas.nonneg j)
  have hgram_norm : ‖(Uᴴ * U) j i‖ = ‖(Uᴴ * U) i j‖ := by
    have hH : (Uᴴ * U).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self U
    have hji : (Uᴴ * U) j i = star ((Uᴴ * U) i j) := by
      have := congrFun (congrFun hH.eq j) i
      simpa only [Matrix.conjTranspose_apply] using this.symm
    rw [hji, RCLike.star_def, RCLike.norm_conj]
  calc w i * w j * RCLike.re (star (Cmat j i) * (Uᴴ * U) j i)
      ≤ w i * w j * ‖star (Cmat j i) * (Uᴴ * U) j i‖ :=
        mul_le_mul_of_nonneg_left (RCLike.re_le_norm _) hwnn
    _ = w i * w j * (‖Cmat j i‖ * ‖(Uᴴ * U) j i‖) := by
        rw [norm_mul, RCLike.star_def, RCLike.norm_conj]
    _ ≤ w i * w j * (1 * ‖(Uᴴ * U) j i‖) := by gcongr; exact hC_bound j i
    _ = w i * w j * ‖(Uᴴ * U) i j‖ := by rw [one_mul, hgram_norm]

private lemma relativeProjectionConstant_toReal_le_sSup_parsevalGramAbsSum {𝕜 : Type u}
    [RCLike 𝕜] {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    {Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜))} (hY : Module.finrank 𝕜 Y = m) :
    Y.relativeProjectionConstant.toReal ≤
      sSup {c : ℝ | ∃ (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ),
        U * Uᴴ = 1 ∧ IsFeasibleWeight t ∧ c = parsevalGramAbsSum U t} := by
  have hN : 1 ≤ N := hm.trans hmN
  obtain ⟨A, hA_orth, rfl⟩ := exists_orthonormal_subspaceOfMatrixRCLike_eq Y hY
  set M_star : ℝ := sSup {c : ℝ | ∃ (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ),
    U * Uᴴ = 1 ∧ IsFeasibleWeight t ∧ c = parsevalGramAbsSum U t}
  obtain ⟨U_max, t_max, _, _, hU_max_ge⟩ := exists_max_parsevalGramAbsSum_aux (𝕜 := 𝕜) hN hmN
  have hbdd : BddAbove {c : ℝ | ∃ (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ),
      U * Uᴴ = 1 ∧ IsFeasibleWeight t ∧ c = parsevalGramAbsSum U t} :=
    ⟨parsevalGramAbsSum U_max t_max, fun _ ⟨U, t, hU, ht, hc⟩ ↦ hc ▸ hU_max_ge U t hU ht⟩
  have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ α : ℝ,
      α < (1 - ε) * (subspaceOfMatrixRCLike A).relativeProjectionConstant.toReal →
      α ≤ M_star := fun ε hε_pos hε_lt α hα ↦ by
    obtain ⟨p, Q, H, hp_ge, hp_sum, hQ_le, hQA, hH_tr⟩ :=
      exists_positive_dual_factorization_rclike hN hA_orth hε_pos hε_lt hα
    obtain ⟨U, w, hU, hw, hH_gram⟩ :=
      parsevalGramAbsSum_lower_of_factorization hN hA_orth hε_pos hp_ge hp_sum hQ_le hQA
    exact hH_tr.trans (hH_gram.trans (le_csSup hbdd ⟨U, w, hU, hw, rfl⟩))
  by_contra hlt
  push Not at hlt
  have hY_pos : 0 < (subspaceOfMatrixRCLike A).relativeProjectionConstant.toReal := by
    have : Nontrivial (subspaceOfMatrixRCLike A) := Module.nontrivial_of_finrank_pos (hY.symm ▸ hm)
    have hfin : (subspaceOfMatrixRCLike A).relativeProjectionConstant ≠ ⊤ :=
      ((subspaceOfMatrixRCLike A).relativeProjectionConstant_le_sqrt_finrank.trans_lt
        ENNReal.ofReal_lt_top).ne
    have h2 := ENNReal.toReal_mono hfin (subspaceOfMatrixRCLike A).one_le_relativeProjectionConstant
    rw [ENNReal.toReal_one] at h2; linarith
  set rY : ℝ := (subspaceOfMatrixRCLike A).relativeProjectionConstant.toReal
  set ε : ℝ := min (1 / 2) ((rY - M_star) / (2 * rY))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hmul : ε * rY ≤ (rY - M_star) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hY_pos.le).trans_eq (by field_simp [hY_pos.ne'])
  have hlt_lhs : M_star < (1 - ε) * rY := by linarith
  set α : ℝ := ((1 - ε) * rY + M_star) / 2
  have hα_le : α ≤ M_star := hstep ε hε0 hε1 α (by dsimp [α]; linarith)
  dsimp [α] at hα_le; linarith

end FoucartSkrzypekHelpers

/-! ### 3. Lower bound and Foucart–Skrzypek variational characterization -/

namespace Matrix

/-- **Lower bound of the Foucart–Skrzypek variational characterization over `[RCLike 𝕜]`.**
For any integers `m ≤ N`, any row-orthonormal matrix `U : Matrix (Fin m) (Fin N) 𝕜` with
`U * Uᴴ = 1`, and any feasible weight `t : Fin N → ℝ`, one has
`parsevalGramAbsSum U t ≤ NormedSpace.maxRelProjConstOf 𝕜 m N`. -/
theorem parsevalGramAbsSum_le_maxRelProjConstOf {𝕜 : Type u} [RCLike 𝕜] {m N : ℕ}
    (hmN : m ≤ N) {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht : IsFeasibleWeight t) :
    parsevalGramAbsSum U t ≤ NormedSpace.maxRelProjConstOf 𝕜 m N := by
  classical
  let G : Matrix (Fin N) (Fin N) 𝕜 := Uᴴ * U
  have hG_herm : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self U
  have hG_ji (i j : Fin N) : G j i = star (G i j) := by
    have h := congrFun (congrFun hG_herm.eq j) i
    simpa only [Matrix.conjTranspose_apply] using h.symm
  let Φ : Matrix (Fin N) (Fin N) 𝕜 :=
    Matrix.of fun i j ↦ if G i j = 0 then 0 else ((‖G i j‖ : ℝ) : 𝕜)⁻¹ * G i j
  have hΦ_herm : Φ.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Φ, Matrix.of_apply, hG_ji i j]
    by_cases h0 : G i j = 0
    · simp [h0]
    · have hstar0 : star (G i j) ≠ 0 := by simpa using h0
      simp only [h0, hstar0, ↓reduceIte]
      rw [star_mul, star_star, star_inv₀, norm_star, RCLike.star_def, RCLike.conj_ofReal, mul_comm]
  have hΦ_le : ∀ i j : Fin N, ‖Φ i j‖ ≤ 1 := fun i j ↦ by
    dsimp [Φ]; split_ifs with h0
    · simp
    · have hpos : 0 < ‖G i j‖ := norm_pos_iff.mpr h0
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  let M : Matrix (Fin N) (Fin N) 𝕜 :=
    Matrix.diagonal (fun i ↦ (t i : 𝕜)) * Φ * Matrix.diagonal (fun i ↦ (t i : 𝕜))
  have hM_herm : M.IsHermitian := isHermitian_weighted_phase hΦ_herm t
  have htr_eq : parsevalGramAbsSum U t = RCLike.re (U * M * Uᴴ).trace := by
    have h1 : (U * M * Uᴴ).trace = (M * G).trace := by
      rw [Matrix.trace_mul_comm (U * M), ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [h1, parsevalGramAbsSum_def]
    change ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖G i j‖ = RCLike.re (M * G).trace
    rw [Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hMij : M i j = ((t i * t j : ℝ) : 𝕜) * Φ i j := by
      simp only [M, Matrix.mul_diagonal, Matrix.diagonal_mul, RCLike.ofReal_mul]; ring
    have hΦG : Φ i j * G j i = ((‖G i j‖ : ℝ) : 𝕜) := by
      dsimp [Φ]; rw [hG_ji i j]; split_ifs with h0
      · simp [h0]
      · have hpos : 0 < ‖G i j‖ := norm_pos_iff.mpr h0
        rw [mul_assoc, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_inv,
          ← RCLike.ofReal_mul]
        congr 1; field_simp [hpos.ne']
    conv_rhs => rw [hMij, mul_assoc, hΦG, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  rw [htr_eq]
  exact (trace_row_orthonormal_mul_le_sum_eigenvalues₀ hmN hM_herm hU).trans
    (weighted_hermitian_sum_eigenvalues₀_le_maxRelProjConstOf hmN hΦ_herm hΦ_le ht)

end Matrix

namespace NormedSpace

/-- **Foucart–Skrzypek variational characterization (supremum form) over `[RCLike 𝕜]`.**
For integers `1 ≤ m ≤ N`, `maxRelProjConstOf 𝕜 m N` equals the supremum of
`Matrix.parsevalGramAbsSum U t` over all row-orthonormal matrices `U : Matrix (Fin m) (Fin N) 𝕜`
(`U * Uᴴ = 1`) and feasible weights `t : Fin N → ℝ`. -/
theorem maxRelProjConstOf_eq_sSup_parsevalGramAbsSum {𝕜 : Type u} [RCLike 𝕜] {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) :
    maxRelProjConstOf 𝕜 m N =
      sSup {c : ℝ | ∃ (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ),
        U * Uᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧ c = Matrix.parsevalGramAbsSum U t} := by
  have hN : 1 ≤ N := hm.trans hmN
  refine le_antisymm ?_ ?_
  · rw [maxRelProjConstOf_def]
    obtain ⟨U₀, hU₀⟩ := exists_parsevalMatrix (𝕜 := 𝕜) hmN
    have hU₀H : U₀ᴴᴴ * U₀ᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hU₀
    refine csSup_le
      ⟨(subspaceOfMatrixRCLike U₀ᴴ).relativeProjectionConstant.toReal,
        subspaceOfMatrixRCLike U₀ᴴ,
        finrank_subspaceOfMatrixRCLike (mulVec_injective_of_conjTranspose_mul_eq_one hU₀H),
        rfl⟩ ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact relativeProjectionConstant_toReal_le_sSup_parsevalGramAbsSum hm hmN hY
  · obtain ⟨U₀, t₀, hU₀, ht₀, _⟩ := exists_max_parsevalGramAbsSum_aux (𝕜 := 𝕜) hN hmN
    refine csSup_le ⟨Matrix.parsevalGramAbsSum U₀ t₀, U₀, t₀, hU₀, ht₀, rfl⟩ ?_
    rintro _ ⟨U, t, hU, ht, rfl⟩
    exact Matrix.parsevalGramAbsSum_le_maxRelProjConstOf hmN hU ht

/-- **Foucart–Skrzypek attainment theorem over `[RCLike 𝕜]`.**
For integers `1 ≤ m ≤ N`, there exist a row-orthonormal matrix `U : Matrix (Fin m) (Fin N) 𝕜`
(`U * Uᴴ = 1`) and a feasible weight `t : Fin N → ℝ` attaining `maxRelProjConstOf 𝕜 m N`. -/
theorem exists_parseval_feasibleWeight_attaining_maxRelProjConstOf {𝕜 : Type u} [RCLike 𝕜]
    {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∃ (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ),
      U * Uᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧
      Matrix.parsevalGramAbsSum U t = maxRelProjConstOf 𝕜 m N := by
  obtain ⟨U, t, hU, ht, hmax⟩ := exists_max_parsevalGramAbsSum_aux (𝕜 := 𝕜) (hm.trans hmN) hmN
  refine ⟨U, t, hU, ht,
    le_antisymm (Matrix.parsevalGramAbsSum_le_maxRelProjConstOf hmN hU ht) ?_⟩
  rw [maxRelProjConstOf_eq_sSup_parsevalGramAbsSum hm hmN]
  exact csSup_le ⟨Matrix.parsevalGramAbsSum U t, U, t, hU, ht, rfl⟩
    fun _ ⟨U', t', hU', ht', hc⟩ ↦ hc ▸ hmax U' t' hU' ht'

/-- **Foucart–Skrzypek greatest-element characterization over `[RCLike 𝕜]`.**
For integers `1 ≤ m ≤ N`, `maxRelProjConstOf 𝕜 m N` is the greatest element of the set of
Parseval Gram absolute sums `{Matrix.parsevalGramAbsSum U t | U * Uᴴ = 1, IsFeasibleWeight t}`. -/
theorem isGreatest_parsevalGramAbsSum_maxRelProjConstOf {𝕜 : Type u} [RCLike 𝕜] {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) :
    IsGreatest {c : ℝ | ∃ (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ),
      U * Uᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧ c = Matrix.parsevalGramAbsSum U t}
      (maxRelProjConstOf 𝕜 m N) := by
  obtain ⟨U, t, hU, ht, hatt⟩ :=
    exists_parseval_feasibleWeight_attaining_maxRelProjConstOf (𝕜 := 𝕜) hm hmN
  exact ⟨⟨U, t, hU, ht, hatt.symm⟩, fun _ ⟨U', t', hU', ht', hc⟩ ↦
    hc ▸ Matrix.parsevalGramAbsSum_le_maxRelProjConstOf hmN hU' ht'⟩

/-! ### 4. Concrete non-degenerate witnesses -/

/-- Concrete complex attainment witness for `(m, N) = (1, 2)`: the complex Parseval frame
`U = [1/√2, I/√2]` and uniform feasible weight `t = (1/√2, 1/√2)` attain
`maxRelProjConstOf ℂ 1 2 = 1`. -/
theorem maxRelProjConstOf_complex_one_two_witness :
    let U : Matrix (Fin 1) (Fin 2) ℂ :=
      Matrix.of fun _ j ↦ if j = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I
    let t : Fin 2 → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
    U * Uᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧
      Matrix.parsevalGramAbsSum U t = maxRelProjConstOf ℂ 1 2 := by
  intro U t
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2_c : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hsq2]
  have hU_norm (j : Fin 2) : ‖U 0 j‖ = (Real.sqrt 2)⁻¹ := by
    by_cases hj : j = 0 <;> simp [U, hj]
  have hU : U * Uᴴ = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self, RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (1 - Complex.I * Complex.I) := by ring
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * 2 := by rw [hsq2_c, Complex.I_mul_I]; ring
      _ = 1 := by norm_num
  have ht : Matrix.IsFeasibleWeight t := ⟨fun _ ↦ by positivity, by
    simp only [dotProduct, Fin.sum_univ_two, t, hsq2]; norm_num⟩
  refine ⟨hU, ht, ?_⟩
  rw [maxRelProjConstOf_complex_one_two, Matrix.parsevalGramAbsSum_def]
  have hG_norm (i j : Fin 2) : ‖(Uᴴ * U) i j‖ = (2 : ℝ)⁻¹ := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, norm_mul, norm_star,
      hU_norm i, hU_norm j, hsq2]
  simp_rw [hG_norm]
  simp only [Fin.sum_univ_two, t, hsq2]; norm_num

/-- Concrete Parseval-frame witness over any `[RCLike 𝕜]` for `(m, N) = (2, 3)`: the equiangular
row-orthonormal matrix with Gram matrix `I - (1/3) J` and uniform weight `t = (1/√3, 1/√3, 1/√3)`
yields `parsevalGramAbsSum U t = 4 / 3` (recovering `4 / 3 ≤ maxRelProjConstOf 𝕜 2 3`). -/
theorem parsevalGramAbsSum_two_three_four_thirds_witness (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (U : Matrix (Fin 2) (Fin 3) 𝕜) (t : Fin 3 → ℝ),
      U * Uᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧
      Matrix.parsevalGramAbsSum U t = (4 / 3 : ℝ) := by
  let a : ℝ := (Real.sqrt 2)⁻¹
  let b : ℝ := (Real.sqrt 6)⁻¹
  let Ur : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![a, -a, 0], ![b, b, -2 * b]]
  let U : Matrix (Fin 2) (Fin 3) 𝕜 := Matrix.of fun i j ↦ (Ur i j : 𝕜)
  let t : Fin 3 → ℝ := fun _ ↦ (Real.sqrt 3)⁻¹
  have ha2 : a * a = 1 / 2 := by
    dsimp [a]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hb2 : b * b = 1 / 6 := by
    dsimp [b]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  have ht2 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hUr_orth : Ur * Urᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ur, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith [ha2, hb2]
  have hU : U * Uᴴ = 1 := by
    ext i j
    have hmul : (U * Uᴴ) i j = ((Ur * Urᵀ) i j : 𝕜) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, U,
        Matrix.of_apply, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_sum, RCLike.ofReal_mul]
    rw [hmul, hUr_orth]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have ht : Matrix.IsFeasibleWeight t := ⟨fun _ ↦ by positivity, by
    simp only [dotProduct, Fin.sum_univ_three, t, ht2]; norm_num⟩
  refine ⟨U, t, hU, ht, ?_⟩
  have hGr : ∀ i j : Fin 3, (Urᵀ * Ur) i j = if i = j then (2 / 3 : ℝ) else (-1 / 3 : ℝ) := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [Ur, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [ha2, hb2]
  have hG : ∀ i j : Fin 3, (Uᴴ * U) i j = ((Urᵀ * Ur) i j : 𝕜) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, U,
      Matrix.of_apply, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_sum, RCLike.ofReal_mul]
  rw [Matrix.parsevalGramAbsSum_def]
  simp_rw [hG, RCLike.norm_ofReal, hGr]
  simp only [Fin.sum_univ_three, t, ht2]
  norm_num

end NormedSpace
