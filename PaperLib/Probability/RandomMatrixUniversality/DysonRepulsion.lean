module

public import PaperLib.Probability.RandomMatrixUniversality.DysonMoser
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeTruncation
public import PaperLib.Probability.RandomMatrixUniversality.GOEDensity
public import PaperLib.Probability.RandomMatrixUniversality.GOETridiagonal
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import PaperLib.Probability.RandomMatrixUniversality.BGG.WignerReduction
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Measurable Eigenbasis, Level Repulsion `O_N(δ^2)`, and Gaussian Matrix Tails

1. **Constructive measurable orthogonal eigenbasis**: `symmPart`, `realSortedEigenvalues`,
   `pickNonzeroColAux`, `unitEigenvec`, `measurableEigenbasis`.
2. **Real coordinate & GOE matrices**: `symmRealMatrixOfCoords` and `goeScaledMatrix`.
3. **Level repulsion `O_N(δ^2)`**: `goe_level_repulsion` and
   `gaussEnsembleMeasure_level_repulsion`.
-/

public section
noncomputable section

open Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### 1. Symmetric part, continuous sorted eigenvalues, and measurable eigenbasis -/

/-- Symmetric part `(1 / 2) • (A + Aᵀ)` of a real `N × N` matrix. -/
def symmPart {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Definitional expansion of `symmPart`. -/
theorem symmPart_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    symmPart A = (1 / 2 : ℝ) • (A + Aᵀ) := (rfl)

/-- `symmPart A` is always symmetric (`IsHermitian`). -/
theorem isHermitian_symmPart {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (symmPart A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, symmPart_def,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

/-- On symmetric matrices, `symmPart A = A`. -/
theorem symmPart_of_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) : symmPart A = A := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA
  ext i j; simp only [symmPart_def, Matrix.smul_apply, Matrix.add_apply, hA, smul_eq_mul]; ring

/-- `symmPart` is continuous. -/
@[fun_prop] theorem continuous_symmPart (N : ℕ) : Continuous (symmPart (N := N)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    have heq : (fun A : Matrix (Fin N) (Fin N) ℝ ↦ symmPart A i j) =
        fun A ↦ (1 / 2 : ℝ) * (A i j + A j i) := by funext A; simp [symmPart_def]
    rw [heq]; fun_prop

/-- Descending eigenvalues `Fin N → ℝ` of `symmPart A`, continuous on all real matrices. -/
def realSortedEigenvalues {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ :=
  fun i ↦ (isHermitian_symmPart A).eigenvalues₀ (i.cast (Fintype.card_fin N).symm)

/-- Definitional expansion of `realSortedEigenvalues`. -/
theorem realSortedEigenvalues_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    realSortedEigenvalues A i =
      (isHermitian_symmPart A).eigenvalues₀ (i.cast (Fintype.card_fin N).symm) := (rfl)

/-- On symmetric matrices, `realSortedEigenvalues A i = hA.eigenvalues₀ (i.cast _)`. -/
theorem realSortedEigenvalues_eq_eigenvalues₀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (i : Fin N) :
    realSortedEigenvalues A i = hA.eigenvalues₀ (i.cast (Fintype.card_fin N).symm) := by
  rw [realSortedEigenvalues_def]; congr 1; exact symmPart_of_isHermitian hA

/-- `realSortedEigenvalues A` is antitone (nonincreasing). -/
theorem realSortedEigenvalues_antitone {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Antitone (realSortedEigenvalues A) := fun _ _ hij ↦
  (isHermitian_symmPart A).eigenvalues₀_antitone (Fin.le_def.mpr (by simpa using hij))

/-- `realSortedEigenvalues` is continuous on `Matrix (Fin N) (Fin N) ℝ`. -/
@[fun_prop] theorem continuous_realSortedEigenvalues (N : ℕ) :
    Continuous (realSortedEigenvalues (N := N)) :=
  continuous_pi fun i ↦ (continuous_apply (i.cast (Fintype.card_fin N).symm)).comp
    ((Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℝ)).comp
      ((continuous_symmPart N).subtype_mk fun A ↦ isHermitian_symmPart A))

/-- `realSortedEigenvalues` is measurable on `Matrix (Fin N) (Fin N) ℝ`. -/
@[fun_prop] theorem measurable_realSortedEigenvalues (N : ℕ) :
    Measurable (realSortedEigenvalues (N := N)) :=
  (continuous_realSortedEigenvalues N).measurable

/-- Orthogonal conjugation preserves `realSortedEigenvalues` of symmetric matrices. -/
theorem realSortedEigenvalues_conj_orthogonal {N : ℕ} {A Q : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    realSortedEigenvalues (Q * A * Qᵀ) = realSortedEigenvalues A := by
  funext i
  rw [realSortedEigenvalues_eq_eigenvalues₀ (isHermitian_conj_orthogonal hA),
    realSortedEigenvalues_eq_eigenvalues₀ hA, eigenvalues₀_conj_orthogonal hA hQ]

/-- Nonnegative scalar multiplication scales `realSortedEigenvalues` linearly. -/
theorem realSortedEigenvalues_smul_of_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (i : Fin N) :
    realSortedEigenvalues (c • A) i = c * realSortedEigenvalues A i := by
  have hcA : (c • A).IsHermitian := hA.smul (by simp [IsSelfAdjoint])
  rw [realSortedEigenvalues_eq_eigenvalues₀ hcA, realSortedEigenvalues_eq_eigenvalues₀ hA]
  by_cases hc0 : c = 0
  · subst hc0; simp only [zero_smul, zero_mul]
    have heq := eigenvalues₀_diagonal_of_antitone (N := N) (lam := fun _ ↦ (0 : ℝ))
      antitone_const i
    simpa [Matrix.diagonal_zero] using heq
  · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hchar : (c • A).charpoly = ∏ j : Fin N,
        (Polynomial.X - Polynomial.C (c * hA.eigenvalues j)) := by
      have h1 : c • A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
          (Matrix.diagonal (fun j ↦ c * hA.eigenvalues j)) := by
        conv_lhs => rw [hA.spectral_theorem]
        rw [← map_smul]; congr 1; ext a b
        by_cases hab : a = b <;> simp [hab]
      rw [h1, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
      simp [Matrix.charpoly_diagonal]
    have hroots : (c • A).charpoly.roots =
        Multiset.map (fun k : Fin (Fintype.card (Fin N)) ↦ c * hA.eigenvalues₀ k)
          Finset.univ.val := by
      rw [hchar, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
        (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      have hmap : Multiset.map (fun j : Fin N ↦ c * hA.eigenvalues j) Finset.univ.val =
          Multiset.map (fun k ↦ c * hA.eigenvalues₀ k) (Multiset.map e Finset.univ.val) := by
        rw [Multiset.map_map]; rfl
      rw [hmap]; exact congrArg _ (congrArg Finset.val (Finset.map_univ_equiv e))
    have hanti : Antitone (fun k : Fin (Fintype.card (Fin N)) ↦ c * hA.eigenvalues₀ k) :=
      fun _ _ h ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone h) hpos.le
    have hfun : hcA.eigenvalues₀ = fun k ↦ c * hA.eigenvalues₀ k := by
      rw [← List.ofFn_inj, ← hcA.sort_roots_charpoly_eq_eigenvalues₀, hroots, Fin.univ_val_map,
        Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
      exact List.mergeSort_of_pairwise (by
        simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
        exact hanti.sortedGE_ofFn)
    exact congrFun hfun _

/-- Weyl's inequality for `realSortedEigenvalues` of symmetric matrices. -/
theorem abs_realSortedEigenvalues_sub_le_norm {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin N) :
    |realSortedEigenvalues A i - realSortedEigenvalues B i| ≤ ‖A - B‖ := by
  rw [realSortedEigenvalues_eq_eigenvalues₀ hA, realSortedEigenvalues_eq_eigenvalues₀ hB]
  exact hA.abs_eigenvalues₀_sub_le_norm hB _

/-- Operator-norm bound on each eigenvalue: `|realSortedEigenvalues A i| ≤ ‖A‖`. -/
theorem abs_realSortedEigenvalues_le_norm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (i : Fin N) : |realSortedEigenvalues A i| ≤ ‖A‖ := by
  have h0 : realSortedEigenvalues (0 : Matrix (Fin N) (Fin N) ℝ) i = 0 := by
    simpa [zero_smul] using realSortedEigenvalues_smul_of_nonneg hA le_rfl i
  simpa [h0] using abs_realSortedEigenvalues_sub_le_norm hA Matrix.isHermitian_zero i

/-- Recursively select the first nonzero column among columns `0, …, m - 1` of `M`, or `0`. -/
@[expose] def pickNonzeroColAux {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℕ → (Fin N → ℝ)
  | 0 => 0
  | m + 1 =>
    if h : m < N then
      let prev := pickNonzeroColAux M m
      if (∑ i : Fin N, (prev i) ^ 2) ≠ 0 then prev
      else fun i ↦ M i ⟨m, h⟩
    else pickNonzeroColAux M m

/-- Normalized first nonzero column of `adjugate (symmPart A - λ_k • 1)`. -/
def unitEigenvec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) : Fin N → ℝ :=
  let v := pickNonzeroColAux (Matrix.adjugate (symmPart A - realSortedEigenvalues A k • 1)) N
  (Real.sqrt (∑ i : Fin N, (v i) ^ 2))⁻¹ • v

section EigenbasisHelpers

private lemma measurable_pickNonzeroColAux (N : ℕ) :
    ∀ m : ℕ, Measurable (fun M : Matrix (Fin N) (Fin N) ℝ ↦ pickNonzeroColAux M m)
  | 0 => measurable_const
  | m + 1 => by
    by_cases h : m < N
    · have heq : (fun M : Matrix (Fin N) (Fin N) ℝ ↦ pickNonzeroColAux M (m + 1)) =
          fun M ↦ if (∑ i : Fin N, (pickNonzeroColAux M m i) ^ 2) ≠ 0
            then pickNonzeroColAux M m else fun i ↦ M i ⟨m, h⟩ := by
        funext M; simp [pickNonzeroColAux, h]
      rw [heq]
      have hm := measurable_pickNonzeroColAux N m
      have hsum : Measurable fun M : Matrix (Fin N) (Fin N) ℝ ↦
          ∑ i : Fin N, (pickNonzeroColAux M m i) ^ 2 :=
        Finset.measurable_sum Finset.univ fun i _ ↦ ((measurable_pi_apply i).comp hm).pow_const 2
      have hcol : Measurable fun M : Matrix (Fin N) (Fin N) ℝ ↦ fun i : Fin N ↦ M i ⟨m, h⟩ :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply (⟨m, h⟩ : Fin N)).comp (measurable_pi_apply i)
      have hset : MeasurableSet {M : Matrix (Fin N) (Fin N) ℝ |
          (∑ i : Fin N, (pickNonzeroColAux M m i) ^ 2) ≠ 0} :=
        (hsum (measurableSet_singleton (0 : ℝ))).compl
      exact Measurable.ite hset hm hcol
    · have heq : (fun M : Matrix (Fin N) (Fin N) ℝ ↦ pickNonzeroColAux M (m + 1)) =
          fun M ↦ pickNonzeroColAux M m := by
        funext M; simp [pickNonzeroColAux, h]
      rw [heq]; exact measurable_pickNonzeroColAux N m

private lemma pickNonzeroColAux_spec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ∀ m : ℕ,
      (pickNonzeroColAux M m = 0 ∧ ∀ j : Fin N, j.val < m → ∀ i, M i j = 0) ∨
      (∃ j : Fin N, j.val < m ∧ pickNonzeroColAux M m = (fun i ↦ M i j) ∧
        0 < ∑ i : Fin N, (M i j) ^ 2)
  | 0 => Or.inl ⟨rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | m + 1 => by
    by_cases h : m < N
    · have hstep : pickNonzeroColAux M (m + 1) =
          if (∑ i : Fin N, (pickNonzeroColAux M m i) ^ 2) ≠ 0
          then pickNonzeroColAux M m else fun i ↦ M i ⟨m, h⟩ := by
        simp [pickNonzeroColAux, h]
      rw [hstep]
      rcases pickNonzeroColAux_spec M m with ⟨h0, hall⟩ | ⟨j, hjm, hjeq, hjpos⟩
      · have hzero : (∑ i : Fin N, (pickNonzeroColAux M m i) ^ 2) = 0 := by simp [h0]
        rw [ite_eq_right (not_not.mpr hzero)]
        by_cases hcol0 : ∑ i : Fin N, (M i ⟨m, h⟩) ^ 2 = 0
        · left
          have hmi0 : ∀ i, M i ⟨m, h⟩ = 0 := fun i ↦ by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ sq_nonneg (M r ⟨m, h⟩))).mp
              hcol0 i (Finset.mem_univ i)
            exact sq_eq_zero_iff.mp this
          refine ⟨funext hmi0, fun j hj i ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hall j hlt i
          · exact (show j = ⟨m, h⟩ from Fin.ext heq) ▸ hmi0 i
        · right
          exact ⟨⟨m, h⟩, Nat.lt_succ_self m, rfl,
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hcol0)⟩
      · have hne : (∑ i : Fin N, (pickNonzeroColAux M m i) ^ 2) ≠ 0 := by
          simpa [hjeq] using hjpos.ne'
        rw [ite_eq_left hne]
        exact Or.inr ⟨j, Nat.lt_succ_of_lt hjm, hjeq, hjpos⟩
    · have hstep : pickNonzeroColAux M (m + 1) = pickNonzeroColAux M m := by
        simp [pickNonzeroColAux, h]
      rw [hstep]
      rcases pickNonzeroColAux_spec M m with ⟨h0, hall⟩ | ⟨j, hjm, hjeq, hjpos⟩
      · exact Or.inl ⟨h0, fun j _ ↦ hall j (by omega)⟩
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hjm, hjeq, hjpos⟩

private lemma pickNonzeroCol_of_ne_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ≠ 0) :
    ∃ j : Fin N, pickNonzeroColAux M N = (fun i ↦ M i j) ∧
      0 < ∑ i : Fin N, (M i j) ^ 2 := by
  rcases pickNonzeroColAux_spec M N with ⟨_, hall⟩ | ⟨j, _, hjeq, hjpos⟩
  · exact (hM (Matrix.ext fun i j ↦ hall j j.isLt i)).elim
  · exact ⟨j, hjeq, hjpos⟩

private lemma continuous_adjugate_real (N : ℕ) :
    Continuous (Matrix.adjugate : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [Matrix.adjugate_apply]
  have hupd : Continuous (fun A : Matrix (Fin N) (Fin N) ℝ ↦
      A.updateRow j (Pi.single i (1 : ℝ))) :=
    continuous_pi fun r ↦ continuous_pi fun c ↦ by
      by_cases hr : r = j
      · subst hr
        have heq : (fun A : Matrix (Fin N) (Fin N) ℝ ↦
            A.updateRow r (Pi.single i (1 : ℝ)) r c) =
            fun _ ↦ (Pi.single i (1 : ℝ) : Fin N → ℝ) c := by funext A; simp
        rw [heq]; exact continuous_const
      · have heq : (fun A : Matrix (Fin N) (Fin N) ℝ ↦
            A.updateRow j (Pi.single i (1 : ℝ)) r c) = fun A ↦ A r c := by
          funext A; simp [hr]
        rw [heq]; exact (continuous_apply c).comp (continuous_apply r)
  have hdet : Continuous (Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ) := by
    have heq : (Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ) = fun M ↦
        ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ r : Fin N, M (σ r) r := by
      funext M; exact Matrix.det_apply M
    rw [heq]; fun_prop
  exact hdet.comp hupd

private lemma adjugate_sub_eigenvalue_ne_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hstrict : StrictAnti (realSortedEigenvalues A)) (k : Fin N) :
    Matrix.adjugate (A - realSortedEigenvalues A k • 1) ≠ 0 ∧
      (A - realSortedEigenvalues A k • 1).det = 0 := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hUUt : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  let lam_k := realSortedEigenvalues A k
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun j ↦ hA.eigenvalues j - lam_k
  have hdecomp : A - lam_k • 1 = U * D * Uᵀ := by
    have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
    have hlam : lam_k • (1 : Matrix (Fin N) (Fin N) ℝ) =
        U * Matrix.diagonal (fun _ ↦ lam_k) * Uᵀ := by
      have hdiag : Matrix.diagonal (fun _ : Fin N ↦ lam_k) =
          lam_k • (1 : Matrix (Fin N) (Fin N) ℝ) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
    rw [hspec, hlam, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext a b; by_cases hab : a = b <;> simp [D, hab]
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let j₀ : Fin N := e.symm (k.cast (Fintype.card_fin N).symm)
  have hj₀_eq : hA.eigenvalues j₀ = lam_k := by
    have : hA.eigenvalues j₀ = hA.eigenvalues₀ (e j₀) := rfl
    rw [this, Equiv.apply_symm_apply, ← realSortedEigenvalues_eq_eigenvalues₀ hA]
  have hdet0 : (A - lam_k • 1).det = 0 := by
    rw [hdecomp, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have h0 : ∏ j : Fin N, (hA.eigenvalues j - lam_k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀_eq, sub_self])
    simp [h0]
  refine ⟨?_, hdet0⟩
  intro hadj0
  have hdetU_sq : U.det * U.det = 1 := by
    calc U.det * U.det = Uᵀ.det * U.det := by rw [Matrix.det_transpose]
      _ = (Uᵀ * U).det := (Matrix.det_mul Uᵀ U).symm
      _ = 1 := by rw [hUtU, Matrix.det_one]
  have hadjD : Matrix.adjugate D = 0 := by
    have hmul : Matrix.adjugate (U * D * Uᵀ) =
        Matrix.adjugate Uᵀ * Matrix.adjugate D * Matrix.adjugate U := by
      rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
    rw [hdecomp, hmul] at hadj0
    have h1 := congrArg (fun X ↦ Uᵀ * X * U) hadj0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    have hL : Uᵀ * Matrix.adjugate Uᵀ = U.det • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [Matrix.mul_adjugate, Matrix.det_transpose]
    have hR : Matrix.adjugate U * U = U.det • (1 : Matrix (Fin N) (Fin N) ℝ) :=
      Matrix.adjugate_mul U
    have h2 : (U.det * U.det) • Matrix.adjugate D = 0 := by
      calc (U.det * U.det) • Matrix.adjugate D
          = (U.det • (1 : Matrix (Fin N) (Fin N) ℝ)) * Matrix.adjugate D *
              (U.det • (1 : Matrix (Fin N) (Fin N) ℝ)) := by simp [smul_smul]
        _ = (Uᵀ * Matrix.adjugate Uᵀ) * Matrix.adjugate D * (Matrix.adjugate U * U) := by
            rw [hL, hR]
        _ = Uᵀ * (Matrix.adjugate Uᵀ * Matrix.adjugate D * Matrix.adjugate U) * U := by
            simp only [Matrix.mul_assoc]
        _ = 0 := h1
    rwa [hdetU_sq, one_smul] at h2
  have hdiag_ne : (Matrix.adjugate D) j₀ j₀ ≠ 0 := by
    rw [Matrix.adjugate_diagonal, Matrix.diagonal_apply_eq]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hinj : Function.Injective hA.eigenvalues := by
      intro a b hab
      have h0 : hA.eigenvalues₀ (e a) = hA.eigenvalues₀ (e b) := hab
      have h1 : realSortedEigenvalues A ((e a).cast (Fintype.card_fin N)) =
          realSortedEigenvalues A ((e b).cast (Fintype.card_fin N)) := by
        rw [realSortedEigenvalues_eq_eigenvalues₀ hA, realSortedEigenvalues_eq_eigenvalues₀ hA]
        simpa using h0
      have h2 := hstrict.injective h1
      exact e.injective (Fin.ext (by simpa using congrArg Fin.val h2))
    exact sub_ne_zero.mpr (by rw [← hj₀_eq]; exact fun h ↦ hjne (hinj h))
  exact hdiag_ne (by rw [hadjD]; rfl)

private lemma measurable_unitEigenvec (N : ℕ) (k : Fin N) :
    Measurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦ unitEigenvec A k) := by
  have hB : Measurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦
      Matrix.adjugate (symmPart A - realSortedEigenvalues A k • 1)) :=
    (continuous_adjugate_real N).measurable.comp
      ((continuous_symmPart N).measurable.sub
        (((continuous_apply k).comp (continuous_realSortedEigenvalues N)).measurable.smul
          measurable_const))
  have hv : Measurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦
      pickNonzeroColAux (Matrix.adjugate (symmPart A - realSortedEigenvalues A k • 1)) N) :=
    (measurable_pickNonzeroColAux N N).comp hB
  have hsc : Measurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦
      (Real.sqrt (∑ i : Fin N,
        (pickNonzeroColAux (Matrix.adjugate (symmPart A - realSortedEigenvalues A k • 1)) N i) ^
          2))⁻¹) :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp hv).pow_const 2).sqrt).inv
  exact hsc.smul hv

end EigenbasisHelpers

/-- Constructive measurable orthogonal eigenbasis of `symmPart A`: returns the matrix whose
columns are `unitEigenvec A k` when `StrictAnti (realSortedEigenvalues A)`, and `1` otherwise. -/
def measurableEigenbasis {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  if ∀ k l : Fin N, k < l → realSortedEigenvalues A l < realSortedEigenvalues A k then
    Matrix.of fun i k ↦ unitEigenvec A k i
  else 1

/-- Definitional expansion of `measurableEigenbasis`. -/
theorem measurableEigenbasis_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    measurableEigenbasis A =
      if ∀ k l : Fin N, k < l → realSortedEigenvalues A l < realSortedEigenvalues A k then
        Matrix.of fun i k ↦ unitEigenvec A k i
      else 1 := (rfl)

/-- `measurableEigenbasis` is measurable on `Matrix (Fin N) (Fin N) ℝ`. -/
@[fun_prop] theorem measurable_measurableEigenbasis (N : ℕ) :
    Measurable (measurableEigenbasis (N := N)) := by
  have hopen : IsOpen {A : Matrix (Fin N) (Fin N) ℝ |
      ∀ k l : Fin N, k < l → realSortedEigenvalues A l < realSortedEigenvalues A k} := by
    have heq : {A : Matrix (Fin N) (Fin N) ℝ |
        ∀ k l : Fin N, k < l → realSortedEigenvalues A l < realSortedEigenvalues A k} =
        ⋂ k : Fin N, ⋂ l : Fin N, ⋂ (_ : k < l),
          {A | realSortedEigenvalues A l < realSortedEigenvalues A k} := by
      ext A; simp [Set.mem_ofPred_eq]
    rw [heq]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun l ↦
      isOpen_iInter_of_finite fun _ ↦
        isOpen_lt ((continuous_apply l).comp (continuous_realSortedEigenvalues N))
          ((continuous_apply k).comp (continuous_realSortedEigenvalues N))
  have hraw : Measurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦
      Matrix.of fun i k ↦ unitEigenvec A k i) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦
      (measurable_pi_apply i).comp (measurable_unitEigenvec N k)
  exact Measurable.ite hopen.measurableSet hraw measurable_const

/-- Diagonalization and orthogonality of `measurableEigenbasis` on symmetric matrices with simple
(`StrictAnti`) spectrum. -/
theorem measurableEigenbasis_diag {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hstrict : StrictAnti (realSortedEigenvalues A)) :
    (measurableEigenbasis A)ᵀ * measurableEigenbasis A = 1 ∧
      (measurableEigenbasis A)ᵀ * A * measurableEigenbasis A =
        Matrix.diagonal (realSortedEigenvalues A) := by
  have hcond : ∀ k l : Fin N, k < l → realSortedEigenvalues A l < realSortedEigenvalues A k :=
    fun _ _ h ↦ hstrict h
  have hU : measurableEigenbasis A = Matrix.of fun i k ↦ unitEigenvec A k i := by
    rw [measurableEigenbasis_def, ite_eq_left hcond]
  have hAsym : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  have heig (k : Fin N) :
      A *ᵥ unitEigenvec A k = realSortedEigenvalues A k • unitEigenvec A k ∧
        ∑ i : Fin N, (unitEigenvec A k i) ^ 2 = 1 := by
    obtain ⟨hne, hdet0⟩ := adjugate_sub_eigenvalue_ne_zero hA hstrict k
    obtain ⟨j, hveq, hvpos⟩ := pickNonzeroCol_of_ne_zero hne
    set B := A - realSortedEigenvalues A k • 1
    set v := pickNonzeroColAux (Matrix.adjugate B) N
    have hmul0 : B * Matrix.adjugate B = 0 := by rw [Matrix.mul_adjugate, hdet0, zero_smul]
    have hBv : B *ᵥ v = 0 := by
      ext i
      have h0 : (B * Matrix.adjugate B) i j = 0 := by rw [hmul0]; rfl
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, v, hveq] using h0
    have hAv : A *ᵥ v = realSortedEigenvalues A k • v := by
      have : A *ᵥ v - realSortedEigenvalues A k • v = 0 := by
        simpa [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hBv
      exact sub_eq_zero.mp this
    have hu_def : unitEigenvec A k = (Real.sqrt (∑ i : Fin N, (v i) ^ 2))⁻¹ • v := by
      simp [unitEigenvec, symmPart_of_isHermitian hA, B, v]
    have hv_sum_pos : 0 < ∑ i : Fin N, (v i) ^ 2 := by simpa [v, hveq] using hvpos
    refine ⟨?_, ?_⟩
    · rw [hu_def, Matrix.mulVec_smul, hAv, smul_comm]
    · rw [hu_def]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hv_sum_pos.le,
        ← Finset.mul_sum]
      exact inv_mul_cancel₀ hv_sum_pos.ne'
  have horth (k l : Fin N) :
      ∑ i : Fin N, unitEigenvec A k i * unitEigenvec A l i = if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]; simpa [sq] using (heig k).2
    · simp only [hkl, ↓reduceIte]
      have hsym_dot : dotProduct (A *ᵥ unitEigenvec A k) (unitEigenvec A l) =
          dotProduct (unitEigenvec A k) (A *ᵥ unitEigenvec A l) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : A j i = A i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hAsym i) j
        rw [hij]; ring
      rw [(heig k).1, (heig l).1, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul] at hsym_dot
      have hne : realSortedEigenvalues A k - realSortedEigenvalues A l ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hkl (hstrict.injective h))
      have h0 : (realSortedEigenvalues A k - realSortedEigenvalues A l) *
          dotProduct (unitEigenvec A k) (unitEigenvec A l) = 0 := by linarith
      simpa [dotProduct] using (mul_eq_zero.mp h0).resolve_left hne
  have hUtU : (measurableEigenbasis A)ᵀ * measurableEigenbasis A = 1 := by
    rw [hU]; ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact horth k l
  refine ⟨hUtU, ?_⟩
  rw [hU]; ext k l
  have hrow : ((Matrix.of fun i m ↦ unitEigenvec A m i)ᵀ * A *
      Matrix.of fun i m ↦ unitEigenvec A m i) k l =
      dotProduct (unitEigenvec A k) (A *ᵥ unitEigenvec A l) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrow, (heig l).1, dotProduct_smul, smul_eq_mul, Matrix.diagonal_apply]
  change realSortedEigenvalues A l * (∑ i : Fin N, unitEigenvec A k i * unitEigenvec A l i) = _
  rw [horth k l]; split_ifs with hkl
  · subst hkl; ring
  · ring

/-- For EVERY real matrix `A`, `measurableEigenbasis A ∈ Matrix.orthogonalGroup (Fin N) ℝ`. -/
theorem measurableEigenbasis_mem_orthogonalGroup {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    measurableEigenbasis A ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  by_cases hcond : ∀ k l : Fin N, k < l →
      realSortedEigenvalues A l < realSortedEigenvalues A k
  · have heq : realSortedEigenvalues (symmPart A) = realSortedEigenvalues A := by
      funext i; simp [realSortedEigenvalues_def, symmPart_of_isHermitian (isHermitian_symmPart A)]
    have hstrict : StrictAnti (realSortedEigenvalues (symmPart A)) := fun k l hkl ↦ by
      rw [heq]; exact hcond k l hkl
    have hmeq : measurableEigenbasis A = measurableEigenbasis (symmPart A) := by
      rw [measurableEigenbasis_def, measurableEigenbasis_def, ite_eq_left hcond,
        ite_eq_left (heq ▸ hcond)]
      ext i k; simp [unitEigenvec, symmPart_of_isHermitian (isHermitian_symmPart A), heq]
    rw [Matrix.mem_orthogonalGroup_iff', hmeq]
    exact (measurableEigenbasis_diag (isHermitian_symmPart A) hstrict).1
  · rw [measurableEigenbasis_def, ite_eq_right hcond, Matrix.mem_orthogonalGroup_iff']; simp

/-! ### 2. Real coordinate & GOE matrices -/

/-- Real symmetric `N × N` matrix built from upper-triangular coordinates `GoeUpTri N → ℝ`. -/
def symmRealMatrixOfCoords {N : ℕ} (x : GoeUpTri N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  realSymMatrixOfUpper x

/-- Definitional expansion of `symmRealMatrixOfCoords`. -/
theorem symmRealMatrixOfCoords_def {N : ℕ} (x : GoeUpTri N → ℝ) :
    symmRealMatrixOfCoords x = Matrix.of fun i j ↦
      if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), (lt_of_not_ge h).le⟩ :=
  realSymMatrixOfUpper_def x

/-- Upper-triangular entry evaluation of `symmRealMatrixOfCoords`. -/
@[simp] theorem symmRealMatrixOfCoords_apply_of_le {N : ℕ} (x : GoeUpTri N → ℝ)
    {i j : Fin N} (hij : i ≤ j) : symmRealMatrixOfCoords x i j = x ⟨(i, j), hij⟩ :=
  realSymMatrixOfUpper_apply_of_le x hij

/-- Lower-triangular entry evaluation of `symmRealMatrixOfCoords`. -/
theorem symmRealMatrixOfCoords_apply_of_gt {N : ℕ} (x : GoeUpTri N → ℝ)
    {i j : Fin N} (hji : j < i) : symmRealMatrixOfCoords x i j = x ⟨(j, i), hji.le⟩ :=
  realSymMatrixOfUpper_apply_of_gt x hji

/-- `symmRealMatrixOfCoords x` is always symmetric (`IsHermitian`). -/
theorem isHermitian_symmRealMatrixOfCoords {N : ℕ} (x : GoeUpTri N → ℝ) :
    (symmRealMatrixOfCoords x).IsHermitian :=
  isHermitian_realSymMatrixOfUpper x

/-- Casting `symmRealMatrixOfCoords x` to `ℂ` yields `symmMatrixOfCoords x`. -/
theorem map_ofReal_symmRealMatrixOfCoords {N : ℕ} (x : GoeUpTri N → ℝ) :
    (symmRealMatrixOfCoords x).map Complex.ofReal = symmMatrixOfCoords x := by
  rw [symmRealMatrixOfCoords, map_ofReal_realSymMatrixOfUpper]
  ext i j
  by_cases h : i ≤ j
  · simp [symMatrixOfUpper_apply_of_le x h, symmMatrixOfCoords_apply_of_le x h]
  · have hji : j < i := lt_of_not_ge h
    simp [symMatrixOfUpper_apply_of_gt x hji, symmMatrixOfCoords_apply_of_gt x hji]

/-- `symmRealMatrixOfCoords` is continuous. -/
@[fun_prop] theorem continuous_symmRealMatrixOfCoords (N : ℕ) :
    Continuous (symmRealMatrixOfCoords (N := N)) :=
  continuous_realSymMatrixOfUpper N

/-- Wigner-scaled real GOE matrix `√(2 / N) • goeRealMatrix N g` with diagonal variance `2 / N`
and off-diagonal variance `1 / N` (exact real part of `gaussianEnsemble 1 N g`). -/
def goeScaledMatrix (N : ℕ) (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Real.sqrt (2 / (N : ℝ)) • goeRealMatrix N g

/-- Definitional expansion of `goeScaledMatrix`. -/
theorem goeScaledMatrix_def (N : ℕ) (g : Fin N × Fin N → ℝ) :
    goeScaledMatrix N g = Real.sqrt (2 / (N : ℝ)) • goeRealMatrix N g := (rfl)

/-- `goeScaledMatrix N g` is symmetric (`IsHermitian`). -/
theorem isHermitian_goeScaledMatrix (N : ℕ) (g : Fin N × Fin N → ℝ) :
    (goeScaledMatrix N g).IsHermitian :=
  (isHermitian_goeRealMatrix N g).smul (by simp [IsSelfAdjoint])

/-- Casting `goeScaledMatrix N g` to `ℂ` equals `gaussianEnsemble 1 N g`. -/
theorem map_ofReal_goeScaledMatrix (N : ℕ) (g : Fin N × Fin N → ℝ) :
    (goeScaledMatrix N g).map Complex.ofReal = gaussianEnsemble 1 N g := by
  rw [gaussianEnsemble_one_eq_smul_map_goeRealMatrix, goeScaledMatrix_def]
  ext i j; simp

private lemma measurable_const_smul_matrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {f : Ω → Matrix (Fin N) (Fin N) ℝ} (c : ℝ) (hf : Measurable f) :
    Measurable (fun ω ↦ c • f ω) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_const.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf))

/-- `goeScaledMatrix N` is measurable. -/
@[fun_prop] theorem measurable_goeScaledMatrix (N : ℕ) : Measurable (goeScaledMatrix N) :=
  measurable_const_smul_matrix _ (measurable_goeRealMatrix N)

/-- Orthogonal invariance of `goeScaledMatrix N` under `gaussianMatrixMeasure N`. -/
theorem map_conj_goeScaledMatrix (N : ℕ) {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    (gaussianMatrixMeasure N).map (fun g ↦ Q * goeScaledMatrix N g * Qᵀ) =
      (gaussianMatrixMeasure N).map (goeScaledMatrix N) := by
  let sc : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun A ↦ Real.sqrt (2 / (N : ℝ)) • A
  have hsc_m : Measurable sc := measurable_const_smul_matrix _ measurable_id
  have hcomp : (fun g ↦ Q * goeScaledMatrix N g * Qᵀ) =
      sc ∘ (fun g ↦ Q * goeRealMatrix N g * Qᵀ) := by
    funext g; simp [sc, goeScaledMatrix_def]
  have hcomp2 : goeScaledMatrix N = sc ∘ goeRealMatrix N := rfl
  have hm_conj : Measurable (fun g ↦ Q * goeRealMatrix N g * Qᵀ) :=
    (measurable_const.mul (measurable_goeRealMatrix N)).mul measurable_const
  rw [hcomp, hcomp2, ← Measure.map_map hsc_m hm_conj,
    ← Measure.map_map hsc_m (measurable_goeRealMatrix N), map_conj_goeRealMatrix N hQ]

/-- Sign symmetry of `goeScaledMatrix N`: `-goeScaledMatrix N g` has the same law as
`goeScaledMatrix N g`. -/
theorem map_neg_goeScaledMatrix (N : ℕ) :
    (gaussianMatrixMeasure N).map (fun g ↦ -goeScaledMatrix N g) =
      (gaussianMatrixMeasure N).map (goeScaledMatrix N) := by
  have hneg_id : (gaussianMatrixMeasure N).map (fun g : Fin N × Fin N → ℝ ↦ -g) =
      gaussianMatrixMeasure N := by
    rw [gaussianMatrixMeasure_def]
    let neg1 : ℝ → ℝ := fun y ↦ (-1 : ℝ) * y
    have hcomp : (fun g : Fin N × Fin N → ℝ ↦ -g) = fun g q ↦ neg1 (g q) := by
      funext g q; simp [neg1]
    rw [hcomp, Measure.pi_map_pi (f := fun _ : Fin N × Fin N ↦ neg1)
      (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
    congr 1; funext q; dsimp only [neg1]; rw [gaussianReal_map_const_mul]; simp
  have hlin : (fun g ↦ -goeScaledMatrix N g) = goeScaledMatrix N ∘ (fun g ↦ -g) := by
    funext g; ext i j
    simp only [Function.comp_apply, Matrix.neg_apply, goeScaledMatrix_def, Matrix.smul_apply,
      smul_eq_mul]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [goeRealMatrix_apply_of_lt _ hij]; ring
    · simp only [goeRealMatrix_apply_self _ i, Pi.neg_apply, mul_neg]
    · simp [goeRealMatrix_apply_of_gt _ hji]; ring
  rw [hlin, ← Measure.map_map (measurable_goeScaledMatrix N) measurable_neg, hneg_id]

/-- Exact real pushforward identity: `(gaussEnsembleMeasure (goeVarianceMatrix N)).map
symmRealMatrixOfCoords = (gaussianMatrixMeasure N).map (goeScaledMatrix N)`. -/
theorem gaussEnsembleMeasure_goe_map_real_eq (N : ℕ) :
    (gaussEnsembleMeasure (goeVarianceMatrix N)).map symmRealMatrixOfCoords =
      (gaussianMatrixMeasure N).map (goeScaledMatrix N) := by
  let reM : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℝ := fun A ↦ A.map Complex.re
  let ofRM : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℂ := fun A ↦ A.map Complex.ofReal
  have hm_re : Measurable reM :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      Complex.continuous_re.measurable.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hm_ofR : Measurable ofRM :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have h1 : reM ∘ symmMatrixOfCoords = symmRealMatrixOfCoords := by
    funext x; ext i j; simp [reM, ← map_ofReal_symmRealMatrixOfCoords x]
  have h2 : reM ∘ gaussianEnsemble 1 N = goeScaledMatrix N := by
    funext g; ext i j; simp [reM, ← map_ofReal_goeScaledMatrix N g]
  have hmeas_g : Measurable (gaussianEnsemble 1 N) := by
    have : gaussianEnsemble 1 N = ofRM ∘ goeScaledMatrix N :=
      funext fun g ↦ (map_ofReal_goeScaledMatrix N g).symm
    rw [this]; exact hm_ofR.comp (measurable_goeScaledMatrix N)
  rw [← h1, ← h2, ← Measure.map_map hm_re (continuous_symmMatrixOfCoords N).measurable,
    ← Measure.map_map hm_re hmeas_g, gaussEnsembleMeasure_goe_map_eq N]

/-- Exact entry first and second moments of `goeScaledMatrix N` under `gaussianMatrixMeasure N`. -/
theorem goeScaledMatrix_entry_moments {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    (∫ g, goeScaledMatrix N g i j ∂gaussianMatrixMeasure N = 0) ∧
    (∫ g, (goeScaledMatrix N g i j) ^ 2 ∂gaussianMatrixMeasure N =
      (if i = j then (2 : ℝ) else 1) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlaw_eval (q : Fin N × Fin N) :
      HasLaw (fun g : Fin N × Fin N → ℝ ↦ g q) (gaussianReal 0 1) (gaussianMatrixMeasure N) := by
    rw [gaussianMatrixMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) q).hasLaw
  have h1 (q : Fin N × Fin N) : ∫ g, g q ∂gaussianMatrixMeasure N = 0 := by
    have := (hlaw_eval q).integral_comp (f := id) measurable_id.aestronglyMeasurable
    simpa [integral_id_gaussianReal] using this
  have h2 (q : Fin N × Fin N) : ∫ g, (g q) ^ 2 ∂gaussianMatrixMeasure N = 1 := by
    have := (hlaw_eval q).integral_comp (f := fun t : ℝ ↦ t ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable
    have hsq : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
      have hv := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at hv
      simpa [integral_id_gaussianReal] using hv
    simpa [hsq] using this
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hent (g) : goeScaledMatrix N g i j =
        (Real.sqrt (2 / (N : ℝ)) / Real.sqrt 2) * g (i, j) := by
      simp only [goeScaledMatrix_def, Matrix.smul_apply, smul_eq_mul,
        goeRealMatrix_apply_of_lt _ hij]; ring
    simp only [hent, mul_pow, integral_const_mul, h1, h2, mul_zero, mul_one, hij.ne, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]
    field_simp [hNpos.ne']
  · have hent (g) : goeScaledMatrix N g i i = Real.sqrt (2 / (N : ℝ)) * g (i, i) := by
      simp [goeScaledMatrix_def]
    simp only [hent, mul_pow, integral_const_mul, h1, h2, mul_zero, mul_one, ↓reduceIte]
    exact ⟨trivial, Real.sq_sqrt (by positivity)⟩
  · have hent (g) : goeScaledMatrix N g i j =
        (Real.sqrt (2 / (N : ℝ)) / Real.sqrt 2) * g (j, i) := by
      simp only [goeScaledMatrix_def, Matrix.smul_apply, smul_eq_mul,
        goeRealMatrix_apply_of_gt _ hji]; ring
    simp only [hent, mul_pow, integral_const_mul, h1, h2, mul_zero, mul_one, hji.ne', ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]
    field_simp [hNpos.ne']

/-! ### 3. Level repulsion `O_N(δ^2)` for GOE and general Gaussian ensembles -/

section RepulsionHelpers

private lemma lintegral_fin_prod_eq_prod : ∀ {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞),
    (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, f i (x i) ∂volume = ∏ i : Fin n, ∫⁻ t : ℝ, f i t ∂volume
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1; simp
  | n + 1, f, hf => by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (0 : Fin (n + 1))
    let g : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun p ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
    have hmeas_g : Measurable g :=
      ((hf 0).comp measurable_fst).mul (Finset.measurable_prod Finset.univ fun j _ ↦
        (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
    have hvol_prod : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), f i (x i) ∂volume =
        ∫⁻ p : ℝ × (Fin n → ℝ), g p ∂(volume.prod volume) := by
      change _ = ∫⁻ p : ℝ × (Fin n → ℝ), g p ∂volume
      rw [← hmp.lintegral_comp hmeas_g]
      refine lintegral_congr fun x ↦ ?_
      rw [Fin.prod_univ_succ]; rfl
    rw [hvol_prod, lintegral_prod _ hmeas_g.aemeasurable]
    have hinner (t : ℝ) : ∫⁻ y : Fin n → ℝ, g (t, y) ∂volume =
        f 0 t * ∫⁻ y : Fin n → ℝ, ∏ j : Fin n, f j.succ (y j) ∂volume := by
      have hm : Measurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, f j.succ (y j)) :=
        Finset.measurable_prod Finset.univ fun (j : Fin n) _ ↦
          (hf j.succ).comp (measurable_pi_apply j)
      exact lintegral_const_mul (f 0 t) hm
    simp_rw [hinner]
    rw [lintegral_mul_const _ (hf 0), lintegral_fin_prod_eq_prod (n := n)
      (fun j : Fin n ↦ f j.succ) (fun j : Fin n ↦ hf j.succ), Fin.prod_univ_succ]

private lemma lintegral_fintype_prod_volume {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → ℝ, ∏ i : ι, f i (x i) ∂volume = ∏ i : ι, ∫⁻ t : ℝ, f i t ∂volume := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) e
  let g : (Fin (Fintype.card ι) → ℝ) → ℝ≥0∞ :=
    fun y ↦ ∏ k : Fin (Fintype.card ι), f (e.symm k) (y k)
  have hmeas_g : Measurable g :=
    Finset.measurable_prod Finset.univ fun k _ ↦ (hf (e.symm k)).comp (measurable_pi_apply k)
  have hcongr (x : ι → ℝ) (k : Fin (Fintype.card ι)) :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) e x) k = x (e.symm k) := by
    have h1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) e x) k =
        (Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) e x) k := rfl
    rw [h1, ← e.apply_symm_apply k, Equiv.piCongrLeft_apply_apply]; simp
  have hcomp : ∫⁻ x : ι → ℝ, ∏ i : ι, f i (x i) ∂volume =
      ∫⁻ y : Fin (Fintype.card ι) → ℝ, g y ∂volume := by
    rw [← hmp.lintegral_comp hmeas_g]
    refine lintegral_congr fun x ↦ Fintype.prod_equiv e (fun i ↦ f i (x i))
      (fun k ↦ f (e.symm k)
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) e x) k)) fun i ↦ by
      rw [hcongr]; simp
  rw [hcomp, lintegral_fin_prod_eq_prod (fun k ↦ f (e.symm k)) fun k ↦ hf (e.symm k)]
  exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

private lemma pi_withDensity_eq_withDensity_prod {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite (volume.withDensity (f i))] :
    Measure.pi (fun i ↦ volume.withDensity (f i)) =
      (volume : Measure (ι → ℝ)).withDensity (fun x ↦ ∏ i : ι, f i (x i)) := by
  refine Measure.pi_eq (μ := fun i ↦ volume.withDensity (f i)) fun s hs ↦ ?_
  rw [withDensity_apply _ (.univ_pi hs)]
  have hind : ∀ x : ι → ℝ, (Set.univ.pi s).indicator (fun y ↦ ∏ i : ι, f i (y i)) x =
      ∏ i : ι, (s i).indicator (f i) (x i) := by
    intro x; by_cases hx : ∀ i, x i ∈ s i
    · have hm : x ∈ Set.univ.pi s := by simpa using hx
      rw [Set.indicator_of_mem hm]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i) _).symm
    · have hm : x ∉ Set.univ.pi s := by simpa using hx
      push Not at hx; obtain ⟨i₀, hi₀⟩ := hx
      rw [Set.indicator_of_notMem hm]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [← lintegral_indicator (.univ_pi hs)]
  simp_rw [hind]
  rw [lintegral_fintype_prod_volume _ fun i ↦ (hf i).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

end RepulsionHelpers

/-- **GOE level repulsion `O_N(δ^2)`**: for every `N`, there exists `C_N > 0` such that for all
`δ > 0`, the probability that any two eigenvalues of `goeRealMatrix N` lie within `< δ` is
at most `C_N * δ ^ 2`. -/
theorem goe_level_repulsion (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      (gaussianMatrixMeasure N).real
        {g : Fin N × Fin N → ℝ | ∃ i j : Fin N, i ≠ j ∧
          |goeOrderedEigenvalues N g i - goeOrderedEigenvalues N g j| < δ} ≤
        C * δ ^ 2 := by
  by_cases hN2 : N < 2
  · refine ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩
    have hempty : {g : Fin N × Fin N → ℝ | ∃ i j : Fin N, i ≠ j ∧
        |goeOrderedEigenvalues N g i - goeOrderedEigenvalues N g j| < δ} = ∅ := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i j hij; exact (hij (Fin.ext (by omega))).elim
    rw [hempty, measureReal_empty]; positivity
  push Not at hN2
  let m : ℕ := N * N
  let B : ℝ := (8 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (1 / 4)
  let C : ℝ := (N : ℝ) * (goeOrderedNormalizingConst N)⁻¹ * B *
    (2 * Real.sqrt Real.pi) ^ (N - 1)
  have hC_pos : 0 < C := by
    have hnorm := goeOrderedNormalizingConst_pos N
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    dsimp only [C, B]; positivity
  refine ⟨C, hC_pos, fun δ hδ ↦ ?_⟩
  let S : Set (Fin N → ℝ) := {x | ∃ i j : Fin N, i ≠ j ∧ |x i - x j| < δ}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j),
        {x : Fin N → ℝ | |x i - x j| < δ} := by ext x; simp [S]
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_lt (continuous_abs.measurable.comp
        ((measurable_pi_apply i).sub (measurable_pi_apply j))) measurable_const
  have hmap : (gaussianMatrixMeasure N).real (goeOrderedEigenvalues N ⁻¹' S) =
      ((volume : Measure (Fin N → ℝ)).withDensity (goeOrderedPDF N)).real S := by
    rw [← law_goeOrderedEigenvalues_eq_withDensity N, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_goeOrderedEigenvalues N) hS_meas]
  change (gaussianMatrixMeasure N).real (goeOrderedEigenvalues N ⁻¹' S) ≤ C * δ ^ 2
  rw [hmap, measureReal_def, withDensity_apply _ hS_meas]
  let A (k : Fin (N - 1)) : Set (Fin N → ℝ) :=
    {x | x ∈ goeOrderedChamber N ∧ x ⟨k.val, by omega⟩ - x ⟨k.val + 1, by omega⟩ < δ}
  have hA_meas (k : Fin (N - 1)) : MeasurableSet (A k) :=
    (measurableSet_goeOrderedChamber N).inter
      (measurableSet_lt ((measurable_pi_apply _).sub (measurable_pi_apply _)) measurable_const)
  have hsub_union : S ∩ goeOrderedChamber N ⊆ ⋃ k : Fin (N - 1), A k := by
    rintro x ⟨⟨i, j, hij, hlt⟩, hch⟩
    have hanti : StrictAnti x := by rwa [goeOrderedChamber_def] at hch
    rw [Set.mem_iUnion]
    rcases lt_or_gt_of_ne hij with hltij | hltji
    · have hi1 : i.val < N - 1 := by have := Fin.lt_def.mp hltij; have := j.isLt; omega
      refine ⟨⟨i.val, hi1⟩, hch, ?_⟩
      have h1 : x ⟨i.val + 1, by omega⟩ ≥ x j :=
        hanti.antitone (Fin.le_def.mpr (by have := Fin.lt_def.mp hltij; dsimp; omega))
      have hpos : 0 < x i - x j := sub_pos.mpr (hanti hltij)
      rw [abs_of_pos hpos] at hlt; linarith
    · have hj1 : j.val < N - 1 := by have := Fin.lt_def.mp hltji; have := i.isLt; omega
      refine ⟨⟨j.val, hj1⟩, hch, ?_⟩
      have h1 : x ⟨j.val + 1, by omega⟩ ≥ x i :=
        hanti.antitone (Fin.le_def.mpr (by have := Fin.lt_def.mp hltji; dsimp; omega))
      have hpos : 0 < x j - x i := sub_pos.mpr (hanti hltji)
      rw [abs_sub_comm, abs_of_pos hpos] at hlt; linarith
  have hset_eq : ∫⁻ x in S, goeOrderedPDF N x ∂volume =
      ∫⁻ x in S ∩ goeOrderedChamber N, goeOrderedPDF N x ∂volume := by
    rw [← lintegral_indicator hS_meas,
      ← lintegral_indicator (hS_meas.inter (measurableSet_goeOrderedChamber N))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hch : x ∈ goeOrderedChamber N
    · by_cases hS : x ∈ S <;> simp [hch, hS]
    · simp [hch, goeOrderedPDF_def]
  have hbound_k (k : Fin (N - 1)) :
      ∫⁻ x in A k, goeOrderedPDF N x ∂volume ≤
        ENNReal.ofReal ((goeOrderedNormalizingConst N)⁻¹ * B *
          (2 * Real.sqrt Real.pi) ^ (N - 1) * δ ^ 2) := by
    let k0 : Fin N := ⟨k.val, by omega⟩
    let k1 : Fin N := ⟨k.val + 1, by omega⟩
    have hk01 : k0 < k1 := Fin.lt_def.mpr (by dsimp [k0, k1]; omega)
    have hpt (x : Fin N → ℝ) (hx : x ∈ A k) :
        goeOrderedPDFReal N x ≤ (goeOrderedNormalizingConst N)⁻¹ * B * δ *
          (Set.Ioo (x k1) (x k1 + δ)).indicator (fun _ ↦ (1 : ℝ)) (x k0) *
          ∏ r ∈ Finset.univ.erase k0, Real.exp (-(1 / 4 : ℝ) * (x r) ^ 2) := by
      have hch : x ∈ goeOrderedChamber N := hx.1
      have hanti : StrictAnti x := by rwa [goeOrderedChamber_def] at hch
      rw [goeOrderedPDFReal_of_mem N hx.1]
      have hx_mem : x k0 ∈ Set.Ioo (x k1) (x k1 + δ) := ⟨hanti hk01, by linarith [hx.2]⟩
      rw [Set.indicator_of_mem hx_mem, mul_one]
      let s : ℝ := ∑ r : Fin N, (x r) ^ 2
      have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hpair_le (i j : Fin N) : |x i - x j| ≤ 2 * (1 + s) := by
        have hi : (x i) ^ 2 ≤ s :=
          Finset.single_le_sum (fun r _ ↦ sq_nonneg (x r)) (Finset.mem_univ i)
        have hj : (x j) ^ 2 ≤ s :=
          Finset.single_le_sum (fun r _ ↦ sq_nonneg (x r)) (Finset.mem_univ j)
        have hai : |x i| ≤ 1 + (x i) ^ 2 := by nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i)]
        have haj : |x j| ≤ 1 + (x j) ^ 2 := by nlinarith [sq_nonneg (|x j| - 1), sq_abs (x j)]
        exact (abs_sub (x i) (x j)).trans (by linarith)
      have hvand : twVdmProd₁ x ≤ δ * (2 * (1 + s)) ^ m := by
        rw [twVdmProd_def]
        let P : Finset (Fin N × Fin N) := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
        have hP_prod : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j|) =
            ∏ p ∈ P, |x p.1 - x p.2| := by
          dsimp only [P]; rw [Finset.prod_filter, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Finset.prod_filter]; congr 1; ext j; simp
        have hmem_k : (k0, k1) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk01⟩
        rw [hP_prod, ← Finset.mul_prod_erase P (fun p ↦ |x p.1 - x p.2|) hmem_k]
        have hk_le : |x k0 - x k1| ≤ δ := by
          rw [abs_of_pos (sub_pos.mpr (hanti hk01))]; exact hx.2.le
        have hcard_le : (P.erase (k0, k1)).card ≤ m :=
          Finset.card_erase_le.trans ((Finset.card_le_univ P).trans_eq (by simp [m]))
        have hrest : ∏ p ∈ P.erase (k0, k1), |x p.1 - x p.2| ≤ (2 * (1 + s)) ^ m :=
          (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun p _ ↦ hpair_le p.1 p.2)).trans
            (by rw [Finset.prod_const]; exact pow_le_pow_right₀ (by linarith) hcard_le)
        exact mul_le_mul hk_le hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hδ.le
      have hexp_pow : (2 * (1 + s)) ^ m * Real.exp (-s / 2) ≤ B * Real.exp (-s / 4) := by
        have hfact := Real.pow_div_factorial_le_exp ((1 + s) / 4) (by linarith) m
        have h1 : (1 + s) ^ m ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 + s) / 4) := by
          rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hfact
          have : (1 + s) ^ m / (4 : ℝ) ^ m ≤ Real.exp ((1 + s) / 4) * (m.factorial : ℝ) := hfact
          rw [div_le_iff₀ (by positivity)] at this; linarith
        have h2 : (2 * (1 + s)) ^ m ≤ B * Real.exp (s / 4) := by
          rw [mul_pow]
          calc (2 : ℝ) ^ m * (1 + s) ^ m
              ≤ (2 : ℝ) ^ m * ((4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp ((1 + s) / 4)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = B * Real.exp (s / 4) := by
                dsimp only [B]
                rw [show (1 + s) / 4 = 1 / 4 + s / 4 by ring, Real.exp_add,
                  show (8 : ℝ) ^ m = (2 : ℝ) ^ m * (4 : ℝ) ^ m by rw [← mul_pow]; norm_num]
                ring
        calc (2 * (1 + s)) ^ m * Real.exp (-s / 2)
            ≤ (B * Real.exp (s / 4)) * Real.exp (-s / 2) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = B * Real.exp (-s / 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hexp_drop : Real.exp (-s / 4) ≤
          ∏ r ∈ Finset.univ.erase k0, Real.exp (-(1 / 4 : ℝ) * (x r) ^ 2) := by
        have hprod_all : Real.exp (-s / 4) =
            ∏ r : Fin N, Real.exp (-(1 / 4 : ℝ) * (x r) ^ 2) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; dsimp only [s]; ring
        rw [hprod_all, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
        have hle1 : Real.exp (-(1 / 4 : ℝ) * (x k0) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x k0)])
        exact (mul_le_mul_of_nonneg_right hle1
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)).trans_eq (one_mul _)
      have hnorm_nn : 0 ≤ (goeOrderedNormalizingConst N)⁻¹ :=
        inv_nonneg.mpr (goeOrderedNormalizingConst_pos N).le
      calc (goeOrderedNormalizingConst N)⁻¹ * twVdmProd₁ x * Real.exp (-s / 2)
          ≤ (goeOrderedNormalizingConst N)⁻¹ * (δ * (2 * (1 + s)) ^ m) * Real.exp (-s / 2) := by
            gcongr
        _ = (goeOrderedNormalizingConst N)⁻¹ * δ * ((2 * (1 + s)) ^ m * Real.exp (-s / 2)) := by
            ring
        _ ≤ (goeOrderedNormalizingConst N)⁻¹ * δ * (B * Real.exp (-s / 4)) := by gcongr
        _ ≤ (goeOrderedNormalizingConst N)⁻¹ * δ *
              (B * ∏ r ∈ Finset.univ.erase k0, Real.exp (-(1 / 4 : ℝ) * (x r) ^ 2)) := by gcongr
        _ = (goeOrderedNormalizingConst N)⁻¹ * B * δ *
              ∏ r ∈ Finset.univ.erase k0, Real.exp (-(1 / 4 : ℝ) * (x r) ^ 2) := by ring
    let M : ℕ := N - 1
    have hMN : M + 1 = N := by omega
    let eN : Fin N ≃ Fin (M + 1) := finCongr hMN.symm
    let k0' : Fin (M + 1) := eN k0
    let k1' : Fin (M + 1) := eN k1
    have hk01' : k0' ≠ k1' := fun h ↦ hk01.ne (eN.injective h)
    obtain ⟨j1, hj1⟩ : ∃ j1 : Fin M, k0'.succAbove j1 = k1' :=
      Fin.exists_succAbove_eq hk01'.symm
    let g_dom (x : Fin N → ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal ((goeOrderedNormalizingConst N)⁻¹ * B * δ) *
        (Set.Ioo (x k1) (x k1 + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x k0) *
        ∏ r ∈ Finset.univ.erase k0, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * (x r) ^ 2))
    have hle_dom : ∫⁻ x in A k, goeOrderedPDF N x ∂volume ≤ ∫⁻ x, g_dom x ∂volume := by
      rw [← lintegral_indicator (hA_meas k)]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ A k
      · have hch : x ∈ goeOrderedChamber N := hx.1
        have hanti : StrictAnti x := by rwa [goeOrderedChamber_def] at hch
        rw [Set.indicator_of_mem hx, goeOrderedPDF_def]
        refine (ENNReal.ofReal_le_ofReal (hpt x hx)).trans ?_
        have hx_mem : x k0 ∈ Set.Ioo (x k1) (x k1 + δ) := ⟨hanti hk01, by linarith [hx.2]⟩
        simp only [g_dom, Set.indicator_of_mem hx_mem, mul_one]
        rw [ENNReal.ofReal_mul (by
          have := (goeOrderedNormalizingConst_pos N).le; dsimp only [B]; positivity),
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    refine hle_dom.trans_eq ?_
    have hmp1 := volume_measurePreserving_piCongrLeft (fun _ : Fin (M + 1) ↦ ℝ) eN
    have hmp2 := volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) k0'
    let Φ : (Fin N → ℝ) ≃ᵐ ℝ × (Fin M → ℝ) :=
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (M + 1) ↦ ℝ) eN).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) k0')
    have hΦ_mp : MeasurePreserving Φ volume (volume.prod volume) := hmp2.comp hmp1
    let g_pair : ℝ × (Fin M → ℝ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal ((goeOrderedNormalizingConst N)⁻¹ * B * δ) *
        ((Set.Ioo (p.2 j1) (p.2 j1 + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
          ∏ j : Fin M, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * (p.2 j) ^ 2)))
    have hg_eq : ∀ x, g_dom x = g_pair (Φ x) := fun x ↦ by
      have hcongr (i : Fin (M + 1)) :
          MeasurableEquiv.piCongrLeft (fun _ : Fin (M + 1) ↦ ℝ) eN x i = x (eN.symm i) := by
        have h1 : MeasurableEquiv.piCongrLeft (fun _ : Fin (M + 1) ↦ ℝ) eN x i =
            Equiv.piCongrLeft (fun _ : Fin (M + 1) ↦ ℝ) eN x i := rfl
        rw [h1, ← eN.apply_symm_apply i, Equiv.piCongrLeft_apply_apply]; simp
      have hx0 : (Φ x).1 = x k0 := by
        change MeasurableEquiv.piCongrLeft (fun _ : Fin (M + 1) ↦ ℝ) eN x k0' = x k0
        rw [hcongr]; simp [k0']
      have hxj (j : Fin M) : (Φ x).2 j = x (eN.symm (k0'.succAbove j)) := by
        change MeasurableEquiv.piCongrLeft (fun _ : Fin (M + 1) ↦ ℝ) eN x (k0'.succAbove j) = _
        exact hcongr _
      have hx1 : (Φ x).2 j1 = x k1 := by rw [hxj, hj1]; simp [k1']
      have hprod_eq : (∏ r ∈ Finset.univ.erase k0,
            ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * (x r) ^ 2))) =
          ∏ j : Fin M, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ((Φ x).2 j) ^ 2)) := by
        refine Finset.prod_bij (fun r hr ↦
            (Fin.exists_succAbove_eq (show eN r ≠ k0' from fun h ↦
              (Finset.mem_erase.mp hr).1 (eN.injective h))).choose)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have ha' := (Fin.exists_succAbove_eq (show eN a ≠ k0' from fun h ↦
              (Finset.mem_erase.mp ha).1 (eN.injective h))).choose_spec
            have hb' := (Fin.exists_succAbove_eq (show eN b ≠ k0' from fun h ↦
              (Finset.mem_erase.mp hb).1 (eN.injective h))).choose_spec
            rw [h, hb'] at ha'; exact eN.injective ha'.symm)
          (fun j _ ↦ ⟨eN.symm (k0'.succAbove j),
            Finset.mem_erase.mpr ⟨fun h ↦ Fin.succAbove_ne k0' j (by
              simpa [k0'] using congrArg eN h), Finset.mem_univ _⟩,
            Fin.succAbove_right_injective (p := k0') (by
              have hs := (Fin.exists_succAbove_eq (show eN (eN.symm (k0'.succAbove j)) ≠ k0' from
                by simp [Fin.succAbove_ne k0' j])).choose_spec
              rw [hs]; simp)⟩)
          (fun r hr ↦ by
            have hs := (Fin.exists_succAbove_eq (show eN r ≠ k0' from fun h ↦
              (Finset.mem_erase.mp hr).1 (eN.injective h))).choose_spec
            rw [hxj, hs]; simp)
      simp only [g_dom, g_pair, hx0, hx1, hprod_eq, mul_assoc]
    have hg_meas : Measurable g_pair := by
      have hind_m : Measurable fun p : ℝ × (Fin M → ℝ) ↦
          (Set.Ioo (p.2 j1) (p.2 j1 + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 := by
        let S_ioo : Set (ℝ × (Fin M → ℝ)) :=
          {p | p.2 j1 < p.1} ∩ {p | p.1 < p.2 j1 + δ}
        have hEq : (fun p : ℝ × (Fin M → ℝ) ↦
            (Set.Ioo (p.2 j1) (p.2 j1 + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) =
            S_ioo.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          funext p; by_cases hp : p.2 j1 < p.1 ∧ p.1 < p.2 j1 + δ <;> simp [S_ioo, hp]
        have hms1 : MeasurableSet {p : ℝ × (Fin M → ℝ) | p.2 j1 < p.1} :=
          measurableSet_lt (by fun_prop) measurable_fst
        have hms2 : MeasurableSet {p : ℝ × (Fin M → ℝ) | p.1 < p.2 j1 + δ} :=
          measurableSet_lt measurable_fst (by fun_prop)
        rw [hEq]; exact Measurable.indicator measurable_const (hms1.inter hms2)
      exact measurable_const.mul (hind_m.mul
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (measurable_const.mul
            (((measurable_pi_apply j).comp measurable_snd).pow_const 2)).exp.ennreal_ofReal))
    have hch_var : ∫⁻ x : Fin N → ℝ, g_dom x ∂volume =
        ∫⁻ p : ℝ × (Fin M → ℝ), g_pair p ∂(volume.prod volume) := by
      rw [← hΦ_mp.lintegral_comp hg_meas]; exact lintegral_congr hg_eq
    rw [hch_var, lintegral_prod_symm _ hg_meas.aemeasurable]
    have hinner (y : Fin M → ℝ) :
        ∫⁻ t : ℝ, g_pair (t, y) ∂volume =
          ENNReal.ofReal ((goeOrderedNormalizingConst N)⁻¹ * B * δ) *
            ENNReal.ofReal δ *
            ∏ j : Fin M, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * (y j) ^ 2)) := by
      have hm_t : Measurable (fun t : ℝ ↦
          (Set.Ioo (y j1) (y j1 + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
            ∏ j : Fin M, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * (y j) ^ 2))) :=
        (Measurable.indicator measurable_const measurableSet_Ioo).mul measurable_const
      change ∫⁻ t : ℝ, ENNReal.ofReal ((goeOrderedNormalizingConst N)⁻¹ * B * δ) *
          ((Set.Ioo (y j1) (y j1 + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
            ∏ j : Fin M, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * (y j) ^ 2))) ∂volume = _
      rw [lintegral_const_mul _ hm_t, lintegral_mul_const _ (Measurable.indicator measurable_const
        measurableSet_Ioo), lintegral_indicator measurableSet_Ioo, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, add_sub_cancel_left, one_mul, ← mul_assoc]
    simp_rw [hinner]
    have hm_y : Measurable (fun y : Fin M → ℝ ↦
        ∏ j : Fin M, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * (y j) ^ 2))) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (measurable_const.mul ((measurable_pi_apply j).pow_const 2)).exp.ennreal_ofReal
    have hprod_vol := lintegral_fintype_prod_volume
      (fun (_ : Fin M) (t : ℝ) ↦ ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * t ^ 2)))
      (fun _ ↦ (measurable_const.mul (measurable_id.pow_const 2)).exp.ennreal_ofReal)
    rw [lintegral_const_mul _ hm_y, hprod_vol]
    have hgauss : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * t ^ 2)) ∂volume =
        ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num))
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      congr 1
      rw [integral_gaussian (1 / 4 : ℝ), show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
        Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    simp_rw [hgauss, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnn1 : 0 ≤ (goeOrderedNormalizingConst N)⁻¹ * B * δ := by
      have := (goeOrderedNormalizingConst_pos N).le; dsimp only [B]; positivity
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hnn1,
      ← ENNReal.ofReal_mul (mul_nonneg hnn1 hδ.le)]
    congr 1; ring
  have htot : ∫⁻ x in S, goeOrderedPDF N x ∂volume ≤ ENNReal.ofReal (C * δ ^ 2) := by
    rw [hset_eq]
    calc ∫⁻ x in S ∩ goeOrderedChamber N, goeOrderedPDF N x ∂volume
        ≤ ∫⁻ x in ⋃ k : Fin (N - 1), A k, goeOrderedPDF N x ∂volume :=
          lintegral_mono_set hsub_union
      _ ≤ ∑' k : Fin (N - 1), ∫⁻ x in A k, goeOrderedPDF N x ∂volume :=
          lintegral_iUnion_le _ _
      _ = ∑ k : Fin (N - 1), ∫⁻ x in A k, goeOrderedPDF N x ∂volume := tsum_fintype _
      _ ≤ ∑ _k : Fin (N - 1), ENNReal.ofReal ((goeOrderedNormalizingConst N)⁻¹ * B *
            (2 * Real.sqrt Real.pi) ^ (N - 1) * δ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hbound_k k
      _ = ENNReal.ofReal (((N - 1 : ℕ) : ℝ) * ((goeOrderedNormalizingConst N)⁻¹ * B *
            (2 * Real.sqrt Real.pi) ^ (N - 1) * δ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C * δ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsub : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
          have hfac_nn : 0 ≤ (goeOrderedNormalizingConst N)⁻¹ * B *
              (2 * Real.sqrt Real.pi) ^ (N - 1) * δ ^ 2 := by
            have := (goeOrderedNormalizingConst_pos N).le; dsimp only [B]; positivity
          calc ((N - 1 : ℕ) : ℝ) * ((goeOrderedNormalizingConst N)⁻¹ * B *
                (2 * Real.sqrt Real.pi) ^ (N - 1) * δ ^ 2)
              ≤ (N : ℝ) * ((goeOrderedNormalizingConst N)⁻¹ * B *
                (2 * Real.sqrt Real.pi) ^ (N - 1) * δ ^ 2) :=
                mul_le_mul_of_nonneg_right hsub hfac_nn
            _ = C * δ ^ 2 := by dsimp only [C]; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Level repulsion `O_N(δ^2)` for ANY non-degenerate real symmetric Gaussian ensemble**:
uniform over all variance matrices `S` with `0 < a ≤ S i j ≤ b` for all `i, j : Fin N`. -/
theorem gaussEnsembleMeasure_level_repulsion (N : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Matrix (Fin N) (Fin N) ℝ),
      (∀ i j : Fin N, a ≤ S i j ∧ S i j ≤ b) →
      ∀ δ : ℝ, 0 < δ →
        (gaussEnsembleMeasure S).real
          {x : GoeUpTri N → ℝ | ∃ i j : Fin N, i ≠ j ∧
            |realSortedEigenvalues (symmRealMatrixOfCoords x) i -
              realSortedEigenvalues (symmRealMatrixOfCoords x) j| < δ} ≤
          C * δ ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨C_goe, hC_goe, hrep_goe⟩ := goe_level_repulsion N
  let K : ℝ := (Real.sqrt (2 * b / a)) ^ (Fintype.card (GoeUpTri N))
  let C : ℝ := K * (C_goe / (2 * b))
  have hC_pos : 0 < C := by dsimp only [C, K]; positivity
  refine ⟨C, hC_pos, fun S hS δ hδ ↦ ?_⟩
  by_cases hN0 : N = 0
  · subst hN0
    have hempty : {x : GoeUpTri 0 → ℝ | ∃ i j : Fin 0, i ≠ j ∧
        |realSortedEigenvalues (symmRealMatrixOfCoords x) i -
          realSortedEigenvalues (symmRealMatrixOfCoords x) j| < δ} = ∅ := by
      ext x; simp
    rw [hempty, measureReal_empty]; positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  let S_dom : Matrix (Fin N) (Fin N) ℝ := (b * (N : ℝ)) • goeVarianceMatrix N
  have hdom : gaussEnsembleMeasure S ≤ ENNReal.ofReal K • gaussEnsembleMeasure S_dom := by
    rw [gaussEnsembleMeasure_def, gaussEnsembleMeasure_def]
    have hS_ne (p : GoeUpTri N) : Real.toNNReal (S p.val.1 p.val.2) ≠ 0 := by
      intro h0
      have := congrArg NNReal.toReal h0
      rw [Real.coe_toNNReal _ (ha.le.trans (hS p.val.1 p.val.2).1), NNReal.coe_zero] at this
      linarith [(hS p.val.1 p.val.2).1]
    have hD_pos (p : GoeUpTri N) : 0 < S_dom p.val.1 p.val.2 := by
      dsimp only [S_dom]; rw [Matrix.smul_apply, smul_eq_mul, goeVarianceMatrix_apply]
      split_ifs <;> positivity
    have hD_ne (p : GoeUpTri N) : Real.toNNReal (S_dom p.val.1 p.val.2) ≠ 0 := by
      intro h0
      have := congrArg NNReal.toReal h0
      rw [Real.coe_toNNReal _ (hD_pos p).le, NNReal.coe_zero] at this
      linarith [hD_pos p]
    have hpi1 : Measure.pi (fun p : GoeUpTri N ↦
        gaussianReal 0 (Real.toNNReal (S p.val.1 p.val.2))) =
        (volume : Measure (GoeUpTri N → ℝ)).withDensity
          (fun x ↦ ∏ p : GoeUpTri N, gaussianPDF 0 (Real.toNNReal (S p.val.1 p.val.2)) (x p)) := by
      have heq : (fun p : GoeUpTri N ↦ gaussianReal 0 (Real.toNNReal (S p.val.1 p.val.2))) =
          fun p : GoeUpTri N ↦ volume.withDensity (gaussianPDF 0 (Real.toNNReal
              (S p.val.1 p.val.2))) :=
        funext fun p ↦ gaussianReal_of_var_ne_zero 0 (hS_ne p)
      rw [heq]
      have _ (p : GoeUpTri N) :
          SigmaFinite (volume.withDensity (gaussianPDF 0 (Real.toNNReal (S p.val.1 p.val.2)))) := by
        rw [← gaussianReal_of_var_ne_zero 0 (hS_ne p)]; infer_instance
      exact pi_withDensity_eq_withDensity_prod _ fun _ ↦ measurable_gaussianPDF _ _
    have hpi2 : Measure.pi (fun p : GoeUpTri N ↦
        gaussianReal 0 (Real.toNNReal (S_dom p.val.1 p.val.2))) =
        (volume : Measure (GoeUpTri N → ℝ)).withDensity
          (fun x ↦ ∏ p : GoeUpTri N, gaussianPDF 0 (Real.toNNReal (S_dom p.val.1 p.val.2))
              (x p)) := by
      have heq : (fun p : GoeUpTri N ↦ gaussianReal 0 (Real.toNNReal (S_dom p.val.1 p.val.2))) =
          fun p : GoeUpTri N ↦
            volume.withDensity (gaussianPDF 0 (Real.toNNReal (S_dom p.val.1 p.val.2))) :=
        funext fun p ↦ gaussianReal_of_var_ne_zero 0 (hD_ne p)
      rw [heq]
      have _ (p : GoeUpTri N) :
          SigmaFinite (volume.withDensity (gaussianPDF 0 (Real.toNNReal
              (S_dom p.val.1 p.val.2)))) := by
        rw [← gaussianReal_of_var_ne_zero 0 (hD_ne p)]; infer_instance
      exact pi_withDensity_eq_withDensity_prod _ fun _ ↦ measurable_gaussianPDF _ _
    have hsmul_wd : ENNReal.ofReal K • (volume : Measure (GoeUpTri N → ℝ)).withDensity
        (fun x ↦ ∏ p : GoeUpTri N, gaussianPDF 0 (Real.toNNReal (S_dom p.val.1 p.val.2)) (x p)) =
        (volume : Measure (GoeUpTri N → ℝ)).withDensity
          (fun x ↦ ENNReal.ofReal K *
            ∏ p : GoeUpTri N, gaussianPDF 0 (Real.toNNReal (S_dom p.val.1 p.val.2)) (x p)) := by
      ext s hs
      rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs]
      exact (lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun p _ ↦
        (measurable_gaussianPDF _ _).comp (measurable_pi_apply p))).symm
    rw [hpi1, hpi2, hsmul_wd]
    refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
    have h1d (p : GoeUpTri N) :
        gaussianPDF 0 (Real.toNNReal (S p.val.1 p.val.2)) (x p) ≤
          ENNReal.ofReal (Real.sqrt (2 * b / a)) *
            gaussianPDF 0 (Real.toNNReal (S_dom p.val.1 p.val.2)) (x p) := by
      simp only [gaussianPDF_def, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      set v := S p.val.1 p.val.2
      set w := S_dom p.val.1 p.val.2
      have hv_pos : 0 < v := lt_of_lt_of_le ha (hS p.val.1 p.val.2).1
      have hw_pos : 0 < w := hD_pos p
      have hw_ge : b ≤ w := by
        dsimp only [w, S_dom]; rw [Matrix.smul_apply, smul_eq_mul, goeVarianceMatrix_apply]
        have : b * (N : ℝ) * ((if p.val.1 = p.val.2 then (2 : ℝ) else 1) / (N : ℝ)) =
            b * (if p.val.1 = p.val.2 then 2 else 1) := by field_simp [hNpos.ne']
        rw [this]; split_ifs <;> linarith
      have hw_le : w ≤ 2 * b := by
        dsimp only [w, S_dom]; rw [Matrix.smul_apply, smul_eq_mul, goeVarianceMatrix_apply]
        have : b * (N : ℝ) * ((if p.val.1 = p.val.2 then (2 : ℝ) else 1) / (N : ℝ)) =
            b * (if p.val.1 = p.val.2 then 2 else 1) := by field_simp [hNpos.ne']
        rw [this]; split_ifs <;> linarith
      have hvw : v ≤ w := (hS p.val.1 p.val.2).2.trans hw_ge
      simp only [sub_zero, Real.coe_toNNReal v hv_pos.le, Real.coe_toNNReal w hw_pos.le]
      have hexp : Real.exp (-(x p) ^ 2 / (2 * v)) ≤ Real.exp (-(x p) ^ 2 / (2 * w)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have hpre : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤
          Real.sqrt (2 * b / a) * (Real.sqrt (2 * Real.pi * w))⁻¹ := by
        rw [inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr (by positivity)),
          ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr (by positivity)),
          ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have : (2 * Real.pi * v) * (2 * b / a) = 2 * Real.pi * (2 * b * (v / a)) := by ring
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1va : 1 ≤ v / a := (one_le_div ha).mpr (hS p.val.1 p.val.2).1
        nlinarith
      calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x p) ^ 2 / (2 * v))
          ≤ (Real.sqrt (2 * b / a) * (Real.sqrt (2 * Real.pi * w))⁻¹) *
              Real.exp (-(x p) ^ 2 / (2 * w)) :=
            mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)
        _ = Real.sqrt (2 * b / a) *
              ((Real.sqrt (2 * Real.pi * w))⁻¹ * Real.exp (-(x p) ^ 2 / (2 * w))) := by ring
    calc ∏ p : GoeUpTri N, gaussianPDF 0 (Real.toNNReal (S p.val.1 p.val.2)) (x p)
        ≤ ∏ p : GoeUpTri N, (ENNReal.ofReal (Real.sqrt (2 * b / a)) *
            gaussianPDF 0 (Real.toNNReal (S_dom p.val.1 p.val.2)) (x p)) :=
          Finset.prod_le_prod fun p _ ↦ h1d p
      _ = ENNReal.ofReal K *
            ∏ p : GoeUpTri N, gaussianPDF 0 (Real.toNNReal (S_dom p.val.1 p.val.2)) (x p) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  let E : Set (Matrix (Fin N) (Fin N) ℝ) :=
    {A | ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j),
        {A : Matrix (Fin N) (Fin N) ℝ |
          |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ} := by ext A; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_lt (continuous_abs.measurable.comp
        (((measurable_pi_apply i).comp (measurable_realSortedEigenvalues N)).sub
          ((measurable_pi_apply j).comp (measurable_realSortedEigenvalues N))))
        measurable_const
  let sc1 : ℝ → ℝ := fun y ↦ Real.sqrt (b * (N : ℝ)) * y
  let scCoord : (GoeUpTri N → ℝ) → (GoeUpTri N → ℝ) := fun x p ↦ sc1 (x p)
  let scMat : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun A ↦ Real.sqrt (b * (N : ℝ)) • A
  have hscCoord_m : Measurable scCoord :=
    Measurable.of_eval fun p ↦ (measurable_const.mul measurable_id).comp (measurable_pi_apply p)
  have hscMat_m : Measurable scMat := measurable_const_smul_matrix _ measurable_id
  have hSdom_law : (gaussEnsembleMeasure S_dom).map symmRealMatrixOfCoords =
      (gaussianMatrixMeasure N).map (fun g ↦ Real.sqrt (2 * b) • goeRealMatrix N g) := by
    have hscale_coord : (gaussEnsembleMeasure (goeVarianceMatrix N)).map scCoord =
        gaussEnsembleMeasure S_dom := by
      rw [gaussEnsembleMeasure_def, gaussEnsembleMeasure_def]
      change (Measure.pi fun p : GoeUpTri N ↦
          gaussianReal 0 (Real.toNNReal (goeVarianceMatrix N p.val.1 p.val.2))).map
          (fun x p ↦ sc1 (x p)) = _
      rw [Measure.pi_map_pi (f := fun _ : GoeUpTri N ↦ sc1)
        (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
      congr 1; funext p; dsimp only [sc1]
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.eq
      have hgoe_nn : 0 ≤ goeVarianceMatrix N p.val.1 p.val.2 := by
        rw [goeVarianceMatrix_apply]; split_ifs <;> positivity
      have hdom_nn : 0 ≤ S_dom p.val.1 p.val.2 := by
        dsimp only [S_dom]; rw [Matrix.smul_apply, smul_eq_mul]; positivity
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt (by positivity : 0 ≤ b * (N : ℝ)),
        Real.coe_toNNReal _ hgoe_nn, S_dom, Matrix.smul_apply, smul_eq_mul]
      rw [Real.coe_toNNReal _ (by positivity)]
    have hlin_c : symmRealMatrixOfCoords ∘ scCoord = scMat ∘ symmRealMatrixOfCoords := by
      funext x; ext i j; by_cases h : i ≤ j
      · simp [scCoord, sc1, scMat, symmRealMatrixOfCoords_apply_of_le _ h]
      · simp [scCoord, sc1, scMat, symmRealMatrixOfCoords_apply_of_gt _ (lt_of_not_ge h)]
    have hlin_g : scMat ∘ goeScaledMatrix N =
        fun g ↦ Real.sqrt (2 * b) • goeRealMatrix N g := by
      funext g
      dsimp only [Function.comp_apply, scMat]
      rw [goeScaledMatrix_def, smul_smul, ← Real.sqrt_mul (by positivity)]
      congr 2; field_simp [hNpos.ne']
    rw [← hscale_coord,
      Measure.map_map (continuous_symmRealMatrixOfCoords N).measurable hscCoord_m,
      hlin_c, ← Measure.map_map hscMat_m (continuous_symmRealMatrixOfCoords N).measurable,
      gaussEnsembleMeasure_goe_map_real_eq N,
      Measure.map_map hscMat_m (measurable_goeScaledMatrix N), hlin_g]
  have h1 : (gaussEnsembleMeasure S).real (symmRealMatrixOfCoords ⁻¹' E) ≤
      K * (gaussEnsembleMeasure S_dom).real (symmRealMatrixOfCoords ⁻¹' E) := by
    have hle := hdom (symmRealMatrixOfCoords ⁻¹' E)
    simp only [smul_apply, smul_eq_mul] at hle
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp only [K]; positivity)] at hto
    simpa [measureReal_def] using hto
  have h2 : (gaussEnsembleMeasure S_dom).real (symmRealMatrixOfCoords ⁻¹' E) =
      (gaussianMatrixMeasure N).real
        {g | ∃ i j : Fin N, i ≠ j ∧
          |goeOrderedEigenvalues N g i - goeOrderedEigenvalues N g j| < δ / Real.sqrt (2 * b)} := by
    let fG : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
      fun g ↦ Real.sqrt (2 * b) • goeRealMatrix N g
    have hfG_m : Measurable fG := measurable_const_smul_matrix _ (measurable_goeRealMatrix N)
    have hset : fG ⁻¹' E =
        {g | ∃ i j : Fin N, i ≠ j ∧
          |goeOrderedEigenvalues N g i - goeOrderedEigenvalues N g j| < δ / Real.sqrt (2 * b)} := by
      ext g; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, fG]
      refine exists_congr fun i ↦ exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
      rw [realSortedEigenvalues_smul_of_nonneg (isHermitian_goeRealMatrix N g) (Real.sqrt_nonneg _),
        realSortedEigenvalues_smul_of_nonneg (isHermitian_goeRealMatrix N g) (Real.sqrt_nonneg _),
        ← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        realSortedEigenvalues_eq_eigenvalues₀ (isHermitian_goeRealMatrix N g),
        realSortedEigenvalues_eq_eigenvalues₀ (isHermitian_goeRealMatrix N g),
        ← goeOrderedEigenvalues_def, ← goeOrderedEigenvalues_def,
        lt_div_iff₀' (Real.sqrt_pos.mpr (by positivity))]
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (continuous_symmRealMatrixOfCoords N).measurable hE_meas,
      hSdom_law, Measure.map_apply hfG_m hE_meas, hset]
  have hrep := hrep_goe (δ / Real.sqrt (2 * b)) (div_pos hδ (Real.sqrt_pos.mpr (by positivity)))
  calc (gaussEnsembleMeasure S).real (symmRealMatrixOfCoords ⁻¹' E)
      ≤ K * (C_goe * (δ / Real.sqrt (2 * b)) ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2 ▸ hrep) (by dsimp only [K]; positivity))
    _ = C * δ ^ 2 := by
        dsimp only [C]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring

end ProbabilityTheory
