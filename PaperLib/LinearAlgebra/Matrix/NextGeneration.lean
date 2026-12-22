module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
import PaperLib.LinearAlgebra.Matrix.SmallGain
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# M-Matrix Hurwitz Equivalence and Next-Generation Matrix Spectral Thresholds

This module establishes the spectral equivalence between nonsingular M-matrices and Hurwitz-stable
Metzler matrices, introduces the next-generation operator `F * V⁻¹` and its spectral threshold
`perronRoot (F * V⁻¹)` for regular nonnegative splittings `F - V`, proves explicit rank-one and
single-row spectral radius formulas, and proves the subcritical, critical, and supercritical
threshold equivalences under standard Lean axioms.

## Main declarations

* Hurwitz / spectral-bound / M-matrix equivalences: `Matrix.mem_spectrum_map_ofReal_iff`,
  `Matrix.isHurwitzStable_iff_spectralBound_lt_zero`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isHurwitzStable_neg`,
  `Matrix.IsZMatrix.isMMatrix_iff_spectralBound_neg_nonpos`.
* Spectral radius & next-generation formulas: `Matrix.perronRoot_mul_comm`,
  `Matrix.le_perronRoot_of_exists_nonneg_mulVec_ge`, `Matrix.perronRoot_vecMulVec`,
  `Matrix.perronRoot_eq_of_row_support`, `Matrix.nextGenerationMatrix`,
  `Matrix.nextGenerationNumber`, `Matrix.nextGenerationNumber_vecMulVec`,
  `Matrix.nextGenerationNumber_eq_of_row_support`.
* Threshold equivalences & `2 × 2` witnesses:
  `Matrix.isHurwitzStable_sub_iff_nextGenerationNumber_lt_one`,
  `Matrix.isMMatrix_sub_iff_nextGenerationNumber_le_one`,
  `Matrix.zero_lt_spectralBound_sub_iff_one_lt_nextGenerationNumber`,
  `Matrix.spectralBound_sub_eq_zero_iff_nextGenerationNumber_eq_one`,
  `Matrix.exists_pos_real_eigenvalue_sub_of_one_lt_nextGenerationNumber`,
  `Matrix.exists_subcritical_nextGeneration_finTwo`,
  `Matrix.exists_supercritical_nextGeneration_finTwo`,
  `Matrix.exists_not_isHurwitzStable_nextGeneration_lt_one_not_isNonsingularMMatrix_finTwo`.

## References

* Tridip Sardar, Sourav Rana, *Effective lockdown and role of hospital-based COVID-19
  transmission in some Indian states: An outbreak risk analysis*, arXiv:2005.01149 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Spectrum, Hurwitz stability, and spectral bound bridge -/

section HurwitzSpectralBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex scalar `z` lies in the complex spectrum of `A.map Complex.ofReal` if and only if
`z` is a complex root of the characteristic polynomial `A.charpoly`. -/
theorem mem_spectrum_map_ofReal_iff {A : Matrix ι ι ℝ} {z : ℂ} :
    z ∈ spectrum ℂ (A.map Complex.ofReal) ↔ Polynomial.aeval z A.charpoly = 0 := by
  have haeval : Polynomial.aeval z A.charpoly = (A.map Complex.ofReal).charpoly.eval z := by
    rw [charpoly_map_ofReal]
    exact (Polynomial.eval_map_algebraMap A.charpoly z).symm
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, haeval]

/-- On an empty index set, every real square matrix is vacuously Hurwitz stable. -/
@[simp]
theorem isHurwitzStable_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) : A.IsHurwitzStable := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  exact fun _ v hv _ ↦ False.elim (hv (funext fun i ↦ isEmptyElim i))

/-- On a nonempty finite index set, a real square matrix `A` is Hurwitz stable if and only if its
spectral bound satisfies `spectralBound A < 0`. -/
theorem isHurwitzStable_iff_spectralBound_lt_zero [Nonempty ι] (A : Matrix ι ι ℝ) :
    A.IsHurwitzStable ↔ spectralBound A < 0 := by
  rw [isHurwitzStable_iff]
  refine ⟨fun hA ↦ ?_, fun hs z hz ↦
    (re_le_spectralBound (mem_spectrum_map_ofReal_iff.mpr hz)).trans_lt hs⟩
  obtain ⟨μ, hμ, hre⟩ := exists_mem_spectrum_re_eq_spectralBound A
  exact hre ▸ hA μ (mem_spectrum_map_ofReal_iff.mp hμ)

/-- If `0 ≤ spectralBound A` on a nonempty index set, then `A` is not Hurwitz stable. -/
theorem not_isHurwitzStable_of_spectralBound_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (h : 0 ≤ spectralBound A) : ¬ A.IsHurwitzStable :=
  (isHurwitzStable_iff_spectralBound_lt_zero A).not.mpr (not_lt_of_ge h)

/-- If `0 < spectralBound A`, then `A.charpoly` admits a complex root with strictly positive real
part (note `0 < spectralBound A` automatically forces `ι` to be nonempty). -/
theorem exists_aeval_charpoly_eq_zero_re_pos_of_zero_lt_spectralBound {A : Matrix ι ι ℝ}
    (h : 0 < spectralBound A) :
    ∃ z : ℂ, Polynomial.aeval z A.charpoly = 0 ∧ 0 < z.re := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact False.elim (lt_irrefl 0 (spectralBound_of_isEmpty A ▸ h))
  · obtain ⟨z, hz, hre⟩ := exists_mem_spectrum_re_eq_spectralBound A
    exact ⟨z, mem_spectrum_map_ofReal_iff.mp hz, hre.symm ▸ h⟩

/-- For a Metzler matrix `A` on a nonempty finite index set, the spectral bound `spectralBound A`
is itself a real root of `A.charpoly`. -/
theorem IsMetzler.aeval_charpoly_spectralBound [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    Polynomial.aeval (spectralBound A : ℂ) A.charpoly = 0 :=
  mem_spectrum_map_ofReal_iff.mp hA.exists_mulVec_eq_smul_spectralBound.1.1

end HurwitzSpectralBound

/-! ### 2. Z-matrices, Metzler negation, and M-matrix Hurwitz equivalence -/

section ZMatrixSign

variable {ι : Type*}

/-- The negation `-V` is Metzler if and only if `V` is a Z-matrix. -/
theorem isMetzler_neg_iff_isZMatrix {V : Matrix ι ι ℝ} :
    (-V).IsMetzler ↔ V.IsZMatrix := by
  rw [isMetzler_iff, isZMatrix_iff]
  exact ⟨fun h i j hij ↦ neg_nonneg.mp (h i j hij), fun h i j hij ↦ neg_nonneg.mpr (h hij)⟩

/-- The negation `-A` is a Z-matrix if and only if `A` is Metzler. -/
@[simp]
theorem isZMatrix_neg_iff_isMetzler {A : Matrix ι ι ℝ} :
    (-A).IsZMatrix ↔ A.IsMetzler := by
  rw [isZMatrix_iff, isMetzler_iff]
  exact ⟨fun h i j hij ↦ neg_nonpos.mp (h hij), fun h i j hij ↦ neg_nonpos.mpr (h i j hij)⟩

/-- Subtracting an entrywise nonnegative matrix `F` from a Z-matrix `V` yields a Z-matrix. -/
theorem isZMatrix_sub_of_isZMatrix_of_nonneg {V F : Matrix ι ι ℝ}
    (hV : V.IsZMatrix) (hF : F.IsEntrywiseNonneg) : (V - F).IsZMatrix := by
  rw [isZMatrix_iff] at hV ⊢
  rw [isEntrywiseNonneg_iff] at hF
  exact fun i j hij ↦ sub_nonpos_of_le ((hV hij).trans (hF i j))

/-- Subtracting a Z-matrix `V` from an entrywise nonnegative matrix `F` yields a Metzler matrix. -/
theorem isMetzler_sub_of_nonneg_of_isZMatrix {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsZMatrix) : (F - V).IsMetzler := by
  rw [show F - V = -(V - F) from (neg_sub V F).symm, isMetzler_neg_iff_isZMatrix]
  exact isZMatrix_sub_of_isZMatrix_of_nonneg hV hF

end ZMatrixSign

section MMatrixHurwitz

private lemma exists_nonneg_shift_of_isZMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.IsZMatrix) :
    ∃ (α : ℝ) (N : Matrix ι ι ℝ),
      0 < α ∧ N.IsEntrywiseNonneg ∧ V = α • (1 : Matrix ι ι ℝ) - N ∧
        N = -V + α • (1 : Matrix ι ι ℝ) := by
  let _ := Fintype.ofFinite ι
  let α : ℝ := (∑ i : ι, |V i i|) + 1
  refine ⟨α, -V + α • (1 : Matrix ι ι ℝ), by positivity,
    isEntrywiseNonneg_iff.mpr fun i j ↦ ?_, by ext i j; simp [sub_eq_add_neg, add_comm], rfl⟩
  by_cases hij : i = j
  · subst hij
    have hi : |V i i| ≤ ∑ k : ι, |V k k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (V k k)) (Finset.mem_univ i)
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, α]
    linarith [le_abs_self (V i i)]
  · rw [isZMatrix_iff] at hV
    simpa [hij] using hV hij

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectralBound_neg_sub_add [Nonempty ι] {N : Matrix ι ι ℝ}
    (hN : N.IsEntrywiseNonneg) (α : ℝ) :
    spectralBound (-(α • (1 : Matrix ι ι ℝ) - N)) + α = perronRoot N := by
  have hshift : -(α • (1 : Matrix ι ι ℝ) - N) + α • (1 : Matrix ι ι ℝ) = N := by ext; simp
  rw [← spectralBound_add_smul_one, hshift, (spectralBound_eq_perronRoot_of_nonneg hN).1]

/-- **Z-matrix / nonsingular M-matrix Hurwitz equivalence**: a real Z-matrix `V` is a nonsingular
M-matrix if and only if `-V` is Hurwitz stable. -/
theorem IsZMatrix.isNonsingularMMatrix_iff_isHurwitzStable_neg {V : Matrix ι ι ℝ}
    (hV : V.IsZMatrix) :
    V.IsNonsingularMMatrix ↔ (-V).IsHurwitzStable := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨fun _ ↦ isHurwitzStable_of_isEmpty (-V), fun _ ↦ isNonsingularMMatrix_iff.mpr ?_⟩
    exact ⟨1, 0, zero_le_one, isEntrywiseNonneg_zero, by simp [perronRoot_zero],
      Matrix.ext fun i ↦ isEmptyElim i⟩
  · rw [isHurwitzStable_iff_spectralBound_lt_zero, isNonsingularMMatrix_iff]
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro ⟨α, N, _, hN, hρ, rfl⟩
      linarith [spectralBound_neg_sub_add hN α]
    · obtain ⟨α, N, hα, hN, hVeq, hNeq⟩ := exists_nonneg_shift_of_isZMatrix hV
      refine ⟨α, N, hα.le, hN, ?_, hVeq⟩
      rw [← (spectralBound_eq_perronRoot_of_nonneg hN).1, hNeq, spectralBound_add_smul_one]
      linarith

/-- For every nonsingular M-matrix `V`, its negation `-V` is Hurwitz stable. -/
theorem IsNonsingularMMatrix.isHurwitzStable_neg {V : Matrix ι ι ℝ}
    (hV : V.IsNonsingularMMatrix) : (-V).IsHurwitzStable :=
  hV.isZMatrix.isNonsingularMMatrix_iff_isHurwitzStable_neg.mp hV

/-- On a nonempty finite index set, every nonsingular M-matrix `V` satisfies
`spectralBound (-V) < 0`. -/
theorem IsNonsingularMMatrix.spectralBound_neg_lt_zero [Nonempty ι] {V : Matrix ι ι ℝ}
    (hV : V.IsNonsingularMMatrix) : spectralBound (-V) < 0 :=
  (isHurwitzStable_iff_spectralBound_lt_zero (-V)).mp hV.isHurwitzStable_neg

/-- **Z-matrix / general M-matrix spectral-bound equivalence**: a real Z-matrix `V` is an M-matrix
if and only if `spectralBound (-V) ≤ 0`. -/
theorem IsZMatrix.isMMatrix_iff_spectralBound_neg_nonpos {V : Matrix ι ι ℝ}
    (hV : V.IsZMatrix) :
    V.IsMMatrix ↔ spectralBound (-V) ≤ 0 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨fun _ ↦ by simp, fun _ ↦ isMMatrix_iff.mpr ?_⟩
    exact ⟨0, 0, le_rfl, isEntrywiseNonneg_zero, by simp [perronRoot_zero],
      Matrix.ext fun i ↦ isEmptyElim i⟩
  · rw [isMMatrix_iff]
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro ⟨α, N, _, hN, hρ, rfl⟩
      linarith [spectralBound_neg_sub_add hN α]
    · obtain ⟨α, N, hα, hN, hVeq, hNeq⟩ := exists_nonneg_shift_of_isZMatrix hV
      refine ⟨α, N, hα.le, hN, ?_, hVeq⟩
      rw [← (spectralBound_eq_perronRoot_of_nonneg hN).1, hNeq, spectralBound_add_smul_one]
      linarith

/-- Every real M-matrix `V` satisfies `spectralBound (-V) ≤ 0`. -/
theorem IsMMatrix.spectralBound_neg_nonpos {V : Matrix ι ι ℝ} (hV : V.IsMMatrix) :
    spectralBound (-V) ≤ 0 :=
  hV.isZMatrix.isMMatrix_iff_spectralBound_neg_nonpos.mp hV

end MMatrixHurwitz

/-! ### 3. Spectral radius commutativity, Collatz–Wielandt lower bound, and rank-one formulas -/

section SpectralRadiusFormulas

variable {ι : Type*} [Fintype ι]

/-- The real spectral radius `perronRoot` is invariant under cyclic product order:
`perronRoot (A * B) = perronRoot (B * A)`. -/
theorem perronRoot_mul_comm (A B : Matrix ι ι ℝ) :
    perronRoot (A * B) = perronRoot (B * A) := by
  classical
  have hspec :
      spectrum ℂ ((A * B).map Complex.ofReal) = spectrum ℂ ((B * A).map Complex.ofReal) := by
    ext z
    rw [mem_spectrum_map_ofReal_iff, mem_spectrum_map_ofReal_iff, Matrix.charpoly_mul_comm]
  rw [perronRoot_def, perronRoot_def]
  congr 1
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

/-- **Collatz–Wielandt sub-eigenvector lower bound**: if `A` is entrywise nonnegative and `w` is a
nonzero entrywise nonnegative vector satisfying `μ * w i ≤ (A *ᵥ w) i` for all `i`, then
`μ ≤ perronRoot A`. -/
theorem le_perronRoot_of_exists_nonneg_mulVec_ge {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    {μ : ℝ} {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwne : w ≠ 0)
    (hAw : ∀ i, μ * w i ≤ (A *ᵥ w) i) : μ ≤ perronRoot A := by
  classical
  rcases le_or_gt μ 0 with hμ | hμ
  · exact hμ.trans (perronRoot_nonneg A)
  · by_contra! hlt
    have hM : (μ • (1 : Matrix ι ι ℝ) - A).IsNonsingularMMatrix :=
      isNonsingularMMatrix_iff.mpr ⟨μ, A, hμ.le, hA, hlt, rfl⟩
    have hnonneg : ∀ i, 0 ≤ ((μ • (1 : Matrix ι ι ℝ) - A) *ᵥ (-w)) i := fun i ↦ by
      simp only [mulVec_neg, sub_mulVec, smul_mulVec, one_mulVec, Pi.neg_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      linarith [hAw i]
    have hw_nonpos : ∀ i, 0 ≤ (-w) i := hM.nonneg_of_mulVec_nonneg hnonneg
    exact hwne (funext fun i ↦ le_antisymm (neg_nonneg.mp (hw_nonpos i)) (hw0 i))

/-- **Spectral radius of a rank-at-most-one outer product**: for any vectors `u w : ι → ℝ`,
`perronRoot (vecMulVec u w) = |w ⬝ᵥ u|`. -/
theorem perronRoot_vecMulVec (u w : ι → ℝ) :
    perronRoot (vecMulVec u w) = |w ⬝ᵥ u| := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [perronRoot_eq_zero_of_isEmpty, dotProduct]
  · by_cases hu : u = 0
    · subst hu
      rw [show vecMulVec (0 : ι → ℝ) w = 0 by ext; simp [vecMulVec_apply], perronRoot_zero]
      simp [dotProduct]
    · set A := vecMulVec u w
      set c : ℝ := w ⬝ᵥ u
      have huC_ne : (Complex.ofReal ∘ u) ≠ 0 := fun h0 ↦
        hu (funext fun i ↦ Complex.ofReal_injective (by simpa using congrFun h0 i))
      have hmul_vec : ∀ x : ι → ℂ,
          (A.map Complex.ofReal) *ᵥ x = (∑ j, (w j : ℂ) * x j) • (Complex.ofReal ∘ u) := by
        intro x; ext i
        simp only [mulVec, dotProduct, map_apply, A, vecMulVec_apply, Complex.ofReal_mul,
          Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hc_mem : (c : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
        rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
        refine ⟨Complex.ofReal ∘ u, huC_ne, ?_⟩
        rw [hmul_vec]; congr 1; simp [c, dotProduct]
      have hspec_sub : ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), z = 0 ∨ z = (c : ℂ) := by
        intro z hz
        rcases Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz with ⟨x, hxne, hzx⟩
        by_cases hz0 : z = 0
        · exact Or.inl hz0
        · right
          rw [hmul_vec] at hzx
          set α : ℂ := ∑ j, (w j : ℂ) * x j
          have hα0 : α ≠ 0 := fun h0 ↦ by
            rw [h0, zero_smul] at hzx
            exact (smul_eq_zero.mp hzx.symm).elim hz0 hxne
          have hx_eq : ∀ j, z * x j = α * (u j : ℂ) := fun j ↦ by
            simpa [Pi.smul_apply, Function.comp_apply, smul_eq_mul] using (congrFun hzx j).symm
          have hsum : z * α = α * (c : ℂ) := calc
            z * α = ∑ j, (w j : ℂ) * (z * x j) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = ∑ j, (w j : ℂ) * (α * (u j : ℂ)) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hx_eq j]
            _ = α * (c : ℂ) := by
              simp only [c, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          exact mul_right_cancel₀ hα0 (by linear_combination hsum)
      have hnorm_c : (‖(c : ℂ)‖₊ : ENNReal) = ENNReal.ofReal |c| := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
      have hrad : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal |c| := by
        rw [spectralRadius_eq_of_unital]
        refine le_antisymm (iSup₂_le fun z hz ↦ ?_)
          (hnorm_c ▸ le_iSup₂_of_le (c : ℂ) hc_mem le_rfl)
        rcases hspec_sub z hz with rfl | rfl
        · simp
        · exact hnorm_c.le
      rw [perronRoot_def, hrad, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- **Single-row spectral radius formula**: if `A` vanishes outside a single row `i₀`, then
`perronRoot A = |A i₀ i₀|`. -/
theorem perronRoot_eq_abs_of_row_support {A : Matrix ι ι ℝ} {i₀ : ι}
    (hrow : ∀ i, i ≠ i₀ → ∀ j, A i j = 0) : perronRoot A = |A i₀ i₀| := by
  classical
  have hA : A = vecMulVec (Pi.single i₀ (1 : ℝ)) (fun j ↦ A i₀ j) := by
    ext i j
    by_cases hi : i = i₀
    · subst hi; simp [vecMulVec_apply]
    · simp [vecMulVec_apply, hi, hrow i hi j]
  conv_lhs => rw [hA]
  rw [perronRoot_vecMulVec]
  congr 1
  rw [dotProduct, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
    (fun hi₀ ↦ False.elim (hi₀ (Finset.mem_univ i₀)))]
  simp

/-- If `A` vanishes outside row `i₀` and `0 ≤ A i₀ i₀` (in particular if `A` is entrywise
nonnegative), then `perronRoot A = A i₀ i₀`. -/
theorem perronRoot_eq_of_row_support {A : Matrix ι ι ℝ} {i₀ : ι}
    (hrow : ∀ i, i ≠ i₀ → ∀ j, A i j = 0) (hdiag : 0 ≤ A i₀ i₀) :
    perronRoot A = A i₀ i₀ := by
  rw [perronRoot_eq_abs_of_row_support hrow, abs_of_nonneg hdiag]

/-- **Single-column spectral radius formula**: if `A` vanishes outside a single column `j₀`, then
`perronRoot A = |A j₀ j₀|`. -/
theorem perronRoot_eq_abs_of_col_support {A : Matrix ι ι ℝ} {j₀ : ι}
    (hcol : ∀ i j, j ≠ j₀ → A i j = 0) : perronRoot A = |A j₀ j₀| := by
  rw [← perronRoot_transpose]
  exact perronRoot_eq_abs_of_row_support fun j hj i ↦ hcol i j hj

end SpectralRadiusFormulas

/-! ### 4. Next-generation matrix and next-generation number -/

section NextGenerationDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **next-generation matrix** `F * V⁻¹` associated with a nonnegative inflow/gain matrix `F`
and transition Z-matrix `V`. -/
noncomputable def nextGenerationMatrix (F V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  F * V⁻¹

/-- Definitional expansion of `Matrix.nextGenerationMatrix`. -/
theorem nextGenerationMatrix_def (F V : Matrix ι ι ℝ) :
    nextGenerationMatrix F V = F * V⁻¹ := by rfl

/-- Entrywise expansion of `Matrix.nextGenerationMatrix`. -/
@[simp]
theorem nextGenerationMatrix_apply (F V : Matrix ι ι ℝ) (i j : ι) :
    nextGenerationMatrix F V i j = ∑ k, F i k * V⁻¹ k j := by
  rw [nextGenerationMatrix_def, Matrix.mul_apply]

/-- The **next-generation number** (spectral threshold `perronRoot (F * V⁻¹)`) of `(F, V)`. -/
noncomputable def nextGenerationNumber (F V : Matrix ι ι ℝ) : ℝ :=
  perronRoot (F * V⁻¹)

/-- Definitional expansion of `Matrix.nextGenerationNumber`. -/
theorem nextGenerationNumber_def (F V : Matrix ι ι ℝ) :
    nextGenerationNumber F V = perronRoot (F * V⁻¹) := by rfl

/-- `Matrix.nextGenerationNumber F V` equals `perronRoot (nextGenerationMatrix F V)`. -/
theorem nextGenerationNumber_eq_perronRoot (F V : Matrix ι ι ℝ) :
    nextGenerationNumber F V = perronRoot (nextGenerationMatrix F V) := by rfl

/-- The next-generation number is always nonnegative. -/
theorem nextGenerationNumber_nonneg (F V : Matrix ι ι ℝ) :
    0 ≤ nextGenerationNumber F V :=
  perronRoot_nonneg _

/-- On an empty index set, the next-generation number is `0`. -/
@[simp]
theorem nextGenerationNumber_of_isEmpty [IsEmpty ι] (F V : Matrix ι ι ℝ) :
    nextGenerationNumber F V = 0 :=
  perronRoot_eq_zero_of_isEmpty _

/-- When `F = 0`, the next-generation number is `0`. -/
@[simp]
theorem nextGenerationNumber_zero_left (V : Matrix ι ι ℝ) :
    nextGenerationNumber (0 : Matrix ι ι ℝ) V = 0 := by
  simp [nextGenerationNumber_def, perronRoot_zero]

/-- When `F` is entrywise nonnegative and `V` is a nonsingular M-matrix, `nextGenerationMatrix F V`
is entrywise nonnegative. -/
theorem nextGenerationMatrix_isEntrywiseNonneg {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    (nextGenerationMatrix F V).IsEntrywiseNonneg := by
  rw [nextGenerationMatrix_def]
  exact hF.mul hV.inv_isEntrywiseNonneg

/-- **Rank-one outer-product formula for the next-generation number**: for `F = vecMulVec u c`,
`nextGenerationNumber (vecMulVec u c) V = |c ⬝ᵥ (V⁻¹ *ᵥ u)|`. -/
theorem nextGenerationNumber_vecMulVec (u c : ι → ℝ) (V : Matrix ι ι ℝ) :
    nextGenerationNumber (vecMulVec u c) V = |c ⬝ᵥ (V⁻¹ *ᵥ u)| := by
  have hmul : vecMulVec u c * V⁻¹ = vecMulVec u (c ᵥ* V⁻¹) := by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  rw [nextGenerationNumber_def, hmul, perronRoot_vecMulVec, dotProduct_mulVec]

/-- **Single-row next-generation number formula**: if `F` is entrywise nonnegative, `V` is a
nonsingular M-matrix, and `F` vanishes outside row `i₀`, then
`nextGenerationNumber F V = ∑ j, F i₀ j * V⁻¹ j i₀`. -/
theorem nextGenerationNumber_eq_of_row_support {F V : Matrix ι ι ℝ} {i₀ : ι}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix)
    (hrow : ∀ i, i ≠ i₀ → ∀ j, F i j = 0) :
    nextGenerationNumber F V = ∑ j, F i₀ j * V⁻¹ j i₀ := by
  have hnn : (F * V⁻¹).IsEntrywiseNonneg := hF.mul hV.inv_isEntrywiseNonneg
  have hrowK : ∀ i, i ≠ i₀ → ∀ j, (F * V⁻¹) i j = 0 := fun i hi j ↦ by
    simp [Matrix.mul_apply, hrow i hi]
  rw [nextGenerationNumber_def, perronRoot_eq_of_row_support hrowK (hnn i₀ i₀), Matrix.mul_apply]

end NextGenerationDefs

/-! ### 5. Diekmann–van den Driessche–Watmough spectral threshold theorem -/

section SpectralThreshold

private lemma perronRoot_smul_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) {c : ℝ} (hc : 0 ≤ c) :
    perronRoot (c • A) = c * perronRoot A := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [perronRoot_zero]
  · rcases isEmpty_or_nonempty ι with _ | _
    · simp [perronRoot_eq_zero_of_isEmpty]
    · apply le_antisymm
      · obtain ⟨r, hr0, hspec, v, hv0, hvne, hAv⟩ :=
          exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hA.smul hc i j)
        rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
        have hle : c⁻¹ * r ≤ perronRoot A :=
          le_perronRoot_of_exists_nonneg_mulVec_ge hA hv0 hvne fun i ↦ by
            have hi := congrFun hAv i
            simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul] at hi
            have hi' : (A *ᵥ v) i = c⁻¹ * r * v i := by
              calc (A *ᵥ v) i = c⁻¹ * (c * (A *ᵥ v) i) := by field_simp [hc_pos.ne']
                _ = c⁻¹ * r * v i := by rw [hi]; ring
            exact hi'.ge
        calc r = c * (c⁻¹ * r) := by field_simp [hc_pos.ne']
          _ ≤ c * perronRoot A := mul_le_mul_of_nonneg_left hle hc
      · obtain ⟨r, hr0, hspec, v, hv0, hvne, hAv⟩ :=
          exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hA i j)
        rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
        exact le_perronRoot_of_exists_nonneg_mulVec_ge (hA.smul hc) hv0 hvne fun i ↦ by
          have hi := congrFun hAv i
          simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul] at hi ⊢
          rw [hi, mul_assoc]

private lemma add_smul_one_eq_add_diagonal {ι : Type*} [DecidableEq ι]
    (V : Matrix ι ι ℝ) (ε : ℝ) :
    V + ε • (1 : Matrix ι ι ℝ) = V + diagonal (fun _ ↦ ε) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For an entrywise nonnegative `F` and Z-matrix `V`, `F - V` is Hurwitz stable if and only if
`V - F` is a nonsingular M-matrix. -/
theorem isHurwitzStable_sub_iff_isNonsingularMMatrix {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsZMatrix) :
    (F - V).IsHurwitzStable ↔ (V - F).IsNonsingularMMatrix := by
  rw [(isZMatrix_sub_of_isZMatrix_of_nonneg hV hF).isNonsingularMMatrix_iff_isHurwitzStable_neg,
    neg_sub]

/-- **Regular nonnegative M-splitting subthreshold equivalence**: for `F ≥ 0` and a nonsingular
M-matrix `V`, `V - F` is a nonsingular M-matrix if and only if `nextGenerationNumber F V < 1`. -/
theorem isNonsingularMMatrix_sub_iff_nextGenerationNumber_lt_one {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    (V - F).IsNonsingularMMatrix ↔ nextGenerationNumber F V < 1 := by
  rw [nextGenerationNumber_def]
  constructor
  · intro hVF
    rw [perronRoot_mul_comm]
    exact hVF.perronRoot_inv_mul_lt_one_of_isMSplitting (isMSplitting_iff.mpr ⟨rfl, hV, hF⟩)
  · intro hρ
    set K : Matrix ι ι ℝ := F * V⁻¹
    have hK : K.IsEntrywiseNonneg := hF.mul hV.inv_isEntrywiseNonneg
    have h13 :
        perronRoot K < 1 ↔
          IsUnit ((1 : ℝ) • (1 : Matrix ι ι ℝ) - K) ∧
            ((1 : ℝ) • (1 : Matrix ι ι ℝ) - K)⁻¹.IsEntrywiseNonneg :=
      (tfae_perronRoot_lt hK zero_lt_one).out 1 3
    have hunitK_nn := h13.mp hρ
    rw [one_smul] at hunitK_nn
    rcases hunitK_nn with ⟨hunitK, hinvK⟩
    have hV_det : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV.isUnit
    have hK_det : IsUnit (1 - K).det := (1 - K).isUnit_iff_isUnit_det.mp hunitK
    have hVinv_V : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV_det
    have hV_Vinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV_det
    have hK_Kinv : (1 - K) * (1 - K)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - K) hK_det
    have hfactor : (1 - K) * V = V - F := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVinv_V, Matrix.mul_one]
    have hmul_inv : (V - F) * (V⁻¹ * (1 - K)⁻¹) = 1 := by
      rw [← hfactor]
      calc (1 - K) * V * (V⁻¹ * (1 - K)⁻¹) = (1 - K) * (V * V⁻¹) * (1 - K)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hV_Vinv, Matrix.mul_one, hK_Kinv]
    rw [isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg]
    exact ⟨isZMatrix_sub_of_isZMatrix_of_nonneg hV.isZMatrix hF,
      isUnit_iff_exists_inv.mpr ⟨V⁻¹ * (1 - K)⁻¹, hmul_inv⟩,
      (Matrix.inv_eq_right_inv hmul_inv) ▸ hV.inv_isEntrywiseNonneg.mul hinvK⟩

/-- **Next-generation subthreshold Hurwitz stability theorem**: for `F ≥ 0` and a nonsingular
M-matrix `V`, `F - V` is Hurwitz stable if and only if `nextGenerationNumber F V < 1`. -/
theorem isHurwitzStable_sub_iff_nextGenerationNumber_lt_one {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    (F - V).IsHurwitzStable ↔ nextGenerationNumber F V < 1 :=
  (isHurwitzStable_sub_iff_isNonsingularMMatrix hF hV.isZMatrix).trans
    (isNonsingularMMatrix_sub_iff_nextGenerationNumber_lt_one hF hV)

/-- On a nonempty finite index set, `spectralBound (F - V) < 0` holds if and only if
`nextGenerationNumber F V < 1`. -/
theorem spectralBound_sub_lt_zero_iff_nextGenerationNumber_lt_one [Nonempty ι]
    {F V : Matrix ι ι ℝ} (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    spectralBound (F - V) < 0 ↔ nextGenerationNumber F V < 1 :=
  (isHurwitzStable_iff_spectralBound_lt_zero (F - V)).symm.trans
    (isHurwitzStable_sub_iff_nextGenerationNumber_lt_one hF hV)

private lemma isNonsingularMMatrix_smul {V : Matrix ι ι ℝ} (hV : V.IsNonsingularMMatrix)
    {c : ℝ} (hc : 0 < c) : (c • V).IsNonsingularMMatrix := by
  rcases isNonsingularMMatrix_iff.mp hV with ⟨α, N, hα, hN, hρ, rfl⟩
  refine isNonsingularMMatrix_iff.mpr ⟨c * α, c • N, mul_nonneg hc.le hα, hN.smul hc.le, ?_, ?_⟩
  · rw [perronRoot_smul_nonneg hN hc.le]; exact mul_lt_mul_of_pos_left hρ hc
  · ext i j; simp [mul_sub, mul_assoc]

private lemma inv_smul_eq {V : Matrix ι ι ℝ} (hV : IsUnit V) {c : ℝ} (hc : c ≠ 0) :
    (c • V)⁻¹ = c⁻¹ • V⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv V (V.isUnit_iff_isUnit_det.mp hV)]

private lemma exists_pos_entrywise_close_mul_add_smul_one_inv {F V : Matrix ι ι ℝ}
    (hV : V.IsNonsingularMMatrix) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ i j : ι, |(F * (V + ε • (1 : Matrix ι ι ℝ))⁻¹) i j - (F * V⁻¹) i j| < η := by
  have hV_det : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV.isUnit
  have hV_Vinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV_det
  have hVinv_V : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV_det
  have hlim_res : Filter.Tendsto (fun ε : ℝ ↦ (1 - (-ε) • V⁻¹)⁻¹) (nhds 0) (nhds 1) :=
    (tendsto_inv_one_sub_smul_nhds_zero V⁻¹).comp (by simpa using continuous_neg.tendsto (0 : ℝ))
  have hlim_prod :
      Filter.Tendsto (fun ε : ℝ ↦ F * ((1 - (-ε) • V⁻¹)⁻¹ * V⁻¹)) (nhds 0)
        (nhds (F * ((1 : Matrix ι ι ℝ) * V⁻¹))) :=
    ((continuous_const.mul (continuous_id.mul continuous_const)).tendsto
      (1 : Matrix ι ι ℝ)).comp hlim_res
  rw [Matrix.one_mul] at hlim_prod
  have hev_all :
      ∀ᶠ ε : ℝ in nhds 0,
        ∀ i j : ι, |(F * ((1 - (-ε) • V⁻¹)⁻¹ * V⁻¹)) i j - (F * V⁻¹) i j| < η := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hcont_ij : Continuous fun M : Matrix ι ι ℝ ↦ M i j :=
      (continuous_apply j).comp (continuous_apply i : Continuous fun M : Matrix ι ι ℝ ↦ M i)
    exact Metric.tendsto_nhds.mp ((hcont_ij.tendsto (F * V⁻¹)).comp hlim_prod) η hη
  rcases Metric.eventually_nhds_iff.mp hev_all with ⟨r_ball, hr_ball_pos, hr_ball⟩
  let ε : ℝ := r_ball / 2
  have hε_pos : 0 < ε := half_pos hr_ball_pos
  have hclose_raw :
      ∀ i j : ι, |(F * ((1 - (-ε) • V⁻¹)⁻¹ * V⁻¹)) i j - (F * V⁻¹) i j| < η :=
    hr_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hr_ball_pos)
  have hVε : (V + ε • (1 : Matrix ι ι ℝ)).IsNonsingularMMatrix :=
    add_smul_one_eq_add_diagonal V ε ▸ hV.add_diagonal fun _ ↦ hε_pos.le
  have hVε_inv : (V + ε • (1 : Matrix ι ι ℝ)) * (V + ε • (1 : Matrix ι ι ℝ))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((V + ε • (1 : Matrix ι ι ℝ)).isUnit_iff_isUnit_det.mp hVε.isUnit)
  have hmul_one :
      ((1 : Matrix ι ι ℝ) - (-ε) • V⁻¹) * ((V + ε • (1 : Matrix ι ι ℝ))⁻¹ * V) = 1 := by
    have hres_eq : (1 : Matrix ι ι ℝ) - (-ε) • V⁻¹ = V⁻¹ * (V + ε • (1 : Matrix ι ι ℝ)) := by
      rw [Matrix.mul_add, hVinv_V, Matrix.mul_smul, Matrix.mul_one, neg_smul, sub_neg_eq_add]
    rw [hres_eq]
    calc V⁻¹ * (V + ε • (1 : Matrix ι ι ℝ)) * ((V + ε • (1 : Matrix ι ι ℝ))⁻¹ * V)
        = V⁻¹ * ((V + ε • (1 : Matrix ι ι ℝ)) * (V + ε • (1 : Matrix ι ι ℝ))⁻¹) * V := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVε_inv, Matrix.mul_one, hVinv_V]
  have hprod_eq : (1 - (-ε) • V⁻¹)⁻¹ * V⁻¹ = (V + ε • (1 : Matrix ι ι ℝ))⁻¹ := by
    rw [Matrix.inv_eq_right_inv hmul_one, Matrix.mul_assoc, hV_Vinv, Matrix.mul_one]
  refine ⟨ε, hε_pos, fun i j ↦ ?_⟩
  rw [← hprod_eq]
  exact hclose_raw i j

/-- **Critical / subcritical M-matrix threshold equivalence**: for `F ≥ 0` and a nonsingular
M-matrix `V`, `V - F` is an M-matrix if and only if `nextGenerationNumber F V ≤ 1`. -/
theorem isMMatrix_sub_iff_nextGenerationNumber_le_one {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    (V - F).IsMMatrix ↔ nextGenerationNumber F V ≤ 1 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨fun _ ↦ by simp, fun _ ↦
      (isZMatrix_sub_of_isZMatrix_of_nonneg hV.isZMatrix hF).isMMatrix_iff_spectralBound_neg_nonpos
        |>.mpr (by simp)⟩
  · constructor
    · intro hM
      by_contra! hgt
      rw [nextGenerationNumber_def] at hgt
      set K : Matrix ι ι ℝ := F * V⁻¹
      have hK : K.IsEntrywiseNonneg := hF.mul hV.inv_isEntrywiseNonneg
      obtain ⟨ρ, hρ0, hspec, w, hw0, hwne, hKw⟩ :=
        exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hK i j)
      have hρ_eq : perronRoot K = ρ := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hρ0]
      rw [hρ_eq] at hgt
      let S : Finset ι := Finset.univ.filter fun i ↦ 0 < w i
      have hS_ne : S.Nonempty := by
        by_contra hS0
        rw [Finset.not_nonempty_iff_eq_empty] at hS0
        refine hwne (funext fun i ↦ ?_)
        have hi_not : i ∉ S := by simp [hS0]
        have hi_le : w i ≤ 0 := by simpa [S] using hi_not
        exact le_antisymm hi_le (hw0 i)
      let δ : ℝ := S.inf' hS_ne w
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
      let W : ℝ := ∑ j : ι, w j
      have hW_pos : 0 < W := by
        obtain ⟨i₀, hi₀⟩ := hS_ne
        exact lt_of_lt_of_le (Finset.mem_filter.mp hi₀).2
          (Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ i₀))
      let η : ℝ := (ρ - 1) / 2 * δ / W
      have hη_pos : 0 < η := by have : 0 < ρ - 1 := by linarith
                                positivity
      obtain ⟨ε, hε_pos, hclose⟩ :=
        exists_pos_entrywise_close_mul_add_smul_one_inv (F := F) hV hη_pos
      set Kε : Matrix ι ι ℝ := F * (V + ε • (1 : Matrix ι ι ℝ))⁻¹
      have hVε : (V + ε • (1 : Matrix ι ι ℝ)).IsNonsingularMMatrix :=
        add_smul_one_eq_add_diagonal V ε ▸ hV.add_diagonal fun _ ↦ hε_pos.le
      have hVFε : (V + ε • (1 : Matrix ι ι ℝ) - F).IsNonsingularMMatrix := by
        rw [show V + ε • (1 : Matrix ι ι ℝ) - F = V - F + ε • (1 : Matrix ι ι ℝ) by abel]
        exact (isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM).2 ε hε_pos
      have hρ_lt : perronRoot Kε < 1 := by
        have hlt := (isNonsingularMMatrix_sub_iff_nextGenerationNumber_lt_one hF hVε).mp hVFε
        rwa [nextGenerationNumber_def] at hlt
      have hKε_nn : Kε.IsEntrywiseNonneg := hF.mul hVε.inv_isEntrywiseNonneg
      have hsub_eig : ∀ i : ι, ((ρ + 1) / 2) * w i ≤ (Kε *ᵥ w) i := fun i ↦ by
        by_cases hi : i ∈ S
        · have hwi_ge : δ ≤ w i := Finset.inf'_le w hi
          have hdiff : (K *ᵥ w) i - (Kε *ᵥ w) i ≤ ((ρ - 1) / 2) * w i := by
            calc (K *ᵥ w) i - (Kε *ᵥ w) i
                = ∑ j : ι, (K i j - Kε i j) * w j := by
                  simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
              _ ≤ ∑ j : ι, η * w j := Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_right
                    ((le_abs_self _).trans (abs_sub_comm (K i j) (Kε i j) ▸ (hclose i j).le))
                    (hw0 j)
              _ = η * W := by rw [← Finset.mul_sum]
              _ = ((ρ - 1) / 2) * δ := by dsimp [η]; field_simp [hW_pos.ne']
              _ ≤ ((ρ - 1) / 2) * w i := mul_le_mul_of_nonneg_left hwi_ge (by linarith)
          have hKwi : (K *ᵥ w) i = ρ * w i := by
            simpa [Pi.smul_apply, smul_eq_mul] using congrFun hKw i
          linarith
        · have hwi0 : w i = 0 := le_antisymm (by simpa [S] using hi) (hw0 i)
          rw [hwi0, mul_zero]; exact hKε_nn.mulVec_nonneg hw0 i
      linarith [le_perronRoot_of_exists_nonneg_mulVec_ge hKε_nn hw0 hwne hsub_eig]
    · intro hle
      rw [nextGenerationNumber_def] at hle
      rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
      refine ⟨isZMatrix_sub_of_isZMatrix_of_nonneg hV.isZMatrix hF, fun ε hε ↦ ?_⟩
      rw [show V - F + ε • (1 : Matrix ι ι ℝ) = V + ε • (1 : Matrix ι ι ℝ) - F by abel]
      have hVε : (V + ε • (1 : Matrix ι ι ℝ)).IsNonsingularMMatrix :=
        add_smul_one_eq_add_diagonal V ε ▸ hV.add_diagonal fun _ ↦ hε.le
      rw [isNonsingularMMatrix_sub_iff_nextGenerationNumber_lt_one hF hVε, nextGenerationNumber_def]
      obtain ⟨α, N, _, hN, hρN, hVeq⟩ := isNonsingularMMatrix_iff.mp hV
      have hα_pos : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρN
      set c : ℝ := 1 + ε / α
      have hc_gt_one : 1 < c := by dsimp [c]; linarith [div_pos hε hα_pos]
      have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
      have hcV_le : ∀ i j : ι, (c • V) i j ≤ (V + ε • (1 : Matrix ι ι ℝ)) i j := fun i j ↦ by
        have hdiff_mat : V + ε • (1 : Matrix ι ι ℝ) - c • V = (ε / α) • N := by
          ext a b; rw [hVeq]; dsimp only [c]
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
              smul_eq_mul, mul_one]; field_simp [hα_pos.ne']; ring
          · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
              Matrix.one_apply_ne hab, smul_eq_mul, mul_zero]; ring
        have hdiff : (V + ε • (1 : Matrix ι ι ℝ)) i j - (c • V) i j = (ε / α) * N i j := by
          simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
            congrArg (fun M ↦ M i j) hdiff_mat
        linarith [mul_nonneg (div_pos hε hα_pos).le (hN i j)]
      have hinv_le := (isNonsingularMMatrix_smul hV hc_pos).inv_anti hVε.isZMatrix hcV_le
      have hprod_le : ∀ i j : ι,
          (F * (V + ε • (1 : Matrix ι ι ℝ))⁻¹) i j ≤ (c⁻¹ • (F * V⁻¹)) i j := fun i j ↦ by
        rw [inv_smul_eq hV.isUnit hc_pos.ne'] at hinv_le
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := hinv_le k j; rw [Matrix.smul_apply, smul_eq_mul] at hk
        linarith [mul_le_mul_of_nonneg_left hk (hF i k)]
      calc perronRoot (F * (V + ε • (1 : Matrix ι ι ℝ))⁻¹)
          ≤ perronRoot (c⁻¹ • (F * V⁻¹)) :=
            perronRoot_le_of_entrywise_le (hF.mul hVε.inv_isEntrywiseNonneg) hprod_le
        _ = c⁻¹ * perronRoot (F * V⁻¹) :=
            perronRoot_smul_nonneg (hF.mul hV.inv_isEntrywiseNonneg) (inv_pos.mpr hc_pos).le
        _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc_pos).le
        _ < 1 := by simpa using inv_lt_one_of_one_lt₀ hc_gt_one

/-- `spectralBound (F - V) ≤ 0` holds if and only if `nextGenerationNumber F V ≤ 1`. -/
theorem spectralBound_sub_nonpos_iff_nextGenerationNumber_le_one {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    spectralBound (F - V) ≤ 0 ↔ nextGenerationNumber F V ≤ 1 := by
  rw [← neg_sub V F,
    ← (isZMatrix_sub_of_isZMatrix_of_nonneg hV.isZMatrix hF).isMMatrix_iff_spectralBound_neg_nonpos,
    isMMatrix_sub_iff_nextGenerationNumber_le_one hF hV]

/-- **Superthreshold instability equivalence**: for `F ≥ 0` and a nonsingular M-matrix `V`,
`0 < spectralBound (F - V)` holds if and only if `1 < nextGenerationNumber F V`. -/
theorem zero_lt_spectralBound_sub_iff_one_lt_nextGenerationNumber {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    0 < spectralBound (F - V) ↔ 1 < nextGenerationNumber F V := by
  rw [← not_le, ← not_le, spectralBound_sub_nonpos_iff_nextGenerationNumber_le_one hF hV]

/-- **Critical spectral threshold equality**: on a nonempty finite index set, for `F ≥ 0` and a
nonsingular M-matrix `V`, `spectralBound (F - V) = 0` holds if and only if
`nextGenerationNumber F V = 1`. -/
theorem spectralBound_sub_eq_zero_iff_nextGenerationNumber_eq_one [Nonempty ι]
    {F V : Matrix ι ι ℝ} (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    spectralBound (F - V) = 0 ↔ nextGenerationNumber F V = 1 := by
  have hle := spectralBound_sub_nonpos_iff_nextGenerationNumber_le_one hF hV
  have hlt := spectralBound_sub_lt_zero_iff_nextGenerationNumber_lt_one hF hV
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linarith [hle.mp h.le, show ¬ nextGenerationNumber F V < 1 from fun hc ↦ (hlt.mpr hc).ne h]
  · linarith [hle.mpr h.le, show ¬ spectralBound (F - V) < 0 from fun hc ↦ (hlt.mp hc).ne h]

/-- **Superthreshold positive real eigenvalue and nonnegative eigenvector**: when `F ≥ 0`, `V` is
a nonsingular M-matrix, and `1 < nextGenerationNumber F V`, the spectral bound
`r := spectralBound (F - V)` is strictly positive, is a root of `(F - V).charpoly`, satisfies
`¬ (F - V).IsHurwitzStable`, and admits a nonzero entrywise nonnegative right eigenvector
`v ≥ 0` with `(F - V) *ᵥ v = r • v`. -/
theorem exists_pos_real_eigenvalue_sub_of_one_lt_nextGenerationNumber {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix)
    (hgt : 1 < nextGenerationNumber F V) :
    0 < spectralBound (F - V) ∧
      Polynomial.aeval (spectralBound (F - V) : ℂ) (F - V).charpoly = 0 ∧
      ¬ (F - V).IsHurwitzStable ∧
      ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ (F - V) *ᵥ v = spectralBound (F - V) • v := by
  rcases isEmpty_or_nonempty ι with _ | _
  · linarith [nextGenerationNumber_of_isEmpty F V]
  · have hpos := (zero_lt_spectralBound_sub_iff_one_lt_nextGenerationNumber hF hV).mpr hgt
    have hMetz := isMetzler_sub_of_nonneg_of_isZMatrix hF hV.isZMatrix
    exact ⟨hpos, hMetz.aeval_charpoly_spectralBound,
      not_isHurwitzStable_of_spectralBound_nonneg hpos.le,
      hMetz.exists_mulVec_eq_smul_spectralBound.2⟩

end SpectralThreshold

/-! ### 6. Concrete `2 × 2` witnesses and hypothesis sharpness -/

section FinTwoWitnesses

private def twoStageTransition : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 0; -1, 2]

private lemma twoStageTransition_isNonsingularMMatrix :
    twoStageTransition.IsNonsingularMMatrix := by
  have hZ : twoStageTransition.IsZMatrix := isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [twoStageTransition]
  have h21 :
      (0 < twoStageTransition 0 0 ∧ 0 < twoStageTransition 1 1 ∧ 0 < twoStageTransition.det) ↔
        twoStageTransition.IsNonsingularMMatrix :=
    (isNonsingularMMatrix_finTwo_tfae hZ).out 2 1
  exact h21.mp ⟨by norm_num [twoStageTransition], by norm_num [twoStageTransition],
    by norm_num [twoStageTransition, Matrix.det_fin_two]⟩

private lemma twoStageTransition_inv :
    twoStageTransition⁻¹ = !![(1 / 2 : ℝ), 0; 1 / 4, 1 / 2] := by
  apply Matrix.inv_eq_right_inv; ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twoStageTransition, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Subcritical `2 × 2` witness**: there exist coupled `2 × 2` matrices `F ≥ 0` and a
nonsingular M-matrix `V` with `nextGenerationNumber F V = 1 / 2 < 1`, `(F - V).IsHurwitzStable`,
and `(V - F).IsNonsingularMMatrix`. -/
theorem exists_subcritical_nextGeneration_finTwo :
    ∃ F V : Matrix (Fin 2) (Fin 2) ℝ,
      F.IsEntrywiseNonneg ∧ V.IsNonsingularMMatrix ∧
        nextGenerationNumber F V = 1 / 2 ∧
        (F - V).IsHurwitzStable ∧ (V - F).IsNonsingularMMatrix := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1; 0, 0]
  have hF : F.IsEntrywiseNonneg := isEntrywiseNonneg_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [F]
  have hV := twoStageTransition_isNonsingularMMatrix
  have hR0 : nextGenerationNumber F twoStageTransition = 1 / 2 := by
    rw [nextGenerationNumber_eq_of_row_support (i₀ := 0) hF hV
      (fun i hi j ↦ by fin_cases i <;> fin_cases j <;> simp_all [F]),
      Fin.sum_univ_two, twoStageTransition_inv]
    norm_num [F]
  have hlt : nextGenerationNumber F twoStageTransition < 1 := by linarith
  exact ⟨F, twoStageTransition, hF, hV, hR0,
    (isHurwitzStable_sub_iff_nextGenerationNumber_lt_one hF hV).mpr hlt,
    (isNonsingularMMatrix_sub_iff_nextGenerationNumber_lt_one hF hV).mpr hlt⟩

/-- **Supercritical `2 × 2` witness**: there exist coupled `2 × 2` matrices `F ≥ 0` and a
nonsingular M-matrix `V` with `nextGenerationNumber F V = 2 > 1`, `0 < spectralBound (F - V)`,
`¬ (F - V).IsHurwitzStable`, and `¬ (V - F).IsMMatrix`. -/
theorem exists_supercritical_nextGeneration_finTwo :
    ∃ F V : Matrix (Fin 2) (Fin 2) ℝ,
      F.IsEntrywiseNonneg ∧ V.IsNonsingularMMatrix ∧
        nextGenerationNumber F V = 2 ∧
        0 < spectralBound (F - V) ∧ ¬ (F - V).IsHurwitzStable ∧ ¬ (V - F).IsMMatrix := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 4; 0, 0]
  have hF : F.IsEntrywiseNonneg := isEntrywiseNonneg_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [F]
  have hV := twoStageTransition_isNonsingularMMatrix
  have hR0 : nextGenerationNumber F twoStageTransition = 2 := by
    rw [nextGenerationNumber_eq_of_row_support (i₀ := 0) hF hV
      (fun i hi j ↦ by fin_cases i <;> fin_cases j <;> simp_all [F]),
      Fin.sum_univ_two, twoStageTransition_inv]
    norm_num [F]
  have hpos := (zero_lt_spectralBound_sub_iff_one_lt_nextGenerationNumber hF hV).mpr (by linarith)
  exact ⟨F, twoStageTransition, hF, hV, hR0, hpos,
    not_isHurwitzStable_of_spectralBound_nonneg hpos.le,
    fun hM ↦ by linarith [(isMMatrix_sub_iff_nextGenerationNumber_le_one hF hV).mp hM]⟩

/-- **Hypothesis-sharpness `2 × 2` witness**: there exist `2 × 2` matrices `F ≥ 0` and an
invertible Z-matrix `V` that is *not* a nonsingular M-matrix such that
`nextGenerationNumber F V = 1 / 2 < 1`, yet `F - V` is *not* Hurwitz stable. -/
theorem exists_not_isHurwitzStable_nextGeneration_lt_one_not_isNonsingularMMatrix_finTwo :
    ∃ F V : Matrix (Fin 2) (Fin 2) ℝ,
      F.IsEntrywiseNonneg ∧ V.IsZMatrix ∧ IsUnit V ∧ ¬ V.IsNonsingularMMatrix ∧
        nextGenerationNumber F V = 1 / 2 ∧ ¬ (F - V).IsHurwitzStable := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; 0, 0]
  let V : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hF : F.IsEntrywiseNonneg := isEntrywiseNonneg_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [F]
  have hVZ : V.IsZMatrix := isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [V]
  have hV_mul : V * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hnotV : ¬ V.IsNonsingularMMatrix := fun hM ↦ by
    have hdiag := hM.diag_pos 0; norm_num [V] at hdiag
  have hR0 : nextGenerationNumber F V = 1 / 2 := by
    rw [nextGenerationNumber_def, Matrix.inv_eq_right_inv hV_mul,
      perronRoot_eq_abs_of_row_support (i₀ := 0) (fun i hi j ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [F, Matrix.mul_apply, Fin.sum_univ_two])]
    norm_num [F, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hnotH : ¬ (F - V).IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff]
    exact fun h ↦ by
      have htr : (F - V).trace = 5 / 2 := by norm_num [F, V, Matrix.trace, Fin.sum_univ_two]
      linarith [h.1]
  exact ⟨F, V, hF, hVZ, isUnit_iff_exists_inv.mpr ⟨V, hV_mul⟩, hnotV, hR0, hnotH⟩

end FinTwoWitnesses

end Matrix
