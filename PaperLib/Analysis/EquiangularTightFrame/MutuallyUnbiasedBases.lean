module

public import PaperLib.Analysis.EquiangularTightFrame.HyperbolicPaired
public import PaperLib.Analysis.EquiangularTightFrame.Spark
public import PaperLib.Analysis.InnerProductSpace.BasisCoherence
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic

/-!
# Mutually Unbiased Bases, Wootters--Fields Constructions, and Sparse Recovery

Develops column mutual coherence (`Matrix.colMutualCoherence`) over `[RCLike 𝕜]` and sparse
recovery, MUB families (`Matrix.IsMUBFamily`) and `Matrix.stackMUB` bridged to
`OrthonormalBasis.mutualCoherence`, the Wootters--Fields upper bound `d + 1` (`d ≥ 2`, sharp at
`d = 1`), explicit prime-power and power-of-two four-sign MUB constructions, the Gaussian-integer
`2 ^ n` root-of-unity theorem, and `[Nontrivial]` witnesses in dimensions `2` and `4`.

## Main declarations

- **Coherence & spark**: `Matrix.colMutualCoherence`, `Matrix.colMutualCoherence_le_iff`,
  `Matrix.colMutualCoherence_eq_mutualCoherence`,
  `Matrix.one_add_inv_colMutualCoherence_le_spark_ennreal`,
  `Matrix.injOn_sparse_of_two_mul_lt_one_add_inv_colMutualCoherence`.
- **MUB families & bases**: `Matrix.IsMUBFamily`, `Matrix.stackMUB`,
  `Matrix.colMutualCoherence_stackMUB`, `Matrix.IsMUBFamily.injOn_sparse_stackMUB`,
  `Matrix.IsMUBFamily.orthonormalBasis`, `OrthonormalBasis.isMUBFamily_transitionMatrix_iff`.
- **Bounds & prime powers**: `Matrix.card_le_add_one_of_isMUBFamily`,
  `Matrix.woottersFieldsOddMUB`, `Matrix.woottersFieldsTraceFormZModFour`,
  `Matrix.woottersFieldsEvenMUB`, `Matrix.exists_mubFamily_card_add_one_of_isPrimePow`,
  `Matrix.exists_fourSign_mubFamily_of_two_pow`.
- **Quantization & witnesses**: `Matrix.gaussianInt_div_sqrt_two_pow_mem_rootOfUnity`,
  `Matrix.inner_mem_rootOfUnity_of_fourSign_two_pow`, `Matrix.mubFinTwo`,
  `Matrix.exists_mubFamily_fin_two_three`, `Matrix.exists_fourSign_mubFamily_fin_four`.

## References

* Madhusudan Kumar Sinha, Arun Pachai Kannu, *Generalized Sparse Regression Codes for Short
  Block Lengths*, arXiv:2303.13860 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal Matrix

namespace Matrix

/-! ### 1. Column mutual coherence and sparse recovery over `RCLike` fields -/

section ColMutualCoherence

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I]

private lemma pair_colCoherence_le_one (Φ : Matrix I J 𝕜) (j₁ j₂ : J) :
    ‖⟪frameCol Φ j₁, frameCol Φ j₂⟫_𝕜‖ / (‖frameCol Φ j₁‖ * ‖frameCol Φ j₂‖) ≤ 1 := by
  by_cases h : ‖frameCol Φ j₁‖ * ‖frameCol Φ j₂‖ = 0
  · rw [h, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))]
    exact norm_inner_le_norm (frameCol Φ j₁) (frameCol Φ j₂)

/-- The column mutual coherence of `Φ : Matrix I J 𝕜` over any `RCLike` field `𝕜`: the
supremum of `0` and all off-diagonal normalized column inner-product magnitudes
`‖⟪frameCol Φ j₁, frameCol Φ j₂⟫_𝕜‖ / (‖frameCol Φ j₁‖ * ‖frameCol Φ j₂‖)` (`j₁ ≠ j₂`). -/
noncomputable def colMutualCoherence (Φ : Matrix I J 𝕜) : ℝ :=
  sSup (insert (0 : ℝ) {c : ℝ | ∃ j₁ j₂ : J, j₁ ≠ j₂ ∧
    c = ‖⟪frameCol Φ j₁, frameCol Φ j₂⟫_𝕜‖ / (‖frameCol Φ j₁‖ * ‖frameCol Φ j₂‖)})

/-- Definitional formula for `Matrix.colMutualCoherence`. -/
theorem colMutualCoherence_def (Φ : Matrix I J 𝕜) :
    Φ.colMutualCoherence = sSup (insert (0 : ℝ) {c : ℝ | ∃ j₁ j₂ : J, j₁ ≠ j₂ ∧
      c = ‖⟪frameCol Φ j₁, frameCol Φ j₂⟫_𝕜‖ / (‖frameCol Φ j₁‖ * ‖frameCol Φ j₂‖)}) := rfl

private lemma bddAbove_colMutualCoherence_set (Φ : Matrix I J 𝕜) :
    BddAbove (insert (0 : ℝ) {c : ℝ | ∃ j₁ j₂ : J, j₁ ≠ j₂ ∧
      c = ‖⟪frameCol Φ j₁, frameCol Φ j₂⟫_𝕜‖ / (‖frameCol Φ j₁‖ * ‖frameCol Φ j₂‖)}) :=
  ⟨1, by rintro c (rfl | ⟨j₁, j₂, -, rfl⟩)
         exacts [zero_le_one, pair_colCoherence_le_one Φ j₁ j₂]⟩

/-- Column mutual coherence is always nonnegative. -/
theorem colMutualCoherence_nonneg (Φ : Matrix I J 𝕜) : 0 ≤ Φ.colMutualCoherence :=
  le_csSup (bddAbove_colMutualCoherence_set Φ) (Set.mem_insert 0 _)

/-- Characterization of upper bounds on `Matrix.colMutualCoherence`. -/
theorem colMutualCoherence_le_iff (Φ : Matrix I J 𝕜) {C : ℝ} (hC : 0 ≤ C) :
    Φ.colMutualCoherence ≤ C ↔ ∀ j₁ j₂ : J, j₁ ≠ j₂ →
      ‖⟪frameCol Φ j₁, frameCol Φ j₂⟫_𝕜‖ / (‖frameCol Φ j₁‖ * ‖frameCol Φ j₂‖) ≤ C :=
  ⟨fun h j₁ j₂ hj ↦ (le_csSup (bddAbove_colMutualCoherence_set Φ)
      (Set.mem_insert_of_mem 0 ⟨j₁, j₂, hj, rfl⟩)).trans h,
   fun h ↦ csSup_le (Set.insert_nonempty 0 _) <| by
     rintro c (rfl | ⟨j₁, j₂, hj, rfl⟩); exacts [hC, h j₁ j₂ hj]⟩

/-- Column mutual coherence is always at most `1`. -/
theorem colMutualCoherence_le_one (Φ : Matrix I J 𝕜) : Φ.colMutualCoherence ≤ 1 :=
  (colMutualCoherence_le_iff Φ zero_le_one).mpr fun j₁ j₂ _ ↦ pair_colCoherence_le_one Φ j₁ j₂

/-- The identity matrix has column mutual coherence `0`. -/
@[simp]
theorem colMutualCoherence_one [DecidableEq I] : (1 : Matrix I I 𝕜).colMutualCoherence = 0 := by
  refine le_antisymm ((colMutualCoherence_le_iff _ le_rfl).mpr fun j₁ j₂ hj ↦ ?_)
    (colMutualCoherence_nonneg _)
  have h0 : ⟪frameCol (1 : Matrix I I 𝕜) j₁, frameCol (1 : Matrix I I 𝕜) j₂⟫_𝕜 = 0 := by
    rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun r _ ↦ by
      by_cases hr1 : r = j₁ <;> simp [Matrix.one_apply, hr1, hj]
  simp [h0]

/-- Pairwise inner-product bound in terms of `Matrix.colMutualCoherence`. -/
theorem norm_inner_frameCol_le_colMutualCoherence (Φ : Matrix I J 𝕜) {j₁ j₂ : J}
    (hj : j₁ ≠ j₂) :
    ‖⟪frameCol Φ j₁, frameCol Φ j₂⟫_𝕜‖ ≤
      Φ.colMutualCoherence * ‖frameCol Φ j₁‖ * ‖frameCol Φ j₂‖ := by
  by_cases h : ‖frameCol Φ j₁‖ * ‖frameCol Φ j₂‖ = 0
  · rcases mul_eq_zero.mp h with h1 | h2 <;> simp [norm_eq_zero.mp ‹_›]
  · have hle := le_csSup (bddAbove_colMutualCoherence_set Φ)
      (Set.mem_insert_of_mem 0 ⟨j₁, j₂, hj, rfl⟩)
    rwa [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h)), ← mul_assoc] at hle

/-- Over `ℝ`, `Matrix.colMutualCoherence` coincides with `Matrix.mutualCoherence`. -/
theorem colMutualCoherence_eq_mutualCoherence (A : Matrix I J ℝ) :
    A.colMutualCoherence = A.mutualCoherence := by
  rw [colMutualCoherence_def, mutualCoherence_def]
  simp_rw [show ∀ j : J, frameCol A j = A.colEuclidean j from fun _ ↦ rfl, Real.norm_eq_abs]

/-- Core Geršgorin / Donoho--Elad inequality over any `[RCLike 𝕜]` for matrices with nonzero
columns. -/
theorem one_le_colMutualCoherence_mul_ncard_support_sub_one [Fintype J] {A : Matrix I J 𝕜}
    (hnz : ∀ j : J, frameCol A j ≠ 0) {x : J → 𝕜} (hx : x ≠ 0) (hAx : A.mulVec x = 0) :
    1 ≤ A.colMutualCoherence * (((Function.support x).ncard : ℝ) - 1) := by
  classical
  set S : Finset J := Finset.univ.filter fun j ↦ x j ≠ 0
  have hSne : S.Nonempty :=
    let ⟨j, hj⟩ := Function.ne_iff.mp hx; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let w : J → ℝ := fun j ↦ ‖x j‖ * ‖frameCol A j‖
  obtain ⟨i₀, hi₀S, hi₀max⟩ := S.exists_max_image w hSne
  have hni₀ : 0 < ‖frameCol A i₀‖ := norm_pos_iff.mpr (hnz i₀)
  have hwi₀_pos : 0 < w i₀ := mul_pos (norm_pos_iff.mpr (Finset.mem_filter.mp hi₀S).2) hni₀
  have hvec : ∑ j ∈ S, x j • frameCol A j = 0 := by
    ext r; have hr := congr_fun hAx r
    rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
      simp [show x j = 0 by simpa [S] using hj]] at hr
    simpa [mul_comm] using hr
  have hinner0 : ∑ j ∈ S, x j * ⟪frameCol A i₀, frameCol A j⟫_𝕜 = 0 := by
    simpa [inner_sum, inner_smul_right] using congr_arg (fun v ↦ ⟪frameCol A i₀, v⟫_𝕜) hvec
  rw [← Finset.add_sum_erase _ _ hi₀S, inner_self_eq_norm_sq_to_K] at hinner0
  have hdiag := eq_neg_of_add_eq_zero_left hinner0
  have hsum_le : ∑ j ∈ S.erase i₀, w j ≤ ((S.card : ℝ) - 1) * w i₀ :=
    (Finset.sum_le_sum fun j hj ↦ hi₀max j (Finset.mem_of_mem_erase hj)).trans_eq <| by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi₀S,
        Nat.cast_sub (Finset.one_le_card.mpr hSne), Nat.cast_one]
  have hbound : ‖x i₀‖ * ‖frameCol A i₀‖ ^ 2 ≤
      A.colMutualCoherence * ‖frameCol A i₀‖ * ((S.card : ℝ) - 1) * w i₀ := calc
    ‖x i₀‖ * ‖frameCol A i₀‖ ^ 2 = ‖x i₀ * ((‖frameCol A i₀‖ : 𝕜) ^ 2)‖ := by
      rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ = ‖∑ j ∈ S.erase i₀, x j * ⟪frameCol A i₀, frameCol A j⟫_𝕜‖ := by rw [hdiag, norm_neg]
    _ ≤ ∑ j ∈ S.erase i₀, ‖x j * ⟪frameCol A i₀, frameCol A j⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S.erase i₀, ‖x j‖ * (A.colMutualCoherence * ‖frameCol A i₀‖ * ‖frameCol A j‖) :=
      Finset.sum_le_sum fun j hj ↦ (norm_mul _ _).trans_le <| mul_le_mul_of_nonneg_left
        (norm_inner_frameCol_le_colMutualCoherence A (Finset.ne_of_mem_erase hj).symm)
        (norm_nonneg _)
    _ = A.colMutualCoherence * ‖frameCol A i₀‖ * ∑ j ∈ S.erase i₀, w j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [w]; ring
    _ ≤ A.colMutualCoherence * ‖frameCol A i₀‖ * ((S.card : ℝ) - 1) * w i₀ :=
      (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (colMutualCoherence_nonneg A)
        hni₀.le)).trans_eq (by ring)
  rw [show (Function.support x).ncard = S.card from by
    rw [← Set.ncard_coe_finset]; congr 1; ext j; simp [S]]
  exact le_of_mul_le_mul_right (by simp only [w] at hbound ⊢; linarith) (mul_pos hni₀ hwi₀_pos)

private lemma colMutualCoherence_pos_of_spark_ne_top [Fintype J] {A : Matrix I J 𝕜}
    (hnz : ∀ j : J, frameCol A j ≠ 0) (htop : A.spark ≠ ⊤) : 0 < A.colMutualCoherence := by
  have hnot_inj : ¬ Function.Injective A.mulVecLin := mt (spark_eq_top_iff A).mpr htop
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨x, hAx, hx⟩ := hnot_inj
  have h1 := one_le_colMutualCoherence_mul_ncard_support_sub_one hnz hx hAx
  by_contra hle; rw [le_antisymm (not_lt.mp hle) (colMutualCoherence_nonneg A), zero_mul] at h1
  linarith

/-- Extended-nonnegative-real Donoho--Elad / Geršgorin spark lower bound over `[RCLike 𝕜]`. -/
theorem one_add_inv_colMutualCoherence_le_spark_ennreal [Fintype J] {A : Matrix I J 𝕜}
    (hnz : ∀ j : J, frameCol A j ≠ 0) :
    1 + (ENNReal.ofReal A.colMutualCoherence)⁻¹ ≤ (A.spark : ℝ≥0∞) := by
  cases hspark : A.spark with
  | top => simp
  | coe k =>
    have hcoh_pos := colMutualCoherence_pos_of_spark_ne_top hnz (by simp [hspark])
    rw [← ENNReal.ofReal_inv_of_pos hcoh_pos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add
      zero_le_one (by positivity), ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (by_contra fun hgt ↦ ?_)
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ A.spark := le_spark_iff.mpr fun x hx hAx ↦ by
      have h1 := one_le_colMutualCoherence_mul_ncard_support_sub_one hnz hx hAx
      have hdiv : 1 + A.colMutualCoherence⁻¹ ≤ ((Function.support x).ncard : ℝ) := by
        rw [← one_div]; linarith [(div_le_iff₀' hcoh_pos).mpr h1]
      exact_mod_cast Nat.succ_le_of_lt
        (by exact_mod_cast (lt_of_not_ge hgt).trans_le hdiv : k < (Function.support x).ncard)
    rw [hspark] at hge; exact Nat.not_succ_le_self k (by exact_mod_cast hge)

/-- Donoho--Elad sparse recovery injectivity on `{x | (Function.support x).ncard ≤ K}` under
`2 * K * μ < 1 + μ` (valid for both `μ = 0` and `μ > 0`). -/
theorem injOn_sparse_of_two_mul_lt_one_add_inv_colMutualCoherence [Fintype J]
    {A : Matrix I J 𝕜} (hnz : ∀ j : J, frameCol A j ≠ 0) {K : ℕ}
    (hK : 2 * (K : ℝ) * A.colMutualCoherence < 1 + A.colMutualCoherence) :
    Set.InjOn A.mulVec {x : J → 𝕜 | (Function.support x).ncard ≤ K} := by
  intro x₁ hx₁ x₂ hx₂ hAx; by_contra hne
  have hsupp : Function.support (x₁ - x₂) ⊆ Function.support x₁ ∪ Function.support x₂ :=
    fun j hj ↦ by_contra fun h ↦ by simp_all [Function.mem_support, sub_eq_zero]
  have hcard : ((Function.support (x₁ - x₂)).ncard : ℝ) ≤ 2 * (K : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsupp).trans ((Set.ncard_union_le _ _).trans
      ((Nat.add_le_add hx₁ hx₂).trans_eq (two_mul K).symm))
  have h1 := one_le_colMutualCoherence_mul_ncard_support_sub_one hnz (sub_ne_zero.mpr hne)
    (by rw [Matrix.mulVec_sub, hAx, sub_self])
  have hle := mul_le_mul_of_nonneg_left (show ((Function.support (x₁ - x₂)).ncard : ℝ) - 1 ≤
    2 * (K : ℝ) - 1 by linarith) (colMutualCoherence_nonneg A)
  linarith

end ColMutualCoherence

/-! ### 2. Mutually unbiased bases, stacked dictionaries, and `OrthonormalBasis` bridge -/

section StackMUB

variable {𝕜 I J R : Type*}

/-- Horizontal concatenation `stackMUB U : Matrix I (R × J) 𝕜` of a matrix family
`U : R → Matrix I J 𝕜`. -/
def stackMUB (U : R → Matrix I J 𝕜) : Matrix I (R × J) 𝕜 := Matrix.of fun i rj ↦ U rj.1 i rj.2

/-- Definitional formula for `Matrix.stackMUB`. -/
theorem stackMUB_def (U : R → Matrix I J 𝕜) :
    stackMUB U = Matrix.of fun i rj ↦ U rj.1 i rj.2 := rfl

/-- Entrywise evaluation of `Matrix.stackMUB`. -/
@[simp, grind =]
theorem stackMUB_apply (U : R → Matrix I J 𝕜) (i : I) (r : R) (j : J) :
    stackMUB U i (r, j) = U r i j := rfl

/-- Column `(r, j)` of `Matrix.stackMUB U` equals column `j` of `U r`. -/
@[simp]
theorem frameCol_stackMUB (U : R → Matrix I J 𝕜) (r : R) (j : J) :
    frameCol (stackMUB U) (r, j) = frameCol (U r) j := rfl

end StackMUB

section MUBFamily

variable {𝕜 I R : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]

/-- A family `U : R → Matrix I I 𝕜` is a family of mutually unbiased bases (MUBs) if each `U r`
is unitary (`(U r)ᴴ * U r = 1`) and distinct matrices `U r`, `U s` (`r ≠ s`) are mutually unbiased
with cross-coherence `1 / √(Fintype.card I)`. -/
def IsMUBFamily (U : R → Matrix I I 𝕜) : Prop :=
  (∀ r, (U r)ᴴ * U r = 1) ∧
    ∀ r s, r ≠ s → IsMutuallyUnbiased (U r) (U s) (1 / Real.sqrt (Fintype.card I))

/-- Definitional formula for `Matrix.IsMUBFamily`. -/
theorem isMUBFamily_def (U : R → Matrix I I 𝕜) :
    IsMUBFamily U = ((∀ r, (U r)ᴴ * U r = 1) ∧
      ∀ r s, r ≠ s → IsMutuallyUnbiased (U r) (U s) (1 / Real.sqrt (Fintype.card I))) := rfl

/-- Characterization of `Matrix.IsMUBFamily`. -/
theorem isMUBFamily_iff {U : R → Matrix I I 𝕜} :
    IsMUBFamily U ↔ (∀ r, (U r)ᴴ * U r = 1) ∧
      ∀ r s, r ≠ s → IsMutuallyUnbiased (U r) (U s) (1 / Real.sqrt (Fintype.card I)) := Iff.rfl

/-- Each basis matrix in an `IsMUBFamily` satisfies `(U r)ᴴ * U r = 1`. -/
theorem IsMUBFamily.conjTranspose_mul_self {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) (r : R) :
    (U r)ᴴ * U r = 1 := hU.1 r

/-- Each basis matrix in an `IsMUBFamily` satisfies `U r * (U r)ᴴ = 1`. -/
theorem IsMUBFamily.mul_conjTranspose_self {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) (r : R) :
    U r * (U r)ᴴ = 1 := mul_eq_one_comm.mp (hU.1 r)

/-- Each basis matrix in an `IsMUBFamily` lies in `Matrix.unitaryGroup I 𝕜`. -/
theorem IsMUBFamily.mem_unitaryGroup {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) (r : R) :
    U r ∈ Matrix.unitaryGroup I 𝕜 := (Matrix.mem_unitaryGroup_iff').mpr (hU.1 r)

/-- The `r`-th matrix of an `IsMUBFamily` packaged in `Matrix.unitaryGroup I 𝕜`. -/
def IsMUBFamily.unitary {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) (r : R) :
    Matrix.unitaryGroup I 𝕜 := ⟨U r, hU.mem_unitaryGroup r⟩

@[simp] theorem IsMUBFamily.coe_unitary {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) (r : R) :
    (hU.unitary r : Matrix I I 𝕜) = U r := rfl

/-- Distinct matrices in an `IsMUBFamily` are mutually unbiased with coherence `1 / √|I|`. -/
theorem IsMUBFamily.isMutuallyUnbiased {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) {r s : R}
    (hrs : r ≠ s) : IsMutuallyUnbiased (U r) (U s) (1 / Real.sqrt (Fintype.card I)) :=
  hU.2 r s hrs

/-- Column orthogonality within each basis `U r` of an `IsMUBFamily`. -/
theorem IsMUBFamily.inner_frameCol_eq_ite {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) (r : R)
    (j k : I) : ⟪frameCol (U r) j, frameCol (U r) k⟫_𝕜 = if j = k then 1 else 0 := by
  rw [inner_frameCol_eq_conjTranspose_mul, hU.conjTranspose_mul_self r, Matrix.one_apply]

/-- Every column of every basis in an `IsMUBFamily` has Euclidean norm `1`. -/
theorem IsMUBFamily.norm_frameCol {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) (r : R) (j : I) :
    ‖frameCol (U r) j‖ = 1 := by
  have h1 := hU.inner_frameCol_eq_ite r j j
  rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_one] at h1
  nlinarith [RCLike.ofReal_inj.mp h1, norm_nonneg (frameCol (U r) j)]

/-- Every column of every basis in an `IsMUBFamily` is nonzero. -/
theorem IsMUBFamily.frameCol_ne_zero {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) (r : R) (j : I) :
    frameCol (U r) j ≠ 0 := fun h0 ↦
  zero_ne_one <| (h0 ▸ norm_zero : ‖frameCol (U r) j‖ = 0).symm.trans (hU.norm_frameCol r j)

/-- Pullback along an injective reindexing of bases preserves `Matrix.IsMUBFamily`. -/
theorem IsMUBFamily.comp_injective {R' : Type*} {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U)
    {f : R' → R} (hf : Function.Injective f) : IsMUBFamily (U ∘ f) :=
  ⟨fun r ↦ hU.1 (f r), fun r s hrs ↦ hU.2 (f r) (f s) (hf.ne hrs)⟩

/-- Reindexing rows and columns by an equivalence `e : I ≃ I'` preserves `Matrix.IsMUBFamily`. -/
theorem IsMUBFamily.reindex {I' : Type*} [Fintype I'] [DecidableEq I'] {U : R → Matrix I I 𝕜}
    (hU : IsMUBFamily U) (e : I ≃ I') : IsMUBFamily (fun r ↦ (U r).reindex e e) := by
  have hmul (r s : R) (j₁ j₂ : I') : (((U r).reindex e e)ᴴ * ((U s).reindex e e)) j₁ j₂ =
      ((U r)ᴴ * U s) (e.symm j₁) (e.symm j₂) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simpa [Matrix.reindex_apply, Matrix.conjTranspose_apply] using
      Equiv.sum_comp e.symm (fun i ↦ star (U r i (e.symm j₁)) * U s i (e.symm j₂))
  refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
  · ext j₁ j₂; rw [hmul, congrFun (congrFun (hU.1 r) (e.symm j₁)) (e.symm j₂)]
    simp only [Matrix.one_apply, e.symm.apply_eq_iff_eq]
  · rw [← Fintype.card_congr e, isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply]
    exact ⟨by positivity, fun j₁ j₂ ↦ by rw [hmul]; exact
      (isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply.mp (hU.2 r s hrs)).2 _ _⟩

/-- The stacked dictionary `stackMUB U` of an MUB family has column mutual coherence at most
`1 / Real.sqrt (Fintype.card I)`. -/
theorem colMutualCoherence_stackMUB_le {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) :
    (stackMUB U).colMutualCoherence ≤ 1 / Real.sqrt (Fintype.card I) := by
  rw [colMutualCoherence_le_iff _ (by positivity)]; rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ hne
  rw [frameCol_stackMUB, frameCol_stackMUB, hU.norm_frameCol, hU.norm_frameCol, mul_one, div_one]
  by_cases hr : r₁ = r₂
  · subst hr; have h0 := hU.inner_frameCol_eq_ite r₁ j₁ j₂
    simp [show j₁ ≠ j₂ from fun h ↦ hne (Prod.ext rfl h)] at h0; simp [h0]
  · rw [(hU.isMutuallyUnbiased hr).norm_inner_frameCol j₁ j₂]

/-- The stacked dictionary `stackMUB U` of at least two MUBs (`[Nontrivial R]`, `[Nonempty I]`)
has column mutual coherence `1 / Real.sqrt (Fintype.card I)`. -/
theorem colMutualCoherence_stackMUB [Nonempty I] [Nontrivial R] {U : R → Matrix I I 𝕜}
    (hU : IsMUBFamily U) : (stackMUB U).colMutualCoherence = 1 / Real.sqrt (Fintype.card I) := by
  refine le_antisymm (colMutualCoherence_stackMUB_le hU) ?_
  obtain ⟨r₁, r₂, hr⟩ := exists_pair_ne R; obtain ⟨i₀⟩ := ‹Nonempty I›
  have hnorm := norm_inner_frameCol_le_colMutualCoherence (stackMUB U)
    (show (r₁, i₀) ≠ (r₂, i₀) from fun h ↦ hr (congrArg Prod.fst h))
  rwa [frameCol_stackMUB, frameCol_stackMUB, hU.norm_frameCol, hU.norm_frameCol, mul_one,
    mul_one, (hU.isMutuallyUnbiased hr).norm_inner_frameCol i₀ i₀] at hnorm

/-- Sparse recovery injectivity for the stacked MUB dictionary `stackMUB U` when
`2 * K < 1 + Real.sqrt (Fintype.card I)`. -/
theorem IsMUBFamily.injOn_sparse_stackMUB [Nonempty I] [Fintype R]
    {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) {K : ℕ}
    (hK : 2 * (K : ℝ) < 1 + Real.sqrt (Fintype.card I)) :
    Set.InjOn (stackMUB U).mulVec {x : R × I → 𝕜 | (Function.support x).ncard ≤ K} := by
  refine injOn_sparse_of_two_mul_lt_one_add_inv_colMutualCoherence
    (fun (p : R × I) ↦ hU.frameCol_ne_zero p.1 p.2) ?_
  change 2 * (K : ℝ) * (stackMUB U).colMutualCoherence < 1 + (stackMUB U).colMutualCoherence
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp only [Nat.cast_zero, mul_zero, zero_mul]
    linarith [colMutualCoherence_nonneg (stackMUB U)]
  · have hμ := colMutualCoherence_stackMUB_le hU
    have hs : 0 < Real.sqrt (Fintype.card I) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hK1 : (0 : ℝ) ≤ 2 * (K : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K from hKpos)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hμ hK1
    rw [sub_mul, one_mul] at h1
    have h2 : (2 * (K : ℝ) - 1) * (1 / Real.sqrt (Fintype.card I)) < 1 := by
      rw [mul_one_div, div_lt_one hs]; linarith
    linarith

/-- The orthonormal basis of `EuclideanSpace 𝕜 I` formed by the columns of `U r` for `r : R`. -/
noncomputable def IsMUBFamily.orthonormalBasis {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U)
    (r : R) : OrthonormalBasis I 𝕜 (EuclideanSpace 𝕜 I) :=
  (EuclideanSpace.basisFun I 𝕜).map (Matrix.UnitaryGroup.toLinearIsometryEquiv (hU.unitary r))

/-- The `j`-th vector of `hU.orthonormalBasis r` equals `frameCol (U r) j`. -/
@[simp] theorem IsMUBFamily.orthonormalBasis_apply {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U)
    (r : R) (j : I) : hU.orthonormalBasis r j = frameCol (U r) j := by
  simp only [IsMUBFamily.orthonormalBasis, OrthonormalBasis.map_apply,
    EuclideanSpace.basisFun_apply]
  exact Matrix.UnitaryGroup.toLinearIsometryEquiv_single (hU.unitary r) j

/-- Distinct orthonormal bases `hU.orthonormalBasis r` and `hU.orthonormalBasis s` have mutual
coherence `1 / Real.sqrt (Fintype.card I)`. -/
theorem IsMUBFamily.mutualCoherence_orthonormalBasis [Nonempty I] {U : R → Matrix I I 𝕜}
    (hU : IsMUBFamily U) {r s : R} (hrs : r ≠ s) :
    (hU.orthonormalBasis r).mutualCoherence (hU.orthonormalBasis s) =
      1 / Real.sqrt (Fintype.card I) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hinner (i j : I) : ‖⟪hU.orthonormalBasis r i, hU.orthonormalBasis s j⟫_𝕜‖ =
      1 / Real.sqrt (Fintype.card I) := by
    rw [hU.orthonormalBasis_apply, hU.orthonormalBasis_apply]
    exact (hU.isMutuallyUnbiased hrs).norm_inner_frameCol i j
  exact le_antisymm ((OrthonormalBasis.mutualCoherence_le_iff _ _).mpr fun i j ↦ (hinner i j).le)
    ((hinner i₀ i₀).symm.trans_le
      ((hU.orthonormalBasis r).norm_inner_le_mutualCoherence (hU.orthonormalBasis s) i₀ i₀))

end MUBFamily

end Matrix

namespace OrthonormalBasis

section MUBBridge

variable {𝕜 E I R : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype I] [Nonempty I]

/-- Two finite orthonormal bases `b₁` and `b₂` of `E` have transition matrices (relative to any
reference basis `e`) that are mutually unbiased with cross-coherence `1 / √(card I)` if and only
if `b₁.mutualCoherence b₂ = 1 / √(card I)`. -/
theorem isMutuallyUnbiased_transitionMatrix_iff (e b₁ b₂ : OrthonormalBasis I 𝕜 E) :
    Matrix.IsMutuallyUnbiased (e.transitionMatrix b₁) (e.transitionMatrix b₂)
        (1 / Real.sqrt (Fintype.card I)) ↔
      b₁.mutualCoherence b₂ = 1 / Real.sqrt (Fintype.card I) := by
  rw [Matrix.isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply, transitionMatrix_conjTranspose,
    transitionMatrix_mul]
  have hd_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rintro ⟨_, h⟩; obtain ⟨i₀⟩ := ‹Nonempty I›
    exact le_antisymm ((b₁.mutualCoherence_le_iff b₂).mpr fun i j ↦ by simpa using (h i j).le)
      ((by simpa using (h i₀ i₀).symm : _ = ‖⟪b₁ i₀, b₂ i₀⟫_𝕜‖).trans_le
        (b₁.norm_inner_le_mutualCoherence b₂ i₀ i₀))
  · intro hcoh; refine ⟨by positivity, fun i j ↦ ?_⟩; simp only [transitionMatrix_apply]
    have hle_sq (k : I) : ‖⟪b₁ k, b₂ j⟫_𝕜‖ ^ 2 ≤ 1 / (Fintype.card I : ℝ) := by
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (hcoh ▸ b₁.norm_inner_le_mutualCoherence b₂ k j)
      rwa [div_pow, one_pow, Real.sq_sqrt hd_pos.le] at hsq
    have hsum_zero : ∑ k : I, (1 / (Fintype.card I : ℝ) - ‖⟪b₁ k, b₂ j⟫_𝕜‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        b₁.sum_sq_norm_inner_right, b₂.norm_eq_one, one_pow, mul_one_div_cancel hd_pos.ne',
        sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hle_sq k)).mp
      hsum_zero i (Finset.mem_univ i)
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]; linarith

/-- A family of orthonormal bases `b : R → OrthonormalBasis I 𝕜 E` yields an `IsMUBFamily` of
transition matrices `r ↦ e.transitionMatrix (b r)` iff `mutualCoherence = 1 / √(card I)`. -/
theorem isMUBFamily_transitionMatrix_iff [DecidableEq I] (e : OrthonormalBasis I 𝕜 E)
    (b : R → OrthonormalBasis I 𝕜 E) :
    Matrix.IsMUBFamily (fun r ↦ e.transitionMatrix (b r)) ↔
      ∀ r s, r ≠ s → (b r).mutualCoherence (b s) = 1 / Real.sqrt (Fintype.card I) := by
  rw [Matrix.isMUBFamily_iff]
  exact ⟨fun ⟨_, h⟩ r s hrs ↦ (isMutuallyUnbiased_transitionMatrix_iff e (b r) (b s)).mp
      (h r s hrs),
    fun h ↦ ⟨fun r ↦ transitionMatrix_conjTranspose_mul e (b r),
      fun r s hrs ↦ (isMutuallyUnbiased_transitionMatrix_iff e (b r) (b s)).mpr (h r s hrs)⟩⟩

end MUBBridge

end OrthonormalBasis

namespace Matrix

/-! ### 3. Wootters--Fields upper bound and `d = 1` sharpness -/

section WoottersFieldsUpperBound

private lemma eq_zero_of_trace_conjTranspose_mul_self_eq_zero {𝕜 I : Type*} [RCLike 𝕜] [Fintype I]
    {M : Matrix I I 𝕜} (htr : (Mᴴ * M).trace = 0) : M = 0 := by
  have hexp : (Mᴴ * M).trace = ∑ i : I, ∑ j : I, ((‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_comm, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
  rw [hexp] at htr; simp_rw [← RCLike.ofReal_sum] at htr; rw [← RCLike.ofReal_zero] at htr
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _).mp (RCLike.ofReal_inj.mp htr)
  ext i j; exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ sq_nonneg _).mp (hsum i (Finset.mem_univ i)) j (Finset.mem_univ j)))

/-- Dimension count for traceless projectors of an MUB family: for any `[Nonempty I]` and
`[Fintype R]`, `1 + Fintype.card R * (Fintype.card I - 1) ≤ Fintype.card I ^ 2`. -/
theorem card_mul_sub_one_add_one_le_sq_of_isMUBFamily {𝕜 I R : Type*} [RCLike 𝕜] [Fintype I]
    [DecidableEq I] [Nonempty I] [Fintype R] {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) :
    1 + Fintype.card R * (Fintype.card I - 1) ≤ Fintype.card I ^ 2 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty I›; let d : ℕ := Fintype.card I
  have hd_ne : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let P : R → I → Matrix I I 𝕜 := fun r j ↦ vecMulVec (fun i ↦ U r i j) (fun i ↦ star (U r i j))
  let Q : R → I → Matrix I I 𝕜 := fun r j ↦ P r j - ((d : 𝕜)⁻¹) • (1 : Matrix I I 𝕜)
  have hQherm (r : R) (j : I) : (Q r j)ᴴ = Q r j := by
    have hPh : (P r j)ᴴ = P r j := by simp only [P, conjTranspose_vecMulVec]; congr 1; ext i; simp
    simp only [Q, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hPh, RCLike.star_def,
      map_inv₀, map_natCast]
  have hdot (r s : R) (j k : I) : (fun i ↦ star (U r i j)) ⬝ᵥ (fun i ↦ U s i k) =
      ⟪frameCol (U r) j, frameCol (U s) k⟫_𝕜 := Finset.sum_congr rfl fun _ _ ↦ by
    simp only [RCLike.inner_apply, frameCol_apply, ← RCLike.star_def, mul_comm]
  have hPtr (r : R) (j : I) : (P r j).trace = 1 := by simp only [P, trace_vecMulVec,
    dotProduct_comm (fun i ↦ U r i j), hdot, hU.inner_frameCol_eq_ite, ↓reduceIte]
  have hQtr (r : R) (j : I) : (Q r j).trace = 0 := by rw [trace_sub, trace_smul, trace_one,
    smul_eq_mul, hPtr, inv_mul_cancel₀ hd_ne, sub_self]
  have hPmul (r s : R) (j k : I) :
      ((P r j) * (P s k)).trace = ((‖⟪frameCol (U r) j, frameCol (U s) k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    have hdot' : (fun i ↦ U r i j) ⬝ᵥ (fun i ↦ star (U s i k)) =
        conj ⟪frameCol (U r) j, frameCol (U s) k⟫_𝕜 := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, frameCol_apply, RCLike.star_def, mul_comm]
    simp only [P, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul]
    rw [hdot, hdot', RCLike.mul_conj, ← RCLike.ofReal_pow]
  have hQorth {r s : R} (hrs : r ≠ s) (j k : I) : ((Q r j)ᴴ * Q s k).trace = 0 := by
    rw [hQherm]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_one, hPtr, hPmul, (hU.isMutuallyUnbiased hrs).norm_inner_frameCol j k,
      one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), RCLike.ofReal_inv,
      RCLike.ofReal_natCast]
    have hc : (Fintype.card I : 𝕜) ≠ 0 := hd_ne; field_simp [hc, hd_ne]; ring
  let I' := {j : I // j ≠ j₀}
  have hli : LinearIndependent 𝕜
      (Sum.elim (fun _ : Unit ↦ (1 : Matrix I I 𝕜)) (fun p : R × I' ↦ Q p.1 p.2.val)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let c₀ : 𝕜 := c (Sum.inl ())
    let S : R → Matrix I I 𝕜 := fun r ↦ ∑ j : I', c (Sum.inr (r, j)) • Q r j.val
    have hc_eq : c₀ • (1 : Matrix I I 𝕜) + ∑ r : R, S r = 0 := by
      have hu : ∑ a : Unit, c (Sum.inl a) • (1 : Matrix I I 𝕜) = c₀ • 1 := by simp [c₀]
      rw [← hc, Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, hu]
      rw [Fintype.sum_prod_type]
    have hc₀ : c₀ = 0 := by
      have htr0 := congrArg Matrix.trace hc_eq
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_sum,
        Finset.sum_eq_zero (fun r _ ↦ by simp [S, Matrix.trace_sum, Matrix.trace_smul, hQtr]),
        add_zero, smul_eq_mul, Matrix.trace_zero] at htr0
      exact (mul_eq_zero.mp htr0).resolve_right hd_ne
    have hsumS : ∑ r : R, S r = 0 := by rwa [hc₀, zero_smul, zero_add] at hc_eq
    have hS_zero (r : R) : S r = 0 := eq_zero_of_trace_conjTranspose_mul_self_eq_zero <| by
      have htr : ((S r)ᴴ * ∑ s : R, S s).trace = 0 := by rw [hsumS, Matrix.mul_zero, trace_zero]
      rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single r] at htr
      · exact htr
      · intro s _ hsr
        simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
          Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
          smul_eq_mul]
        exact Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by
          rw [hQorth hsr.symm, mul_zero, mul_zero]
      · exact fun hr ↦ (hr (Finset.mem_univ _)).elim
    have hmulVec_P (r : R) (j₁ k : I) : (P r j₁) *ᵥ (WithLp.ofLp (frameCol (U r) k)) =
        (if j₁ = k then (1 : 𝕜) else 0) • (WithLp.ofLp (frameCol (U r) j₁)) := by
      ext i; simp only [P, vecMulVec_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        frameCol_apply]; simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [show (∑ x : I, star (U r x j₁) * U r x k) = ⟪frameCol (U r) j₁, frameCol (U r) k⟫_𝕜 by
        simp [PiLp.inner_apply, mul_comm], hU.inner_frameCol_eq_ite]
      split_ifs <;> simp [mul_comm]
    have hS_mulVec (r : R) (v : I → 𝕜) : S r *ᵥ v = (∑ j₁ : I', c (Sum.inr (r, j₁)) •
        (P r j₁.val *ᵥ v)) - ((∑ j₁ : I', c (Sum.inr (r, j₁))) * (d : 𝕜)⁻¹) • v := by
      simp only [S, sum_mulVec, smul_mulVec, Q, sub_mulVec, one_mulVec, smul_sub,
        Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, ← Finset.sum_mul]
    have hc_inr (r : R) (j : I') : c (Sum.inr (r, j)) = 0 := by
      have hcol_ne (k : I) : WithLp.ofLp (frameCol (U r) k) ≠ 0 := fun h ↦
        hU.frameCol_ne_zero r k (PiLp.ext fun i ↦ congr_fun h i)
      have hsum_c : ∑ j₁ : I', c (Sum.inr (r, j₁)) = 0 := by
        have h0 := hS_mulVec r (WithLp.ofLp (frameCol (U r) j₀))
        rw [hS_zero r, zero_mulVec, Finset.sum_eq_zero (fun j₁ _ ↦ by
          simp [hmulVec_P r j₁.val j₀, j₁.property]), zero_sub] at h0
        exact (mul_eq_zero.mp ((smul_eq_zero.mp (neg_eq_zero.mp h0.symm)).resolve_right
          (hcol_ne j₀))).resolve_right (inv_ne_zero hd_ne)
      have hj0 := hS_mulVec r (WithLp.ofLp (frameCol (U r) j.val))
      rw [hS_zero r, zero_mulVec, hsum_c, zero_mul, zero_smul, sub_zero, Finset.sum_eq_single j]
        at hj0
      · rw [hmulVec_P r j.val j.val, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_smul] at hj0
        exact (smul_eq_zero.mp hj0.symm).resolve_right (hcol_ne j.val)
      · exact fun j₁ _ hj₁ ↦ by
          simp [hmulVec_P r j₁.val j.val, show j₁.val ≠ j.val from fun h ↦ hj₁ (Subtype.ext h)]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    rintro (_ | ⟨r, j⟩); exacts [hc₀, hc_inr r j]
  have hfin := hli.fintype_card_le_finrank
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq, Fintype.card_sum,
    Fintype.card_prod, show Fintype.card Unit = 1 from rfl, show Fintype.card I' =
      Fintype.card I - 1 by rw [Fintype.card_subtype_compl,
      show Fintype.card {x : I // x = j₀} = 1 by simp]] at hfin
  exact hfin

/-- **Wootters--Fields upper bound**: in dimension `d = Fintype.card I ≥ 2`, any family of
mutually unbiased bases over `𝕜` (`[RCLike 𝕜]`) has cardinality at most `d + 1`. -/
theorem card_le_add_one_of_isMUBFamily {𝕜 I R : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    [Fintype R] (hI : 2 ≤ Fintype.card I) {U : R → Matrix I I 𝕜} (hU : IsMUBFamily U) :
    Fintype.card R ≤ Fintype.card I + 1 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hle := card_mul_sub_one_add_one_le_sq_of_isMUBFamily hU
  have hsq : Fintype.card I ^ 2 - 1 = (Fintype.card I + 1) * (Fintype.card I - 1) := by
    zify [show 1 ≤ Fintype.card I by omega, show 1 ≤ Fintype.card I ^ 2 by nlinarith]; ring
  have hmul : Fintype.card R * (Fintype.card I - 1) ≤
      (Fintype.card I + 1) * (Fintype.card I - 1) := by omega
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- In dimension `1`, any family of copies of `(1 : Matrix (Fin 1) (Fin 1) 𝕜)` forms an
`IsMUBFamily`, regardless of the cardinality of the index type `R`. -/
theorem isMUBFamily_const_one_fin_one (𝕜 R : Type*) [RCLike 𝕜] :
    IsMUBFamily (fun _ : R ↦ (1 : Matrix (Fin 1) (Fin 1) 𝕜)) := by
  refine ⟨fun _ ↦ by simp, fun _ _ _ ↦ ?_⟩
  rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply]
  refine ⟨by positivity, fun j₁ j₂ ↦ ?_⟩; fin_cases j₁; fin_cases j₂; simp

/-- Sharpness witness for `d = 1`: `Matrix.card_le_add_one_of_isMUBFamily` fails when
`Fintype.card I = 1`, as demonstrated by three `1 × 1` identity matrices (`3 > 1 + 1`). -/
theorem exists_isMUBFamily_fin_one_card_gt :
    ∃ U : Fin 3 → Matrix (Fin 1) (Fin 1) ℂ,
      IsMUBFamily U ∧ Fintype.card (Fin 1) + 1 < Fintype.card (Fin 3) :=
  ⟨fun _ ↦ 1, isMUBFamily_const_one_fin_one ℂ (Fin 3), by decide⟩

end WoottersFieldsUpperBound

/-! ### 4. Explicit Wootters--Fields MUB constructions for prime powers -/

section WoottersFieldsConstructions

section OddPrimePower

private lemma character_sum_trace_zmod_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod (ringChar F)) F] (c : F) :
    (∑ x : F, WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod (ringChar F)) F (c * x))) =
      if c = 0 then (Fintype.card F : ℂ) else 0 := by
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have : NeZero (ringChar F) := ⟨hp.out.ne_zero⟩
  split_ifs with hc
  · subst hc; simp
  · obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F hc
    let ψ : F → ℂ := fun x ↦
      WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod (ringChar F)) F (c * x))
    have hshift : ψ b * ∑ x : F, ψ x = ∑ x : F, ψ x := by
      rw [Finset.mul_sum, show (∑ x : F, ψ b * ψ x) = ∑ x : F, ψ (b + x) from Finset.sum_congr
        rfl fun x _ ↦ by simp only [ψ, mul_add, map_add, WeylHeisenberg.rootOfUnity_add]]
      exact Fintype.sum_bijective (b + ·) (AddGroup.addLeft_bijective b) _ _ fun _ ↦ rfl
    exact eq_zero_of_mul_eq_self_left (fun h1 ↦ hb ((WeylHeisenberg.rootOfUnity_eq_one_iff _).mp
      h1)) hshift

/-- The Wootters--Fields family of `|F| + 1` mutually unbiased bases in dimension `|F|` for a
finite field `F` of odd characteristic (`ringChar F ≠ 2`), indexed by `Option F`:
`none ↦ 1` and `some r` has `(x, k)`-entry `(1 / √|F|) * ω_p^{Tr(r x^2 + k x)}`. -/
noncomputable def woottersFieldsOddMUB (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Option F → Matrix F F ℂ
  | none => 1
  | some r =>
    let _ : Algebra (ZMod (ringChar F)) F := @ZMod.algebra F _ (ringChar F) (ringChar.charP F)
    ((1 / Real.sqrt (Fintype.card F) : ℝ) : ℂ) • Matrix.of fun x k ↦
      WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod (ringChar F)) F (r * x ^ 2 + k * x))

/-- Definitional formula for `Matrix.woottersFieldsOddMUB`. -/
theorem woottersFieldsOddMUB_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    woottersFieldsOddMUB F = fun o ↦ match o with
      | none => 1
      | some r =>
        let _ : Algebra (ZMod (ringChar F)) F := @ZMod.algebra F _ (ringChar F) (ringChar.charP F)
        ((1 / Real.sqrt (Fintype.card F) : ℝ) : ℂ) • Matrix.of fun x k ↦
          WeylHeisenberg.rootOfUnity
            (Algebra.trace (ZMod (ringChar F)) F (r * x ^ 2 + k * x)) := rfl

/-- Evaluation of `Matrix.woottersFieldsOddMUB` at `none`. -/
@[simp]
theorem woottersFieldsOddMUB_none (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    woottersFieldsOddMUB F none = 1 := rfl

/-- Entrywise evaluation of `Matrix.woottersFieldsOddMUB F (some r)`. -/
@[simp]
theorem woottersFieldsOddMUB_some_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [alg : Algebra (ZMod (ringChar F)) F] (r x k : F) :
    woottersFieldsOddMUB F (some r) x k = ((1 / Real.sqrt (Fintype.card F) : ℝ) : ℂ) *
      WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod (ringChar F)) F (r * x ^ 2 + k * x)) := by
  have heq : alg = @ZMod.algebra F _ (ringChar F) (ringChar.charP F) := Subsingleton.elim _ _
  subst heq; rfl

/-- For every finite field `F` with `ringChar F ≠ 2`, `woottersFieldsOddMUB F` is an
`IsMUBFamily` of `|F| + 1` mutually unbiased bases in dimension `|F|`. -/
theorem isMUBFamily_woottersFieldsOddMUB {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : IsMUBFamily (woottersFieldsOddMUB F) := by
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have : NeZero (ringChar F) := ⟨hp.out.ne_zero⟩
  have : Algebra (ZMod (ringChar F)) F := @ZMod.algebra F _ (ringChar F) (ringChar.charP F)
  have h2ne : (2 : F) ≠ 0 := fun h2 ↦ hF <| by
    have hle := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F (ringChar F) 2).mp h2)
    have hge := hp.out.two_le; omega
  have hd_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hsd_pos : 0 < Real.sqrt (Fintype.card F) := Real.sqrt_pos.mpr hd_pos
  have hsd_sq : ((1 / Real.sqrt (Fintype.card F) : ℝ) : ℂ) *
      ((1 / Real.sqrt (Fintype.card F) : ℝ) : ℂ) = (Fintype.card F : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, one_div, ← mul_inv, Real.mul_self_sqrt hd_pos.le,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hconj_mul (r s k l : F) :
      ((woottersFieldsOddMUB F (some r))ᴴ * woottersFieldsOddMUB F (some s)) k l =
        (Fintype.card F : ℂ)⁻¹ * ∑ x : F, WeylHeisenberg.rootOfUnity
          (Algebra.trace (ZMod (ringChar F)) F ((s - r) * x ^ 2 + (l - k) * x)) := by
    rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, woottersFieldsOddMUB_some_apply, star_mul',
      WeylHeisenberg.rootOfUnity_star]
    rw [RCLike.star_def, Complex.conj_ofReal, mul_mul_mul_comm, hsd_sq,
      ← WeylHeisenberg.rootOfUnity_add, ← map_neg, ← map_add,
      show -(r * x ^ 2 + k * x) + (s * x ^ 2 + l * x) = (s - r) * x ^ 2 + (l - k) * x by ring]
  have hunitary_some (r : F) :
      (woottersFieldsOddMUB F (some r))ᴴ * woottersFieldsOddMUB F (some r) = 1 := by
    ext k l; rw [hconj_mul r r k l]; simp_rw [sub_self, zero_mul, zero_add]
    rw [character_sum_trace_zmod_eq_ite, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl; simp [sub_self, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
    · simp [hkl, sub_ne_zero.mpr (Ne.symm hkl)]
  have hmu_none_some (r : F) : IsMutuallyUnbiased (woottersFieldsOddMUB F none)
      (woottersFieldsOddMUB F (some r)) (1 / Real.sqrt (Fintype.card F)) := by
    rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply]; refine ⟨by positivity, fun x k ↦ ?_⟩
    simp only [woottersFieldsOddMUB_none, Matrix.conjTranspose_one, Matrix.one_mul,
      WeylHeisenberg.rootOfUnity_def, woottersFieldsOddMUB_some_apply, norm_mul,
      Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity), show 2 * (Real.pi : ℂ) * Complex.I *
        ((Algebra.trace (ZMod (ringChar F)) F (r * x ^ 2 + k * x)).val : ℂ) /
          ((ringChar F : ℕ) : ℂ) = ((2 * Real.pi * ((Algebra.trace (ZMod (ringChar F)) F
            (r * x ^ 2 + k * x)).val : ℝ) / (ringChar F : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨fun o ↦ ?_, fun o₁ o₂ ho ↦ ?_⟩
  · rcases o with _ | r; exacts [by simp, hunitary_some r]
  · rcases o₁ with _ | r <;> rcases o₂ with _ | s
    exacts [(ho rfl).elim, hmu_none_some s, (hmu_none_some r).symm, by
      have hrs : r ≠ s := fun h ↦ ho (congrArg some h)
      rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply]
      refine ⟨by positivity, fun k l ↦ ?_⟩; rw [hconj_mul r s k l]
      let a : F := s - r; let b : F := l - k
      let S : ℂ := ∑ x : F, WeylHeisenberg.rootOfUnity
        (Algebra.trace (ZMod (ringChar F)) F (a * x ^ 2 + b * x))
      have ha : a ≠ 0 := sub_ne_zero.mpr (Ne.symm hrs)
      have hS_sq : star S * S = (Fintype.card F : ℂ) := by
        dsimp only [S]; rw [star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, WeylHeisenberg.rootOfUnity_star,
          ← WeylHeisenberg.rootOfUnity_add, ← map_neg, ← map_add]
        have hinner (x : F) : (∑ y : F, WeylHeisenberg.rootOfUnity (Algebra.trace
            (ZMod (ringChar F)) F (-(a * x ^ 2 + b * x) + (a * y ^ 2 + b * y)))) =
            ∑ z : F, WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod (ringChar F)) F
              (a * z ^ 2 + b * z)) * WeylHeisenberg.rootOfUnity
              (Algebra.trace (ZMod (ringChar F)) F (2 * a * z * x)) :=
          (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z ↦ by
            rw [← WeylHeisenberg.rootOfUnity_add, ← map_add]; congr 2; dsimp; ring).symm
        simp_rw [hinner]; rw [Finset.sum_comm]
        have hsum_z (z : F) : (∑ x : F, WeylHeisenberg.rootOfUnity (Algebra.trace
            (ZMod (ringChar F)) F (a * z ^ 2 + b * z)) * WeylHeisenberg.rootOfUnity
            (Algebra.trace (ZMod (ringChar F)) F (2 * a * z * x))) =
            if z = 0 then (Fintype.card F : ℂ) else 0 := by
          rw [← Finset.mul_sum, character_sum_trace_zmod_eq_ite]
          have hzero : 2 * a * z = 0 ↔ z = 0 := ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left
            (mul_ne_zero h2ne ha), fun h ↦ by subst h; simp⟩
          by_cases hz : z = 0; · subst hz; simp
          · simp [hz, mt hzero.mp hz]
        simp_rw [hsum_z]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hc : ‖S‖ ^ 2 = (Fintype.card F : ℝ) := Complex.ofReal_inj.mp <| by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, mul_comm, hS_sq,
          Complex.ofReal_natCast]
      change ‖(Fintype.card F : ℂ)⁻¹ * S‖ = 1 / Real.sqrt (Fintype.card F)
      rw [norm_mul, norm_inv, Complex.norm_natCast, ← Real.sqrt_sq (norm_nonneg S), hc]
      field_simp [hsd_pos.ne']; rw [Real.sq_sqrt hd_pos.le]]

end OddPrimePower

section EvenPrimePower

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod_four_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide

private lemma zmod_four_xor_polar_diag (x z : ZMod 2) :
    ((x + z).val : ZMod 4) * ((x + z).val : ZMod 4) - (x.val : ZMod 4) * (x.val : ZMod 4) -
      (z.val : ZMod 4) * (z.val : ZMod 4) = 2 * (x.val : ZMod 4) * (z.val : ZMod 4) := by
  revert x z; decide

private lemma zmod_four_xor_polar_pair (xa za xb zb : ZMod 2) :
    (((xa + za).val : ZMod 4) * ((xb + zb).val : ZMod 4) - (xa.val : ZMod 4) * (xb.val : ZMod 4) -
      (za.val : ZMod 4) * (zb.val : ZMod 4)) + (((xb + zb).val : ZMod 4) *
      ((xa + za).val : ZMod 4) - (xb.val : ZMod 4) * (xa.val : ZMod 4) -
      (zb.val : ZMod 4) * (za.val : ZMod 4)) =
      2 * ((xa.val : ZMod 4) * (zb.val : ZMod 4) + (za.val : ZMod 4) * (xb.val : ZMod 4)) := by
  revert xa za xb zb; decide

private lemma two_mul_zmod_two_add_val_zmod_four (u w : ZMod 2) : (2 : ZMod 4) *
    ((u + w : ZMod 2).val : ZMod 4) = (2 : ZMod 4) * ((u.val : ZMod 4) + (w.val : ZMod 4)) := by
  revert u w; decide

private lemma two_mul_zmod_two_sub_val_zmod_four (u w : ZMod 2) : (2 : ZMod 4) *
    (u.val : ZMod 4) - 2 * (w.val : ZMod 4) = 2 * ((w + u : ZMod 2).val : ZMod 4) := by
  revert u w; decide

private lemma two_mul_natCast_eq_two_mul_val_zmod_four (k : ℕ) (a : ZMod 2)
    (hk : (k : ZMod 2) = a) : (2 : ZMod 4) * (k : ZMod 4) = 2 * (a.val : ZMod 4) := by
  have hdiv : k = 2 * (k / 2) + a.val := by
    rw [← show k % 2 = a.val by rw [← ZMod.val_natCast, hk]]; exact (Nat.div_add_mod k 2).symm
  have hk4 : (k : ZMod 4) = 2 * ((k / 2 : ℕ) : ZMod 4) + (a.val : ZMod 4) := by
    simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod 4) hdiv
  rw [hk4]; linear_combination ((k / 2 : ℕ) : ZMod 4) * (by decide : (4 : ZMod 4) = 0)

private lemma sum_fin_prod_eq_diag_add_lt {M : Type*} [AddCommMonoid M] {n : ℕ}
    (g : Fin n → Fin n → M) : (∑ a : Fin n, ∑ b : Fin n, g a b) = (∑ a : Fin n, g a a) +
      ∑ a : Fin n, ∑ b : Fin n, if a < b then g a b + g b a else 0 := by
  have hite (a b : Fin n) : (if a < b then g a b + g b a else 0) =
      (if a < b then g a b else 0) + (if a < b then g b a else 0) := by split_ifs <;> simp
  simp_rw [hite, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun b a ↦ if b < a then g a b else 0),
    show (∑ a : Fin n, g a a) = ∑ a : Fin n, ∑ b : Fin n, if a = b then g a b else 0 from
      Finset.sum_congr rfl fun a _ ↦ by simp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases lt_trichotomy a b with hab | rfl | hba <;>
    simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt]

private lemma complex_i_pow_eq_mod_four (m : ℕ) :
    Complex.I ^ m = Complex.I ^ (m : ZMod 4).val := by
  rw [ZMod.val_natCast 4 m]; conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul,
    show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num,
    one_pow, one_mul]

private lemma neg_one_pow_eq_mod_two (m : ℕ) : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m : ZMod 2).val := by
  rw [ZMod.val_natCast 2 m]
  conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma complex_i_pow_add_zmod_four (a b : ZMod 4) :
    Complex.I ^ a.val * Complex.I ^ b.val = Complex.I ^ (a + b).val := by
  rw [← pow_add, complex_i_pow_eq_mod_four, Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

private lemma star_complex_i_pow_zmod_four (a : ZMod 4) :
    star (Complex.I ^ a.val) = Complex.I ^ (-a).val := by
  rcases zmod_four_cases a with rfl | rfl | rfl | rfl
  exacts [by simp, by simp [show (1 : ZMod 4).val = 1 from rfl,
      show (-1 : ZMod 4).val = 3 from by decide, pow_succ, RCLike.star_def],
    by simp [show (2 : ZMod 4).val = 2 from rfl, show (-2 : ZMod 4).val = 2 from by decide],
    by simp [show (3 : ZMod 4).val = 3 from rfl,
      show (-3 : ZMod 4).val = 1 from by decide, pow_succ, RCLike.star_def]]

private lemma complex_i_pow_two_mul_zmod_two (t : ZMod 2) :
    Complex.I ^ (2 * t.val) = (-1 : ℂ) ^ t.val := by rw [pow_mul, Complex.I_sq]

private lemma complex_i_pow_four_cases (m : ℕ) : Complex.I ^ m = 1 ∨ Complex.I ^ m = -1 ∨
    Complex.I ^ m = Complex.I ∨ Complex.I ^ m = -Complex.I := by
  rw [complex_i_pow_eq_mod_four]
  rcases zmod_four_cases (m : ZMod 4) with h | h | h | h <;> rw [h]
  exacts [Or.inl (by simp),
    Or.inr (Or.inr (Or.inl (by simp [show (1 : ZMod 4).val = 1 from rfl]))),
    Or.inr (Or.inl (by simp [show (2 : ZMod 4).val = 2 from rfl])),
    Or.inr (Or.inr (Or.inr (by simp [show (3 : ZMod 4).val = 3 from rfl, pow_succ])))]

/-- The `ZMod 4`-valued quadratic form
`Q_r(v) = ∑ a b, (Tr(r * α a * α b)).val * (v a).val * (v b).val` on `Fin n → ZMod 2`
associated to a `ZMod 2`-basis `α : Module.Basis (Fin n) (ZMod 2) F`. -/
noncomputable def woottersFieldsTraceFormZModFour {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} (α : Module.Basis (Fin n) (ZMod 2) F) (r : F) (v : Fin n → ZMod 2) : ZMod 4 :=
  ∑ a : Fin n, ∑ b : Fin n, ((Algebra.trace (ZMod 2) F (r * α a * α b)).val : ZMod 4) *
    ((v a).val : ZMod 4) * ((v b).val : ZMod 4)

/-- Definitional formula for `Matrix.woottersFieldsTraceFormZModFour`. -/
theorem woottersFieldsTraceFormZModFour_def {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} (α : Module.Basis (Fin n) (ZMod 2) F) (r : F) (v : Fin n → ZMod 2) :
    woottersFieldsTraceFormZModFour α r v = ∑ a : Fin n, ∑ b : Fin n,
      ((Algebra.trace (ZMod 2) F (r * α a * α b)).val : ZMod 4) *
        ((v a).val : ZMod 4) * ((v b).val : ZMod 4) := rfl

/-- XOR mod-4 quadratic polar identity for `Matrix.woottersFieldsTraceFormZModFour`:
`Q_r(x + z) - Q_r(x) - Q_r(z) = 2 * (Tr(r * (∑ a, x a • α a) * (∑ b, z b • α b))).val`
in `ZMod 4`. -/
theorem woottersFieldsTraceFormZModFour_add {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} (α : Module.Basis (Fin n) (ZMod 2) F) (r : F) (x z : Fin n → ZMod 2) :
    woottersFieldsTraceFormZModFour α r (x + z) - woottersFieldsTraceFormZModFour α r x -
        woottersFieldsTraceFormZModFour α r z =
      2 * ((Algebra.trace (ZMod 2) F
        (r * (∑ a : Fin n, x a • α a) * (∑ b : Fin n, z b • α b))).val : ZMod 4) := by
  let A : Fin n → Fin n → ZMod 4 := fun a b ↦
    ((Algebra.trace (ZMod 2) F (r * α a * α b)).val : ZMod 4)
  have hAsym (a b : Fin n) : A a b = A b a := by simp only [A, mul_right_comm]
  let D : Fin n → Fin n → ZMod 4 := fun a b ↦ (((x + z) a).val : ZMod 4) *
    (((x + z) b).val : ZMod 4) - ((x a).val : ZMod 4) * ((x b).val : ZMod 4) -
    ((z a).val : ZMod 4) * ((z b).val : ZMod 4)
  have hdiff : woottersFieldsTraceFormZModFour α r (x + z) -
      woottersFieldsTraceFormZModFour α r x - woottersFieldsTraceFormZModFour α r z =
      ∑ a : Fin n, ∑ b : Fin n, A a b * D a b := by
    simp only [woottersFieldsTraceFormZModFour_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp only [A, D]; ring
  have hsum_A : (∑ a : Fin n, ∑ b : Fin n, A a b * D a b) =
      ∑ a : Fin n, ∑ b : Fin n, 2 * A a b * ((x a).val : ZMod 4) * ((z b).val : ZMod 4) := by
    rw [sum_fin_prod_eq_diag_add_lt (fun a b ↦ A a b * D a b), sum_fin_prod_eq_diag_add_lt
      (fun a b ↦ 2 * A a b * ((x a).val : ZMod 4) * ((z b).val : ZMod 4))]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ by
        rw [show D a a = 2 * ((x a).val : ZMod 4) * ((z a).val : ZMod 4) from
          zmod_four_xor_polar_diag (x a) (z a)]; ring
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs
      · rw [← hAsym a b]; dsimp only [D]; simp only [Pi.add_apply]
        linear_combination A a b * zmod_four_xor_polar_pair (x a) (z a) (x b) (z b)
      · rfl
  let k : ℕ := ∑ a : Fin n, ∑ b : Fin n,
    (Algebra.trace (ZMod 2) F (r * α a * α b)).val * (x a).val * (z b).val
  have hprod : r * (∑ a : Fin n, x a • α a) * (∑ b : Fin n, z b • α b) =
      ∑ a : Fin n, ∑ b : Fin n, (x a * z b) • (r * α a * α b) := by
    have hr : r * ∑ a : Fin n, x a • α a = ∑ a : Fin n, r * (x a • α a) := Finset.mul_sum ..
    rw [hr, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Algebra.smul_def, map_mul]; ring
  have hk_eq : (k : ZMod 2) =
      Algebra.trace (ZMod 2) F (r * (∑ a : Fin n, x a • α a) * (∑ b : Fin n, z b • α b)) := by
    rw [hprod, map_sum]; simp_rw [map_sum, LinearMap.map_smul, smul_eq_mul]
    simp only [k, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hdiff, hsum_A, ← two_mul_natCast_eq_two_mul_val_zmod_four k _ hk_eq]
  simp only [k, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, A]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- The Wootters--Fields family of `2 ^ n + 1` mutually unbiased bases in dimension `2 ^ n`
associated to a `ZMod 2`-basis `α : Module.Basis (Fin n) (ZMod 2) F` of a characteristic-2 finite
field `F`: `none ↦ 1`, and `some r` has `(v, w)`-entry
`(Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I ^ ((Q_r v).val + 2 * ∑ a, (v a).val * (w a).val)`. -/
noncomputable def woottersFieldsEvenMUB {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (α : Module.Basis (Fin n) (ZMod 2) F) :
    Option F → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
  | none => 1
  | some r =>
    ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) •
      Matrix.of fun v w ↦ Complex.I ^
        ((woottersFieldsTraceFormZModFour α r v).val + 2 * ∑ a : Fin n, (v a).val * (w a).val)

/-- Definitional formula for `Matrix.woottersFieldsEvenMUB`. -/
theorem woottersFieldsEvenMUB_def {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (α : Module.Basis (Fin n) (ZMod 2) F) :
    woottersFieldsEvenMUB α = fun o ↦ match o with
      | none => 1
      | some r =>
        ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) •
          Matrix.of fun v w ↦ Complex.I ^ ((woottersFieldsTraceFormZModFour α r v).val +
            2 * ∑ a : Fin n, (v a).val * (w a).val) := rfl

/-- Evaluation of `Matrix.woottersFieldsEvenMUB` at `none`. -/
@[simp]
theorem woottersFieldsEvenMUB_none {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (α : Module.Basis (Fin n) (ZMod 2) F) : woottersFieldsEvenMUB α none = 1 := rfl

/-- Entrywise evaluation of `Matrix.woottersFieldsEvenMUB α (some r)`. -/
@[simp]
theorem woottersFieldsEvenMUB_some_apply {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (α : Module.Basis (Fin n) (ZMod 2) F) (r : F) (v w : Fin n → ZMod 2) :
    woottersFieldsEvenMUB α (some r) v w =
      ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) *
        Complex.I ^ ((woottersFieldsTraceFormZModFour α r v).val +
          2 * ∑ a : Fin n, (v a).val * (w a).val) := rfl

/-- Every entry of `woottersFieldsEvenMUB α (some r)` belongs to the four-sign set
`{c, -c, c * I, -c * I}` with `c = (Real.sqrt (2 ^ n) : ℂ)⁻¹`. -/
theorem woottersFieldsEvenMUB_some_mem_fourSign {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} (α : Module.Basis (Fin n) (ZMod 2) F) (r : F) (v w : Fin n → ZMod 2) :
    let c : ℂ := (Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹
    woottersFieldsEvenMUB α (some r) v w ∈ ({c, -c, c * Complex.I, -c * Complex.I} : Set ℂ) := by
  intro c; rw [woottersFieldsEvenMUB_some_apply]
  rcases complex_i_pow_four_cases
      ((woottersFieldsTraceFormZModFour α r v).val + 2 * ∑ a : Fin n, (v a).val * (w a).val) with
    h | h | h | h <;> simp [c, h]

private lemma sum_neg_one_pow_addHom_zmod_two {G : Type*} [AddCommGroup G] [Fintype G]
    (φ : G →+ ZMod 2) (hb : ∃ b : G, φ b ≠ 0) : (∑ x : G, (-1 : ℂ) ^ (φ x).val) = 0 := by
  obtain ⟨b, hbne⟩ := hb; have hb1 : φ b = 1 := (zmod_two_eq_zero_or_one _).resolve_left hbne
  let f : G → ℂ := fun x ↦ (-1 : ℂ) ^ (φ x).val
  have hsign (t : ZMod 2) : (-1 : ℂ) ^ (1 + t).val = -((-1 : ℂ) ^ t.val) := by
    rcases zmod_two_eq_zero_or_one t with rfl | rfl <;>
      simp [show (1 : ZMod 2).val = 1 from rfl, show (1 + 1 : ZMod 2) = 0 from by decide]
  have hshift : -∑ x : G, f x = ∑ x : G, f x := by
    rw [← Finset.sum_neg_distrib, show ∑ x : G, -f x = ∑ x : G, f (b + x) from
      Finset.sum_congr rfl fun x _ ↦ by simp only [f, map_add, hb1]; exact (hsign _).symm]
    exact Fintype.sum_bijective (b + ·) (AddGroup.addLeft_bijective b) _ _ fun _ ↦ rfl
  exact (mul_eq_zero.mp (by linear_combination -hshift : (2 : ℂ) * ∑ x : G, f x = 0)).resolve_left
    (by norm_num)

private lemma sum_neg_one_pow_dot_zmod_two (n : ℕ) (u : Fin n → ZMod 2) :
    (∑ v : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ a : Fin n, v a * u a).val) =
      if u = 0 then ((2 : ℂ) ^ n) else 0 := by
  split_ifs with hu
  · subst hu; simp [ZMod.card]
  · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hu
    let φ : (Fin n → ZMod 2) →+ ZMod 2 :=
      { toFun := fun v ↦ ∑ a : Fin n, v a * u a, map_zero' := by simp
        map_add' := fun x y ↦ by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
    refine sum_neg_one_pow_addHom_zmod_two φ ⟨Pi.single a₀ 1, ?_⟩
    rw [show φ (Pi.single a₀ 1) = u a₀ from by
      dsimp [φ]; rw [Finset.sum_eq_single a₀]
      exacts [by simp, fun a _ ha ↦ by simp [ha], fun hm ↦ (hm (Finset.mem_univ _)).elim]]
    exact ha₀

private lemma trace_zmod_val_eq_of_eq {F : Type*} [Field F] {p q : ℕ} (hpq : p = q)
    [alg1 : Algebra (ZMod p) F] [alg2 : Algebra (ZMod q) F] (x : F) :
    (Algebra.trace (ZMod p) F x).val = (Algebra.trace (ZMod q) F x).val := by
  subst hpq; cases Subsingleton.elim alg1 alg2; rfl

private lemma sum_neg_one_pow_trace_zmod_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (c : F) :
    (∑ x : F, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) F (c * x)).val) =
      if c = 0 then (Fintype.card F : ℂ) else 0 := by
  have hrc : ringChar F = 2 :=
    ringChar.eq_iff.mpr ((Algebra.charP_iff (ZMod 2) F 2).mp (ZMod.charP 2))
  have : NeZero (ringChar F) := ⟨by rw [hrc]; decide⟩
  have : Algebra (ZMod (ringChar F)) F := @ZMod.algebra F _ (ringChar F) (ringChar.charP F)
  split_ifs with hc
  · subst hc; simp
  · obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F hc
    let φ : F →+ ZMod 2 :=
      { toFun := fun x ↦ Algebra.trace (ZMod 2) F (c * x), map_zero' := by simp
        map_add' := fun x y ↦ by rw [mul_add, map_add] }
    exact sum_neg_one_pow_addHom_zmod_two φ ⟨b, fun h0 ↦ by
      have hv := trace_zmod_val_eq_of_eq hrc (c * b)
      dsimp [φ] at h0; rw [h0, ZMod.val_zero] at hv
      exact hb (ZMod.val_injective _ (by simpa using hv))⟩

private lemma two_mul_val_zmod_four_val (t : ZMod 2) :
    (2 * (t.val : ZMod 4)).val = 2 * t.val := by revert t; decide

private lemma two_mul_sub_zmod_two_zmod_four (p q : ZMod 2) :
    (2 : ZMod 4) * (p.val : ZMod 4) - 2 * (q.val : ZMod 4) =
      2 * ((p - q : ZMod 2).val : ZMod 4) := by revert p q; decide

/-- For every characteristic-2 finite field `F` with `ZMod 2`-basis
`α : Module.Basis (Fin n) (ZMod 2) F`, `woottersFieldsEvenMUB α` is an `IsMUBFamily` of
`2 ^ n + 1` mutually unbiased bases in dimension `2 ^ n`. -/
theorem isMUBFamily_woottersFieldsEvenMUB {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (α : Module.Basis (Fin n) (ZMod 2) F) : IsMUBFamily (woottersFieldsEvenMUB α) := by
  classical
  have : Finite F := Finite.of_equiv (Fin n → ZMod 2) α.equivFun.toEquiv.symm
  have : Fintype F := Fintype.ofFinite F
  have hcard_F : Fintype.card F = 2 ^ n := by
    simpa [ZMod.card] using Fintype.card_congr α.equivFun.toEquiv
  have hcard_dom : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [ZMod.card]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsd_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr h2n_pos
  have hsd_sq : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) =
      ((2 : ℂ) ^ n)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2n_pos.le]; push_cast; rfl
  let L : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 4 := fun v w ↦
    2 * ∑ a : Fin n, ((v a).val : ZMod 4) * ((w a).val : ZMod 4)
  have hL_add (x z w : Fin n → ZMod 2) : L (x + z) w = L x w + L z w := by
    simp only [L, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Pi.add_apply]
    linear_combination ((w a).val : ZMod 4) * two_mul_zmod_two_add_val_zmod_four (x a) (z a)
  have hM_entry (r : F) (v w : Fin n → ZMod 2) : woottersFieldsEvenMUB α (some r) v w =
      ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) *
        Complex.I ^ (woottersFieldsTraceFormZModFour α r v + L v w).val := by
    rw [woottersFieldsEvenMUB_some_apply, complex_i_pow_eq_mod_four,
      complex_i_pow_eq_mod_four (woottersFieldsTraceFormZModFour α r v + L v w).val]
    congr 2; push_cast; simp [L]
  have hconj_mul (r s : F) (w₁ w₂ : Fin n → ZMod 2) :
      ((woottersFieldsEvenMUB α (some r))ᴴ * woottersFieldsEvenMUB α (some s)) w₁ w₂ =
        ((2 : ℂ) ^ n)⁻¹ * ∑ v : Fin n → ZMod 2, Complex.I ^
          (-(woottersFieldsTraceFormZModFour α r v + L v w₁) +
            (woottersFieldsTraceFormZModFour α s v + L v w₂)).val := by
    rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.conjTranspose_apply, hM_entry r v w₁, hM_entry s v w₂, star_mul',
      RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← RCLike.star_def,
      star_complex_i_pow_zmod_four, mul_mul_mul_comm, hsd_sq, complex_i_pow_add_zmod_four]
  have hunitary_some (r : F) :
      (woottersFieldsEvenMUB α (some r))ᴴ * woottersFieldsEvenMUB α (some r) = 1 := by
    ext w₁ w₂; rw [hconj_mul r r w₁ w₂, Matrix.one_apply]
    have hterm (v : Fin n → ZMod 2) : Complex.I ^ (-(woottersFieldsTraceFormZModFour α r v +
        L v w₁) + (woottersFieldsTraceFormZModFour α r v + L v w₂)).val =
          (-1 : ℂ) ^ (∑ a : Fin n, v a * (w₁ a + w₂ a)).val := by
      have hexp : -(woottersFieldsTraceFormZModFour α r v + L v w₁) +
          (woottersFieldsTraceFormZModFour α r v + L v w₂) =
          ((2 * ∑ a : Fin n, (v a).val * (w₁ a + w₂ a).val : ℕ) : ZMod 4) := by
        rw [show -(woottersFieldsTraceFormZModFour α r v + L v w₁) +
            (woottersFieldsTraceFormZModFour α r v + L v w₂) = L v w₂ - L v w₁ by ring]
        simp only [L, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by
          linear_combination ((v a).val : ZMod 4) *
            two_mul_zmod_two_sub_val_zmod_four (w₂ a) (w₁ a)
      rw [hexp, ← complex_i_pow_eq_mod_four, pow_mul, Complex.I_sq, neg_one_pow_eq_mod_two]
      simp [Nat.cast_sum, Nat.cast_mul]
    simp_rw [hterm, sum_neg_one_pow_dot_zmod_two]
    have hiff : (fun a ↦ w₁ a + w₂ a) = 0 ↔ w₁ = w₂ :=
      ⟨fun h ↦ funext fun a ↦ (by decide : ∀ u v : ZMod 2, u + v = 0 → u = v) _ _ (congr_fun h a),
       fun h ↦ by subst h; funext a; exact (by decide : ∀ u : ZMod 2, u + u = 0) _⟩
    by_cases hw : w₁ = w₂
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hw)).elim]; simp [hw]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hw (hiff.mp h)).elim]; simp [hw]
  have hmu_none_some (r : F) :
      IsMutuallyUnbiased (woottersFieldsEvenMUB α none) (woottersFieldsEvenMUB α (some r))
        (1 / Real.sqrt (Fintype.card (Fin n → ZMod 2))) := by
    rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply, hcard_dom]
    refine ⟨by positivity, fun v w ↦ ?_⟩
    simp only [woottersFieldsEvenMUB_none, Matrix.conjTranspose_one, Matrix.one_mul,
      woottersFieldsEvenMUB_some_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hsd_pos.le, norm_pow, Complex.norm_I, one_pow, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, one_div]
  refine ⟨fun o ↦ ?_, fun o₁ o₂ ho ↦ ?_⟩
  · rcases o with _ | r; exacts [by simp, hunitary_some r]
  · rcases o₁ with _ | r <;> rcases o₂ with _ | s
    exacts [(ho rfl).elim, hmu_none_some s, (hmu_none_some r).symm, by
      have hrs : r ≠ s := fun h ↦ ho (congrArg some h)
      rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply, hcard_dom]
      refine ⟨by positivity, fun w₁ w₂ ↦ ?_⟩; rw [hconj_mul r s w₁ w₂]
      let f : (Fin n → ZMod 2) → ZMod 4 := fun v ↦
        -(woottersFieldsTraceFormZModFour α r v + L v w₁) +
          (woottersFieldsTraceFormZModFour α s v + L v w₂)
      let S : ℂ := ∑ v : Fin n → ZMod 2, Complex.I ^ (f v).val
      let Qdiff : (Fin n → ZMod 2) → ZMod 4 := fun z ↦
        woottersFieldsTraceFormZModFour α s z - woottersFieldsTraceFormZModFour α r z +
          L z w₂ - L z w₁
      have hS_sq : star S * S = ((2 : ℂ) ^ n) := by
        dsimp only [S]; rw [star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, star_complex_i_pow_zmod_four, complex_i_pow_add_zmod_four]
        have hinner (x : Fin n → ZMod 2) :
            (∑ y : Fin n → ZMod 2, Complex.I ^ (-f x + f y).val) =
              ∑ z : Fin n → ZMod 2, Complex.I ^ (Qdiff z).val * (-1 : ℂ) ^ (Algebra.trace (ZMod 2)
                F ((s - r) * (∑ a : Fin n, x a • α a) * (∑ b : Fin n, z b • α b))).val := by
          refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z ↦ ?_).symm
          have hpolar : -(f x) + f (x + z) = Qdiff z + 2 * ((Algebra.trace (ZMod 2) F
              ((s - r) * (∑ a : Fin n, x a • α a) * (∑ b : Fin n, z b • α b))).val : ZMod 4) := by
            have h2tr := two_mul_sub_zmod_two_zmod_four
              (Algebra.trace (ZMod 2) F (s * (∑ a, x a • α a) * (∑ b, z b • α b)))
              (Algebra.trace (ZMod 2) F (r * (∑ a, x a • α a) * (∑ b, z b • α b)))
            rw [← map_sub, show s * (∑ a, x a • α a) * (∑ b, z b • α b) -
              r * (∑ a, x a • α a) * (∑ b, z b • α b) =
              (s - r) * (∑ a, x a • α a) * (∑ b, z b • α b) by ring] at h2tr
            dsimp only [f, Qdiff]
            linear_combination woottersFieldsTraceFormZModFour_add α s x z -
              woottersFieldsTraceFormZModFour_add α r x z + hL_add x z w₂ - hL_add x z w₁ + h2tr
          rw [show Equiv.addLeft x z = x + z from rfl, hpolar, ← complex_i_pow_add_zmod_four,
            two_mul_val_zmod_four_val, complex_i_pow_two_mul_zmod_two]
        simp_rw [hinner]; rw [Finset.sum_comm]
        have hsum_z (z : Fin n → ZMod 2) :
            (∑ x : Fin n → ZMod 2, Complex.I ^ (Qdiff z).val * (-1 : ℂ) ^ (Algebra.trace (ZMod 2)
              F ((s - r) * (∑ a : Fin n, x a • α a) * (∑ b : Fin n, z b • α b))).val) =
              if z = 0 then ((2 : ℂ) ^ n) else 0 := by
          rw [← Finset.mul_sum]; let e : (Fin n → ZMod 2) ≃ F := α.equivFun.toEquiv.symm
          have he_apply (x : Fin n → ZMod 2) : e x = ∑ a : Fin n, x a • α a :=
            α.equivFun_symm_apply x
          rw [show (∑ x : Fin n → ZMod 2, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) F
              ((s - r) * (∑ a : Fin n, x a • α a) * (∑ b : Fin n, z b • α b))).val) =
              ∑ X : F, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) F
                (((s - r) * (∑ b : Fin n, z b • α b)) * X)).val from
            Fintype.sum_equiv e _ _ fun x ↦ by congr 3; rw [he_apply x]; ring,
            sum_neg_one_pow_trace_zmod_two]
          have hzero : (s - r) * (∑ b : Fin n, z b • α b) = 0 ↔ z = 0 := by
            rw [mul_eq_zero, or_iff_right (sub_ne_zero.mpr (Ne.symm hrs)), ← he_apply z,
              show (0 : F) = e 0 by simp [e], e.injective.eq_iff]
          by_cases hz : z = 0
          · subst hz; simp [Qdiff, woottersFieldsTraceFormZModFour_def, L, hcard_F]
          · simp [hz, mt hzero.mp hz]
        simp_rw [hsum_z]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hc : ‖S‖ ^ 2 = (2 : ℝ) ^ n := Complex.ofReal_inj.mp <| by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, mul_comm,
          hS_sq, Complex.ofReal_pow, Complex.ofReal_ofNat]
      change ‖((2 : ℂ) ^ n)⁻¹ * S‖ = 1 / Real.sqrt ((2 ^ n : ℕ) : ℝ)
      rw [norm_mul, norm_inv, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
        ← Real.sqrt_sq (norm_nonneg S), hc,
        show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n by push_cast; rfl]
      field_simp [hsd_pos.ne']; rw [Real.sq_sqrt h2n_pos.le]]

end EvenPrimePower

section PrimePowerExistence

/-- **Wootters--Fields construction for every prime power**: whenever `IsPrimePow q`, there exists
a family of `q + 1` mutually unbiased bases in `Matrix (Fin q) (Fin q) ℂ`. -/
theorem exists_mubFamily_card_add_one_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ U : Fin (q + 1) → Matrix (Fin q) (Fin q) ℂ, IsMUBFamily U := by
  classical
  rw [isPrimePow_nat_iff] at hq; obtain ⟨p, n, hp, hn, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp⟩; let F := GaloisField p n
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn.ne'
  let eR : Fin (p ^ n + 1) ≃ Option F := (Fintype.equivFinOfCardEq (by simp [hcardF])).symm
  by_cases hp2 : p = 2
  · subst hp2
    let α := Module.finBasisOfFinrankEq (ZMod 2) F (GaloisField.finrank 2 hn.ne')
    let eI : (Fin n → ZMod 2) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp [ZMod.card])
    exact ⟨fun r ↦ (woottersFieldsEvenMUB α (eR r)).reindex eI eI,
      ((isMUBFamily_woottersFieldsEvenMUB α).reindex eI).comp_injective eR.injective⟩
  · have hodd : ringChar F ≠ 2 := by
      rw [ringChar.eq_iff.mpr (inferInstance : CharP F p)]; exact hp2
    let eI : F ≃ Fin (p ^ n) := Fintype.equivFinOfCardEq hcardF
    exact ⟨fun r ↦ (woottersFieldsOddMUB F (eR r)).reindex eI eI,
      ((isMUBFamily_woottersFieldsOddMUB hodd).reindex eI).comp_injective eR.injective⟩

/-- For every `n ≥ 1`, there exists a family of `2 ^ n` mutually unbiased bases in
`Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ` whose entries all lie in the four-sign set
`{c, -c, c * Complex.I, -c * Complex.I}` with `c = (Real.sqrt (2 ^ n) : ℂ)⁻¹`. -/
theorem exists_fourSign_mubFamily_of_two_pow {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Fin (2 ^ n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      (∀ r i j, U r i j ∈ ({(Real.sqrt (2 ^ n) : ℂ)⁻¹, -(Real.sqrt (2 ^ n) : ℂ)⁻¹,
        (Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I,
        -(Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I} : Set ℂ)) ∧ IsMUBFamily U := by
  classical
  let F := GaloisField 2 n; have : Fintype F := Fintype.ofFinite F
  have hn0 : n ≠ 0 := by omega
  have hcardF : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 n hn0
  let α := Module.finBasisOfFinrankEq (ZMod 2) F (GaloisField.finrank 2 hn0)
  let eR : Fin (2 ^ n) ≃ F := (Fintype.equivFinOfCardEq hcardF).symm
  let eI : (Fin n → ZMod 2) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp [ZMod.card])
  let U : Fin (2 ^ n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    fun r ↦ (woottersFieldsEvenMUB α (some (eR r))).reindex eI eI
  refine ⟨U, fun r i j ↦ ?_, ((isMUBFamily_woottersFieldsEvenMUB α).reindex eI).comp_injective
    (Option.some_injective F |>.comp eR.injective)⟩
  simpa [U, Matrix.reindex_apply] using
    woottersFieldsEvenMUB_some_mem_fourSign α (eR r) (eI.symm i) (eI.symm j)

end PrimePowerExistence

end WoottersFieldsConstructions

/-! ### 5. Gaussian-integer `2 ^ n` root-of-unity theorem -/

section GaussianTwoPow

private lemma exp_four_eq_pow (m : ℕ) :
    Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / 4)) = Complex.I ^ m := by
  rw [show Complex.I * (m : ℕ) * (2 * (Real.pi : ℂ) / 4) =
      (m : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) by ring,
    Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]

private lemma exp_eight_eq_pow (m : ℕ) :
    Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / 8)) =
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) ^ m := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [hs2]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  rw [show Complex.I * (m : ℕ) * (2 * (Real.pi : ℂ) / 8) =
      (m : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_natCast_mul, h1]

private lemma even_mod_two_of_sq_add_sq_mod_four {u v : ℤ} (h : (u ^ 2 + v ^ 2) % 4 = 0) :
    u % 2 = 0 ∧ v % 2 = 0 := by
  have hu : 2 * (u / 2) + u % 2 = u := by omega
  have hv : 2 * (v / 2) + v % 2 = v := by omega
  have hexp : u ^ 2 + v ^ 2 = 4 * ((u / 2) ^ 2 + (u / 2) * (u % 2) + (v / 2) ^ 2 +
      (v / 2) * (v % 2)) + ((u % 2) ^ 2 + (v % 2) ^ 2) := by
    linear_combination (u + 2 * (u / 2) + u % 2) * hu.symm +
      (v + 2 * (v / 2) + v % 2) * hv.symm
  rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with hu0 | hu1 <;>
    rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with hv0 | hv1
  exacts [⟨hu0, hv0⟩, by rw [hu0, hv1] at hexp; omega, by rw [hu1, hv0] at hexp; omega,
    by rw [hu1, hv1] at hexp; omega]

private lemma int_bounds_of_sq_add_sq_le_two {u v : ℤ} (h : u ^ 2 + v ^ 2 ≤ 2) :
    -1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 := ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **Gaussian-integer `2 ^ n` root-of-unity theorem**: if `u, v : ℤ` satisfy
`u ^ 2 + v ^ 2 = (2 : ℤ) ^ n`, then `((u : ℂ) + v * I) / √(2 ^ n)` is a `4`-th root of unity
`exp (I * m * (2π / 4))` when `Even n`, and an `8`-th root of unity `exp (I * m * (2π / 8))`
when `Odd n`. -/
theorem gaussianInt_div_sqrt_two_pow_mem_rootOfUnity :
    ∀ n : ℕ, ∀ u v : ℤ, u ^ 2 + v ^ 2 = (2 : ℤ) ^ n →
      (Even n → ∃ m : Fin 4, ((u : ℂ) + (v : ℂ) * Complex.I) / (Real.sqrt (2 ^ n) : ℂ) =
        Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / 4))) ∧
      (Odd n → ∃ m : Fin 8, ((u : ℂ) + (v : ℂ) * Complex.I) / (Real.sqrt (2 ^ n) : ℂ) =
        Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / 8))) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v huv; rcases n with _ | _ | k
    · rcases int_bounds_of_sq_add_sq_le_two (by rw [huv]; norm_num : u ^ 2 + v ^ 2 ≤ 2) with
        ⟨hu1, hu2, hv1, hv2⟩
      refine ⟨fun _ ↦ ?_, fun hodd ↦ absurd hodd (by decide)⟩
      rw [pow_zero, Real.sqrt_one, Complex.ofReal_one, div_one]
      interval_cases u <;> interval_cases v <;> simp at huv
      exacts [⟨2, by rw [exp_four_eq_pow]; simp [Complex.I_sq]⟩,
        ⟨3, by rw [exp_four_eq_pow]; simp [pow_succ]⟩,
        ⟨1, by rw [exp_four_eq_pow]; simp⟩, ⟨0, by rw [exp_four_eq_pow]; simp⟩]
    · rw [pow_one] at huv ⊢
      rcases int_bounds_of_sq_add_sq_le_two huv.le with ⟨hu1, hu2, hv1, hv2⟩
      refine ⟨fun heven ↦ absurd heven (by decide), fun _ ↦ ?_⟩
      let ζ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
      have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hζ2 : ζ ^ 2 = Complex.I := by
        dsimp [ζ]; rw [div_pow]; field_simp [hs2]
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
        linear_combination Complex.I_sq
      have hζ3 : ζ ^ 3 = (-1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hζ2]; dsimp [ζ]
        field_simp [hs2]; linear_combination Complex.I_sq
      have hζ5 : ζ ^ 5 = (-1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
        rw [show (5 : ℕ) = 2 + 3 from rfl, pow_add, hζ2, hζ3]
        field_simp [hs2]; linear_combination Complex.I_sq
      have hζ7 : ζ ^ 7 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
        rw [show (7 : ℕ) = 2 + 5 from rfl, pow_add, hζ2, hζ5]
        field_simp [hs2]; linear_combination -Complex.I_sq
      interval_cases u <;> interval_cases v <;> simp at huv
      exacts [⟨⟨5, by decide⟩, by rw [exp_eight_eq_pow, Fin.val_mk, hζ5]; push_cast; ring⟩,
        ⟨⟨3, by decide⟩, by rw [exp_eight_eq_pow, Fin.val_mk, hζ3]; push_cast; ring⟩,
        ⟨⟨7, by decide⟩, by rw [exp_eight_eq_pow, Fin.val_mk, hζ7]; push_cast; ring⟩,
        ⟨⟨1, by decide⟩, by rw [exp_eight_eq_pow, Fin.val_mk, pow_one]; push_cast; ring⟩]
    · have h4 : u ^ 2 + v ^ 2 = 4 * (2 : ℤ) ^ k := by
        rw [huv, show (2 : ℤ) ^ (k + 1 + 1) = 4 * (2 : ℤ) ^ k by rw [pow_succ, pow_succ]; ring]
      obtain ⟨hu2, hv2⟩ := even_mod_two_of_sq_add_sq_mod_four (h4 ▸ Int.mul_emod_right 4 _)
      obtain ⟨u', rfl⟩ : ∃ u' : ℤ, u = 2 * u' := ⟨u / 2, by omega⟩
      obtain ⟨v', rfl⟩ : ∃ v' : ℤ, v = 2 * v' := ⟨v / 2, by omega⟩
      have hsqrt : Real.sqrt (2 ^ (k + 2)) = 2 * Real.sqrt (2 ^ k) := by
        rw [show (2 : ℝ) ^ (k + 2) = 2 ^ 2 * 2 ^ k by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      have hih := ih k (by omega) u' v' (by linarith [h4])
      rw [show k + 1 + 1 = k + 2 from rfl,
        show ((↑(2 * u') + ↑(2 * v') * Complex.I) / (Real.sqrt (2 ^ (k + 2)) : ℂ)) =
          ((u' : ℂ) + (v' : ℂ) * Complex.I) / (Real.sqrt (2 ^ k) : ℂ) by
          rw [hsqrt]; push_cast; ring]
      exact ⟨fun hk2 ↦ hih.1 (by simpa [Nat.even_add] using hk2),
        fun hk2 ↦ hih.2 (by simpa [Nat.odd_add] using hk2)⟩

private lemma star_mul_fourSign_unit {α β : ℂ}
    (hα : α ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ))
    (hβ : β ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ)) :
    star α * β ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ) := by
  rcases hα with rfl | rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl | rfl <;> simp

private lemma sum_fourSign_unit_eq_gaussianInt {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, g i ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ)) :
    ∃ a b : ℤ, ∑ i ∈ s, g i = (a : ℂ) + (b : ℂ) * Complex.I := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨a, b, hab⟩ := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, hab]; rcases hg i (Finset.mem_insert_self i s) with h | h | h | h
    exacts [⟨1 + a, b, by rw [h]; push_cast; ring⟩, ⟨-1 + a, b, by rw [h]; push_cast; ring⟩,
      ⟨a, 1 + b, by rw [h]; push_cast; ring⟩, ⟨a, -1 + b, by rw [h]; push_cast; ring⟩]

/-- **Root-of-unity quantization of inner products**: if `u, v : EuclideanSpace ℂ I` have all
entries in `{c, -c, c * I, -c * I}` (`c = (Real.sqrt (2 ^ n) : ℂ)⁻¹`) and
`‖⟪u, v⟫_ℂ‖ = 1 / Real.sqrt (2 ^ n)`, then `⟪u, v⟫_ℂ` is `c` times a `4`-th root of unity if
`Even n`, and `c` times an `8`-th root of unity if `Odd n`. -/
theorem inner_mem_rootOfUnity_of_fourSign_two_pow {I : Type*} [Fintype I] {n : ℕ}
    {u v : EuclideanSpace ℂ I}
    (hu : ∀ i, u i ∈ ({(Real.sqrt (2 ^ n) : ℂ)⁻¹, -(Real.sqrt (2 ^ n) : ℂ)⁻¹,
      (Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I,
      -(Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I} : Set ℂ))
    (hv : ∀ i, v i ∈ ({(Real.sqrt (2 ^ n) : ℂ)⁻¹, -(Real.sqrt (2 ^ n) : ℂ)⁻¹,
      (Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I,
      -(Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I} : Set ℂ))
    (hnorm : ‖⟪u, v⟫_ℂ‖ = 1 / Real.sqrt (2 ^ n)) :
    (Even n → ∃ m : Fin 4, ⟪u, v⟫_ℂ =
      (Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / 4))) ∧
    (Odd n → ∃ m : Fin 8, ⟪u, v⟫_ℂ =
      (Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / 8))) := by
  let c : ℂ := (Real.sqrt (2 ^ n) : ℂ)⁻¹
  have hc_sq : c * c = ((2 : ℂ) ^ n)⁻¹ := by
    simp only [c]; rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  have hextract (w : ℂ) (hw : w ∈ ({c, -c, c * Complex.I, -c * Complex.I} : Set ℂ)) :
      ∃ α ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ), w = c * α := by
    rcases hw with rfl | rfl | rfl | rfl
    exacts [⟨1, by simp, by ring⟩, ⟨-1, by simp, by ring⟩,
      ⟨Complex.I, by simp, by ring⟩, ⟨-Complex.I, by simp, by ring⟩]
  have hg (i : I) : ∃ α ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ),
      star (u i) * v i = ((2 : ℂ) ^ n)⁻¹ * α := by
    obtain ⟨α, hα, hu_eq⟩ := hextract (u i) (hu i); obtain ⟨β, hβ, hv_eq⟩ := hextract (v i) (hv i)
    refine ⟨star α * β, star_mul_fourSign_unit hα hβ, ?_⟩
    rw [hu_eq, hv_eq, star_mul',
      show star c = c by simp [c, RCLike.star_def, Complex.conj_ofReal]]
    linear_combination (star α * β) * hc_sq
  choose g hg_mem hg_eq using hg
  obtain ⟨a, b, hab⟩ := sum_fourSign_unit_eq_gaussianInt Finset.univ g fun i _ ↦ hg_mem i
  have hinner : ⟪u, v⟫_ℂ = ((2 : ℂ) ^ n)⁻¹ * ((a : ℂ) + (b : ℂ) * Complex.I) := by
    rw [PiLp.inner_apply, show ∑ i : I, ⟪u i, v i⟫_ℂ = ∑ i : I, ((2 : ℂ) ^ n)⁻¹ * g i from
      Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, mul_comm, ← RCLike.star_def,
        hg_eq i], ← Finset.mul_sum, hab]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnorm_sq : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / ((2 : ℝ) ^ n) ^ 2 = 1 / (2 : ℝ) ^ n := by
    rw [← show ‖⟪u, v⟫_ℂ‖ ^ 2 = 1 / (2 : ℝ) ^ n by
        rw [hnorm, div_pow, one_pow, Real.sq_sqrt h2n_pos.le],
      hinner, norm_mul, norm_inv, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow, inv_pow,
      ← Complex.normSq_eq_norm_sq, show Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) =
        (a : ℝ) ^ 2 + (b : ℝ) ^ 2 by simp [Complex.normSq_apply, sq]]; ring
  have hfactor : ⟪u, v⟫_ℂ =
      c * (((a : ℂ) + (b : ℂ) * Complex.I) / (Real.sqrt (2 ^ n) : ℂ)) := by
    rw [hinner]; simp only [c]
    rw [show ((2 : ℂ) ^ n) = (Real.sqrt (2 ^ n) : ℂ) * (Real.sqrt (2 ^ n) : ℂ) by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h2n_pos.le]; push_cast; rfl]; ring
  have hgauss := gaussianInt_div_sqrt_two_pow_mem_rootOfUnity n a b <| by
    exact_mod_cast (by field_simp [h2n_pos.ne'] at hnorm_sq; linarith :
      (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (2 : ℝ) ^ n)
  exact ⟨fun hev ↦ let ⟨m, hm⟩ := hgauss.1 hev; ⟨m, by rw [hfactor, hm]⟩,
    fun hodd ↦ let ⟨m, hm⟩ := hgauss.2 hodd; ⟨m, by rw [hfactor, hm]⟩⟩

/-- Specialization of `Matrix.inner_mem_rootOfUnity_of_fourSign_two_pow` to columns of two
distinct matrices in a four-sign `IsMUBFamily` in dimension `Fintype.card I = 2 ^ n`. -/
theorem inner_frameCol_mem_rootOfUnity_of_fourSign_two_pow {I R : Type*} [Fintype I]
    [DecidableEq I] {n : ℕ} (hcard : Fintype.card I = 2 ^ n) {U : R → Matrix I I ℂ}
    (hU : IsMUBFamily U) (hfour : ∀ r i j, U r i j ∈ ({(Real.sqrt (2 ^ n) : ℂ)⁻¹,
      -(Real.sqrt (2 ^ n) : ℂ)⁻¹, (Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I,
      -(Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I} : Set ℂ))
    {r s : R} (hrs : r ≠ s) (j k : I) :
    (Even n → ∃ m : Fin 4, ⟪frameCol (U r) j, frameCol (U s) k⟫_ℂ =
      (Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / 4))) ∧
    (Odd n → ∃ m : Fin 8, ⟪frameCol (U r) j, frameCol (U s) k⟫_ℂ =
      (Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / 8))) := by
  refine inner_mem_rootOfUnity_of_fourSign_two_pow (fun i ↦ hfour r i j) (fun i ↦ hfour s i k) ?_
  have hnorm := (hU.isMutuallyUnbiased hrs).norm_inner_frameCol j k
  rw [hcard] at hnorm; simpa using hnorm

end GaussianTwoPow

/-! ### 6. Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

/-- Explicit family of three mutually unbiased bases in `Matrix (Fin 2) (Fin 2) ℂ`: the standard
basis `I₂`, the Hadamard basis `(1/√2) [[1, 1], [1, -1]]`, and `(1/√2) [[1, 1], [i, -i]]`. -/
noncomputable def mubFinTwo : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun i j : Fin 2 ↦
      if i = 1 ∧ j = 1 then (-1 : ℂ) else 1
  | 2 => ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (1 : ℂ) else if j = 0 then Complex.I else -Complex.I

/-- `Matrix.mubFinTwo` forms an `IsMUBFamily` of three mutually unbiased bases in `ℂ ^ 2`. -/
theorem isMUBFamily_mubFinTwo : IsMUBFamily mubFinTwo := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hnorm_inv_s2 : ‖(Real.sqrt 2 : ℂ)⁻¹‖ = 1 / Real.sqrt 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div]
  have h1 : (mubFinTwo 1)ᴴ * mubFinTwo 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mubFinTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination 2 * hs2
  have h2 : (mubFinTwo 2)ᴴ * mubFinTwo 2 = 1 := by
    let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
    ext i j; fin_cases i <;> fin_cases j
    · simpa [mubFinTwo, Matrix.mul_apply, Fin.sum_univ_two, c] using
        (by linear_combination 2 * hs2 - c ^ 2 * Complex.I_sq)
    · simpa [mubFinTwo, Matrix.mul_apply, Fin.sum_univ_two, c] using
        (by linear_combination c ^ 2 * Complex.I_sq)
    · simpa [mubFinTwo, Matrix.mul_apply, Fin.sum_univ_two, c] using
        (by linear_combination c ^ 2 * Complex.I_sq)
    · simpa [mubFinTwo, Matrix.mul_apply, Fin.sum_univ_two, c] using
        (by linear_combination 2 * hs2 - c ^ 2 * Complex.I_sq)
  have h0 (k : Fin 3) (hk : k = 1 ∨ k = 2) :
      IsMutuallyUnbiased (mubFinTwo 0) (mubFinTwo k) (1 / Real.sqrt (Fintype.card (Fin 2))) := by
    rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply, Fintype.card_fin]
    refine ⟨by positivity, fun j₁ j₂ ↦ ?_⟩
    rcases hk with rfl | rfl <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [mubFinTwo, hnorm_inv_s2]
  have h12 : IsMutuallyUnbiased (mubFinTwo 1) (mubFinTwo 2)
      (1 / Real.sqrt (Fintype.card (Fin 2))) := by
    rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply, Fintype.card_fin]
    refine ⟨by positivity, fun j₁ j₂ ↦ ?_⟩
    have hnorm_sum (a : ℂ) (ha : a = 1 + Complex.I ∨ a = 1 - Complex.I) :
        ‖((2 : ℂ)⁻¹) * a‖ = 1 / Real.sqrt 2 := by
      have hsq : ‖a‖ ^ 2 = 2 := by rw [← Complex.normSq_eq_norm_sq]; rcases ha with rfl | rfl <;>
        norm_num [Complex.normSq_apply]
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [norm_mul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num,
        show ‖a‖ = Real.sqrt 2 by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]]
      field_simp [hs2_pos.ne']; rw [Real.sq_sqrt (by norm_num)]
    have h12_s (j₁ j₂ : Fin 2) : ((mubFinTwo 1)ᴴ * mubFinTwo 2) j₁ j₂ =
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ + (if j₁ = j₂ then 1 else -1) *
          ((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) := by
      fin_cases j₁ <;> fin_cases j₂ <;> simp [mubFinTwo, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h12_s j₁ j₂]; split_ifs
    · rw [show (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ + 1 * ((Real.sqrt 2 : ℂ)⁻¹ *
          ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) = ((2 : ℂ)⁻¹) * (1 + Complex.I) by
        linear_combination (1 + Complex.I) * hs2]; simpa [one_div] using hnorm_sum _ (Or.inl rfl)
    · rw [show (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ + -1 * ((Real.sqrt 2 : ℂ)⁻¹ *
          ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) = ((2 : ℂ)⁻¹) * (1 - Complex.I) by
        linear_combination (1 - Complex.I) * hs2]; simpa [one_div] using hnorm_sum _ (Or.inr rfl)
  exact ⟨fun r ↦ by fin_cases r; exacts [by simp [mubFinTwo], h1, h2], fun r s hrs ↦ by
    fin_cases r <;> fin_cases s
    exacts [(hrs rfl).elim, h0 1 (Or.inl rfl), h0 2 (Or.inr rfl), (h0 1 (Or.inl rfl)).symm,
      (hrs rfl).elim, h12, (h0 2 (Or.inr rfl)).symm, h12.symm, (hrs rfl).elim]⟩

/-- Positive `[Nontrivial]` witness in dimension `2`: existence of `3` mutually unbiased bases in
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_mubFamily_fin_two_three :
    ∃ U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ, IsMUBFamily U := ⟨mubFinTwo, isMUBFamily_mubFinTwo⟩

/-- Positive `[Nontrivial]` witness in dimension `4`: existence of `4` four-sign mutually unbiased
bases in `Matrix (Fin 4) (Fin 4) ℂ` with entries in `{1/2, -1/2, I/2, -I/2}`. -/
theorem exists_fourSign_mubFamily_fin_four :
    ∃ U : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ r i j, U r i j ∈ ({(1 / 2 : ℂ), -(1 / 2 : ℂ), (1 / 2 : ℂ) * Complex.I,
        -(1 / 2 : ℂ) * Complex.I} : Set ℂ)) ∧ IsMUBFamily U := by
  obtain ⟨U, hfour, hU⟩ := exists_fourSign_mubFamily_of_two_pow (n := 2) (by decide)
  rw [show (Real.sqrt (2 ^ 2) : ℂ)⁻¹ = 1 / 2 by
    rw [show (2 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num] at hfour
  exact ⟨U, hfour, hU⟩

/-- Negative `[Nontrivial]` witness in dimension `2`: two copies of `I₂` do not form an
`IsMUBFamily`. -/
theorem not_isMUBFamily_const_one_fin_two :
    ¬ IsMUBFamily (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := fun h ↦ by
  have h01 := (isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply.mp
    (h.isMutuallyUnbiased (by decide : (0 : Fin 2) ≠ 1))).2 0 1
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, norm_zero, Fintype.card_fin, Nat.cast_ofNat, one_div] at h01
  exact (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).ne h01

end Witnesses

end Matrix
