module

public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import PaperLib.InformationTheory.UnitaryDesign.SingleQubitClifford

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.RepresentationTheory.Compact.Averaging

/-!
# Haar Second-Moment Orthogonality and Unitary 1-Design Expectations

Exact second-moment entry-orthogonality, transition-probability, and coordinate-free trace and
inner-product expectation identities for normalized Haar probability measure
`TauCeti.haarProb (Matrix.unitaryGroup d ℂ)`, together with finite unitary `1`-design discrete
counterparts and two-level qubit witnesses.

## Main declarations
* `Matrix.integral_haarProb_unitaryGroup_entry_mul_conj`: exact entrywise second-moment
  orthogonality `∫ U, U i j * star (U k l) ∂haarProb = δ_{i, k} δ_{j, l} |d|⁻¹`.
* `Matrix.integral_haarProb_unitaryGroup_normSq`: uniform Haar entry transition probability
  `∫ U, ‖U i j‖ ^ 2 ∂haarProb = |d|⁻¹`.
* `Matrix.integral_haarProb_unitaryGroup_trace_mul_conj`: coordinate-free trace second moment
  `∫ U, (A * U * B * Uᴴ).trace ∂haarProb = |d|⁻¹ * A.trace * B.trace`.
* `Matrix.integral_haarProb_unitaryGroup_inner_mul_inner`,
  `Matrix.integral_haarProb_unitaryGroup_normSq_inner`: coordinate-free inner-product second
  moment `∫ U, ⟪x, U y⟫_ℂ * ⟪U z, w⟫_ℂ ∂haarProb = |d|⁻¹ * ⟪x, w⟫_ℂ * ⟪z, y⟫_ℂ` and unit-vector
  overlap variance `|d|⁻¹`.
* `Matrix.IsUnitaryOneDesign.empirical_entry_mul_conj`,
  `Matrix.IsUnitaryOneDesign.empirical_normSq_eq`,
  `Matrix.IsUnitaryOneDesign.empirical_trace_mul_conj`,
  `Matrix.IsUnitaryOneDesign.empirical_inner_mul_inner`,
  `Matrix.IsUnitaryOneDesign.empirical_normSq_inner`: discrete second-moment identities for
  finite unitary `1`-designs.
* `Matrix.integral_haarProb_unitaryGroup_normSq_fin_two`, `Matrix.empirical_normSq_pauliFour`,
  `Matrix.singleton_one_fin_two_empirical_normSq_ne`: qubit (`Fin 2`) Haar and Pauli `1`-design
  transition probability `1 / 2` (reusing `Matrix.pauliFour` from
  `PaperLib.InformationTheory.UnitaryDesign.SingleQubitClifford`) versus failure on the trivial
  singleton `{1}`.

## References

* Alain Joye, Marco Merkli, *The contact temperature of arbitrary quantum states*,
  arXiv:2606.31969 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

/-! ### 1. Continuous Haar second-moment entry orthogonality and expectations -/

section HaarSecondMoment

private def matrixApplyCLM {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact norm_apply_le_l2_opNorm M i j

private def traceLeftMulCLM {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ (A * X).trace
      map_add' := fun X Y ↦ by rw [mul_add, trace_add]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, trace_smul, RingHom.id_apply] }
    (‖A‖ * Fintype.card m) fun X ↦ by
      change ‖(A * X).trace‖ ≤ (‖A‖ * Fintype.card m) * ‖X‖
      calc
        ‖(A * X).trace‖ ≤ (Fintype.card m : ℝ) * ‖A * X‖ :=
          norm_trace_le_card_mul_l2_opNorm (A * X)
        _ ≤ (Fintype.card m : ℝ) * (‖A‖ * ‖X‖) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_mul A X) (Nat.cast_nonneg _)
        _ = (‖A‖ * Fintype.card m) * ‖X‖ := by ring

private lemma mul_single_mul_conjTranspose_apply {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (i j k l : d) :
    (M * single j l (1 : ℂ) * Mᴴ) i k = M i j * star (M k l) := by
  simp only [Matrix.mul_apply, single_apply, conjTranspose_apply]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro a _ haj
      simp [haj.symm]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  · intro b _ hbl
    have h0 : ∑ a : d, M i a * (if j = a ∧ l = b then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [hbl.symm]
    rw [h0, zero_mul]
  · intro hl
    exact (hl (Finset.mem_univ l)).elim

private lemma trace_single_one {d : Type*} [Fintype d] [DecidableEq d] (j l : d) :
    (single j l (1 : ℂ)).trace = if j = l then 1 else 0 := by
  rw [trace, Finset.sum_eq_single j]
  · simp [single_apply, eq_comm]
  · intro x _ hxj
    simp [hxj.symm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private lemma integral_haarProb_normSq_of_mul_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {z : G → ℂ} (hz : Continuous z) {c : ℝ}
    (h : (∫ g, z g * star (z g) ∂TauCeti.haarProb G) = (c : ℂ)) :
    (∫ g, ‖z g‖ ^ 2 ∂TauCeti.haarProb G) = c := by
  have hint : Integrable (fun g ↦ z g * star (z g)) (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G ⟨_, hz.mul hz.star⟩
  have hre := congrArg Complex.re h
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, Complex.ofReal_re] at hre
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)) hre
  rw [Complex.reCLM_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

private def rankOneMatrix {d : Type*} (u v : EuclideanSpace ℂ d) :
    Matrix d d ℂ :=
  Matrix.of fun i j ↦ u i * star (v j)

private lemma trace_rankOneMatrix {d : Type*} [Fintype d] (u v : EuclideanSpace ℂ d) :
    (rankOneMatrix u v).trace = ⟪v, u⟫_ℂ := by
  simp [rankOneMatrix, Matrix.trace, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma trace_rankOneMatrix_mul_conj {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (x y z w : EuclideanSpace ℂ d) :
    (rankOneMatrix w x * M * rankOneMatrix y z * Mᴴ).trace =
      ⟪x, M.toEuclideanLin y⟫_ℂ * ⟪M.toEuclideanLin z, w⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneMatrix, Matrix.of_apply,
    Matrix.conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Matrix.toLpLin_apply, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext k; arg 2; ext l
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

private lemma integral_haarProb_unitaryGroup_clm_conj
    (L : Matrix d d ℂ →L[ℂ] ℂ) (B : Matrix d d ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      L ((U : Matrix d d ℂ) * B * (U : Matrix d d ℂ)ᴴ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      (B.trace / (Fintype.card d : ℂ)) * L 1 := by
  rw [L.integral_comp_comm (integrable_unitaryGroup_conj B), ← haarTwirl_def,
    haarTwirl_eq_trace_smul_one, map_smul, smul_eq_mul]

/-- **Haar second-moment entry orthogonality:** on `Matrix.unitaryGroup d ℂ`, the normalized
Haar expectation of `U i j * star (U k l)` equals `(Fintype.card d : ℂ)⁻¹` when `i = k` and
`j = l`, and `0` otherwise. -/
theorem integral_haarProb_unitaryGroup_entry_mul_conj (i j k l : d) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      (U : Matrix d d ℂ) i j * star ((U : Matrix d d ℂ) k l)
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      if i = k ∧ j = l then (Fintype.card d : ℂ)⁻¹ else 0 := by
  have hclm := integral_haarProb_unitaryGroup_clm_conj
    (matrixApplyCLM i k) (single j l (1 : ℂ))
  have heval (M : Matrix d d ℂ) : matrixApplyCLM i k M = M i k := rfl
  simp_rw [heval, mul_single_mul_conjTranspose_apply] at hclm
  rw [hclm, trace_single_one]
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [hik, hjl, Matrix.one_apply, one_div]

/-- **Uniform Haar transition probability:** for any indices `i j : d`, the normalized Haar
expectation of `‖U i j‖ ^ 2` over `Matrix.unitaryGroup d ℂ` equals `(Fintype.card d : ℝ)⁻¹`. -/
theorem integral_haarProb_unitaryGroup_normSq (i j : d) :
    (∫ U : Matrix.unitaryGroup d ℂ, ‖(U : Matrix d d ℂ) i j‖ ^ 2
      ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) = (Fintype.card d : ℝ)⁻¹ := by
  refine integral_haarProb_normSq_of_mul_conj (continuous_subtypeVal.matrix_elem i j) ?_
  simpa using integral_haarProb_unitaryGroup_entry_mul_conj i j i j

/-- **Coordinate-free Haar trace second moment:** for all `A B : Matrix d d ℂ`,
`∫ U, (A * U * B * Uᴴ).trace ∂haarProb = (Fintype.card d : ℂ)⁻¹ * A.trace * B.trace`. -/
theorem integral_haarProb_unitaryGroup_trace_mul_conj (A B : Matrix d d ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      (A * (U : Matrix d d ℂ) * B * (U : Matrix d d ℂ)ᴴ).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      (Fintype.card d : ℂ)⁻¹ * A.trace * B.trace := by
  have hclm := integral_haarProb_unitaryGroup_clm_conj (traceLeftMulCLM A) B
  have heval (M : Matrix d d ℂ) : traceLeftMulCLM A M = (A * M).trace := rfl
  simp_rw [heval, ← Matrix.mul_assoc] at hclm
  rw [hclm, Matrix.mul_one, div_eq_mul_inv]
  ring

/-- **Coordinate-free Haar inner-product second moment:** for all `x y z w : EuclideanSpace ℂ d`,
`∫ U, ⟪x, U y⟫_ℂ * ⟪U z, w⟫_ℂ ∂haarProb = (Fintype.card d : ℂ)⁻¹ * ⟪x, w⟫_ℂ * ⟪z, y⟫_ℂ`. -/
theorem integral_haarProb_unitaryGroup_inner_mul_inner (x y z w : EuclideanSpace ℂ d) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      ⟪x, (U : Matrix d d ℂ).toEuclideanLin y⟫_ℂ *
        ⟪(U : Matrix d d ℂ).toEuclideanLin z, w⟫_ℂ
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      (Fintype.card d : ℂ)⁻¹ * ⟪x, w⟫_ℂ * ⟪z, y⟫_ℂ := by
  have h := integral_haarProb_unitaryGroup_trace_mul_conj
    (rankOneMatrix w x) (rankOneMatrix y z)
  simpa only [trace_rankOneMatrix_mul_conj, trace_rankOneMatrix] using h

/-- **Coordinate-free Haar unit-vector transition probability:** for unit vectors `‖x‖ = 1` and
`‖y‖ = 1` in `EuclideanSpace ℂ d`, `∫ U, ‖⟪x, U y⟫_ℂ‖ ^ 2 ∂haarProb = (Fintype.card d : ℝ)⁻¹`. -/
theorem integral_haarProb_unitaryGroup_normSq_inner {x y : EuclideanSpace ℂ d}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      ‖⟪x, (U : Matrix d d ℂ).toEuclideanLin y⟫_ℂ‖ ^ 2
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) = (Fintype.card d : ℝ)⁻¹ := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      ⟪x, (U : Matrix d d ℂ).toEuclideanLin y⟫_ℂ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
      Matrix.mulVec, Pi.star_apply]
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_finsetSum _ fun j _ ↦
        (continuous_subtypeVal.matrix_elem i j).mul continuous_const).mul continuous_const
  refine integral_haarProb_normSq_of_mul_conj hcont ?_
  have h := integral_haarProb_unitaryGroup_inner_mul_inner x y y x
  have hstar : ∀ U : Matrix.unitaryGroup d ℂ,
      star ⟪x, (U : Matrix d d ℂ).toEuclideanLin y⟫_ℂ =
        ⟪(U : Matrix d d ℂ).toEuclideanLin y, x⟫_ℂ := fun U ↦
    inner_conj_symm _ _
  simp_rw [hstar]
  rw [h]
  have hxx : ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    norm_num
  have hyy : ⟪y, y⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hy]
    norm_num
  rw [hxx, hyy]
  simp

end HaarSecondMoment

/-! ### 2. Finite unitary 1-design empirical second-moment counterparts -/

section UnitaryOneDesignSecondMoment

private lemma empirical_normSq_of_mul_conj {α : Type*} (S : Finset α) (z : α → ℂ) {c : ℝ}
    (h : (S.card : ℂ)⁻¹ * ∑ a ∈ S, z a * star (z a) = (c : ℂ)) :
    (S.card : ℝ)⁻¹ * ∑ a ∈ S, ‖z a‖ ^ 2 = c := by
  have hre := congrArg Complex.re h
  have hcardS : ((S.card : ℂ)⁻¹).re = (S.card : ℝ)⁻¹ := by simp
  have him : ((S.card : ℂ)⁻¹).im = 0 := by simp
  have hmul : ∀ a, (z a * star (z a)).re = ‖z a‖ ^ 2 := fun a ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [Complex.mul_re, hcardS, him, zero_mul, sub_zero, Complex.ofReal_re, Complex.re_sum] at hre
  simp_rw [hmul] at hre
  exact hre

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Empirical entry orthogonality for unitary `1`-designs:** any unitary `1`-design `S`
satisfies `(S.card : ℂ)⁻¹ * ∑ V ∈ S, V i j * star (V k l) = δ_{i, k} δ_{j, l} |d|⁻¹`. -/
theorem IsUnitaryOneDesign.empirical_entry_mul_conj {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryOneDesign S) (i j k l : d) :
    (S.card : ℂ)⁻¹ * ∑ V ∈ S, V i j * star (V k l) =
      if i = k ∧ j = l then (Fintype.card d : ℂ)⁻¹ else 0 := by
  have : Nonempty d := ⟨i⟩
  have h := empiricalTwirl_entry_of_depolarizing
    (isUnitaryOneDesign_iff_depolarizing.mp hS).2 i j l k
  simpa [and_comm] using h

/-- **Empirical transition probability for unitary `1`-designs:** for any unitary `1`-design
`S : Finset (Matrix d d ℂ)` and indices `i j : d`,
`(S.card : ℝ)⁻¹ * ∑ V ∈ S, ‖V i j‖ ^ 2 = (Fintype.card d : ℝ)⁻¹`. -/
theorem IsUnitaryOneDesign.empirical_normSq_eq {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryOneDesign S) (i j : d) :
    (S.card : ℝ)⁻¹ * ∑ V ∈ S, ‖V i j‖ ^ 2 = (Fintype.card d : ℝ)⁻¹ := by
  refine empirical_normSq_of_mul_conj S (fun V ↦ V i j) ?_
  simpa using hS.empirical_entry_mul_conj i j i j

/-- **Empirical trace second moment for unitary `1`-designs:** for any unitary `1`-design
`S : Finset (Matrix d d ℂ)` and matrices `A B : Matrix d d ℂ`,
`(S.card : ℂ)⁻¹ * ∑ V ∈ S, (A * V * B * Vᴴ).trace = (Fintype.card d : ℂ)⁻¹ * A.trace * B.trace`. -/
theorem IsUnitaryOneDesign.empirical_trace_mul_conj {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryOneDesign S) (A B : Matrix d d ℂ) :
    (S.card : ℂ)⁻¹ * ∑ V ∈ S, (A * V * B * Vᴴ).trace =
      (Fintype.card d : ℂ)⁻¹ * A.trace * B.trace := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have htw := (isUnitaryOneDesign_iff_depolarizing.mp hS).2 B
    have htr := congrArg (fun M : Matrix d d ℂ ↦ (A * M).trace) htw
    rw [empiricalTwirl_def, Matrix.mul_smul, Finset.mul_sum, trace_smul, trace_sum,
      smul_eq_mul, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul] at htr
    have hterm : ∀ V ∈ S, (A * (V * B * Vᴴ)).trace = (A * V * B * Vᴴ).trace := fun V _ ↦ by
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl hterm] at htr
    rw [htr, div_eq_mul_inv]
    ring
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp [trace]

/-- **Empirical inner-product second moment for unitary `1`-designs:** for any unitary
`1`-design `S` and vectors `x y z w : EuclideanSpace ℂ d`,
`(S.card : ℂ)⁻¹ * ∑ V ∈ S, ⟪x, V y⟫_ℂ * ⟪V z, w⟫_ℂ =`
`(Fintype.card d : ℂ)⁻¹ * ⟪x, w⟫_ℂ * ⟪z, y⟫_ℂ`. -/
theorem IsUnitaryOneDesign.empirical_inner_mul_inner {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryOneDesign S) (x y z w : EuclideanSpace ℂ d) :
    (S.card : ℂ)⁻¹ * ∑ V ∈ S,
      ⟪x, V.toEuclideanLin y⟫_ℂ * ⟪V.toEuclideanLin z, w⟫_ℂ =
      (Fintype.card d : ℂ)⁻¹ * ⟪x, w⟫_ℂ * ⟪z, y⟫_ℂ := by
  have h := hS.empirical_trace_mul_conj (rankOneMatrix w x) (rankOneMatrix y z)
  simpa only [trace_rankOneMatrix_mul_conj, trace_rankOneMatrix] using h

/-- **Empirical unit-vector transition probability for unitary `1`-designs:** for any unitary
`1`-design `S` and unit vectors `‖x‖ = 1`, `‖y‖ = 1`,
`(S.card : ℝ)⁻¹ * ∑ V ∈ S, ‖⟪x, V y⟫_ℂ‖ ^ 2 = (Fintype.card d : ℝ)⁻¹`. -/
theorem IsUnitaryOneDesign.empirical_normSq_inner {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryOneDesign S) {x y : EuclideanSpace ℂ d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (S.card : ℝ)⁻¹ * ∑ V ∈ S, ‖⟪x, V.toEuclideanLin y⟫_ℂ‖ ^ 2 =
      (Fintype.card d : ℝ)⁻¹ := by
  refine empirical_normSq_of_mul_conj S (fun V ↦ ⟪x, V.toEuclideanLin y⟫_ℂ) ?_
  have h := hS.empirical_inner_mul_inner x y y x
  have hstar : ∀ V : Matrix d d ℂ,
      star ⟪x, V.toEuclideanLin y⟫_ℂ = ⟪V.toEuclideanLin y, x⟫_ℂ := fun V ↦
    inner_conj_symm _ _
  simp_rw [hstar]
  rw [h]
  have hxx : ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    norm_num
  have hyy : ⟪y, y⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hy]
    norm_num
  rw [hxx, hyy]
  simp

end UnitaryOneDesignSecondMoment

/-! ### 3. Two-level qubit witnesses on `Fin 2` -/

section QubitWitnesses

/-- On a two-level qubit register `Fin 2`, every entry of a Haar-random unitary matrix has mean
squared modulus `1 / 2`. -/
theorem integral_haarProb_unitaryGroup_normSq_fin_two (i j : Fin 2) :
    (∫ U : Matrix.unitaryGroup (Fin 2) ℂ, ‖(U : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ^ 2
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) = 1 / 2 := by
  rw [integral_haarProb_unitaryGroup_normSq, Fintype.card_fin]
  norm_num

/-- Every entry of the 4-element single-qubit Pauli `1`-design `Matrix.pauliFour` has uniform
empirical transition probability `1 / 2`. -/
theorem empirical_normSq_pauliFour (i j : Fin 2) :
    (pauliFour.card : ℝ)⁻¹ * ∑ V ∈ pauliFour, ‖V i j‖ ^ 2 = 1 / 2 := by
  rw [isUnitaryOneDesign_pauliFour.empirical_normSq_eq, Fintype.card_fin]
  norm_num

/-- On `Fin 2`, the trivial singleton `{1}` fails the second-moment transition-probability law
with `‖(1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 = 1 ≠ 1 / 2` (confirming
`Matrix.not_isUnitaryOneDesign_singleton_one_fin_two`). -/
theorem singleton_one_fin_two_empirical_normSq_ne :
    let S : Finset (Matrix (Fin 2) (Fin 2) ℂ) := {1}
    ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 = 1 ∧
      (S.card : ℝ)⁻¹ * ∑ V ∈ S, ‖V 0 0‖ ^ 2 ≠ 1 / 2 ∧
      ¬ IsUnitaryOneDesign S := by
  intro S
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 = 1 := by simp
  refine ⟨h1, ?_, not_isUnitaryOneDesign_singleton_one_fin_two⟩
  simp [S]

end QubitWitnesses

end Matrix
