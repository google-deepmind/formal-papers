module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.SchattenNorm

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.Matrix.VonNeumannTrace
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Extended-Exponent Matrix Schatten Norms and Shifted PSD Covariance Duality

This module develops real finite-dimensional matrix Schatten norms `Matrix.schattenLPNorm p A`
across extended exponents `p : ℝ≥0∞`, together with positive-semidefinite Loewner monotonicity and
epigraph characterizations, extended-exponent matrix trace Hölder inequalities, and exact linear
trace maximization over shifted positive-semidefinite Schatten balls:

1. **Extended-exponent matrix Schatten norm (`Matrix.schattenLPNorm`)**: defined as the `PiLp p`
   norm of the first `min (Fintype.card m) (Fintype.card n)` singular values of
   `Matrix.toEuclideanLin A`, bridged for all `1 ≤ p ≤ ⊤` to
   `TauCeti.UnitarilyInvariantSeminorm.schatten`, `Matrix.schattenNorm` (`1 ≤ p < ⊤`),
   `Matrix.nuclearNorm` (`p = 1`), the Frobenius norm (`p = 2`), and the Euclidean operator norm
   (`p = ⊤`), together with reverse exponent monotonicity, Lipschitz continuity, orthogonal
   conjugation invariance, and diagonal evaluation.
2. **Positive-semidefinite order, Rayleigh attainment, and epigraphs**: nuclear-norm trace identity,
   Loewner monotonicity on the positive-semidefinite cone, leading unit-eigenvector attainment and
   Rayleigh maximization over the Euclidean unit ball, and semidefinite epigraph representations of
   `schattenLPNorm ⊤ A` and `schattenLPNorm q A`.
3. **Extended-exponent trace Hölder duality and shifted PSD covariance attainment**: uniform trace
   Hölder bounds `|(Xᵀ * Y).trace| ≤ schattenLPNorm p X * schattenLPNorm q Y` and
   `|(A * B).trace| ≤ schattenLPNorm p A * schattenLPNorm q B` for `p.HolderConjugate q`, and exact
   attainment of `(S₀ * C).trace + r * schattenLPNorm q C` over
   `{S | S.PosSemidef ∧ schattenLPNorm p (S - S₀) ≤ r}` across all three regimes `p = 1`,
   `1 < p < ⊤`, and `p = ⊤`.

## Main declarations

- **Extended-exponent Schatten norm**: `Matrix.schattenLPNorm` (`_def`, `_nonneg`, `_zero`, `_neg`,
  `_of_ne_top`, `_eq_tauCeti_schatten`, `_top_eq_singularValues_zero`, `_top_eq_l2_opNorm`,
  `_top_eq_l2OpNorm`, `_eq_zero_iff`, `_smul`, `_add_le`,
  `abs_schattenLPNorm_sub_schattenLPNorm_le`, `_transpose`, `_top_le_schattenLPNorm`,
  `_eq_schattenNorm`, `_one_eq_nuclearNorm`, `_two_eq_frobenius_norm`, `_two_eq_sqrt_sum_sq`,
  `_anti_left`, `continuous_schattenLPNorm`, `_orthogonal_mul_transpose`, `_diagonal`,
  `_orthogonal_conj_diagonal`).
- **Positive-semidefinite order & epigraphs**: `Matrix.PosSemidef.schattenLPNorm_one_eq_trace`,
  `Matrix.PosSemidef.schattenLPNorm_mono`,
  `Matrix.PosSemidef.schattenLPNorm_top_eq_eigenvalues₀_zero`,
  `Matrix.PosSemidef.exists_unit_eigenvector_schattenLPNorm_top`,
  `Matrix.PosSemidef.isGreatest_rayleigh_unitBall`,
  `Matrix.PosSemidef.posSemidef_smul_one_sub_iff`,
  `Matrix.PosSemidef.isLeast_posSemidef_smul_one_sub`,
  `Matrix.PosSemidef.isLeast_schattenLPNorm_epigraph`.
- **Trace Hölder & shifted PSD duality**:
  `Matrix.abs_trace_transpose_mul_le_schattenLPNorm_mul`,
  `Matrix.abs_trace_mul_le_schattenLPNorm_mul`,
  `Matrix.isGreatest_trace_mul_shiftedPsdSchattenBall`,
  `Matrix.isGreatest_trace_mul_psdNuclearBall`.

## References

* Feras Al Taha, Eilyan Bitar, *Distributionally Robust Regret Optimal Control Under
  Moment-Based Ambiguity Sets*, arXiv:2512.10906 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Extended-Exponent Matrix Schatten `p`-Norm -/

section SchattenLPNorm

private lemma piLp_norm_nonneg {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (f : ι → ℝ) :
    0 ≤ ‖WithLp.toLp p f‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [PiLp.norm_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

private lemma piLp_norm_zero {ι : Type*} [Fintype ι] (p : ℝ≥0∞) :
    ‖WithLp.toLp p (0 : ι → ℝ)‖ = 0 := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp
  · rw [PiLp.norm_eq_sum hp]
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

private lemma piLp_norm_abs {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (f : ι → ℝ) :
    ‖WithLp.toLp p (fun i ↦ |f i|)‖ = ‖WithLp.toLp p f‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp [PiLp.norm_eq_ciSup]
  · simp [PiLp.norm_eq_sum hp]

private lemma sum_fin_castLE_zero {a b : ℕ} (hab : a ≤ b) (f : Fin b → ℝ)
    (hf : ∀ k : Fin b, a ≤ k.val → f k = 0) :
    ∑ l : Fin a, f (Fin.castLE hab l) = ∑ k : Fin b, f k := by
  classical
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hab)))]
  · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hab h
  · exact fun k _ hk ↦ hf k (by
      by_contra hlt
      exact hk (Finset.mem_image.mpr ⟨⟨k.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext
          rfl⟩))

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The **extended-exponent matrix Schatten `p`-norm** (`p : ℝ≥0∞`) of `A : Matrix m n ℝ`,
defined as the `PiLp p` norm of the first `min (Fintype.card m) (Fintype.card n)` singular values
of `A.toEuclideanLin`. -/
noncomputable def schattenLPNorm (p : ℝ≥0∞) (A : Matrix m n ℝ) : ℝ :=
  ‖WithLp.toLp p fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
    A.toEuclideanLin.singularValues i‖

/-- Definitional expansion of `Matrix.schattenLPNorm`. -/
theorem schattenLPNorm_def (p : ℝ≥0∞) (A : Matrix m n ℝ) :
    schattenLPNorm p A =
      ‖WithLp.toLp p fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        A.toEuclideanLin.singularValues i‖ := rfl

/-- Nonnegativity of `Matrix.schattenLPNorm` for every extended exponent `p : ℝ≥0∞`. -/
theorem schattenLPNorm_nonneg (p : ℝ≥0∞) (A : Matrix m n ℝ) : 0 ≤ schattenLPNorm p A :=
  piLp_norm_nonneg p _

@[simp, grind =]
theorem schattenLPNorm_zero (p : ℝ≥0∞) : schattenLPNorm p (0 : Matrix m n ℝ) = 0 := by
  rw [schattenLPNorm_def, map_zero, LinearMap.singularValues_zero]
  exact piLp_norm_zero p

@[simp, grind =]
theorem schattenLPNorm_neg (p : ℝ≥0∞) (A : Matrix m n ℝ) :
    schattenLPNorm p (-A) = schattenLPNorm p A := by
  have hsv : (-A).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by simp
  simp only [schattenLPNorm_def, hsv]

/-- Singular-value power-sum formula for `Matrix.schattenLPNorm` when `1 ≤ p` and `p ≠ ⊤`. -/
theorem schattenLPNorm_of_ne_top {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) (A : Matrix m n ℝ) :
    schattenLPNorm p A =
      (∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
        A.toEuclideanLin.singularValues i ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
  rw [schattenLPNorm_def, PiLp.norm_eq_sum hp0]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [PiLp.toLp_apply, Real.norm_of_nonneg (A.toEuclideanLin.singularValues_nonneg i)]

private lemma schattenLPNorm_eq_schatten_aux {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : Matrix m n ℝ) :
    schattenLPNorm p A =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) p
        A.toEuclideanLin := by
  obtain rfl | hpt := eq_or_ne p ⊤
  · rw [TauCeti.UnitarilyInvariantSeminorm.schatten_top,
      TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
      A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero,
      schattenLPNorm_def, PiLp.norm_toLp]
    rcases (min (Fintype.card m) (Fintype.card n)).eq_zero_or_pos with hk | hk
    · have h0 : A.toEuclideanLin.singularValues 0 = 0 := by
        rcases Nat.min_eq_zero_iff.mp hk with hm | hn
        · exact A.toEuclideanLin.singularValues_of_finrank_le_right
            (by simpa only [finrank_euclideanSpace] using hm.le)
        · exact A.toEuclideanLin.singularValues_of_finrank_le
            (by simpa only [finrank_euclideanSpace] using hn.le)
      have : IsEmpty (Fin (min (Fintype.card m) (Fintype.card n))) := hk ▸ Fin.isEmpty
      rw [h0]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).mpr fun i ↦ isEmptyElim i)
        (norm_nonneg _)
    · refine le_antisymm
        ((pi_norm_le_iff_of_nonneg (A.toEuclideanLin.singularValues_nonneg 0)).mpr fun i ↦ ?_)
        (by simpa only [Real.norm_of_nonneg (A.toEuclideanLin.singularValues_nonneg 0)] using
          norm_le_pi_norm (fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
            A.toEuclideanLin.singularValues i) ⟨0, hk⟩)
      rw [Real.norm_of_nonneg (A.toEuclideanLin.singularValues_nonneg i)]
      exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)
  · have hp1 : 1 ≤ p := Fact.out
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
    rw [schattenLPNorm_of_ne_top hp1 hpt,
      TauCeti.UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hpt,
      ← A.toEuclideanLin.sum_fin_singularValues (· ^ p.toReal) (Real.zero_rpow hp0.ne')]
    congr 1
    have hreidx : (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
        A.toEuclideanLin.singularValues i ^ p.toReal) =
        ∑ k : Fin (Fintype.card n), A.toEuclideanLin.singularValues k ^ p.toReal :=
      Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun _ ↦ rfl
    rw [hreidx]
    exact sum_fin_castLE_zero (min_le_right (Fintype.card m) (Fintype.card n))
      (fun k : Fin (Fintype.card n) ↦ A.toEuclideanLin.singularValues k ^ p.toReal) fun k hk ↦ by
        have hm : Fintype.card m ≤ k.val := by have := k.isLt; omega
        rw [A.toEuclideanLin.singularValues_of_finrank_le_right
          (by simpa only [finrank_euclideanSpace] using hm), Real.zero_rpow hp0.ne']

/-- **Bridge to `TauCeti.UnitarilyInvariantSeminorm.schatten`.** For every `1 ≤ p ≤ ⊤`,
`schattenLPNorm p A` agrees with `TauCeti.UnitarilyInvariantSeminorm.schatten` evaluated on
`A.toEuclideanLin`. -/
theorem schattenLPNorm_eq_tauCeti_schatten {p : ℝ≥0∞} (hp : 1 ≤ p) (A : Matrix m n ℝ) :
    have : Fact (1 ≤ p) := ⟨hp⟩
    schattenLPNorm p A =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) p
        A.toEuclideanLin := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  exact schattenLPNorm_eq_schatten_aux A

/-- At `p = ⊤`, `schattenLPNorm ⊤ A` equals `A.toEuclideanLin.singularValues 0` (including when
`min (Fintype.card m) (Fintype.card n) = 0`). -/
theorem schattenLPNorm_top_eq_singularValues_zero (A : Matrix m n ℝ) :
    schattenLPNorm ⊤ A = A.toEuclideanLin.singularValues 0 := by
  let _ : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  rw [schattenLPNorm_eq_schatten_aux, TauCeti.UnitarilyInvariantSeminorm.schatten_top,
    TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
    A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero]

open scoped Matrix.Norms.L2Operator in
/-- At `p = ⊤`, `schattenLPNorm ⊤ A` equals the rectangular Euclidean operator norm `‖A‖`. -/
theorem schattenLPNorm_top_eq_l2_opNorm (A : Matrix m n ℝ) :
    schattenLPNorm ⊤ A = ‖A‖ := by
  rw [schattenLPNorm_top_eq_singularValues_zero, l2_opNorm_def, LinearEquiv.trans_apply,
    A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero]

/-- At `p = ⊤`, for square `A : Matrix n n ℝ`, `schattenLPNorm ⊤ A` equals
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖`. -/
theorem schattenLPNorm_top_eq_l2OpNorm (A : Matrix n n ℝ) :
    schattenLPNorm ⊤ A = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [schattenLPNorm_top_eq_l2_opNorm, l2_opNorm_toEuclideanCLM]

/-- Definiteness of `Matrix.schattenLPNorm` in the norm regime `1 ≤ p`. -/
@[simp]
theorem schattenLPNorm_eq_zero_iff {p : ℝ≥0∞} (hp : 1 ≤ p) {A : Matrix m n ℝ} :
    schattenLPNorm p A = 0 ↔ A = 0 := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  rw [schattenLPNorm_eq_schatten_aux,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff]
  exact (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).map_eq_zero_iff

/-- Absolute homogeneity of `Matrix.schattenLPNorm` for `1 ≤ p`. -/
theorem schattenLPNorm_smul {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) (A : Matrix m n ℝ) :
    schattenLPNorm p (c • A) = |c| * schattenLPNorm p A := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  rw [schattenLPNorm_eq_schatten_aux, schattenLPNorm_eq_schatten_aux, map_smul,
    map_smul_eq_mul, Real.norm_eq_abs]

/-- Triangle inequality for `Matrix.schattenLPNorm` when `1 ≤ p`. -/
theorem schattenLPNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (A B : Matrix m n ℝ) :
    schattenLPNorm p (A + B) ≤ schattenLPNorm p A + schattenLPNorm p B := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  rw [schattenLPNorm_eq_schatten_aux, schattenLPNorm_eq_schatten_aux,
    schattenLPNorm_eq_schatten_aux, map_add]
  exact map_add_le_add _ _ _

/-- Reverse triangle inequality for `Matrix.schattenLPNorm` when `1 ≤ p`. -/
theorem abs_schattenLPNorm_sub_schattenLPNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) (A B : Matrix m n ℝ) :
    |schattenLPNorm p A - schattenLPNorm p B| ≤ schattenLPNorm p (A - B) := by
  have h1 := schattenLPNorm_add_le hp (B - A) A
  rw [sub_add_cancel, show B - A = -(A - B) by abel, schattenLPNorm_neg] at h1
  have h2 := schattenLPNorm_add_le hp (A - B) B
  rw [sub_add_cancel] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Transpose invariance of `Matrix.schattenLPNorm` for `1 ≤ p`. -/
theorem schattenLPNorm_transpose [DecidableEq m] {p : ℝ≥0∞} (hp : 1 ≤ p) (A : Matrix m n ℝ) :
    schattenLPNorm p Aᵀ = schattenLPNorm p A := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  rw [schattenLPNorm_eq_schatten_aux, schattenLPNorm_eq_schatten_aux,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_adjoint]

/-- Every Schatten `p`-norm (`1 ≤ p`) dominates `schattenLPNorm ⊤ A`. -/
theorem schattenLPNorm_top_le_schattenLPNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (A : Matrix m n ℝ) :
    schattenLPNorm ⊤ A ≤ schattenLPNorm p A := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  rw [schattenLPNorm_eq_schatten_aux (p := ⊤), schattenLPNorm_eq_schatten_aux (p := p),
    TauCeti.UnitarilyInvariantSeminorm.schatten_top]
  exact TauCeti.UnitarilyInvariantSeminorm.opNorm_apply_le_schatten_apply p A.toEuclideanLin

/-- For finite `1 ≤ p < ⊤`, `schattenLPNorm p A` agrees with `Matrix.schattenNorm p.toReal A`. -/
theorem schattenLPNorm_eq_schattenNorm {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (A : Matrix m n ℝ) : schattenLPNorm p A = schattenNorm p.toReal A := by
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  rw [schattenLPNorm_eq_schatten_aux, schattenNorm_eq_tauCeti_schatten hpt]

/-- At `p = 1`, `schattenLPNorm 1 A` coincides with `Matrix.nuclearNorm A`. -/
theorem schattenLPNorm_one_eq_nuclearNorm (A : Matrix m n ℝ) :
    schattenLPNorm 1 A = nuclearNorm A := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  rw [schattenLPNorm_eq_schatten_aux, TauCeti.UnitarilyInvariantSeminorm.schatten_one,
    nuclearNorm_def]

open scoped Matrix.Norms.Frobenius in
/-- At `p = 2`, `schattenLPNorm 2 A` coincides with the Frobenius norm `‖A‖`. -/
theorem schattenLPNorm_two_eq_frobenius_norm (A : Matrix m n ℝ) :
    schattenLPNorm 2 A = ‖A‖ := by
  have hp2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨hp2⟩
  rw [schattenLPNorm_eq_schatten_aux, TauCeti.UnitarilyInvariantSeminorm.schatten_two]
  symm
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] using
    LinearMap.frobenius_norm_toMatrix (𝕜 := ℝ) (A := A.toEuclideanLin)
      (EuclideanSpace.basisFun n ℝ) (EuclideanSpace.basisFun m ℝ)

/-- At `p = 2`, `schattenLPNorm 2 A = Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)`. -/
theorem schattenLPNorm_two_eq_sqrt_sum_sq (A : Matrix m n ℝ) :
    schattenLPNorm 2 A = Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [schattenLPNorm_two_eq_frobenius_norm, frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Reverse monotonicity in the extended exponent: for `1 ≤ p ≤ q ≤ ⊤`,
`schattenLPNorm q A ≤ schattenLPNorm p A`. -/
theorem schattenLPNorm_anti_left {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (A : Matrix m n ℝ) :
    schattenLPNorm q A ≤ schattenLPNorm p A := by
  obtain rfl | hqt := eq_or_ne q ⊤
  · exact schattenLPNorm_top_le_schattenLPNorm hp A
  · have hpt : p ≠ ⊤ := ne_top_of_le_ne_top hqt hpq
    rw [schattenLPNorm_eq_schattenNorm (hp.trans hpq) hqt, schattenLPNorm_eq_schattenNorm hp hpt]
    exact schattenNorm_anti_left
      (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt) (ENNReal.toReal_mono hqt hpq) A

/-- Continuity of `Matrix.schattenLPNorm p` on `Matrix m n ℝ` for `1 ≤ p`. -/
theorem continuous_schattenLPNorm {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Continuous (schattenLPNorm p : Matrix m n ℝ → ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  refine (LipschitzWith.of_dist_le_mul (K := ⟨√(Fintype.card n : ℝ), Real.sqrt_nonneg _⟩)
    fun X Y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  calc |schattenLPNorm p X - schattenLPNorm p Y|
      ≤ schattenLPNorm p (X - Y) := abs_schattenLPNorm_sub_schattenLPNorm_le hp X Y
    _ ≤ schattenLPNorm 1 (X - Y) := schattenLPNorm_anti_left le_rfl hp (X - Y)
    _ = nuclearNorm (X - Y) := schattenLPNorm_one_eq_nuclearNorm (X - Y)
    _ ≤ √((X - Y).rank : ℝ) * ‖X - Y‖ := nuclearNorm_le_sqrt_rank_mul_frobenius (X - Y)
    _ ≤ √(Fintype.card n : ℝ) * ‖X - Y‖ := by
          gcongr; exact_mod_cast (X - Y).rank_le_card_width

end SchattenLPNorm

/-! ### 2. Orthogonal Conjugation, Diagonal Evaluation, and PSD Order Properties -/

section SquareAndPSD

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mem_orthogonalGroup_transpose {U : Matrix n n ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) : Uᵀ ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU

private lemma isHermitian_eq_orthogonal_conj_diagonal {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at h
  simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h

/-- Orthogonal conjugation `U * A * Uᵀ` (`U ∈ Matrix.orthogonalGroup n ℝ`) preserves
`Matrix.schattenLPNorm p` for `1 ≤ p`. -/
theorem schattenLPNorm_orthogonal_mul_transpose {p : ℝ≥0∞} (hp : 1 ≤ p) {U : Matrix n n ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) (A : Matrix n n ℝ) :
    schattenLPNorm p (U * A * Uᵀ) = schattenLPNorm p A := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let u : unitaryGroup n ℝ := ⟨U, hU⟩
  let ut : unitaryGroup n ℝ := ⟨Uᵀ, mem_orthogonalGroup_transpose hU⟩
  have hsv : (toEuclideanLin (U * A * Uᵀ)).singularValues = (toEuclideanLin A).singularValues := by
    change (toEuclideanLin ((u : Matrix n n ℝ) * A * (ut : Matrix n n ℝ))).singularValues = _
    rw [singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul]
  rw [schattenLPNorm_eq_schatten_aux, schattenLPNorm_eq_schatten_aux,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply, hsv]

/-- For `1 ≤ p`, `schattenLPNorm p (Matrix.diagonal d) = ‖WithLp.toLp p d‖`. -/
theorem schattenLPNorm_diagonal {p : ℝ≥0∞} (hp : 1 ≤ p) (d : n → ℝ) :
    schattenLPNorm p (Matrix.diagonal d) = ‖WithLp.toLp p d‖ := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let f : Fin (Fintype.card n) → ℝ := fun k ↦ |d (e k)|
  let π : Fin (Fintype.card n) ≃ n := (Fin.revPerm.trans (Tuple.sort f)).trans e
  have hπ : Antitone fun k : Fin (Fintype.card n) ↦ ‖d (π k)‖ := fun _ _ hab ↦ by
    simp only [π, Equiv.trans_apply, Fin.revPerm_apply, Real.norm_eq_abs]
    exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hab)
  have hdiag (k : Fin (Fintype.card n)) :
      (Matrix.diagonal d).toEuclideanLin.singularValues k = |d (π k)| := by
    simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Real.norm_eq_abs] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun n ℝ) d π hπ k
  let σ : Fin (min (Fintype.card n) (Fintype.card n)) ≃ n :=
    (Fin.castOrderIso (min_self (Fintype.card n))).toEquiv.trans π
  have hfun : (fun i : Fin (min (Fintype.card n) (Fintype.card n)) ↦
      (Matrix.diagonal d).toEuclideanLin.singularValues i) = fun i ↦ |d (σ i)| := by
    ext i; exact hdiag ⟨i.val, Nat.lt_of_lt_of_le i.isLt (min_le_left _ _)⟩
  rw [schattenLPNorm_def, hfun, ← piLp_norm_abs p d]
  obtain rfl | hpt := eq_or_ne p ⊤
  · rw [PiLp.norm_toLp, PiLp.norm_toLp]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ norm_le_pi_norm (fun j ↦ |d j|) (σ i))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_)
    simpa only [Equiv.apply_symm_apply] using norm_le_pi_norm (fun i ↦ |d (σ i)|) (σ.symm j)
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    congr 1
    exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Orthogonal conjugation of `Matrix.diagonal d` has Schatten `p`-norm `‖WithLp.toLp p d‖`. -/
theorem schattenLPNorm_orthogonal_conj_diagonal {p : ℝ≥0∞} (hp : 1 ≤ p) {U : Matrix n n ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) (d : n → ℝ) :
    schattenLPNorm p (U * Matrix.diagonal d * Uᵀ) = ‖WithLp.toLp p d‖ := by
  rw [schattenLPNorm_orthogonal_mul_transpose hp hU, schattenLPNorm_diagonal hp]

/-- For a positive-semidefinite matrix `A : Matrix n n ℝ`, `schattenLPNorm 1 A = A.trace`. -/
theorem PosSemidef.schattenLPNorm_one_eq_trace {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    schattenLPNorm 1 A = A.trace := by
  rw [schattenLPNorm_one_eq_nuclearNorm, nuclearNorm_eq_sum_singularValues]
  have htr : A.trace = ∑ k : Fin (Fintype.card n), hA.isHermitian.eigenvalues₀ k := by
    simpa only [RCLike.re_to_real] using hA.isHermitian.sum_eigenvalues₀_eq_re_trace.symm
  rw [htr]
  exact Finset.sum_congr rfl fun k _ ↦ singularValues_toEuclideanLin_of_posSemidef hA k

/-- **Loewner monotonicity of `Matrix.schattenLPNorm`.** If `A` and `B - A` are positive
semidefinite, then `schattenLPNorm p A ≤ schattenLPNorm p B` for all `1 ≤ p ≤ ⊤`. -/
theorem PosSemidef.schattenLPNorm_mono {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hAB : (B - A).PosSemidef) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    schattenLPNorm p A ≤ schattenLPNorm p B := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hB : B.PosSemidef := by simpa only [add_sub_cancel] using hA.add hAB
  have hle_sv (k : Fin (Fintype.card n)) :
      A.toEuclideanLin.singularValues k ≤ B.toEuclideanLin.singularValues k := by
    have hpos : 0 < Fintype.card n := Nat.zero_le k.val |>.trans_lt k.isLt
    let last : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hweyl := hA.isHermitian.le_eigenvalues₀_add hAB.isHermitian
      (i := k) (j := last) (k := k) (by dsimp [last]; omega)
    have hcongr : (hA.isHermitian.add hAB.isHermitian).eigenvalues₀ k =
        hB.isHermitian.eigenvalues₀ k := by congr 1; simp
    rw [singularValues_toEuclideanLin_of_posSemidef hA k,
      singularValues_toEuclideanLin_of_posSemidef hB k]
    linarith [hAB.eigenvalues₀_nonneg last, hweyl, hcongr]
  have h := (Seminorm.isSymmetricGauge_piLp
    (ι := Fin (min (Fintype.card n) (Fintype.card n))) p).apply_le_of_abs_le
    (x := fun i ↦ A.toEuclideanLin.singularValues i)
    (y := fun i ↦ B.toEuclideanLin.singularValues i) fun i ↦ by
      simp only [Pi.abs_apply, abs_of_nonneg (LinearMap.singularValues_nonneg _ _)]
      exact hle_sv ⟨i.val, Nat.lt_of_lt_of_le i.isLt (min_le_left _ _)⟩
  simpa only [Seminorm.comp_apply, coe_normSeminorm, LinearEquiv.coe_toLinearMap,
    WithLp.coe_symm_linearEquiv, schattenLPNorm_def] using h

section NonemptyPSD

variable [Nonempty n]

/-- For `hA : A.PosSemidef` (`[Nonempty n]`), `schattenLPNorm ⊤ A` is the largest sorted
eigenvalue `hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem PosSemidef.schattenLPNorm_top_eq_eigenvalues₀_zero {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    schattenLPNorm ⊤ A = hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [schattenLPNorm_top_eq_singularValues_zero]
  exact singularValues_toEuclideanLin_of_posSemidef hA ⟨0, Fintype.card_pos⟩

/-- Leading unit eigenvector attainment for `hA : A.PosSemidef` (`[Nonempty n]`). -/
theorem PosSemidef.exists_unit_eigenvector_schattenLPNorm_top {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    ∃ ξ : EuclideanSpace ℝ n, ‖ξ‖ = 1 ∧
      A.toEuclideanLin ξ = schattenLPNorm ⊤ A • ξ ∧
      ⟪ξ, A.toEuclideanLin ξ⟫_ℝ = schattenLPNorm ⊤ A := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  have happly : A.toEuclideanLin (b i₀) = schattenLPNorm ⊤ A • b i₀ := by
    rw [hA.schattenLPNorm_top_eq_eigenvalues₀_zero]
    simpa only [IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
      hT.apply_eigenvectorBasis finrank_euclideanSpace i₀
  refine ⟨b i₀, b.orthonormal.1 i₀, happly, ?_⟩
  rw [happly, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow,
    mul_one]

/-- Rayleigh maximization over `{v | ‖v‖ ≤ 1}` for `hA : A.PosSemidef` (`[Nonempty n]`). -/
theorem PosSemidef.isGreatest_rayleigh_unitBall {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    IsGreatest ((fun v : EuclideanSpace ℝ n ↦ ⟪v, A.toEuclideanLin v⟫_ℝ) '' {v | ‖v‖ ≤ 1})
      (schattenLPNorm ⊤ A) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ξ, hξ_norm, -, hξ_inner⟩ := hA.exists_unit_eigenvector_schattenLPNorm_top
    exact ⟨ξ, hξ_norm.le, hξ_inner⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := hv
    have hv_sq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    calc ⟪v, A.toEuclideanLin v⟫_ℝ
        ≤ hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖v‖ ^ 2 :=
          hA.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v
      _ = schattenLPNorm ⊤ A * ‖v‖ ^ 2 := by rw [hA.schattenLPNorm_top_eq_eigenvalues₀_zero]
      _ ≤ schattenLPNorm ⊤ A * 1 :=
          mul_le_mul_of_nonneg_left hv_sq (schattenLPNorm_nonneg ⊤ A)
      _ = schattenLPNorm ⊤ A := mul_one _

/-- Semidefinite epigraph equivalence `(γ • 1 - A).PosSemidef ↔ schattenLPNorm ⊤ A ≤ γ`. -/
theorem PosSemidef.posSemidef_smul_one_sub_iff {A : Matrix n n ℝ} (hA : A.PosSemidef) {γ : ℝ} :
    (γ • (1 : Matrix n n ℝ) - A).PosSemidef ↔ schattenLPNorm ⊤ A ≤ γ := by
  have hinner (x : EuclideanSpace ℝ n) :
      x.ofLp ⬝ᵥ (γ • (1 : Matrix n n ℝ) - A) *ᵥ x.ofLp =
        γ * ‖x‖ ^ 2 - ⟪x, A.toEuclideanLin x⟫_ℝ := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, EuclideanSpace.norm_sq_eq]
    congr 1
    · simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
    · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin, toLpLin_apply,
        dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ ↦ ?_, fun hγ ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · obtain ⟨ξ, hξ_norm, -, hξ_inner⟩ := hA.exists_unit_eigenvector_schattenLPNorm_top
    have h0 := hquad ξ.ofLp
    rw [star_trivial, hinner ξ, hξ_norm, one_pow, mul_one, hξ_inner] at h0
    linarith
  · rw [isHermitian_iff_isSymm]
    exact (isSymm_one.smul γ).sub (isHermitian_iff_isSymm.mp hA.isHermitian)
  · rw [star_trivial]
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
    change 0 ≤ v.ofLp ⬝ᵥ (γ • (1 : Matrix n n ℝ) - A) *ᵥ v.ofLp
    rw [hinner v, sub_nonneg]
    calc ⟪v, A.toEuclideanLin v⟫_ℝ
        ≤ hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖v‖ ^ 2 :=
          hA.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v
      _ = schattenLPNorm ⊤ A * ‖v‖ ^ 2 := by rw [hA.schattenLPNorm_top_eq_eigenvalues₀_zero]
      _ ≤ γ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hγ (sq_nonneg _)

/-- Spectral epigraph identity (`[Nonempty n]`): `schattenLPNorm ⊤ A` is the least `γ` with
`(γ • 1 - A).PosSemidef`. -/
theorem PosSemidef.isLeast_posSemidef_smul_one_sub {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    IsLeast {γ : ℝ | (γ • (1 : Matrix n n ℝ) - A).PosSemidef} (schattenLPNorm ⊤ A) :=
  ⟨hA.posSemidef_smul_one_sub_iff.mpr le_rfl, fun _ hγ ↦ hA.posSemidef_smul_one_sub_iff.mp hγ⟩

end NonemptyPSD

/-- General PSD Schatten epigraph identity (`1 ≤ q`) for `hA : A.PosSemidef`. -/
theorem PosSemidef.isLeast_schattenLPNorm_epigraph {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    IsLeast ((fun p : ℝ × Matrix n n ℝ ↦ p.1) ''
      {p : ℝ × Matrix n n ℝ | p.2.IsSymm ∧ (p.2 - A).PosSemidef ∧ schattenLPNorm q p.2 ≤ p.1})
      (schattenLPNorm q A) := by
  refine ⟨⟨(schattenLPNorm q A, A), ⟨isHermitian_iff_isSymm.mp hA.isHermitian,
    by simpa only [sub_self] using PosSemidef.zero, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨t, M⟩, ⟨-, hMA, hMt⟩, rfl⟩
  exact (hA.schattenLPNorm_mono hMA hq).trans hMt

end SquareAndPSD

/-! ### 3. Trace Hölder Inequality and Shifted PSD Covariance Ball Dual Attainment -/

section TraceHolderAndShiftedDuality

private lemma piLp_norm_one_eq_sum_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ‖WithLp.toLp 1 f‖ = ∑ i : ι, |f i| := by
  rw [PiLp.norm_eq_sum (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp

private lemma sum_abs_mul_le_piLp_norm_mul {ι : Type*} [Fintype ι] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (f g : ι → ℝ) :
    ∑ i : ι, |f i| * |g i| ≤ ‖WithLp.toLp p f‖ * ‖WithLp.toLp q g‖ := by
  let _ : p.HolderConjugate q := hpq
  let _ : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain rfl | hpt := eq_or_ne p ⊤
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
    rw [piLp_norm_one_eq_sum_abs, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    simpa only [Real.norm_eq_abs, PiLp.toLp_apply] using PiLp.norm_apply_le (WithLp.toLp ⊤ f) i
  · obtain rfl | hqt := eq_or_ne q ⊤
    · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ p).mp rfl
      rw [piLp_norm_one_eq_sum_abs, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa only [Real.norm_eq_abs, PiLp.toLp_apply] using PiLp.norm_apply_le (WithLp.toLp ⊤ g) i
    · have hpq_real : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hpt hqt
      rw [PiLp.norm_eq_sum hpq_real.pos, PiLp.norm_eq_sum hpq_real.symm.pos]
      simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using
        Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq_real
          (fun i _ ↦ abs_nonneg (f i)) (fun i _ ↦ abs_nonneg (g i))

/-- **Extended-exponent matrix trace Hölder inequality** for rectangular matrices. -/
theorem abs_trace_transpose_mul_le_schattenLPNorm_mul
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (X Y : Matrix m n ℝ) :
    |(Xᵀ * Y).trace| ≤ schattenLPNorm p X * schattenLPNorm q Y := by
  calc |(Xᵀ * Y).trace|
      ≤ ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
          X.toEuclideanLin.singularValues i * Y.toEuclideanLin.singularValues i :=
        abs_trace_transpose_mul_le_sum_mul_singularValues X Y
    _ = ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
          |X.toEuclideanLin.singularValues i| * |Y.toEuclideanLin.singularValues i| :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_of_nonneg (X.toEuclideanLin.singularValues_nonneg i),
            abs_of_nonneg (Y.toEuclideanLin.singularValues_nonneg i)]
    _ ≤ schattenLPNorm p X * schattenLPNorm q Y := sum_abs_mul_le_piLp_norm_mul hpq _ _

/-- Square-matrix trace Hölder inequality:
`|(A * B).trace| ≤ schattenLPNorm p A * schattenLPNorm q B`. -/
theorem abs_trace_mul_le_schattenLPNorm_mul {n : Type*} [Fintype n] [DecidableEq n]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (A B : Matrix n n ℝ) :
    |(A * B).trace| ≤ schattenLPNorm p A * schattenLPNorm q B := by
  let _ : p.HolderConjugate q := hpq
  calc |(A * B).trace|
      = |((Aᵀ)ᵀ * B).trace| := by rw [Matrix.transpose_transpose]
    _ ≤ schattenLPNorm p Aᵀ * schattenLPNorm q B :=
        abs_trace_transpose_mul_le_schattenLPNorm_mul hpq Aᵀ B
    _ = schattenLPNorm p A * schattenLPNorm q B := by
        rw [schattenLPNorm_transpose (ENNReal.HolderConjugate.one_le p q)]

private lemma exists_nonneg_piLp_dual_attainment {n : Type*} [Fintype n] [Nonempty n]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r : ℝ} (hr : 0 ≤ r)
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hd_pos : 0 < ‖WithLp.toLp q d‖) :
    ∃ w : n → ℝ, (∀ i, 0 ≤ w i) ∧ ‖WithLp.toLp p w‖ ≤ r ∧
      ∑ i : n, w i * d i = r * ‖WithLp.toLp q d‖ := by
  classical
  let _ : p.HolderConjugate q := hpq
  let _ : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain rfl | hpt := eq_or_ne p ⊤
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
    refine ⟨Function.const n r, fun _ ↦ hr, ?_, ?_⟩
    · rw [PiLp.norm_toLp_const' r, Real.norm_of_nonneg hr]; simp
    · rw [piLp_norm_one_eq_sum_abs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Function.const_apply, abs_of_nonneg (hd i)]
  · obtain rfl | hqt := eq_or_ne q ⊤
    · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ p).mp rfl
      obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_max_image d Finset.univ_nonempty
      have hd_top : ‖WithLp.toLp ⊤ d‖ = d i₀ := by
        rw [PiLp.norm_toLp]
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (hd i₀)).mpr fun j ↦ by
            rw [Real.norm_of_nonneg (hd j)]; exact hi₀ j (Finset.mem_univ j))
          (by simpa only [Real.norm_of_nonneg (hd i₀)] using norm_le_pi_norm d i₀)
      refine ⟨Pi.single i₀ r, fun i ↦ by by_cases h : i = i₀ <;> simp [h, hr], ?_, ?_⟩
      · rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_of_nonneg hr]
      · rw [hd_top, Fintype.sum_eq_single i₀ (fun j hj ↦ by simp [hj]), Pi.single_eq_same]
    · have hpq_real : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hpt hqt
      set P := p.toReal; set Q := q.toReal; set S := ‖WithLp.toLp q d‖
      have hP0 : 0 < P := hpq_real.pos
      have hQ0 : 0 < Q := hpq_real.symm.pos
      have hQ1_pos : 0 < Q - 1 := hpq_real.symm.sub_one_pos
      have hQP : (Q - 1) * P = Q := hpq_real.symm.sub_one_mul_conj
      have hSQ : ∑ i : n, d i ^ Q = S ^ Q := by
        have hdef : S = (∑ i : n, d i ^ Q) ^ (1 / Q) := by
          rw [show S = ‖WithLp.toLp q d‖ from rfl, PiLp.norm_eq_sum hQ0]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [PiLp.toLp_apply, Real.norm_of_nonneg (hd i)]
        rw [hdef, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd i) Q),
          one_div_mul_cancel hQ0.ne', Real.rpow_one]
      have hSQ_pos : 0 < S ^ Q := Real.rpow_pos_of_pos hd_pos Q
      let w : n → ℝ := fun i ↦ r * (d i / S) ^ (Q - 1)
      have hw_nn (i : n) : 0 ≤ w i :=
        mul_nonneg hr (Real.rpow_nonneg (div_nonneg (hd i) hd_pos.le) _)
      refine ⟨w, hw_nn, ?_, ?_⟩
      · have hw_sum : ∑ i : n, w i ^ P = r ^ P := by
          have hterm (i : n) : w i ^ P = (r ^ P / S ^ Q) * d i ^ Q := by
            dsimp only [w]
            rw [Real.mul_rpow hr (Real.rpow_nonneg (div_nonneg (hd i) hd_pos.le) _),
              ← Real.rpow_mul (div_nonneg (hd i) hd_pos.le), hQP, Real.div_rpow (hd i) hd_pos.le]
            ring
          simp_rw [hterm, ← Finset.mul_sum, hSQ]
          exact div_mul_cancel₀ _ hSQ_pos.ne'
        rw [PiLp.norm_eq_sum hP0]
        have hcongr : (∑ i : n, ‖(WithLp.toLp p w) i‖ ^ P) = r ^ P := by
          rw [← hw_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [PiLp.toLp_apply, Real.norm_of_nonneg (hw_nn i)]
        rw [hcongr, ← Real.rpow_mul hr, mul_one_div_cancel hP0.ne', Real.rpow_one]
      · have hterm (i : n) : w i * d i = (r * S / S ^ Q) * d i ^ Q := by
          dsimp only [w]
          rcases eq_or_lt_of_le (hd i) with hdi | hdi
          · rw [← hdi, zero_div, Real.zero_rpow hQ1_pos.ne', Real.zero_rpow hQ0.ne']; ring
          · have h1 : (d i / S) ^ (Q - 1) * (d i / S) = (d i / S) ^ Q := by
              calc (d i / S) ^ (Q - 1) * (d i / S)
                  = (d i / S) ^ (Q - 1) * (d i / S) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (d i / S) ^ (Q - 1 + 1) := (Real.rpow_add (div_pos hdi hd_pos) (Q - 1) 1).symm
                _ = (d i / S) ^ Q := by ring_nf
            have h2 : (d i / S) ^ (Q - 1) * d i = S * (d i / S) ^ Q := by
              calc (d i / S) ^ (Q - 1) * d i
                  = S * ((d i / S) ^ (Q - 1) * (d i / S)) := by field_simp [hd_pos.ne']
                _ = S * (d i / S) ^ Q := by rw [h1]
            rw [mul_assoc, h2, Real.div_rpow hdi.le hd_pos.le]; ring
        simp_rw [hterm, ← Finset.mul_sum, hSQ]
        exact div_mul_cancel₀ _ hSQ_pos.ne'

/-- **Shifted PSD Covariance Ball Dual Attainment.** For `hS₀ : S₀.PosSemidef`, `hC : C.PosSemidef`,
`hpq : p.HolderConjugate q`, and `hr : 0 ≤ r`, `S ↦ (S * C).trace` attains its maximum
`(S₀ * C).trace + r * schattenLPNorm q C` over
`{S | S.PosSemidef ∧ schattenLPNorm p (S - S₀) ≤ r}`. -/
theorem isGreatest_trace_mul_shiftedPsdSchattenBall {n : Type*} [Fintype n] [DecidableEq n]
    {S₀ C : Matrix n n ℝ} (hS₀ : S₀.PosSemidef) (hC : C.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest ((fun S : Matrix n n ℝ ↦ (S * C).trace) ''
      {S : Matrix n n ℝ | S.PosSemidef ∧ schattenLPNorm p (S - S₀) ≤ r})
      ((S₀ * C).trace + r * schattenLPNorm q C) := by
  let _ : p.HolderConjugate q := hpq
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne C 0 with rfl | hC_ne
    · exact ⟨S₀, ⟨hS₀, by simpa only [sub_self, schattenLPNorm_zero] using hr⟩, by simp⟩
    · have : Nonempty n := by
        by_contra! hempty; let _ : IsEmpty n := hempty; exact hC_ne (Subsingleton.elim C 0)
      let U : Matrix n n ℝ := hC.isHermitian.eigenvectorUnitary
      have hU : U ∈ Matrix.orthogonalGroup n ℝ := hC.isHermitian.eigenvectorUnitary.property
      let d : n → ℝ := hC.isHermitian.eigenvalues
      have hC_eq : C = U * Matrix.diagonal d * Uᵀ :=
        isHermitian_eq_orthogonal_conj_diagonal hC.isHermitian
      have hd_nn : ∀ i, 0 ≤ d i := hC.eigenvalues_nonneg
      have hqC : schattenLPNorm q C = ‖WithLp.toLp q d‖ := by
        rw [hC_eq, schattenLPNorm_orthogonal_conj_diagonal hq1 hU]
      have hd_pos : 0 < ‖WithLp.toLp q d‖ := by
        rw [← hqC]
        exact lt_of_le_of_ne (schattenLPNorm_nonneg q C)
          (Ne.symm ((schattenLPNorm_eq_zero_iff hq1).not.mpr hC_ne))
      obtain ⟨w, hw_nn, hw_norm, hw_sum⟩ :=
        exists_nonneg_piLp_dual_attainment hpq hr hd_nn hd_pos
      let Δ : Matrix n n ℝ := U * Matrix.diagonal w * Uᵀ
      have hΔ_psd : Δ.PosSemidef := by
        simpa only [Δ, conjTranspose_eq_transpose_of_trivial] using
          (PosSemidef.diagonal hw_nn).mul_mul_conjTranspose_same U
      refine ⟨S₀ + Δ, ⟨hS₀.add hΔ_psd, ?_⟩, ?_⟩
      · simpa only [add_sub_cancel_left, Δ,
          schattenLPNorm_orthogonal_conj_diagonal hp1 hU] using hw_norm
      · have hUl : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
        have htrΔ : (Δ * C).trace = ∑ i : n, w i * d i := by
          calc (Δ * C).trace
              = ((U * Matrix.diagonal w * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)).trace := by
                rw [hC_eq]
            _ = (((U * Matrix.diagonal w * Uᵀ) * (U * Matrix.diagonal d)) * Uᵀ).trace := by
                simp only [Matrix.mul_assoc]
            _ = (Uᵀ * ((U * Matrix.diagonal w * Uᵀ) * (U * Matrix.diagonal d))).trace :=
                Matrix.trace_mul_comm _ _
            _ = (Matrix.diagonal w * Matrix.diagonal d).trace := by
                simp only [← Matrix.mul_assoc, hUl, Matrix.one_mul]
                rw [Matrix.mul_assoc (Matrix.diagonal w) Uᵀ U, hUl, Matrix.mul_one]
            _ = ∑ i : n, w i * d i := by rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        dsimp only
        rw [Matrix.add_mul, Matrix.trace_add, htrΔ, hw_sum, hqC]
  · rintro _ ⟨S, ⟨-, hnorm⟩, rfl⟩
    have hsplit : (S * C).trace = (S₀ * C).trace + ((S - S₀) * C).trace := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel]
    have hbound : ((S - S₀) * C).trace ≤ r * schattenLPNorm q C :=
      calc ((S - S₀) * C).trace
          ≤ |((S - S₀) * C).trace| := le_abs_self _
        _ ≤ schattenLPNorm p (S - S₀) * schattenLPNorm q C :=
          abs_trace_mul_le_schattenLPNorm_mul hpq (S - S₀) C
        _ ≤ r * schattenLPNorm q C :=
          mul_le_mul_of_nonneg_right hnorm (schattenLPNorm_nonneg q C)
    linarith

/-- Specialization of `isGreatest_trace_mul_shiftedPsdSchattenBall` at `S₀ = 0, p = 1, q = ⊤`. -/
theorem isGreatest_trace_mul_psdNuclearBall {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest ((fun S : Matrix n n ℝ ↦ (S * C).trace) ''
      {S : Matrix n n ℝ | S.PosSemidef ∧ schattenLPNorm 1 S ≤ r})
      (r * schattenLPNorm ⊤ C) := by
  simpa only [sub_zero, Matrix.zero_mul, Matrix.trace_zero, zero_add] using
    isGreatest_trace_mul_shiftedPsdSchattenBall PosSemidef.zero hC
      ENNReal.HolderConjugate.one_top hr

end TraceHolderAndShiftedDuality

end Matrix
