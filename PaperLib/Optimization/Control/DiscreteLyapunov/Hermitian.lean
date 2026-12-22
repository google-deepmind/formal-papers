module

public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Complex Hermitian Discrete-Time Lyapunov and Stein Theory

This module develops discrete-time linear stability, Loewner monotone and antitone matrix
convergence, Stein's Hermitian Lyapunov equation, and semidefinite spectral/positivity criteria on
complex square matrices `Matrix n n ℂ` under standard Lean axioms:

1. **Complex Hermitian Loewner monotone and antitone convergence**: entrywise limit
   `Matrix.hermitianLoewnerLim`, monotone convergence (`tendsto_hermitianLoewnerLim`),
   Hermiticity, Loewner sandwich bounds, positive (semi)definiteness preservation, and antitone
   bounded-below convergence (`tendsto_hermitianLoewnerLim_antitone`,
   `posSemidef_sub_hermitianLoewnerLim_antitone`, `posSemidef_hermitianLoewnerLim_sub_antitone`,
   `posSemidef_hermitianLoewnerLim_antitone`).
2. **Complex Schur stability and the Hermitian Stein operator**: `Matrix.IsComplexSchurStable`
   (empty, zero, scalar contraction, nilpotent, and conjugate-transpose invariance) and
   `Matrix.hermitianSteinMap` ($X \mapsto X - A^{\mathrm{H}} X A$) with finite-horizon matrix and
   sesquilinear trajectory telescoping identities.
3. **Hermitian Stein infinite series and spectral equivalences**: `Matrix.hermitianSteinSeries`
   ($\sum_{k=0}^\infty (A^{\mathrm{H}})^k Q A^k$), spectral and operator-norm characterizations of
   `IsComplexSchurStable`, the `ℝ`-linear automorphism `IsComplexSchurStable.hermitianSteinEquiv`,
   Loewner monotonicity, and positive-definite Stein Lyapunov characterizations.
4. **Semidefinite Stein spectral, observability, and quadratic comparison criteria**:
   closed-loop eigenvalue modulus bounds
   (`forall_mem_spectrum_norm_le_of_posSemidef_hermitianSteinMap_sub`), disjoint
   generalized-eigenspace stability
   (`isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_of_disjoint`), Hautus Gramian
   stability and positivity (`isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_gram`,
   `posDef_of_posSemidef_hermitianSteinMap_sub_gram`,
   `posDef_of_isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_gram`), and positive
   semidefiniteness under quadratic Stein dominance
   (`posSemidef_of_hermitianSteinMap_ge_conj_gram`), with explicit two-dimensional witnesses.

## Main declarations

- `Matrix.posDef_of_posDef_of_posSemidef_sub_complex`, `Matrix.hermitianLoewnerLim`,
  `Matrix.tendsto_hermitianLoewnerLim`, `Matrix.isHermitian_hermitianLoewnerLim`,
  `Matrix.posSemidef_hermitianLoewnerLim_sub`, `Matrix.posSemidef_sub_hermitianLoewnerLim`,
  `Matrix.posSemidef_hermitianLoewnerLim`, `Matrix.posDef_hermitianLoewnerLim`,
  `Matrix.tendsto_hermitianLoewnerLim_antitone`,
  `Matrix.isHermitian_hermitianLoewnerLim_antitone`,
  `Matrix.posSemidef_sub_hermitianLoewnerLim_antitone`,
  `Matrix.posSemidef_hermitianLoewnerLim_sub_antitone`,
  `Matrix.posSemidef_hermitianLoewnerLim_antitone`.
- `Matrix.IsComplexSchurStable`, `Matrix.isComplexSchurStable_smul_one`,
  `Matrix.IsNilpotent.isComplexSchurStable`, `Matrix.IsComplexSchurStable.conjTranspose`,
  `Matrix.isComplexSchurStable_conjTranspose_iff`, `Matrix.hermitianSteinMap`,
  `Matrix.isHermitian_hermitianSteinMap`, `Matrix.sum_conj_hermitianSteinMap`,
  `Matrix.star_dotProduct_hermitianSteinMap_mulVec`,
  `Matrix.sum_star_dotProduct_hermitianSteinMap_pow_mulVec`.
- `Matrix.hermitianSteinSeries`, `Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one`,
  `Matrix.isComplexSchurStable_iff_spectralRadius_lt_one`,
  `Matrix.IsComplexSchurStable.exists_l2_opNorm_pow_bound`,
  `Matrix.IsComplexSchurStable.summable_hermitianSteinSeries`,
  `Matrix.IsComplexSchurStable.hasSum_hermitianSteinSeries`,
  `Matrix.IsComplexSchurStable.hermitianSteinMap_hermitianSteinSeries`,
  `Matrix.IsComplexSchurStable.eq_hermitianSteinSeries_of_hermitianSteinMap_eq`,
  `Matrix.IsComplexSchurStable.hermitianSteinEquiv`,
  `Matrix.IsComplexSchurStable.isHermitian_hermitianSteinSeries`,
  `Matrix.IsComplexSchurStable.posSemidef_hermitianSteinSeries_sub_self`,
  `Matrix.IsComplexSchurStable.posSemidef_hermitianSteinSeries`,
  `Matrix.IsComplexSchurStable.posDef_hermitianSteinSeries`,
  `Matrix.IsComplexSchurStable.hermitianSteinSeries_mono`,
  `Matrix.isComplexSchurStable_iff_forall_posDef_existsUnique_hermitianSteinMap`,
  `Matrix.isComplexSchurStable_iff_exists_posDef_hermitianSteinMap`.
- `Matrix.forall_mem_spectrum_norm_le_of_posSemidef_hermitianSteinMap_sub`,
  `Matrix.isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_of_disjoint`,
  `Matrix.isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_gram`,
  `Matrix.posDef_of_posSemidef_hermitianSteinMap_sub_gram`,
  `Matrix.posDef_of_isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_gram`,
  `Matrix.posSemidef_of_hermitianSteinMap_ge_conj_gram`,
  `Matrix.isComplexSchurStable_fin_two_witness`,
  `Matrix.unit_circle_posSemidef_hermitianSteinMap_ge_conj_gram_fin_two_witness`.

## References

* Chun-Yueh Chiang, Hung-Yuan Fan, *An efficient iteration for the extremal solutions of
  discrete-time algebraic Riccati equations*, arXiv:2111.08923 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix ComplexOrder

namespace Matrix

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

/-! ### Complex Hermitian Loewner monotone and antitone convergence -/

section LoewnerConvergence

variable {n : Type*}

private lemma posSemidef_quad_re_nonneg {S : Matrix n n ℂ} (hS : S.PosSemidef) (i j : n) :
    0 ≤ (S i i).re + 2 * (S i j).re + (S j j).re := by
  have hher : S j i = star (S i j) := by simpa using (hS.1.apply j i).symm
  have hv := (Complex.nonneg_iff.mp (hS.2 (.single i 1 + .single j 1))).1
  have hin : ∀ (a : n) (xa : ℂ),
      (Finsupp.single i (1 : ℂ) + Finsupp.single j 1).sum (fun b xb ↦ star xa * S a b * xb) =
        star xa * (S a i + S a j) := fun a xa ↦ by
    simp_rw [mul_assoc, ← Finsupp.mul_sum]
    rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]
    simp
  have hsum : (Finsupp.single i (1 : ℂ) + Finsupp.single j 1).sum
      (fun a xa ↦ (Finsupp.single i (1 : ℂ) + Finsupp.single j 1).sum
        (fun b xb ↦ star xa * S a b * xb)) = (S i i + S i j) + (S j i + S j j) := by
    simp_rw [hin]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [star_add, add_mul])]
    simp
  rw [hsum, hher] at hv
  simp only [Complex.add_re, RCLike.star_def, Complex.conj_re] at hv
  linarith

private lemma posSemidef_quad_im_nonneg {S : Matrix n n ℂ} (hS : S.PosSemidef) (i j : n) :
    0 ≤ (S i i).re + 2 * (S i j).im + (S j j).re := by
  have hher : S j i = star (S i j) := by simpa using (hS.1.apply j i).symm
  let c : ℂ := -Complex.I
  have hv := (Complex.nonneg_iff.mp (hS.2 (.single i 1 + .single j c))).1
  have hin : ∀ (a : n) (xa : ℂ),
      (Finsupp.single i (1 : ℂ) + Finsupp.single j c).sum (fun b xb ↦ star xa * S a b * xb) =
        star xa * (S a i + S a j * c) := fun a xa ↦ by
    simp_rw [mul_assoc, ← Finsupp.mul_sum]
    rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]
    simp
  have hsum : (Finsupp.single i (1 : ℂ) + Finsupp.single j c).sum
      (fun a xa ↦ (Finsupp.single i (1 : ℂ) + Finsupp.single j c).sum
        (fun b xb ↦ star xa * S a b * xb)) =
        (S i i + S i j * c) + star c * (S j i + S j j * c) := by
    simp_rw [hin]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [star_add, add_mul])]
    simp
  rw [hsum, hher] at hv
  simp only [c, star_neg, RCLike.star_def, Complex.conj_I, neg_neg, mul_neg, Complex.add_re,
    Complex.neg_re, Complex.mul_re, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im] at hv
  linarith

/-- If `P₀ : Matrix n n ℂ` is positive definite and `P - P₀` is positive semidefinite, then `P`
is positive definite. -/
theorem posDef_of_posDef_of_posSemidef_sub_complex {P₀ P : Matrix n n ℂ}
    (hP₀ : P₀.PosDef) (hsub : (P - P₀).PosSemidef) : P.PosDef :=
  add_sub_cancel P₀ P ▸ hP₀.add_posSemidef hsub

/-- Entrywise limit candidate for a Loewner-monotone or Loewner-antitone sequence
`P : ℕ → Matrix n n ℂ`, defined as `Filter.limUnder Filter.atTop P`. -/
noncomputable def hermitianLoewnerLim (P : ℕ → Matrix n n ℂ) : Matrix n n ℂ :=
  limUnder atTop P

/-- Definitional equality unfolding `Matrix.hermitianLoewnerLim` as `limUnder atTop P`. -/
theorem hermitianLoewnerLim_def (P : ℕ → Matrix n n ℂ) :
    hermitianLoewnerLim P = limUnder atTop P := by rfl

/-- If `P : ℕ → Matrix n n ℂ` converges entrywise to `L`, then `hermitianLoewnerLim P = L`. -/
theorem hermitianLoewnerLim_eq_of_tendsto {P : ℕ → Matrix n n ℂ} {L : Matrix n n ℂ}
    (h : Tendsto P atTop (𝓝 L)) : hermitianLoewnerLim P = L :=
  h.limUnder_eq

private lemma exists_tendsto_of_posSemidef_monotone_bddAbove_complex {P : ℕ → Matrix n n ℂ}
    {M : Matrix n n ℂ} (hmono : ∀ k, (P (k + 1) - P k).PosSemidef)
    (hbdd : ∀ k, (M - P k).PosSemidef) :
    ∃ P_inf : Matrix n n ℂ, Tendsto P atTop (𝓝 P_inf) := by
  have hdiag : ∀ i : n, ∃ l : ℝ, Tendsto (fun k ↦ (P k i i).re) atTop (𝓝 l) := fun i ↦
    ⟨_, tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun k ↦ by
        have hd := (Complex.nonneg_iff.mp ((hmono k).diag_nonneg (i := i))).1
        simp only [Matrix.sub_apply, Complex.sub_re] at hd; linarith)
      ⟨(M i i).re, by
        rintro _ ⟨k, rfl⟩
        have hd := (Complex.nonneg_iff.mp ((hbdd k).diag_nonneg (i := i))).1
        simp only [Matrix.sub_apply, Complex.sub_re] at hd; linarith⟩⟩
  have hqre : ∀ i j : n, ∃ q : ℝ,
      Tendsto (fun k ↦ (P k i i).re + 2 * (P k i j).re + (P k j j).re) atTop (𝓝 q) :=
    fun i j ↦ ⟨_, tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun k ↦ by
        have hq := posSemidef_quad_re_nonneg (hmono k) i j
        simp only [Matrix.sub_apply, Complex.sub_re] at hq; linarith)
      ⟨(M i i).re + 2 * (M i j).re + (M j j).re, by
        rintro _ ⟨k, rfl⟩
        have hq := posSemidef_quad_re_nonneg (hbdd k) i j
        simp only [Matrix.sub_apply, Complex.sub_re] at hq; linarith⟩⟩
  have hqim : ∀ i j : n, ∃ s : ℝ,
      Tendsto (fun k ↦ (P k i i).re + 2 * (P k i j).im + (P k j j).re) atTop (𝓝 s) :=
    fun i j ↦ ⟨_, tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun k ↦ by
        have hq := posSemidef_quad_im_nonneg (hmono k) i j
        simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im] at hq; linarith)
      ⟨(M i i).re + 2 * (M i j).im + (M j j).re, by
        rintro _ ⟨k, rfl⟩
        have hq := posSemidef_quad_im_nonneg (hbdd k) i j
        simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im] at hq; linarith⟩⟩
  choose d hd using hdiag
  choose qr hqr using hqre
  choose qi hqi using hqim
  refine ⟨of fun i j ↦ (((qr i j - d i - d j) / 2 : ℝ) : ℂ) +
      (((qi i j - d i - d j) / 2 : ℝ) : ℂ) * Complex.I,
    tendsto_matrix_iff.mpr fun i j ↦ ?_⟩
  have hre : Tendsto (fun k ↦ (P k i j).re) atTop (𝓝 ((qr i j - d i - d j) / 2)) :=
    ((((hqr i j).sub (hd i)).sub (hd j)).div_const 2).congr fun k ↦ by ring
  have him : Tendsto (fun k ↦ (P k i j).im) atTop (𝓝 ((qi i j - d i - d j) / 2)) :=
    ((((hqi i j).sub (hd i)).sub (hd j)).div_const 2).congr fun k ↦ by ring
  have hc := ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  exact hc.congr fun k ↦ Complex.re_add_im (P k i j)

/-- **Complex Loewner monotone convergence**: every Loewner-increasing sequence
`P : ℕ → Matrix n n ℂ` bounded above in the Loewner order by `M` converges entrywise to
`hermitianLoewnerLim P`. -/
theorem tendsto_hermitianLoewnerLim {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hmono : ∀ k, (P (k + 1) - P k).PosSemidef) (hbdd : ∀ k, (M - P k).PosSemidef) :
    Tendsto P atTop (𝓝 (hermitianLoewnerLim P)) := by
  obtain ⟨P_inf, hP⟩ := exists_tendsto_of_posSemidef_monotone_bddAbove_complex hmono hbdd
  rwa [hermitianLoewnerLim_eq_of_tendsto hP]

/-- Hermiticity of the Loewner monotone limit `hermitianLoewnerLim P` when `M` is Hermitian. -/
theorem isHermitian_hermitianLoewnerLim {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hmono : ∀ k, (P (k + 1) - P k).PosSemidef)
    (hbdd : ∀ k, (M - P k).PosSemidef) :
    (hermitianLoewnerLim P).IsHermitian := by
  have hlim := tendsto_hermitianLoewnerLim hmono hbdd
  have hPk_her : ∀ k, (P k).IsHermitian := fun k ↦
    sub_sub_cancel M (P k) ▸ hM.sub (hbdd k).isHermitian
  ext i j
  have hij := (continuous_star.tendsto _).comp (tendsto_matrix_iff.mp hlim j i)
  exact tendsto_nhds_unique hij
    ((tendsto_matrix_iff.mp hlim i j).congr fun k ↦ ((hPk_her k).apply i j).symm)

/-- Lower Loewner bound `(hermitianLoewnerLim P - P k).PosSemidef` for a Loewner-increasing
bounded-above sequence `P`. -/
theorem posSemidef_hermitianLoewnerLim_sub {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hmono : ∀ k, (P (k + 1) - P k).PosSemidef) (hbdd : ∀ k, (M - P k).PosSemidef) (k : ℕ) :
    (hermitianLoewnerLim P - P k).PosSemidef := by
  have hlim := (tendsto_hermitianLoewnerLim hmono hbdd).sub (tendsto_const_nhds (x := P k))
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using PosSemidef.zero
  | succ m _ ih =>
    exact (show P (m + 1) - P k = (P (m + 1) - P m) + (P m - P k) by abel) ▸ (hmono m).add ih

/-- Upper Loewner bound `(M - hermitianLoewnerLim P).PosSemidef` for a Loewner-increasing
sequence `P` bounded above by `M`. -/
theorem posSemidef_sub_hermitianLoewnerLim {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hmono : ∀ k, (P (k + 1) - P k).PosSemidef) (hbdd : ∀ k, (M - P k).PosSemidef) :
    (M - hermitianLoewnerLim P).PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto
    (tendsto_const_nhds.sub (tendsto_hermitianLoewnerLim hmono hbdd))
    (Filter.Eventually.of_forall hbdd)

/-- Preservation of positive semidefiniteness from `P 0` to `hermitianLoewnerLim P`. -/
theorem posSemidef_hermitianLoewnerLim {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hP0 : (P 0).PosSemidef) (hmono : ∀ k, (P (k + 1) - P k).PosSemidef)
    (hbdd : ∀ k, (M - P k).PosSemidef) :
    (hermitianLoewnerLim P).PosSemidef :=
  add_sub_cancel (P 0) (hermitianLoewnerLim P) ▸
    hP0.add (posSemidef_hermitianLoewnerLim_sub hmono hbdd 0)

/-- Preservation of positive definiteness from `P 0` to `hermitianLoewnerLim P`. -/
theorem posDef_hermitianLoewnerLim {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hP0 : (P 0).PosDef) (hmono : ∀ k, (P (k + 1) - P k).PosSemidef)
    (hbdd : ∀ k, (M - P k).PosSemidef) :
    (hermitianLoewnerLim P).PosDef :=
  posDef_of_posDef_of_posSemidef_sub_complex hP0
    (posSemidef_hermitianLoewnerLim_sub hmono hbdd 0)

/-- **Complex Loewner antitone convergence**: every Loewner-decreasing sequence
`P : ℕ → Matrix n n ℂ` bounded below in the Loewner order by `M` converges entrywise to
`hermitianLoewnerLim P`. -/
theorem tendsto_hermitianLoewnerLim_antitone {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hanti : ∀ k, (P k - P (k + 1)).PosSemidef) (hbdd : ∀ k, (P k - M).PosSemidef) :
    Tendsto P atTop (𝓝 (hermitianLoewnerLim P)) := by
  have hmono : ∀ k, ((-P (k + 1)) - (-P k)).PosSemidef := fun k ↦ by
    simpa [sub_eq_add_neg, add_comm] using hanti k
  have hbdd' : ∀ k, ((-M) - (-P k)).PosSemidef := fun k ↦ by
    simpa [sub_eq_add_neg, add_comm] using hbdd k
  have hP := ((tendsto_hermitianLoewnerLim (P := fun k ↦ -P k) hmono hbdd').neg).congr
    fun k ↦ neg_neg (P k)
  rwa [hermitianLoewnerLim_eq_of_tendsto hP]

/-- Hermiticity of the Loewner antitone limit `hermitianLoewnerLim P` when `M` is Hermitian. -/
theorem isHermitian_hermitianLoewnerLim_antitone {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hanti : ∀ k, (P k - P (k + 1)).PosSemidef)
    (hbdd : ∀ k, (P k - M).PosSemidef) :
    (hermitianLoewnerLim P).IsHermitian := by
  have hlim := tendsto_hermitianLoewnerLim_antitone hanti hbdd
  have hPk_her : ∀ k, (P k).IsHermitian := fun k ↦
    sub_add_cancel (P k) M ▸ (hbdd k).isHermitian.add hM
  ext i j
  have hij := (continuous_star.tendsto _).comp (tendsto_matrix_iff.mp hlim j i)
  exact tendsto_nhds_unique hij
    ((tendsto_matrix_iff.mp hlim i j).congr fun k ↦ ((hPk_her k).apply i j).symm)

/-- Upper Loewner bound `(P k - hermitianLoewnerLim P).PosSemidef` for a Loewner-decreasing
bounded-below sequence `P`. -/
theorem posSemidef_sub_hermitianLoewnerLim_antitone {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hanti : ∀ k, (P k - P (k + 1)).PosSemidef) (hbdd : ∀ k, (P k - M).PosSemidef) (k : ℕ) :
    (P k - hermitianLoewnerLim P).PosSemidef := by
  have hlim := (tendsto_const_nhds (x := P k)).sub (tendsto_hermitianLoewnerLim_antitone hanti hbdd)
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using PosSemidef.zero
  | succ m _ ih =>
    exact (show P k - P (m + 1) = (P k - P m) + (P m - P (m + 1)) by abel) ▸ ih.add (hanti m)

/-- Lower Loewner bound `(hermitianLoewnerLim P - M).PosSemidef` for a Loewner-decreasing
sequence `P` bounded below by `M`. -/
theorem posSemidef_hermitianLoewnerLim_sub_antitone {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hanti : ∀ k, (P k - P (k + 1)).PosSemidef) (hbdd : ∀ k, (P k - M).PosSemidef) :
    (hermitianLoewnerLim P - M).PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto
    ((tendsto_hermitianLoewnerLim_antitone hanti hbdd).sub tendsto_const_nhds)
    (Filter.Eventually.of_forall hbdd)

/-- Preservation of positive semidefiniteness from a lower bound `M` to the antitone Loewner
limit `hermitianLoewnerLim P`. -/
theorem posSemidef_hermitianLoewnerLim_antitone {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (hanti : ∀ k, (P k - P (k + 1)).PosSemidef)
    (hbdd : ∀ k, (P k - M).PosSemidef) :
    (hermitianLoewnerLim P).PosSemidef :=
  add_sub_cancel M (hermitianLoewnerLim P) ▸
    hM.add (posSemidef_hermitianLoewnerLim_sub_antitone hanti hbdd)

end LoewnerConvergence

/-! ### Complex Schur stability and the Hermitian Stein operator -/

section SchurStableDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma conjTranspose_pow_eq (A : Matrix n n ℂ) (k : ℕ) : (A ^ k)ᴴ = Aᴴ ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, conjTranspose_mul, ih, pow_succ']

/-- A complex square matrix `A : Matrix n n ℂ` is discrete-time asymptotically stable
(**complex Schur stable**) if `A ^ k → 0` entrywise as `k → ∞`. -/
def IsComplexSchurStable (A : Matrix n n ℂ) : Prop :=
  Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)

/-- Definitional equality `A.IsComplexSchurStable = Tendsto (fun k ↦ A ^ k) atTop (𝓝 0)`. -/
theorem isComplexSchurStable_def (A : Matrix n n ℂ) :
    A.IsComplexSchurStable = Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := by rfl

@[simp, grind =]
theorem isComplexSchurStable_iff {A : Matrix n n ℂ} :
    A.IsComplexSchurStable ↔ Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := by rfl

/-- On an empty index set, every complex square matrix is Schur stable. -/
theorem isComplexSchurStable_of_isEmpty [IsEmpty n] (A : Matrix n n ℂ) :
    A.IsComplexSchurStable :=
  isComplexSchurStable_iff.mpr (tendsto_const_nhds.congr fun k ↦ Subsingleton.elim 0 (A ^ k))

/-- The zero complex square matrix is Schur stable. -/
theorem isComplexSchurStable_zero : (0 : Matrix n n ℂ).IsComplexSchurStable := by
  rw [isComplexSchurStable_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  exact (zero_pow hk).symm

/-- A complex scalar matrix `c • 1` is Schur stable whenever `‖c‖ < 1`. -/
theorem isComplexSchurStable_smul_one {c : ℂ} (hc : ‖c‖ < 1) :
    (c • (1 : Matrix n n ℂ)).IsComplexSchurStable := by
  rw [isComplexSchurStable_iff]
  simpa [smul_pow] using
    (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr hc).smul_const (1 : Matrix n n ℂ)

/-- Every nilpotent complex square matrix is Schur stable. -/
theorem IsNilpotent.isComplexSchurStable {A : Matrix n n ℂ} (hA : _root_.IsNilpotent A) :
    A.IsComplexSchurStable := by
  obtain ⟨N, hN⟩ := hA
  rw [isComplexSchurStable_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (pow_eq_zero_of_le hk hN).symm

/-- Conjugate transposition preserves complex Schur stability. -/
theorem IsComplexSchurStable.conjTranspose {A : Matrix n n ℂ} (hA : A.IsComplexSchurStable) :
    Aᴴ.IsComplexSchurStable := by
  rw [isComplexSchurStable_iff] at hA ⊢
  have hlim := ((continuous_star (R := Matrix n n ℂ)).tendsto 0).comp hA
  rw [star_zero] at hlim
  exact hlim.congr fun k ↦ conjTranspose_pow_eq A k

/-- `Aᴴ` is complex Schur stable if and only if `A` is complex Schur stable. -/
theorem isComplexSchurStable_conjTranspose_iff {A : Matrix n n ℂ} :
    Aᴴ.IsComplexSchurStable ↔ A.IsComplexSchurStable :=
  ⟨fun h ↦ conjTranspose_conjTranspose A ▸ h.conjTranspose, IsComplexSchurStable.conjTranspose⟩

end SchurStableDefs

section HermitianSteinOperator

variable {n : Type*} [Fintype n]

/-- The **Hermitian Stein discrete Lyapunov operator**
$\mathcal{S}_A : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ defined as an `ℝ`-linear map by
$\mathcal{S}_A(X) = X - A^{\mathrm{H}} X A$. -/
def hermitianSteinMap (A : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ where
  toFun X := X - Aᴴ * X * A
  map_add' _ _ := by simp only [mul_add, add_mul]; abel
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

/-- Underlying function of `Matrix.hermitianSteinMap A`. -/
theorem hermitianSteinMap_def (A : Matrix n n ℂ) :
    ⇑(hermitianSteinMap A) = fun X ↦ X - Aᴴ * X * A := by rfl

@[simp, grind =]
theorem hermitianSteinMap_apply (A X : Matrix n n ℂ) :
    hermitianSteinMap A X = X - Aᴴ * X * A := by rfl

/-- `hermitianSteinMap A` preserves Hermiticity. -/
theorem isHermitian_hermitianSteinMap (A : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : X.IsHermitian) :
    (hermitianSteinMap A X).IsHermitian := by
  rw [hermitianSteinMap_apply]
  refine hX.sub ?_
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX.eq,
    Matrix.mul_assoc]

/-- Single-step sesquilinear difference identity along `x ↦ A *ᵥ x` for
`hermitianSteinMap A X`. -/
theorem star_dotProduct_hermitianSteinMap_mulVec (A X : Matrix n n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ (X *ᵥ x) - star (A *ᵥ x) ⬝ᵥ (X *ᵥ (A *ᵥ x)) =
      star x ⬝ᵥ (hermitianSteinMap A X *ᵥ x) := by
  have hconj : star (A *ᵥ x) ⬝ᵥ (X *ᵥ (A *ᵥ x)) = star x ⬝ᵥ ((Aᴴ * X * A) *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, star_mulVec,
      dotProduct_mulVec (star x) Aᴴ (X *ᵥ (A *ᵥ x))]
  rw [hermitianSteinMap_apply, sub_mulVec, dotProduct_sub, hconj]

private lemma re_star_dotProduct_hermitianSteinMap_eigenvector {A X : Matrix n n ℂ}
    {μ : ℂ} {v : n → ℂ} (hAv : A *ᵥ v = μ • v) :
    (star v ⬝ᵥ (hermitianSteinMap A X *ᵥ v)).re =
      (1 - ‖μ‖ ^ 2) * (star v ⬝ᵥ (X *ᵥ v)).re := by
  rw [← star_dotProduct_hermitianSteinMap_mulVec A X v, hAv, mulVec_smul, star_smul,
    smul_dotProduct, dotProduct_smul]
  simp only [RCLike.star_def, smul_eq_mul, Complex.sub_re]
  have hmul : starRingEnd ℂ μ * (μ * (star v ⬝ᵥ (X *ᵥ v))) =
      (Complex.normSq μ : ℂ) * (star v ⬝ᵥ (X *ᵥ v)) := by
    rw [← mul_assoc, mul_comm (starRingEnd ℂ μ) μ, Complex.mul_conj]
  rw [hmul, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  ring

private lemma mulVec_eq_zero_of_posSemidef_re_dotProduct_eq_zero {Q : Matrix n n ℂ}
    (hQ : Q.PosSemidef) {v : n → ℂ} (hre : (star v ⬝ᵥ (Q *ᵥ v)).re = 0) :
    Q *ᵥ v = 0 := by
  have hnonneg := Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg v)
  exact hQ.dotProduct_mulVec_zero_iff.mp (Complex.ext hre hnonneg.2.symm)

private lemma mulVec_eq_zero_of_posSemidef_hermitianSteinMap_sub_of_one_le_norm
    {B X Q : Matrix n n ℂ} (hX : X.PosSemidef)
    (hstein : (hermitianSteinMap B X - Q).PosSemidef) (hQ : Q.PosSemidef)
    {lam : ℂ} {v : n → ℂ} (hBv : B *ᵥ v = lam • v) (hlam : 1 ≤ ‖lam‖) :
    Q *ᵥ v = 0 := by
  let W : Matrix n n ℂ := hermitianSteinMap B X - Q
  have hdecomp : hermitianSteinMap B X = Q + W := by dsimp [W]; abel
  have hlhs : (star v ⬝ᵥ (hermitianSteinMap B X *ᵥ v)).re ≤ 0 := by
    rw [re_star_dotProduct_hermitianSteinMap_eigenvector hBv]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg lam])
      (hX.re_dotProduct_nonneg v)
  have hrhs : (star v ⬝ᵥ (hermitianSteinMap B X *ᵥ v)).re =
      (star v ⬝ᵥ (Q *ᵥ v)).re + (star v ⬝ᵥ (W *ᵥ v)).re := by
    rw [hdecomp, add_mulVec, dotProduct_add, Complex.add_re]
  have hq_nonneg : 0 ≤ (star v ⬝ᵥ (Q *ᵥ v)).re := hQ.re_dotProduct_nonneg v
  have hw_nonneg : 0 ≤ (star v ⬝ᵥ (W *ᵥ v)).re := hstein.re_dotProduct_nonneg v
  exact mulVec_eq_zero_of_posSemidef_re_dotProduct_eq_zero hQ (by linarith)

end HermitianSteinOperator

section HermitianSteinTelescoping

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Telescoping Hermitian Stein identity**: summing `(Aᴴ ^ k) * hermitianSteinMap A X * (A ^ k)`
over `0 ≤ k < N` yields `X - (Aᴴ ^ N) * X * (A ^ N)`. -/
theorem sum_conj_hermitianSteinMap (A X : Matrix n n ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (Aᴴ ^ k) * hermitianSteinMap A X * (A ^ k)) =
      X - (Aᴴ ^ N) * X * (A ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, hermitianSteinMap_apply]
    have hterm : (Aᴴ ^ N) * (X - Aᴴ * X * A) * (A ^ N) =
        (Aᴴ ^ N) * X * (A ^ N) - (Aᴴ ^ (N + 1)) * X * (A ^ (N + 1)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      rw [pow_succ (Aᴴ) N, pow_succ' A N]
      simp only [Matrix.mul_assoc]
    rw [hterm]
    abel

/-- Finite-horizon sesquilinear telescoping identity along the unforced trajectory
`x_k = A ^ k *ᵥ x₀` for `hermitianSteinMap A X`. -/
theorem sum_star_dotProduct_hermitianSteinMap_pow_mulVec (A X : Matrix n n ℂ) (x₀ : n → ℂ)
    (N : ℕ) :
    (∑ k ∈ Finset.range N,
        star ((A ^ k) *ᵥ x₀) ⬝ᵥ (hermitianSteinMap A X *ᵥ ((A ^ k) *ᵥ x₀))) =
      star x₀ ⬝ᵥ (X *ᵥ x₀) - star ((A ^ N) *ᵥ x₀) ⬝ᵥ (X *ᵥ ((A ^ N) *ᵥ x₀)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
      ← star_dotProduct_hermitianSteinMap_mulVec A X ((A ^ N) *ᵥ x₀)]
    have hstep : A *ᵥ ((A ^ N) *ᵥ x₀) = (A ^ (N + 1)) *ᵥ x₀ := by
      rw [mulVec_mulVec, ← pow_succ']
    rw [hstep]
    ring

end HermitianSteinTelescoping

/-! ### Complex Stein infinite series and spectral equivalences -/

section L2OpNormBound

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma forall_mem_spectrum_norm_lt_one_of_isComplexSchurStable {A : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) :
    ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1 := by
  intro μ hμ
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, ← pow_succ]
  obtain ⟨i, hi⟩ : ∃ i : n, v i ≠ 0 := Function.ne_iff.mp hv_ne
  have hcont_eval : Continuous (fun M : Matrix n n ℂ ↦ (M *ᵥ v) i) := by fun_prop
  have hv_tendsto := (hcont_eval.tendsto 0).comp (isComplexSchurStable_iff.mp hA)
  rw [zero_mulVec, Pi.zero_apply] at hv_tendsto
  have hμ_tendsto : Tendsto (fun k : ℕ ↦ μ ^ k * v i) atTop (𝓝 0) :=
    hv_tendsto.congr fun k ↦ by simp [hpow k]
  have hμ_pow : Tendsto (fun k : ℕ ↦ μ ^ k) atTop (𝓝 0) := by
    simpa [hi] using hμ_tendsto.mul_const (v i)⁻¹
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hμ_pow

private lemma exists_l2_pow_bound_of_forall_mem_spectrum_norm_lt_one {A : Matrix n n ℂ}
    (hspec : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ C * γ ^ k := by
  by_cases hne : Nonempty n
  · have hlt : spectralRadius ℂ A < (1 : NNReal) :=
      spectrum.spectralRadius_lt_of_forall_lt A (r := 1) fun μ hμ ↦ mod_cast hspec μ hμ
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
    have hgr : gelfandRadius A < 1 := ENNReal.ofReal_lt_one.mp (by simpa using hlt)
    have hgr0 : 0 ≤ gelfandRadius A := gelfandRadius_nonneg A
    let γ : ℝ := (gelfandRadius A + 1) / 2
    have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
    have hγ_gt : gelfandRadius A < γ := by dsimp [γ]; linarith
    obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hγ_gt
    exact ⟨C, hC, γ, hγ_mem, hpow⟩
  · have : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k ↦ ?_⟩
    rw [Subsingleton.elim (A ^ k) 0, norm_zero]
    positivity

/-- **Spectral characterization of complex Schur stability**: `A` is complex Schur stable if and
only if every eigenvalue `μ ∈ spectrum ℂ A` satisfies `‖μ‖ < 1`. -/
theorem isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one {A : Matrix n n ℂ} :
    A.IsComplexSchurStable ↔ ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1 := by
  refine ⟨forall_mem_spectrum_norm_lt_one_of_isComplexSchurStable, fun hspec ↦ ?_⟩
  obtain ⟨C, _, γ, hγ, hpow⟩ := exists_l2_pow_bound_of_forall_mem_spectrum_norm_lt_one hspec
  rw [isComplexSchurStable_iff]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C

/-- **Spectral radius characterization of complex Schur stability** (for nonempty `n`): `A` is
complex Schur stable if and only if `spectralRadius ℂ A < (1 : NNReal)`. -/
theorem isComplexSchurStable_iff_spectralRadius_lt_one [Nonempty n] {A : Matrix n n ℂ} :
    A.IsComplexSchurStable ↔ spectralRadius ℂ A < (1 : NNReal) := by
  rw [isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  refine ⟨fun h ↦ spectrum.spectralRadius_lt_of_forall_lt A (r := 1)
    fun μ hμ ↦ mod_cast h μ hμ, fun h μ hμ ↦ ?_⟩
  by_contra! hle
  exact hμ (spectrum.mem_resolventSet_of_spectralRadius_lt
    (h.trans_le (by exact_mod_cast hle)))

/-- Exponential Euclidean operator-norm contraction bound for powers of a complex Schur-stable
matrix `A`. -/
theorem IsComplexSchurStable.exists_l2_opNorm_pow_bound {A : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ C * γ ^ k :=
  exists_l2_pow_bound_of_forall_mem_spectrum_norm_lt_one
    (isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA)

end L2OpNormBound

section HermitianSteinSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Infinite **Hermitian Stein series** $\sum_{k=0}^\infty (A^{\mathrm{H}})^k Q A^k$ associated
with `A` and `Q`. Converges unconditionally and inverts `hermitianSteinMap A` whenever
`A.IsComplexSchurStable`. -/
noncomputable def hermitianSteinSeries (A Q : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑' k : ℕ, (Aᴴ ^ k) * Q * (A ^ k)

/-- Definitional unfolding of `Matrix.hermitianSteinSeries A Q`. -/
theorem hermitianSteinSeries_def (A Q : Matrix n n ℂ) :
    hermitianSteinSeries A Q = ∑' k : ℕ, (Aᴴ ^ k) * Q * (A ^ k) := by rfl

/-- For any complex Schur-stable matrix `A` and any `Q : Matrix n n ℂ`, the Hermitian Stein
series summands `(Aᴴ ^ k) * Q * (A ^ k)` are unconditionally summable. -/
theorem IsComplexSchurStable.summable_hermitianSteinSeries {A : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (Q : Matrix n n ℂ) :
    Summable (fun k : ℕ ↦ (Aᴴ ^ k) * Q * (A ^ k)) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨C, hC, γ, hγ, hpow⟩ := hA.exists_l2_opNorm_pow_bound
  have hg : Summable (fun k : ℕ ↦ (C ^ 2 * ‖Q‖) * (γ ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg γ) (by nlinarith [hγ.1, hγ.2])).mul_left _
  refine Summable.of_norm_bounded hg fun k ↦ ?_
  calc ‖(Aᴴ ^ k) * Q * (A ^ k)‖
      ≤ ‖(Aᴴ ^ k) * Q‖ * ‖A ^ k‖ := l2_opNorm_mul _ _
    _ ≤ ‖Aᴴ ^ k‖ * ‖Q‖ * ‖A ^ k‖ := by gcongr; exact l2_opNorm_mul _ _
    _ = ‖A ^ k‖ * ‖Q‖ * ‖A ^ k‖ := by rw [← conjTranspose_pow_eq, l2_opNorm_conjTranspose]
    _ ≤ (C * γ ^ k) * ‖Q‖ * (C * γ ^ k) := by
        have hγ0 : 0 ≤ γ := hγ.1.le
        have hCk : 0 ≤ C * γ ^ k := by positivity
        gcongr <;> exact hpow k
    _ = (C ^ 2 * ‖Q‖) * (γ ^ 2) ^ k := by ring

/-- `HasSum` convergence of `(Aᴴ ^ k) * Q * (A ^ k)` to `hermitianSteinSeries A Q` when
`A.IsComplexSchurStable`. -/
theorem IsComplexSchurStable.hasSum_hermitianSteinSeries {A : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (Q : Matrix n n ℂ) :
    HasSum (fun k : ℕ ↦ (Aᴴ ^ k) * Q * (A ^ k)) (hermitianSteinSeries A Q) :=
  (hA.summable_hermitianSteinSeries Q).hasSum

private lemma IsComplexSchurStable.tendsto_conj_pow_zero {A : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (X : Matrix n n ℂ) :
    Tendsto (fun N : ℕ ↦ (Aᴴ ^ N) * X * (A ^ N)) atTop (𝓝 0) := by
  have hAh := hA.conjTranspose
  rw [isComplexSchurStable_iff] at hA hAh
  simpa using (hAh.mul_const X).mul hA

/-- `hermitianSteinSeries A Q` solves the Hermitian Stein equation `hermitianSteinMap A X = Q`
whenever `A` is complex Schur stable. -/
theorem IsComplexSchurStable.hermitianSteinMap_hermitianSteinSeries {A : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (Q : Matrix n n ℂ) :
    hermitianSteinMap A (hermitianSteinSeries A Q) = Q := by
  have hpartial := (hA.hasSum_hermitianSteinSeries Q).tendsto_sum_nat
  have hcont : Continuous (hermitianSteinMap A) := LinearMap.continuous_of_finiteDimensional _
  have hL := (hcont.tendsto _).comp hpartial
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        ((Aᴴ ^ k) * Q * (A ^ k) - (Aᴴ ^ (k + 1)) * Q * (A ^ (k + 1)))) =
        Q - (Aᴴ ^ N) * Q * (A ^ N) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; abel
  have htele' : ∀ N : ℕ,
      hermitianSteinMap A (∑ k ∈ Finset.range N, (Aᴴ ^ k) * Q * (A ^ k)) =
        Q - (Aᴴ ^ N) * Q * (A ^ N) := fun N ↦ by
    rw [map_sum, ← htele N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hermitianSteinMap_apply]
    congr 1
    rw [pow_succ' (Aᴴ) k, pow_succ A k]
    simp only [Matrix.mul_assoc]
  have hrhs : Tendsto (fun N : ℕ ↦ Q - (Aᴴ ^ N) * Q * (A ^ N)) atTop (𝓝 Q) := by
    simpa using tendsto_const_nhds.sub (hA.tendsto_conj_pow_zero Q)
  exact tendsto_nhds_unique (hL.congr htele') hrhs

/-- Uniqueness of Hermitian Stein solutions under `A.IsComplexSchurStable`: if
`hermitianSteinMap A X = Q`, then `X = hermitianSteinSeries A Q`. -/
theorem IsComplexSchurStable.eq_hermitianSteinSeries_of_hermitianSteinMap_eq
    {A X Q : Matrix n n ℂ} (hA : A.IsComplexSchurStable) (hXQ : hermitianSteinMap A X = Q) :
    X = hermitianSteinSeries A Q := by
  have hpartial := (hA.hasSum_hermitianSteinSeries Q).tendsto_sum_nat
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (Aᴴ ^ k) * Q * (A ^ k)) = X - (Aᴴ ^ N) * X * (A ^ N) :=
    fun N ↦ by simpa [hXQ] using sum_conj_hermitianSteinMap A X N
  have hrhs : Tendsto (fun N : ℕ ↦ X - (Aᴴ ^ N) * X * (A ^ N)) atTop (𝓝 X) := by
    simpa using tendsto_const_nhds.sub (hA.tendsto_conj_pow_zero X)
  exact tendsto_nhds_unique hrhs (hpartial.congr htele)

/-- When `A` is complex Schur stable, `hermitianSteinMap A` upgrades to an `ℝ`-linear
automorphism of `Matrix n n ℂ` with inverse `hermitianSteinSeries A`. -/
noncomputable def IsComplexSchurStable.hermitianSteinEquiv {A : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) :
    Matrix n n ℂ ≃ₗ[ℝ] Matrix n n ℂ where
  toLinearMap := hermitianSteinMap A
  invFun := hermitianSteinSeries A
  left_inv _ := (hA.eq_hermitianSteinSeries_of_hermitianSteinMap_eq rfl).symm
  right_inv Q := hA.hermitianSteinMap_hermitianSteinSeries Q

@[simp]
theorem IsComplexSchurStable.hermitianSteinEquiv_apply {A : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (X : Matrix n n ℂ) :
    hA.hermitianSteinEquiv X = hermitianSteinMap A X := by rfl

@[simp]
theorem IsComplexSchurStable.hermitianSteinEquiv_symm_apply {A : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (Q : Matrix n n ℂ) :
    hA.hermitianSteinEquiv.symm Q = hermitianSteinSeries A Q := by rfl

/-- `hermitianSteinSeries A Q` preserves Hermiticity whenever `A` is complex Schur stable. -/
theorem IsComplexSchurStable.isHermitian_hermitianSteinSeries {A Q : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (hQ : Q.IsHermitian) :
    (hermitianSteinSeries A Q).IsHermitian := by
  refine (hA.hasSum_hermitianSteinSeries Q).isSelfAdjoint fun k ↦ ?_
  change ((Aᴴ ^ k) * Q * (A ^ k)).IsHermitian
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, ← conjTranspose_pow_eq,
    conjTranspose_conjTranspose, hQ.eq, Matrix.mul_assoc]

/-- If `A` is complex Schur stable and `Q` is positive semidefinite, then
`hermitianSteinSeries A Q - Q` is positive semidefinite. -/
theorem IsComplexSchurStable.posSemidef_hermitianSteinSeries_sub_self {A Q : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (hQ : Q.PosSemidef) :
    (hermitianSteinSeries A Q - Q).PosSemidef := by
  have hpartial := (hA.hasSum_hermitianSteinSeries Q).tendsto_sum_nat
  have hlim :
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (N + 1), (Aᴴ ^ k) * Q * (A ^ k)) - Q)
        atTop (𝓝 (hermitianSteinSeries A Q - Q)) :=
    (hpartial.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Filter.Eventually.of_forall fun N ↦ ?_)
  rw [Finset.sum_range_succ', pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one,
    add_sub_cancel_right]
  refine posSemidef_sum (Finset.range N) fun k _ ↦ ?_
  rw [← conjTranspose_pow_eq A (k + 1)]
  exact hQ.conjTranspose_mul_mul_same (A ^ (k + 1))

/-- If `A` is complex Schur stable and `Q` is positive semidefinite, then
`hermitianSteinSeries A Q` is positive semidefinite. -/
theorem IsComplexSchurStable.posSemidef_hermitianSteinSeries {A Q : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (hQ : Q.PosSemidef) :
    (hermitianSteinSeries A Q).PosSemidef :=
  add_sub_cancel Q (hermitianSteinSeries A Q) ▸
    hQ.add (hA.posSemidef_hermitianSteinSeries_sub_self hQ)

/-- If `A` is complex Schur stable and `Q` is positive definite, then
`hermitianSteinSeries A Q` is positive definite. -/
theorem IsComplexSchurStable.posDef_hermitianSteinSeries {A Q : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (hQ : Q.PosDef) :
    (hermitianSteinSeries A Q).PosDef :=
  posDef_of_posDef_of_posSemidef_sub_complex hQ
    (hA.posSemidef_hermitianSteinSeries_sub_self hQ.posSemidef)

/-- Loewner monotonicity of `hermitianSteinSeries A` when `A` is complex Schur stable: if
`Q₂ - Q₁` is positive semidefinite, then `hermitianSteinSeries A Q₂ - hermitianSteinSeries A Q₁`
is positive semidefinite. -/
theorem IsComplexSchurStable.hermitianSteinSeries_mono {A Q₁ Q₂ : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (hQ : (Q₂ - Q₁).PosSemidef) :
    (hermitianSteinSeries A Q₂ - hermitianSteinSeries A Q₁).PosSemidef := by
  have hsub : hermitianSteinSeries A Q₂ - hermitianSteinSeries A Q₁ =
      hermitianSteinSeries A (Q₂ - Q₁) :=
    (map_sub hA.hermitianSteinEquiv.symm Q₂ Q₁).symm
  exact hsub ▸ hA.posSemidef_hermitianSteinSeries hQ

private lemma isComplexSchurStable_of_exists_posDef_hermitianSteinMap {A : Matrix n n ℂ}
    (h : ∃ P Q : Matrix n n ℂ, P.PosDef ∧ Q.PosDef ∧ hermitianSteinMap A P = Q) :
    A.IsComplexSchurStable := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := h
  rw [isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hbal := re_star_dotProduct_hermitianSteinMap_eigenvector (X := P) hAv
  rw [hPQ] at hbal
  have hp_pos : 0 < (star v ⬝ᵥ (P *ᵥ v)).re := hP.re_dotProduct_pos hv_ne
  have hq_pos : 0 < (star v ⬝ᵥ (Q *ᵥ v)).re := hQ.re_dotProduct_pos hv_ne
  have h1 : 0 < 1 - ‖μ‖ ^ 2 := pos_of_mul_pos_left (by linarith) hp_pos.le
  nlinarith [norm_nonneg μ]

/-- **Universal positive-definite Hermitian Stein solvability characterization**: `A` is complex
Schur stable if and only if for every positive definite `Q : Matrix n n ℂ`, there exists a unique
`P : Matrix n n ℂ` solving `hermitianSteinMap A P = Q` with `P.PosDef`. -/
theorem isComplexSchurStable_iff_forall_posDef_existsUnique_hermitianSteinMap
    {A : Matrix n n ℂ} :
    A.IsComplexSchurStable ↔
      ∀ Q : Matrix n n ℂ, Q.PosDef →
        ∃! P : Matrix n n ℂ, hermitianSteinMap A P = Q ∧ P.PosDef := by
  refine ⟨fun hA Q hQ ↦ ?_, fun hall ↦ ?_⟩
  · exact ⟨hermitianSteinSeries A Q,
      ⟨hA.hermitianSteinMap_hermitianSteinSeries Q, hA.posDef_hermitianSteinSeries hQ⟩,
      fun _ ⟨hPQ, _⟩ ↦ hA.eq_hermitianSteinSeries_of_hermitianSteinMap_eq hPQ⟩
  · obtain ⟨P, ⟨hP1, hP_pos⟩, -⟩ := hall 1 PosDef.one
    exact isComplexSchurStable_of_exists_posDef_hermitianSteinMap ⟨P, 1, hP_pos, PosDef.one, hP1⟩

/-- **Existential Hermitian Stein Lyapunov characterization**: `A` is complex Schur stable if and
only if there exist positive definite `P, Q : Matrix n n ℂ` satisfying
`hermitianSteinMap A P = Q`. -/
theorem isComplexSchurStable_iff_exists_posDef_hermitianSteinMap {A : Matrix n n ℂ} :
    A.IsComplexSchurStable ↔
      ∃ P Q : Matrix n n ℂ, P.PosDef ∧ Q.PosDef ∧ hermitianSteinMap A P = Q :=
  ⟨fun hA ↦ ⟨hermitianSteinSeries A 1, 1, hA.posDef_hermitianSteinSeries PosDef.one,
    PosDef.one, hA.hermitianSteinMap_hermitianSteinSeries 1⟩,
    isComplexSchurStable_of_exists_posDef_hermitianSteinMap⟩

end HermitianSteinSeries

/-! ### Semidefinite Stein spectral, observability, and positivity criteria -/

section SemidefiniteSteinCriteria

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- **Semidefinite Hermitian Stein spectral comparison**: if `X ≥ 0`,
`hermitianSteinMap B X ≥ Q ≥ 0`, and `ker Q ⊆ ker (B - A)`, then every eigenvalue
`lam ∈ spectrum ℂ B` satisfies either `‖lam‖ ≤ 1` or `‖lam‖ ≤ ‖μ‖` for some
`μ ∈ spectrum ℂ A` (in fact `lam ∈ spectrum ℂ A` whenever `1 ≤ ‖lam‖`). -/
theorem forall_mem_spectrum_norm_le_of_posSemidef_hermitianSteinMap_sub
    {A B X Q : Matrix n n ℂ} (hX : X.PosSemidef)
    (hstein : (hermitianSteinMap B X - Q).PosSemidef) (hQ : Q.PosSemidef)
    (hker : ∀ v : n → ℂ, Q *ᵥ v = 0 → (B - A) *ᵥ v = 0) :
    ∀ lam ∈ spectrum ℂ B, ‖lam‖ ≤ 1 ∨ ∃ μ ∈ spectrum ℂ A, ‖lam‖ ≤ ‖μ‖ := by
  intro lam hlam
  by_cases hle : ‖lam‖ ≤ 1
  · exact Or.inl hle
  · right
    push Not at hle
    obtain ⟨v, hv_ne, hBv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
    have hQv := mulVec_eq_zero_of_posSemidef_hermitianSteinMap_sub_of_one_le_norm
      hX hstein hQ hBv hle.le
    have hBAv := hker v hQv
    rw [sub_mulVec, sub_eq_zero] at hBAv
    exact ⟨lam, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hBAv.symm.trans hBv⟩,
      le_rfl⟩

/-- **Semidefinite Hermitian Stein stability criterion under open-loop stability or disjoint
generalized eigenspaces**: if `X ≥ 0`, `hermitianSteinMap B X ≥ Q ≥ 0`, `ker Q ⊆ ker (B - A)`,
and either `A` is complex Schur stable or `ker Q.mulVecLin` is disjoint from every generalized
eigenspace `maxGenEigenspace B.mulVecLin lam`, then `B` is complex Schur stable. -/
theorem isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_of_disjoint
    {A B X Q : Matrix n n ℂ} (hX : X.PosSemidef)
    (hstein : (hermitianSteinMap B X - Q).PosSemidef) (hQ : Q.PosSemidef)
    (hker : ∀ v : n → ℂ, Q *ᵥ v = 0 → (B - A) *ᵥ v = 0)
    (h : A.IsComplexSchurStable ∨
      ∀ lam ∈ spectrum ℂ B,
        Disjoint (LinearMap.ker Q.mulVecLin) (Module.End.maxGenEigenspace B.mulVecLin lam)) :
    B.IsComplexSchurStable := by
  rw [isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro lam hlam
  by_contra! hge
  obtain ⟨v, hv_ne, hBv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
  have hQv := mulVec_eq_zero_of_posSemidef_hermitianSteinMap_sub_of_one_le_norm
    hX hstein hQ hBv hge
  rcases h with hA | hdisj
  · have hBAv := hker v hQv
    rw [sub_mulVec, sub_eq_zero] at hBAv
    have hlamA : lam ∈ spectrum ℂ A :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hBAv.symm.trans hBv⟩
    linarith [isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA lam hlamA]
  · have hv_ker : v ∈ LinearMap.ker Q.mulVecLin := by simpa [LinearMap.mem_ker] using hQv
    have hv_gen : v ∈ Module.End.maxGenEigenspace B.mulVecLin lam :=
      (Module.End.mem_maxGenEigenspace B.mulVecLin lam v).mpr
        ⟨1, by simp [LinearMap.sub_apply, hBv]⟩
    exact hv_ne ((hdisj lam hlam).le_bot ⟨hv_ker, hv_gen⟩)

/-- **Hautus Gramian semidefinite Stein stability criterion**: if `X ≥ 0`,
`hermitianSteinMap A X ≥ B * Bᴴ`, and every eigenvalue `lam ∈ spectrum ℂ A` with `1 ≤ ‖lam‖` has
trivial intersection `ker (A - lam • 1) ⊓ ker Bᴴ = ⊥`, then `A` is complex Schur stable. -/
theorem isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_gram [Fintype m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {X : Matrix n n ℂ}
    (hX : X.PosSemidef) (hstein : (hermitianSteinMap A X - B * Bᴴ).PosSemidef)
    (hobs : ∀ lam ∈ spectrum ℂ A, 1 ≤ ‖lam‖ →
      LinearMap.ker (A - lam • 1).mulVecLin ⊓ LinearMap.ker Bᴴ.mulVecLin = ⊥) :
    A.IsComplexSchurStable := by
  rw [isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro lam hlam
  by_contra! hge
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
  have hBBv := mulVec_eq_zero_of_posSemidef_hermitianSteinMap_sub_of_one_le_norm
    hX hstein (posSemidef_self_mul_conjTranspose B) hAv hge
  have hBhv : Bᴴ *ᵥ v = 0 := by
    have hdot : star (Bᴴ *ᵥ v) ⬝ᵥ (Bᴴ *ᵥ v) = 0 := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec (star v) B (Bᴴ *ᵥ v),
        mulVec_mulVec, hBBv, dotProduct_zero]
    exact dotProduct_star_self_eq_zero.mp hdot
  have hv_mem : v ∈ LinearMap.ker (A - lam • 1).mulVecLin ⊓ LinearMap.ker Bᴴ.mulVecLin :=
    ⟨by simp [LinearMap.mem_ker, hAv], by simpa [LinearMap.mem_ker] using hBhv⟩
  rw [hobs lam hlam hge, Submodule.mem_bot] at hv_mem
  exact hv_ne hv_mem

/-- **Hautus Gramian semidefinite Stein positivity criterion**: if `X ≥ 0`,
`hermitianSteinMap A X ≥ B * Bᴴ`, and `(A, Bᴴ)` is Hautus observable across all eigenvalues
`lam ∈ spectrum ℂ A`, then `X` is positive definite. -/
theorem posDef_of_posSemidef_hermitianSteinMap_sub_gram [Fintype m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {X : Matrix n n ℂ}
    (hX : X.PosSemidef) (hstein : (hermitianSteinMap A X - B * Bᴴ).PosSemidef)
    (hobs : ∀ lam ∈ spectrum ℂ A,
      LinearMap.ker (A - lam • 1).mulVecLin ⊓ LinearMap.ker Bᴴ.mulVecLin = ⊥) :
    X.PosDef := by
  rw [hX.posDef_iff_mulVec_injective]
  let K : Submodule ℂ (n → ℂ) := LinearMap.ker X.mulVecLin
  suffices hK_bot : K = ⊥ from LinearMap.ker_eq_bot.mp hK_bot
  by_contra hK_ne
  have hstep : ∀ v ∈ K, A.mulVecLin v ∈ K ∧ Bᴴ *ᵥ v = 0 := by
    intro v hv
    have hXv : X *ᵥ v = 0 := by simpa [K, LinearMap.mem_ker] using hv
    let W : Matrix n n ℂ := hermitianSteinMap A X - B * Bᴴ
    have hdecomp : X = Aᴴ * X * A + B * Bᴴ + W := by
      dsimp [W]; rw [hermitianSteinMap_apply]; abel
    have hlhs : (star v ⬝ᵥ (X *ᵥ v)).re = 0 := by simp [hXv]
    have h1_eq : star v ⬝ᵥ ((Aᴴ * X * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (X *ᵥ (A *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, star_mulVec,
        dotProduct_mulVec (star v) Aᴴ (X *ᵥ (A *ᵥ v))]
    have h2_eq : star v ⬝ᵥ ((B * Bᴴ) *ᵥ v) = star (Bᴴ *ᵥ v) ⬝ᵥ (Bᴴ *ᵥ v) := by
      rw [← mulVec_mulVec, star_mulVec, conjTranspose_conjTranspose,
        ← dotProduct_mulVec (star v) B (Bᴴ *ᵥ v)]
    have hrhs : (star v ⬝ᵥ (X *ᵥ v)).re =
        (star (A *ᵥ v) ⬝ᵥ (X *ᵥ (A *ᵥ v))).re +
          (star (Bᴴ *ᵥ v) ⬝ᵥ (Bᴴ *ᵥ v)).re + (star v ⬝ᵥ (W *ᵥ v)).re := by
      conv_lhs => rw [hdecomp]
      simp only [add_mulVec, dotProduct_add, Complex.add_re, h1_eq, h2_eq]
    have ha_nonneg : 0 ≤ (star (A *ᵥ v) ⬝ᵥ (X *ᵥ (A *ᵥ v))).re :=
      hX.re_dotProduct_nonneg (A *ᵥ v)
    have hb_nonneg : 0 ≤ (star (Bᴴ *ᵥ v) ⬝ᵥ (Bᴴ *ᵥ v)).re :=
      (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (Bᴴ *ᵥ v))).1
    have hw_nonneg : 0 ≤ (star v ⬝ᵥ (W *ᵥ v)).re := hstein.re_dotProduct_nonneg v
    have hXAv := mulVec_eq_zero_of_posSemidef_re_dotProduct_eq_zero hX
      (v := A *ᵥ v) (by linarith)
    have hBhv : Bᴴ *ᵥ v = 0 := by
      have hre0 : (star (Bᴴ *ᵥ v) ⬝ᵥ (Bᴴ *ᵥ v)).re = 0 := by linarith
      have hnn := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (Bᴴ *ᵥ v))
      exact dotProduct_star_self_eq_zero.mp (Complex.ext hre0 hnn.2.symm)
    exact ⟨by simpa [K, LinearMap.mem_ker] using hXAv, hBhv⟩
  have hK_inv : ∀ v ∈ K, A.mulVecLin v ∈ K := fun v hv ↦ (hstep v hv).1
  have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK_ne
  let T : Module.End ℂ K := LinearMap.restrict A.mulVecLin hK_inv
  obtain ⟨lam, hlam_eig⟩ := Module.End.exists_eigenvalue T
  have : Nontrivial (T.eigenspace lam) := Submodule.nontrivial_iff_ne_bot.mpr hlam_eig
  obtain ⟨⟨w, hw_mem⟩, hw_ne⟩ := exists_ne (0 : T.eigenspace lam)
  rw [Module.End.mem_eigenspace_iff] at hw_mem
  let v : n → ℂ := w.val
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne (Subtype.ext (Subtype.ext hv0))
  have hAv : A *ᵥ v = lam • v := by simpa [v, T] using congr_arg Subtype.val hw_mem
  have hlam_spec : lam ∈ spectrum ℂ A :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hAv⟩
  have hv_inter : v ∈ LinearMap.ker (A - lam • 1).mulVecLin ⊓ LinearMap.ker Bᴴ.mulVecLin :=
    ⟨by simp [LinearMap.mem_ker, hAv], by simpa [LinearMap.mem_ker] using (hstep v w.property).2⟩
  rw [hobs lam hlam_spec, Submodule.mem_bot] at hv_inter
  exact hv_ne hv_inter

/-- **Schur-stable Hautus Gramian positivity criterion**: if `A` is complex Schur stable,
`X ≥ 0`, `hermitianSteinMap A X ≥ B * Bᴴ`, and `(A, Bᴴ)` has trivial unobservable kernel at
every open-unit-disk eigenvalue `lam ∈ spectrum ℂ A`, then `X` is positive definite. -/
theorem posDef_of_isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_gram [Fintype m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {X : Matrix n n ℂ}
    (hA : A.IsComplexSchurStable) (hX : X.PosSemidef)
    (hstein : (hermitianSteinMap A X - B * Bᴴ).PosSemidef)
    (hobs : ∀ lam ∈ spectrum ℂ A, ‖lam‖ < 1 →
      LinearMap.ker (A - lam • 1).mulVecLin ⊓ LinearMap.ker Bᴴ.mulVecLin = ⊥) :
    X.PosDef :=
  posDef_of_posSemidef_hermitianSteinMap_sub_gram hX hstein fun lam hlam ↦
    hobs lam hlam (isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA lam hlam)

private lemma mem_spectrum_of_mem_maxGenEigenspace_ne_zero {A : Matrix n n ℂ} {μ : ℂ}
    {v : n → ℂ} (hv : v ∈ Module.End.maxGenEigenspace A.mulVecLin μ) (hv_ne : v ≠ 0) :
    μ ∈ spectrum ℂ A := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A.mulVecLin μ v).mp hv
  induction k generalizing v with
  | zero => rw [pow_zero] at hk; exact (hv_ne hk).elim
  | succ k ih =>
    let u : n → ℂ := (A.mulVecLin - μ • 1) v
    by_cases hu : u = 0
    · have hAv : A *ᵥ v = μ • v := sub_eq_zero.mp (by simpa [u, LinearMap.sub_apply] using hu)
      exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hAv⟩
    · have hku : ((A.mulVecLin - μ • 1) ^ k) u = 0 := by
        rw [pow_succ] at hk
        exact hk
      exact ih ((Module.End.mem_maxGenEigenspace A.mulVecLin μ u).mpr ⟨k, hku⟩) hu hku

private lemma mulVec_eq_zero_of_mem_maxGenEigenspace_unit_circle
    {A Q₁ X : Matrix n n ℂ} (hQ₁ : Q₁.PosSemidef) (hX : X.IsHermitian)
    (hstein : (hermitianSteinMap A X - (X * A)ᴴ * Q₁ * (X * A)).PosSemidef)
    (hunit : ∀ lam ∈ spectrum ℂ A, ‖lam‖ = 1 →
      Module.End.maxGenEigenspace Aᴴ.mulVecLin (star lam) ⊓ LinearMap.ker Q₁.mulVecLin = ⊥)
    {lam : ℂ} (hlam_norm : ‖lam‖ = 1) {v : n → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace A.mulVecLin lam) :
    X *ᵥ v = 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hlam_spec : lam ∈ spectrum ℂ A := mem_spectrum_of_mem_maxGenEigenspace_ne_zero hv hv0
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam_norm
  have hstar_mul : star lam * lam = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]
    norm_num
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A.mulVecLin lam v).mp hv
  suffices hstep : ∀ (m : ℕ) (w : n → ℂ),
      ((A.mulVecLin - lam • 1) ^ m) w = 0 → X *ᵥ w = 0 from hstep k v hk
  intro m
  induction m with
  | zero => intro w hw; rw [pow_zero] at hw; change w = 0 at hw; simp [hw]
  | succ m ih =>
    intro w hw
    let u : n → ℂ := A *ᵥ w - lam • w
    have hu_gen : ((A.mulVecLin - lam • 1) ^ m) u = 0 := by
      have hu_eq : u = (A.mulVecLin - lam • 1) w := by simp [u, LinearMap.sub_apply]
      rw [pow_succ] at hw
      simpa [hu_eq] using hw
    have hXu : X *ᵥ u = 0 := ih u hu_gen
    have hAw : A *ᵥ w = lam • w + u := by simp [u]
    have hXAw : (X * A) *ᵥ w = lam • (X *ᵥ w) := by
      rw [← mulVec_mulVec, hAw, mulVec_add, mulVec_smul, hXu, add_zero]
    have north : star u ⬝ᵥ (X *ᵥ w) = 0 := by
      rw [show star u ⬝ᵥ (X *ᵥ w) = star (X *ᵥ u) ⬝ᵥ w by
        rw [star_mulVec, dotProduct_mulVec, hX.eq], hXu, star_zero, zero_dotProduct]
    have hquad_eq : star (A *ᵥ w) ⬝ᵥ (X *ᵥ (A *ᵥ w)) = star w ⬝ᵥ (X *ᵥ w) := by
      rw [hAw, mulVec_add, mulVec_smul, hXu, add_zero, star_add, star_smul, add_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, north]
      simp only [smul_eq_mul, mul_zero, add_zero]
      rw [← mul_assoc, hstar_mul, one_mul]
    have hstein_quad : star w ⬝ᵥ (hermitianSteinMap A X *ᵥ w) = 0 := by
      rw [← star_dotProduct_hermitianSteinMap_mulVec, hquad_eq, sub_self]
    let G : Matrix n n ℂ := (X * A)ᴴ * Q₁ * (X * A)
    let W : Matrix n n ℂ := hermitianSteinMap A X - G
    have hG_psd : G.PosSemidef := hQ₁.conjTranspose_mul_mul_same (X * A)
    have hdecomp : hermitianSteinMap A X = G + W := by dsimp [W]; abel
    have hsum_re : 0 = (star w ⬝ᵥ (G *ᵥ w)).re + (star w ⬝ᵥ (W *ᵥ w)).re := by
      have h0 : (star w ⬝ᵥ (hermitianSteinMap A X *ᵥ w)).re = 0 := by
        rw [hstein_quad, Complex.zero_re]
      rw [← h0, hdecomp, add_mulVec, dotProduct_add, Complex.add_re]
    have hg_nonneg : 0 ≤ (star w ⬝ᵥ (G *ᵥ w)).re := hG_psd.re_dotProduct_nonneg w
    have hw_nonneg : 0 ≤ (star w ⬝ᵥ (W *ᵥ w)).re := hstein.re_dotProduct_nonneg w
    have hWw : W *ᵥ w = 0 :=
      mulVec_eq_zero_of_posSemidef_re_dotProduct_eq_zero hstein (by linarith)
    have hQ1_XAw : Q₁ *ᵥ ((X * A) *ᵥ w) = 0 := by
      have hG_eq : star w ⬝ᵥ (G *ᵥ w) = star ((X * A) *ᵥ w) ⬝ᵥ (Q₁ *ᵥ ((X * A) *ᵥ w)) := by
        dsimp [G]
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec]
      exact mulVec_eq_zero_of_posSemidef_re_dotProduct_eq_zero hQ₁ (by rw [← hG_eq]; linarith)
    have hQ1_Xw : Q₁ *ᵥ (X *ᵥ w) = 0 := by
      rw [hXAw, mulVec_smul, smul_eq_zero] at hQ1_XAw
      exact hQ1_XAw.resolve_left hlam_ne
    have hAh_Xw : Aᴴ *ᵥ (X *ᵥ w) = star lam • (X *ᵥ w) := by
      have hexp : X *ᵥ w - Aᴴ *ᵥ ((X * A) *ᵥ w) - (X * A)ᴴ *ᵥ (Q₁ *ᵥ ((X * A) *ᵥ w)) = 0 := by
        have hw0 : (hermitianSteinMap A X - (X * A)ᴴ * Q₁ * (X * A)) *ᵥ w = 0 := hWw
        rw [sub_mulVec, hermitianSteinMap_apply, sub_mulVec] at hw0
        have h1 : (Aᴴ * X * A) *ᵥ w = Aᴴ *ᵥ ((X * A) *ᵥ w) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec]
        have h2 : ((X * A)ᴴ * Q₁ * (X * A)) *ᵥ w = (X * A)ᴴ *ᵥ (Q₁ *ᵥ ((X * A) *ᵥ w)) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        rwa [h1, h2] at hw0
      rw [hQ1_XAw, mulVec_zero, sub_zero, hXAw, mulVec_smul, sub_eq_zero] at hexp
      calc Aᴴ *ᵥ (X *ᵥ w)
          = (star lam * lam) • (Aᴴ *ᵥ (X *ᵥ w)) := by rw [hstar_mul, one_smul]
        _ = star lam • (lam • (Aᴴ *ᵥ (X *ᵥ w))) := (smul_smul (star lam) lam _).symm
        _ = star lam • (X *ᵥ w) := by rw [← hexp]
    have hXw_mem :
        X *ᵥ w ∈ Module.End.maxGenEigenspace Aᴴ.mulVecLin (star lam) ⊓
          LinearMap.ker Q₁.mulVecLin :=
      ⟨(Module.End.mem_maxGenEigenspace Aᴴ.mulVecLin (star lam) (X *ᵥ w)).mpr
        ⟨1, by simp [LinearMap.sub_apply, hAh_Xw]⟩,
       by simpa [LinearMap.mem_ker] using hQ1_Xw⟩
    rw [hunit lam hlam_spec hlam_norm, Submodule.mem_bot] at hXw_mem
    exact hXw_mem

private lemma tendsto_range_sum_zero {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (k : ℕ) (g : ℕ → ℕ → E)
    (hg : ∀ j ∈ Finset.range k, Tendsto (g j) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range k, g j N) atTop (𝓝 0) := by
  induction k with
  | zero => simpa using tendsto_const_nhds
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    refine (add_zero (0 : E)) ▸ (ih fun j hj ↦ hg j ?_).add (hg k (Finset.self_mem_range_succ k))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))

private lemma end_natCast_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (m : ℕ) (w : V) :
    (m : Module.End ℂ V) w = (m : ℂ) • w := by
  induction m with
  | zero => simp
  | succ m ih => simp [add_smul, ih]

private lemma tendsto_pow_mulVec_zero_of_mem_maxGenEigenspace_lt_one
    {A : Matrix n n ℂ} {μ : ℂ} (hμ : ‖μ‖ < 1) {v : n → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace A.mulVecLin μ) :
    Tendsto (fun N : ℕ ↦ (A ^ N) *ᵥ v) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A.mulVecLin μ v).mp hv
  let f : Module.End ℂ (n → ℂ) := A.mulVecLin
  let D : Module.End ℂ (n → ℂ) := f - μ • 1
  have hpow_eq : ∀ N : ℕ, (A ^ N) *ᵥ v = (f ^ N) v := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, pow_succ']
      rfl
  have hD_zero : ∀ j ≥ k, (D ^ j) v = 0 := fun j hj ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm k d, pow_add]
    change (D ^ d) ((D ^ k) v) = 0
    rw [hk, map_zero]
  have hcomm : Commute D (μ • (1 : Module.End ℂ (n → ℂ))) :=
    Commute.smul_right (Commute.one_right D) μ
  have hterm_eval : ∀ (N j : ℕ),
      (D ^ j * (μ • (1 : Module.End ℂ (n → ℂ))) ^ (N - j) *
        (N.choose j : Module.End ℂ (n → ℂ))) v =
        ((N.choose j : ℂ) * μ ^ (N - j)) • ((D ^ j) v) := fun N j ↦ by
    change (D ^ j) (((μ • (1 : Module.End ℂ (n → ℂ))) ^ (N - j))
      ((N.choose j : Module.End ℂ (n → ℂ)) v)) = _
    rw [end_natCast_apply, smul_pow, one_pow, LinearMap.smul_apply, one_apply_eq_self,
      map_smul, map_smul, smul_smul, mul_comm]
  have hformula : ∀ N ≥ k,
      (A ^ N) *ᵥ v =
        ∑ j ∈ Finset.range k, ((N.choose j : ℂ) * μ ^ (N - j)) • ((D ^ j) v) := by
    intro N hNk
    rw [hpow_eq N, show f = D + μ • 1 by simp [D], hcomm.add_pow, LinearMap.sum_apply]
    have hsplit : Finset.range k ⊆ Finset.range (N + 1) :=
      Finset.range_mono (Nat.le_succ_of_le hNk)
    rw [← Finset.sum_subset hsplit]
    · exact Finset.sum_congr rfl fun j _ ↦ hterm_eval N j
    · intro j _ hj_not
      have hjk : k ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj_not)
      rw [hterm_eval N j, hD_zero j hjk, smul_zero]
  have hsum_tendsto :
      Tendsto
        (fun N : ℕ ↦ ∑ j ∈ Finset.range k, ((N.choose j : ℂ) * μ ^ (N - j)) • ((D ^ j) v))
        atTop (𝓝 0) := by
    refine tendsto_range_sum_zero k _ fun j _ ↦ ?_
    suffices hscalar : Tendsto (fun N : ℕ ↦ (N.choose j : ℂ) * μ ^ (N - j)) atTop (𝓝 0) by
      simpa using hscalar.smul_const ((D ^ j) v)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    by_cases hμ0 : μ = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop j] with N hNj
      simp [hμ0, zero_pow (Nat.sub_ne_zero_of_lt hNj)]
    · have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
      have hbase := (tendsto_pow_const_mul_const_pow_of_lt_one j hμ_pos.le hμ).const_mul
        (‖μ‖ ^ j)⁻¹
      rw [mul_zero] at hbase
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbase
      filter_upwards [eventually_ge_atTop j] with N hNj
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      have hchoose : (N.choose j : ℝ) ≤ (N : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow N j
      have hj_ne : ‖μ‖ ^ j ≠ 0 := pow_ne_zero j hμ_pos.ne'
      have hpow_sub : ‖μ‖ ^ (N - j) = (‖μ‖ ^ j)⁻¹ * ‖μ‖ ^ N := by
        rw [← inv_mul_cancel_left₀ hj_ne (‖μ‖ ^ (N - j)), ← pow_add, Nat.add_sub_of_le hNj]
      rw [hpow_sub]
      calc (N.choose j : ℝ) * ((‖μ‖ ^ j)⁻¹ * ‖μ‖ ^ N)
          ≤ (N : ℝ) ^ j * ((‖μ‖ ^ j)⁻¹ * ‖μ‖ ^ N) :=
            mul_le_mul_of_nonneg_right hchoose (by positivity)
        _ = (‖μ‖ ^ j)⁻¹ * ((N : ℝ) ^ j * ‖μ‖ ^ N) := by ring
  refine hsum_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hNk
  exact (hformula N hNk).symm

/-- **Quadratic Hermitian Stein comparison positivity**: if every eigenvalue of `A` lies in the
closed unit disk (`‖lam‖ ≤ 1`), `Q₁ ≥ 0`, `X` is Hermitian,
`hermitianSteinMap A X ≥ (X * A)ᴴ * Q₁ * (X * A)`, and for every unit-circle eigenvalue
`lam ∈ spectrum ℂ A` (`‖lam‖ = 1`) we have
`maxGenEigenspace Aᴴ.mulVecLin (star lam) ⊓ ker Q₁.mulVecLin = ⊥`, then `X` is positive
semidefinite. -/
theorem posSemidef_of_hermitianSteinMap_ge_conj_gram {A Q₁ X : Matrix n n ℂ}
    (hspec : ∀ lam ∈ spectrum ℂ A, ‖lam‖ ≤ 1)
    (hQ₁ : Q₁.PosSemidef) (hX : X.IsHermitian)
    (hstein : (hermitianSteinMap A X - (X * A)ᴴ * Q₁ * (X * A)).PosSemidef)
    (hunit : ∀ lam ∈ spectrum ℂ A, ‖lam‖ = 1 →
      Module.End.maxGenEigenspace Aᴴ.mulVecLin (star lam) ⊓ LinearMap.ker Q₁.mulVecLin = ⊥) :
    X.PosSemidef := by
  let P₁ : Submodule ℂ (n → ℂ) := LinearMap.ker X.mulVecLin
  let P₂ : Submodule ℂ (n → ℂ) :=
    { carrier := {w | Tendsto (fun N : ℕ ↦ (A ^ N) *ᵥ w) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by simpa [mulVec_add] using ha.add hb
      smul_mem' := fun c {a} ha ↦ by simpa [mulVec_smul] using ha.const_smul c }
  have hsup_top : P₁ ⊔ P₂ = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top A.mulVecLin]
    refine iSup_le fun μ v hv ↦ ?_
    by_cases hnorm1 : ‖μ‖ = 1
    · refine Submodule.mem_sup_left ?_
      simpa [P₁, LinearMap.mem_ker] using
        mulVec_eq_zero_of_mem_maxGenEigenspace_unit_circle hQ₁ hX hstein hunit hnorm1 hv
    · refine Submodule.mem_sup_right ?_
      by_cases hv0 : v = 0
      · simp [P₂, hv0]
      · have hμ_lt : ‖μ‖ < 1 := lt_of_le_of_ne
          (hspec μ (mem_spectrum_of_mem_maxGenEigenspace_ne_zero hv hv0)) hnorm1
        exact tendsto_pow_mulVec_zero_of_mem_maxGenEigenspace_lt_one hμ_lt hv
  have hSA_psd : (hermitianSteinMap A X).PosSemidef := by
    have hadd : hermitianSteinMap A X =
        (X * A)ᴴ * Q₁ * (X * A) + (hermitianSteinMap A X - (X * A)ᴴ * Q₁ * (X * A)) := by abel
    exact hadd ▸ (hQ₁.conjTranspose_mul_mul_same (X * A)).add hstein
  refine PosSemidef.of_dotProduct_mulVec_nonneg hX fun x ↦ ?_
  have hx_sup : x ∈ P₁ ⊔ P₂ := by rw [hsup_top]; trivial
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx_sup
  have hXx₁ : X *ᵥ x₁ = 0 := by simpa [P₁, LinearMap.mem_ker] using hx₁
  have hquad_red : star (x₁ + x₂) ⬝ᵥ (X *ᵥ (x₁ + x₂)) = star x₂ ⬝ᵥ (X *ᵥ x₂) := by
    have hcross : star x₁ ⬝ᵥ (X *ᵥ x₂) = 0 := by
      rw [show star x₁ ⬝ᵥ (X *ᵥ x₂) = star (X *ᵥ x₁) ⬝ᵥ x₂ by
        rw [star_mulVec, dotProduct_mulVec, hX.eq], hXx₁, star_zero, zero_dotProduct]
    rw [mulVec_add, hXx₁, zero_add, star_add, add_dotProduct, hcross, zero_add]
  rw [hquad_red]
  have hre_nonneg : 0 ≤ (star x₂ ⬝ᵥ (X *ᵥ x₂)).re := by
    have hcont_quad : Continuous (fun y : n → ℂ ↦ star y ⬝ᵥ (X *ᵥ y)) := by fun_prop
    have hquad_zero :
        Tendsto (fun N : ℕ ↦ star ((A ^ N) *ᵥ x₂) ⬝ᵥ (X *ᵥ ((A ^ N) *ᵥ x₂))) atTop (𝓝 0) := by
      have h0 : star (0 : n → ℂ) ⬝ᵥ (X *ᵥ 0) = 0 := by simp
      have hcomp := (hcont_quad.tendsto 0).comp hx₂
      rwa [h0] at hcomp
    have htail :
        Tendsto
          (fun N : ℕ ↦ (star x₂ ⬝ᵥ (X *ᵥ x₂) -
            star ((A ^ N) *ᵥ x₂) ⬝ᵥ (X *ᵥ ((A ^ N) *ᵥ x₂))).re)
          atTop (𝓝 (star x₂ ⬝ᵥ (X *ᵥ x₂)).re) := by
      have hdiff := (tendsto_const_nhds (x := star x₂ ⬝ᵥ (X *ᵥ x₂))).sub hquad_zero
      rw [sub_zero] at hdiff
      exact (Complex.continuous_re.tendsto _).comp hdiff
    refine ge_of_tendsto' htail fun N ↦ ?_
    rw [← sum_star_dotProduct_hermitianSteinMap_pow_mulVec A X x₂ N, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ ↦ hSA_psd.re_dotProduct_nonneg ((A ^ k) *ᵥ x₂)
  have him_zero : (star x₂ ⬝ᵥ (X *ᵥ x₂)).im = 0 := by
    have hself_star : star (star x₂ ⬝ᵥ (X *ᵥ x₂)) = star x₂ ⬝ᵥ (X *ᵥ x₂) := by
      conv_lhs =>
        rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec (star x₂) Xᴴ x₂, hX.eq]
    exact Complex.conj_eq_iff_im.mp hself_star
  exact Complex.nonneg_iff.mpr ⟨hre_nonneg, him_zero.symm⟩

end SemidefiniteSteinCriteria

/-! ### Explicit two-dimensional complex witnesses -/

section FinTwoWitnesses

/-- Concrete two-dimensional complex positive and negative witnesses for
`Matrix.IsComplexSchurStable`: `(Complex.I / 2) • 1` is complex Schur stable, whereas the unitary
matrix `Complex.I • 1` is not. -/
theorem isComplexSchurStable_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I / 2 : ℂ) • 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • 1
    A₁.IsComplexSchurStable ∧ ¬ A₂.IsComplexSchurStable := by
  intro A₁ A₂
  refine ⟨isComplexSchurStable_smul_one ?_, fun hA ↦ ?_⟩
  · rw [norm_div, Complex.norm_I, Complex.norm_ofNat]; norm_num
  · have hspec := isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA Complex.I
    have hmem : Complex.I ∈ spectrum ℂ A₂ := by
      refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![1, 0], ?_, ?_⟩
      · intro h0
        have := congr_fun h0 0
        norm_num at this
      · rw [smul_mulVec, one_mulVec]
    have hlt := hspec hmem
    rw [Complex.norm_I] at hlt
    linarith

/-- Concrete two-dimensional complex witness jointly inhabiting all hypotheses of
`posSemidef_of_hermitianSteinMap_ge_conj_gram` with both a unit-circle eigenvalue `Complex.I` and
an interior eigenvalue `1 / 2`: `A = diagonal ![Complex.I, 1 / 2]`, `Q₁ = 1`, and
`X = diagonal ![0, 1]`. -/
theorem unit_circle_posSemidef_hermitianSteinMap_ge_conj_gram_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, (1 / 2 : ℂ)]
    let Q₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]
    ¬ A.IsComplexSchurStable ∧
    Complex.I ∈ spectrum ℂ A ∧
    (1 / 2 : ℂ) ∈ spectrum ℂ A ∧
    (∀ lam ∈ spectrum ℂ A, ‖lam‖ ≤ 1) ∧
    Q₁.PosSemidef ∧
    X.IsHermitian ∧
    (hermitianSteinMap A X - (X * A)ᴴ * Q₁ * (X * A)).PosSemidef ∧
    (∀ lam ∈ spectrum ℂ A, ‖lam‖ = 1 →
      Module.End.maxGenEigenspace Aᴴ.mulVecLin (star lam) ⊓ LinearMap.ker Q₁.mulVecLin = ⊥) ∧
    X.PosSemidef := by
  intro A Q₁ X
  have hmemI : Complex.I ∈ spectrum ℂ A := by rw [spectrum_diagonal]; exact ⟨0, rfl⟩
  have hmemHalf : (1 / 2 : ℂ) ∈ spectrum ℂ A := by rw [spectrum_diagonal]; exact ⟨1, rfl⟩
  have hnot_schur : ¬ A.IsComplexSchurStable := by
    intro hA
    have hlt := isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA Complex.I hmemI
    rw [Complex.norm_I] at hlt
    linarith
  have hspec : ∀ lam ∈ spectrum ℂ A, ‖lam‖ ≤ 1 := by
    intro lam hlam
    rw [spectrum_diagonal] at hlam
    rcases hlam with ⟨i, rfl⟩
    fin_cases i <;> simp
    norm_num
  have hQ₁ : Q₁.PosSemidef := PosSemidef.one
  have hX_her : X.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hstein : (hermitianSteinMap A X - (X * A)ᴴ * Q₁ * (X * A)).PosSemidef := by
    have heq : hermitianSteinMap A X - (X * A)ᴴ * Q₁ * (X * A) = (1 / 2 : ℝ) • (X * Xᴴ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Q₁, X, hermitianSteinMap_apply, diagonal_mul_diagonal, diagonal_conjTranspose,
          map_ofNat]
      norm_num
    rw [heq]
    exact (posSemidef_self_mul_conjTranspose X).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hunit : ∀ lam ∈ spectrum ℂ A, ‖lam‖ = 1 →
      Module.End.maxGenEigenspace Aᴴ.mulVecLin (star lam) ⊓ LinearMap.ker Q₁.mulVecLin = ⊥ := by
    intro _ _ _
    have hker : LinearMap.ker Q₁.mulVecLin = ⊥ := by ext v; simp [Q₁]
    rw [hker, inf_bot_eq]
  exact ⟨hnot_schur, hmemI, hmemHalf, hspec, hQ₁, hX_her, hstein, hunit,
    posSemidef_of_hermitianSteinMap_ge_conj_gram hspec hQ₁ hX_her hstein hunit⟩

end FinTwoWitnesses

end Matrix
