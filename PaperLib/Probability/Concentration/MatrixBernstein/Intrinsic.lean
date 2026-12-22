module

public import PaperLib.Analysis.Matrix.LiebConcavity
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Intrinsic-Dimension Matrix Bernstein Inequalities

For real square matrices `Matrix d d ℝ` under `Matrix.Norms.L2Operator` and `MatrixOrder`:

1. **Largest eigenvalue (`lambdaMax`) & intrinsic dimension (`intrinsicDim`)**: `lambdaMax` via
   `IsHermitian.eigenvalues₀`, Loewner domination `A ≤ t • 1`, PSD norm, and
   `‖A‖ = max A.lambdaMax (-A).lambdaMax`; `intrinsicDim V = V.trace / ‖V‖` with scale
   invariance and `1 ≤ V.intrinsicDim ≤ Fintype.card d` for nonzero `V.PosSemidef`.
2. **Intrinsic trace-exp bound**: `(exp (c • V) - 1).trace ≤ V.intrinsicDim * (exp (c * ‖V‖) - 1)`.
3. **Iterated Lieb concavity & Tropp master MGF bound**: inductive Fubini/Lieb bound for sums of
   independent bounded symmetric random matrices and its centered intrinsic corollary.
4. **Sharp scalar Markov ratio & independent intrinsic Matrix Bernstein**: via
   `exp u * (exp u - 1) ≤ 2 * (exp (2 * u) - 1 - 2 * u)` (`2 / 5 ≤ u`), abstract centered-MGF
   tail bound, one-sided `lambdaMax` (`2 * intrinsicDim`), and two-sided norm (`4 * intrinsicDim`).
5. **Without-replacement Matrix Bernstein**: Hoeffding–Gross–Nesme MGF comparison and sharp
   one-sided (`2 * intrinsicDim`) and two-sided (`4 * intrinsicDim`) bounds via an internal
   canonical i.i.d. uniform product space.
6. **Witnesses**: rank-1 `2 × 2` (`intrinsicDim = 1`), Rademacher permutation witness (`1 / 2`),
   and sharpness at `(V = 0, s = 0)` on `Fin 2`.

## Main declarations

* `Matrix.lambdaMax`, `lambdaMax_def`, `IsHermitian.lambdaMax_eq_eigenvalues₀`,
  `lambdaMax_of_not_isHermitian`, `lambdaMax_empty`, `lambdaMax_zero`, `lambdaMax_one`,
  `IsHermitian.le_lambdaMax_eigenvalues`, `IsHermitian.exists_eigenvalues_eq_lambdaMax`,
  `IsHermitian.lambdaMax_le_iff_le_smul_one`, `IsSymm.lambdaMax_le_iff_le_smul_one`,
  `IsSymm.lambdaMax_smul`, `PosSemidef.lambdaMax_eq_norm`, `PosSemidef.lambdaMax_nonneg`,
  `IsSymm.l2_opNorm_eq_max_lambdaMax`, `IsSymm.lambdaMax_le_norm`, `IsSymm.norm_le_iff_lambdaMax_le`
* `Matrix.intrinsicDim`, `intrinsicDim_def`, `intrinsicDim_zero`, `intrinsicDim_empty`,
  `intrinsicDim_smul_of_pos`, `intrinsicDim_one`, `PosSemidef.intrinsicDim_nonneg`,
  `PosSemidef.one_le_intrinsicDim_of_ne_zero`, `PosSemidef.intrinsicDim_le_card`,
  `PosSemidef.trace_exp_smul_sub_one_le`
* `Matrix.integral_trace_exp_add_sum_le`, `Matrix.integral_trace_exp_sum_sub_one_le`,
  `Matrix.integral_trace_exp_sum_sub_one_le_intrinsicDim`
* `Matrix.exp_mul_exp_sub_one_le_two_mul_exp_two_mul`,
  `Matrix.probReal_lambdaMax_ge_le_of_trace_exp_mgf`,
  `Matrix.intrinsic_matrix_bernstein_lambdaMax`, `Matrix.intrinsic_matrix_bernstein_norm`
* `Matrix.integral_trace_exp_sum_sub_one_withoutReplacement_le`,
  `Matrix.probReal_lambdaMax_sum_withoutReplacement_ge_le`,
  `Matrix.probReal_norm_sum_withoutReplacement_ge_le`
* `Matrix.intrinsicDim_witness_rank_one_fin_two`,
  `Matrix.withoutReplacement_matrix_bernstein_witness_fin_two`,
  `Matrix.not_matrix_bernstein_of_zero_variance_zero_threshold`

## Source correspondence

* J. A. Tropp (2015), *An Introduction to Matrix Concentration Inequalities*, Foundations and
  Trends in Machine Learning 8(1–2), 1–230.
* D. Gross and V. Nesme (2010), *Note on sampling without replacing from a finite collection of
  matrices*, arXiv:1001.2738.
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

private lemma isSymm_finsetSum {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [IsSymm]
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma isSymm_sum_ae {d ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix d d ℝ} (s : Finset ι) (hZs : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, Z i ω).IsSymm := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZs] with ω hω; exact isSymm_finsetSum hω

private lemma sum_perm_apply_eq_zero {d : Type*} {n : ℕ} (hn : 0 < n) (X : Fin n → Matrix d d ℝ)
    (hsum : ∑ j : Fin n, X j = 0) (x : Fin n) : ∑ p : Equiv.Perm (Fin n), X (p x) = 0 := by
  have hconst (k : Fin n) :
      ∑ p : Equiv.Perm (Fin n), X (p k) = ∑ p : Equiv.Perm (Fin n), X (p x) :=
    (sum_congr rfl fun p _ ↦ by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]).trans
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap x k)) (fun p ↦ X (p x)))
  have hmul : (n : ℝ) • ∑ p : Equiv.Perm (Fin n), X (p x) = 0 := by
    calc (n : ℝ) • ∑ p : Equiv.Perm (Fin n), X (p x)
        = ∑ _k : Fin n, ∑ p : Equiv.Perm (Fin n), X (p x) := by
            rw [sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
      _ = ∑ k : Fin n, ∑ p : Equiv.Perm (Fin n), X (p k) := sum_congr rfl fun k _ ↦ (hconst k).symm
      _ = ∑ _p : Equiv.Perm (Fin n), ∑ j : Fin n, X j := by
            rw [sum_comm]; exact sum_congr rfl fun p _ ↦ Equiv.sum_comp p X
      _ = 0 := by simp [hsum]
  exact (smul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

private lemma aemeasurable_finsetSum {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hZm a).add ih

private lemma continuous_trace_local {d : Type*} [Fintype d] :
    Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
  change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop

private lemma posSemidef_trace_nonneg {d : Type*} [Fintype d] {V : Matrix d d ℝ}
    (hV : V.PosSemidef) : 0 ≤ V.trace := by
  classical
  rw [hV.isHermitian.trace_eq_sum_eigenvalues]
  exact sum_nonneg fun i _ ↦ hV.eigenvalues_nonneg i

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ### 1. Largest Eigenvalue and Intrinsic Dimension -/

/-- Largest real eigenvalue of `A : Matrix d d ℝ` (`eigenvalues₀ 0` if nonempty Hermitian,
else `0`). -/
def lambdaMax (A : Matrix d d ℝ) : ℝ :=
  if h : 0 < Fintype.card d then
    @dite ℝ A.IsHermitian (Classical.propDecidable _) (fun hA ↦ hA.eigenvalues₀ ⟨0, h⟩) (fun _ ↦ 0)
  else 0

/-- Definitional unfolding of `Matrix.lambdaMax`. -/
lemma lambdaMax_def (A : Matrix d d ℝ) [Decidable A.IsHermitian] :
    A.lambdaMax = if h : 0 < Fintype.card d then
      if hA : A.IsHermitian then hA.eigenvalues₀ ⟨0, h⟩ else 0 else 0 := by
  unfold lambdaMax; split_ifs <;> rfl

/-- On nonempty `d`, `lambdaMax` of Hermitian `A` is `hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
lemma IsHermitian.lambdaMax_eq_eigenvalues₀ [Nonempty d] {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    A.lambdaMax = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  classical
  simp only [lambdaMax_def, Fintype.card_pos, hA, ↓reduceDIte]

/-- For a non-Hermitian matrix, `lambdaMax` defaults to `0`. -/
lemma lambdaMax_of_not_isHermitian {A : Matrix d d ℝ} (hA : ¬ A.IsHermitian) : A.lambdaMax = 0 := by
  classical
  simp only [lambdaMax_def, hA, ↓reduceDIte, dite_eq_ite, ite_self]

@[simp, grind =]
lemma lambdaMax_empty [IsEmpty d] (A : Matrix d d ℝ) : A.lambdaMax = 0 := by
  classical
  simp [lambdaMax_def]

@[simp, grind =]
lemma lambdaMax_zero : (0 : Matrix d d ℝ).lambdaMax = 0 := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd; have hZ : (0 : Matrix d d ℝ).IsHermitian := isHermitian_zero
    rw [hZ.lambdaMax_eq_eigenvalues₀]
    simpa only [IsHermitian.eigenvalues_apply_equivOfCardEq, Pi.zero_apply] using
      congrFun (hZ.eigenvalues_eq_zero_iff.mpr rfl)
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d)) ⟨0, Fintype.card_pos⟩)
  · have : IsEmpty d := not_nonempty_iff.mp hd; exact lambdaMax_empty _

/-- Every eigenvalue of a real Hermitian matrix is at most `A.lambdaMax`. -/
lemma IsHermitian.le_lambdaMax_eigenvalues {A : Matrix d d ℝ} (hA : A.IsHermitian) (i : d) :
    hA.eigenvalues i ≤ A.lambdaMax := by
  have : Nonempty d := ⟨i⟩; rw [hA.lambdaMax_eq_eigenvalues₀]
  exact hA.eigenvalues₀_antitone (Fin.zero_le _)

/-- On a nonempty index type, some eigenvalue of a real Hermitian matrix attains `A.lambdaMax`. -/
lemma IsHermitian.exists_eigenvalues_eq_lambdaMax [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) : ∃ i : d, hA.eigenvalues i = A.lambdaMax :=
  ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d)) ⟨0, Fintype.card_pos⟩,
    by rw [hA.eigenvalues_apply_equivOfCardEq, hA.lambdaMax_eq_eigenvalues₀]⟩

private lemma IsHermitian.eigenvalues_le_of_le_smul_one {A : Matrix d d ℝ} (hA : A.IsHermitian)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {t : ℝ} (hle : s • A ≤ t • (1 : Matrix d d ℝ)) (i : d) :
    s * hA.eigenvalues i ≤ t := by
  have hnorm : star (WithLp.ofLp (hA.eigenvectorBasis i)) ⬝ᵥ
      WithLp.ofLp (hA.eigenvectorBasis i) = 1 := by
    have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hA.eigenvectorBasis i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, hA.eigenvectorBasis.norm_eq_one i] at hi
    simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, dotProduct_comm] using hi
  have heig : A *ᵥ WithLp.ofLp (hA.eigenvectorBasis i) =
      hA.eigenvalues i • WithLp.ofLp (hA.eigenvectorBasis i) := by
    simpa only [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (WithLp.ofLp (hA.eigenvectorBasis i))
  simp only [RCLike.re_to_real, sub_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hnorm, mul_one, sub_nonneg] at hq
  rcases hs with rfl | rfl <;> linarith

/-- On nonempty `d`, a Hermitian matrix satisfies `A.lambdaMax ≤ t` iff `A ≤ t • 1`. -/
theorem IsHermitian.lambdaMax_le_iff_le_smul_one [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) (t : ℝ) : A.lambdaMax ≤ t ↔ A ≤ t • (1 : Matrix d d ℝ) := by
  refine ⟨fun ht ↦ ?_, fun hle ↦ ?_⟩
  · rw [show A = cfc (fun x : ℝ ↦ x) A from (cfc_id' ℝ A hA.isSelfAdjoint).symm,
      show t • (1 : Matrix d d ℝ) = cfc (fun _ : ℝ ↦ t) A by
        rw [cfc_const t A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
    refine cfc_mono (fun x hx ↦ ?_) (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
    exact (hA.le_lambdaMax_eigenvalues i).trans ht
  · obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq_lambdaMax
    simpa only [one_mul, hi] using
      hA.eigenvalues_le_of_le_smul_one (s := 1) (Or.inl rfl) (by rwa [one_smul]) i

/-- Real symmetric specialization of `IsHermitian.lambdaMax_le_iff_le_smul_one`. -/
theorem IsSymm.lambdaMax_le_iff_le_smul_one [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) (t : ℝ) : A.lambdaMax ≤ t ↔ A ≤ t • (1 : Matrix d d ℝ) :=
  (isHermitian_iff_isSymm.mpr hA).lambdaMax_le_iff_le_smul_one t

/-- Nonnegative scalar multiplication scales `lambdaMax` linearly on symmetric matrices. -/
theorem IsSymm.lambdaMax_smul {A : Matrix d d ℝ} (hA : A.IsSymm) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).lambdaMax = c * A.lambdaMax := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    rcases hc.eq_or_lt with rfl | hcpos
    · simp
    · have hcA := hA.smul c
      refine le_antisymm ?_ ?_
      · rw [hcA.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
        simpa only [smul_sub, smul_smul] using
          (Matrix.le_iff.mp ((hA.lambdaMax_le_iff_le_smul_one _).mp le_rfl)).smul hcpos.le
      · rw [mul_comm, ← le_div_iff₀ hcpos, hA.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
        simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul, div_eq_inv_mul] using
          (Matrix.le_iff.mp ((hcA.lambdaMax_le_iff_le_smul_one _).mp le_rfl)).smul
            (inv_nonneg.mpr hcpos.le)
  · have : IsEmpty d := not_nonempty_iff.mp hd; simp

/-- For a positive-semidefinite real matrix, `lambdaMax` equals the Euclidean operator norm. -/
theorem PosSemidef.lambdaMax_eq_norm {A : Matrix d d ℝ} (hA : A.PosSemidef) :
    A.lambdaMax = ‖A‖ := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    rw [hA.isHermitian.lambdaMax_eq_eigenvalues₀, hA.l2_opNorm_eq_eigenvalues₀_zero]
  · have : IsEmpty d := not_nonempty_iff.mp hd; have h0 : A = 0 := Subsingleton.elim _ _; simp [h0]

/-- The largest eigenvalue of a positive-semidefinite real matrix is nonnegative. -/
lemma PosSemidef.lambdaMax_nonneg {A : Matrix d d ℝ} (hA : A.PosSemidef) : 0 ≤ A.lambdaMax :=
  hA.lambdaMax_eq_norm.symm ▸ norm_nonneg A

@[simp, grind =]
lemma lambdaMax_one [Nonempty d] : (1 : Matrix d d ℝ).lambdaMax = 1 := by
  rw [PosDef.one.posSemidef.lambdaMax_eq_norm, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simp

/-- For real symmetric `A`, `‖A‖ = max A.lambdaMax (-A).lambdaMax` (including empty `d`). -/
theorem IsSymm.l2_opNorm_eq_max_lambdaMax {A : Matrix d d ℝ} (hA : A.IsSymm) :
    ‖A‖ = max A.lambdaMax (-A).lambdaMax := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd; have hH := isHermitian_iff_isSymm.mpr hA
    have hle_norm {M : Matrix d d ℝ} (hM : M.IsHermitian) : M.lambdaMax ≤ ‖M‖ := by
      obtain ⟨i, hi⟩ := hM.exists_eigenvalues_eq_lambdaMax
      rw [← hi, hM.l2_opNorm_eq_norm_eigenvalues]
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm hM.eigenvalues i)
    have hneg_eig (i : d) : -hH.eigenvalues i ≤ (-A).lambdaMax := by
      have hle : (-1 : ℝ) • A ≤ (-A).lambdaMax • (1 : Matrix d d ℝ) := by
        simpa only [neg_smul, one_smul] using (hA.neg.lambdaMax_le_iff_le_smul_one _).mp le_rfl
      simpa only [neg_one_mul] using hH.eigenvalues_le_of_le_smul_one (Or.inr rfl) hle i
    have hnn : 0 ≤ max A.lambdaMax (-A).lambdaMax := by
      obtain ⟨i⟩ := hd
      linarith [hH.le_lambdaMax_eigenvalues i, hneg_eig i,
        le_max_left A.lambdaMax (-A).lambdaMax, le_max_right A.lambdaMax (-A).lambdaMax]
    refine le_antisymm (by
      rw [hH.l2_opNorm_eq_norm_eigenvalues]
      exact (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hneg_eig i, le_max_right A.lambdaMax (-A).lambdaMax],
          (hH.le_lambdaMax_eigenvalues i).trans (le_max_left _ _)⟩)
      (max_le (hle_norm hH) (by simpa only [norm_neg] using hle_norm hH.neg))
  · have : IsEmpty d := not_nonempty_iff.mp hd; have h0 : A = 0 := Subsingleton.elim _ _; simp [h0]

/-- The largest eigenvalue of a real symmetric matrix is bounded above by its operator norm. -/
lemma IsSymm.lambdaMax_le_norm {A : Matrix d d ℝ} (hA : A.IsSymm) : A.lambdaMax ≤ ‖A‖ :=
  hA.l2_opNorm_eq_max_lambdaMax.symm ▸ le_max_left _ _

/-- For real symmetric `A`, `‖A‖ ≤ t` iff both `A.lambdaMax ≤ t` and `(-A).lambdaMax ≤ t`. -/
theorem IsSymm.norm_le_iff_lambdaMax_le {A : Matrix d d ℝ} (hA : A.IsSymm) (t : ℝ) :
    ‖A‖ ≤ t ↔ A.lambdaMax ≤ t ∧ (-A).lambdaMax ≤ t := by
  rw [hA.l2_opNorm_eq_max_lambdaMax, max_le_iff]

/-- **Intrinsic dimension** `V.trace / ‖V‖` of `V : Matrix d d ℝ` under `Matrix.Norms.L2Operator`
(`0` at `V = 0` by totalized real division). -/
def intrinsicDim (V : Matrix d d ℝ) : ℝ := V.trace / ‖V‖

/-- Definitional unfolding of `Matrix.intrinsicDim`. -/
lemma intrinsicDim_def (V : Matrix d d ℝ) : V.intrinsicDim = V.trace / ‖V‖ := by rfl

@[simp, grind =]
lemma intrinsicDim_zero : (0 : Matrix d d ℝ).intrinsicDim = 0 := by simp [intrinsicDim]

@[simp, grind =]
lemma intrinsicDim_empty [IsEmpty d] (V : Matrix d d ℝ) : V.intrinsicDim = 0 := by
  simp [Subsingleton.elim V 0]

/-- Positive scalar multiplication leaves the intrinsic dimension invariant. -/
lemma intrinsicDim_smul_of_pos (V : Matrix d d ℝ) {c : ℝ} (hc : 0 < c) :
    (c • V).intrinsicDim = V.intrinsicDim := by
  simp only [intrinsicDim, trace_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hc.le]
  exact mul_div_mul_left _ _ hc.ne'

@[simp, grind =]
lemma intrinsicDim_one [Nonempty d] : (1 : Matrix d d ℝ).intrinsicDim = (Fintype.card d : ℝ) := by
  simp [intrinsicDim, ← PosDef.one.posSemidef.lambdaMax_eq_norm]

/-- The intrinsic dimension of a positive-semidefinite real matrix is nonnegative. -/
lemma PosSemidef.intrinsicDim_nonneg {V : Matrix d d ℝ} (hV : V.PosSemidef) :
    0 ≤ V.intrinsicDim := div_nonneg (posSemidef_trace_nonneg hV) (norm_nonneg V)

/-- Every nonzero positive-semidefinite real matrix has intrinsic dimension at least `1`. -/
theorem PosSemidef.one_le_intrinsicDim_of_ne_zero {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV0 : V ≠ 0) : 1 ≤ V.intrinsicDim := by
  have : Nonempty d := by
    by_contra h; have : IsEmpty d := not_nonempty_iff.mp h; exact hV0 (Subsingleton.elim _ _)
  rw [intrinsicDim, one_le_div (norm_pos_iff.mpr hV0), hV.isHermitian.trace_eq_sum_eigenvalues]
  obtain ⟨i, hi⟩ := hV.isHermitian.exists_eigenvalues_eq_lambdaMax
  rw [← hV.lambdaMax_eq_norm, ← hi]
  exact single_le_sum (fun j _ ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hV.eigenvalues_nonneg j) (mem_univ i)

/-- The intrinsic dimension of any positive-semidefinite matrix is at most `Fintype.card d`. -/
theorem PosSemidef.intrinsicDim_le_card {V : Matrix d d ℝ} (hV : V.PosSemidef) :
    V.intrinsicDim ≤ (Fintype.card d : ℝ) := by
  by_cases hV0 : V = 0
  · subst hV0; simp
  · rw [intrinsicDim, div_le_iff₀ (norm_pos_iff.mpr hV0)]
    have htr := norm_trace_le_card_mul_l2_opNorm V
    rwa [Real.norm_eq_abs, abs_of_nonneg (posSemidef_trace_nonneg hV)] at htr

/-! ### 2. Intrinsic-Dimension Trace-Exponential Bound -/

private lemma cfc_real_exp_eq_exp_local {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma trace_exp_sub_one_eq_sum {A : Matrix d d ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (exp (c • A) - 1).trace = ∑ i : d, (Real.exp (c * hA.eigenvalues i) - 1) := by
  have hcA : (c • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [trace_sub, ← cfc_real_exp_eq_exp_local hcA,
    ← cfc_comp_smul c Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc,
    trace_one, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]; rfl

/-- **Intrinsic-dimension trace-exponential bound**: for every positive-semidefinite real matrix
`V` and every `c : ℝ`, `(exp (c • V) - 1).trace ≤ V.intrinsicDim * (exp (c * ‖V‖) - 1)`. -/
theorem PosSemidef.trace_exp_smul_sub_one_le {V : Matrix d d ℝ} (hV : V.PosSemidef) (c : ℝ) :
    (exp (c • V) - 1).trace ≤ V.intrinsicDim * (Real.exp (c * ‖V‖) - 1) := by
  by_cases hV0 : V = 0
  · subst hV0; simp [exp_zero]
  · have hMpos : 0 < ‖V‖ := norm_pos_iff.mpr hV0
    rw [trace_exp_sub_one_eq_sum hV.isHermitian c, intrinsicDim,
      hV.isHermitian.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq, sum_div, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    set lam := hV.isHermitian.eigenvalues i; set t := lam / ‖V‖
    have hlamM : lam ≤ ‖V‖ := by
      rw [← hV.lambdaMax_eq_norm]; exact hV.isHermitian.le_lambdaMax_eigenvalues i
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (c * ‖V‖))
      (sub_nonneg.mpr ((div_le_one hMpos).mpr hlamM))
      (div_nonneg (hV.eigenvalues_nonneg i) hMpos.le) (by ring)
    rw [show (1 - t) • (0 : ℝ) + t • (c * ‖V‖) = c * lam by
      simp only [smul_eq_mul, mul_zero, zero_add, t]; field_simp [hMpos.ne'],
      Real.exp_zero] at hconv
    simp only [smul_eq_mul, mul_one] at hconv; linarith

/-! ### 3. Iterated Lieb Concavity and Tropp Master MGF Bound -/

private lemma continuous_exp_real_local : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_symm {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA; rw [← cfc_real_exp_eq_exp_local hH]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

private lemma isSymm_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ) (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) :
    (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ; rw [hT]; exact integral_congr_ae hf_symm

private lemma integral_mono_loewner_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Matrix d d ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ᵐ ω ∂μ, (g ω - f ω).PosSemidef := by
    filter_upwards [hfg] with ω hω; exact Matrix.le_iff.mp hω
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (isSymm_integral
    (hg.sub hf) (by filter_upwards [hpsd] with ω hω; exact isHermitian_iff_isSymm.mp hω.1)))
    fun v ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hL : star v ⬝ᵥ (∫ ω, (g ω - f ω) ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ (g ω - f ω) *ᵥ v) ∂μ :=
    (L.integral_comp_comm (hg.sub hf)).symm
  rw [hL]
  exact integral_nonneg_of_ae (by filter_upwards [hpsd] with ω hω; exact hω.re_dotProduct_nonneg v)

private lemma integrable_trace_exp_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Matrix d d ℝ} (hH : H.IsSymm)
    {Y : Ω → Matrix d d ℝ} (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {r : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ r) : Integrable (fun ω ↦ (exp (H + Y ω)).trace) μ := by
  have hc : Continuous fun M : Matrix d d ℝ ↦ (exp (H + M)).trace :=
    (continuous_trace_local (d := d)).comp
      ((continuous_exp_real_local (d := d)).comp (continuous_const.add continuous_id))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (‖H‖ + r)) ?_
  filter_upwards [hYs, hYb] with ω hs hb
  exact (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_exp_le_of_symm (hH.add hs) (by linarith [norm_add_le H (Y ω), hb])) (Nat.cast_nonneg _))

private lemma norm_sum_le_ae {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix d d ℝ} {b : ℝ} (s : Finset ι)
    (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * b := by
  classical
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZb] with ω hω
  exact (norm_sum_le s fun i ↦ Z i ω).trans ((sum_le_sum fun i hi ↦ hω i hi).trans (by simp))

section IndependentSums
variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ι → Ω → Matrix d d ℝ}

/-- **Iterated Lieb concavity inequality (Tropp master MGF bound)**: for independent bounded
symmetric `Z i` (`i ∈ s`) and symmetric `H`, bounds `∫ (exp (H + ∑ Z_i)).trace` by
`(exp (H + ∑ cfc Real.log (∫ exp (Z_i)))).trace`. -/
theorem integral_trace_exp_add_sum_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ}
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {H : Matrix d d ℝ} (hH : H.IsSymm) :
    ∫ ω, (exp (H + ∑ i ∈ s, Z i ω)).trace ∂μ ≤
      (exp (H + ∑ i ∈ s, cfc Real.log (∫ ω, exp (Z i ω) ∂μ))).trace := by
  classical
  induction s using Finset.induction generalizing H with
  | empty => simp
  | @insert a s' ha ih =>
    have hZa_s := hZ_symm a (mem_insert_self a s'); have hZa_b := hZ_bdd a (mem_insert_self a s')
    have hZs' i hi := hZ_symm i (mem_insert_of_mem hi)
    have hZb' i hi := hZ_bdd i (mem_insert_of_mem hi)
    set Y : Ω → Matrix d d ℝ := fun ω ↦ ∑ i ∈ s', Z i ω
    have hYm := aemeasurable_finsetSum hZ_meas s'
    have hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm := isSymm_sum_ae s' hZs'
    have hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ (s'.card : ℝ) * b := norm_sum_le_ae s' hZb'
    have hpm := (show IndepFun Y (Z a) μ by
      simpa only [show (∑ j ∈ s', Z j) = Y from funext fun ω ↦ Finset.sum_apply ω s' Z] using
        hZ_ind.indepFun_finsetSum_of_notMem₀ hZ_meas ha).map_prod_eq_prod_map_map hYm (hZ_meas a)
    set F : Matrix d d ℝ × Matrix d d ℝ → ℝ := fun p ↦ (exp (H + p.2 + p.1)).trace
    have hFc : Continuous F := (continuous_trace_local (d := d)).comp
      ((continuous_exp_real_local (d := d)).comp ((continuous_const.add continuous_snd).add
        continuous_fst))
    have hFp : Integrable F ((μ.map Y).prod (μ.map (Z a))) := by
      rw [← hpm, integrable_map_measure hFc.aestronglyMeasurable (hYm.prodMk (hZ_meas a))]
      change Integrable (fun ω ↦ F (Y ω, Z a ω)) μ
      simp_rw [show ∀ ω, F (Y ω, Z a ω) = (exp (H + (Z a ω + Y ω))).trace from fun _ ↦ by
        dsimp only [F]; rw [add_assoc]]
      exact integrable_trace_exp_add hH ((hZ_meas a).add hYm)
        (by filter_upwards [hZa_s, hYs] with ω h1 h2; exact h1.add h2) (r := b + (s'.card : ℝ) * b)
        (by filter_upwards [hZa_b, hYb] with ω h1 h2; linarith [norm_add_le (Z a ω) (Y ω)])
    have hinner (y : Matrix d d ℝ) :
        ∫ z, F (y, z) ∂(μ.map (Z a)) = ∫ ω₂, (exp ((H + y) + Z a ω₂)).trace ∂μ := by
      have hc : Continuous fun z ↦ F (y, z) := hFc.comp (continuous_const.prodMk continuous_id)
      rw [integral_map (hZ_meas a) hc.aestronglyMeasurable]
      congr 1; ext ω₂; simp only [F, add_assoc, add_comm (Z a ω₂) y]
    set La : Matrix d d ℝ := cfc Real.log (∫ ω, exp (Z a ω) ∂μ)
    have hLa : La.IsSymm :=
      isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
    have hlhs : Integrable (fun ω₁ ↦ ∫ ω₂, (exp ((H + Y ω₁) + Z a ω₂)).trace ∂μ) μ := by
      have hy := hFp.integral_prod_left
      rw [integrable_map_measure hy.aestronglyMeasurable hYm] at hy
      exact hy.congr (Filter.Eventually.of_forall fun ω₁ ↦ hinner (Y ω₁))
    calc ∫ ω, (exp (H + ∑ i ∈ insert a s', Z i ω)).trace ∂μ
        = ∫ ω, F (Y ω, Z a ω) ∂μ := by congr 1; ext ω; simp only [F, Y, sum_insert ha, add_assoc]
      _ = ∫ y, (∫ z, F (y, z) ∂(μ.map (Z a))) ∂(μ.map Y) := by
            rw [← integral_map (hYm.prodMk (hZ_meas a)) hFc.aestronglyMeasurable, hpm,
              integral_prod F hFp]
      _ = ∫ ω₁, (∫ ω₂, (exp ((H + Y ω₁) + Z a ω₂)).trace ∂μ) ∂μ := by
            rw [integral_map hYm hFp.integral_prod_left.aestronglyMeasurable]
            congr 1; ext ω₁; exact hinner (Y ω₁)
      _ ≤ ∫ ω₁, (exp ((H + La) + Y ω₁)).trace ∂μ := by
            refine integral_mono_ae hlhs (integrable_trace_exp_add (hH.add hLa) hYm hYs hYb) ?_
            filter_upwards [hYs] with ω₁ hY₁
            simpa only [La, add_assoc, add_comm (Y ω₁) La] using
              integral_trace_exp_add_le_real (hH.add hY₁) (hZ_meas a) hZa_s hZa_b
      _ ≤ (exp ((H + La) + ∑ i ∈ s', cfc Real.log (∫ ω, exp (Z i ω) ∂μ))).trace :=
            ih hZs' hZb' (hH.add hLa)
      _ = (exp (H + ∑ i ∈ insert a s', cfc Real.log (∫ ω, exp (Z i ω) ∂μ))).trace := by
            rw [sum_insert ha, add_assoc]

/-- **Matrix Bernstein MGF bound for independent centered symmetric random matrices** (`0 ≤ θ`,
`θ * b < 3`, `∑ i ∈ s, ∫ (Z i) ^ 2 ≤ V`). -/
theorem integral_trace_exp_sum_sub_one_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ}
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ}
    (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {θ : ℝ} (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω) - 1).trace ∂μ ≤
      (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) • V) - 1).trace := by
  set g : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3)); set W : ι → Ω → Matrix d d ℝ := fun i ω ↦ θ • Z i ω
  have hW_ind := hZ_ind.comp (fun _ M ↦ θ • M) (fun _ ↦ measurable_const_smul θ)
  have hW_m i : AEMeasurable (W i) μ := (hZ_meas i).const_smul θ
  have hW_s i (hi : i ∈ s) : ∀ᵐ ω ∂μ, (W i ω).IsSymm := by
    filter_upwards [hZ_symm i hi] with ω hω; exact hω.smul θ
  have hW_b i (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ θ * b := by
    filter_upwards [hZ_bdd i hi] with ω hω
    simpa only [W, norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hω hθ
  have hmaster := integral_trace_exp_add_sum_le hW_ind hW_m hW_s hW_b isSymm_zero
  simp only [zero_add] at hmaster
  have hterm i (hi : i ∈ s) : cfc Real.log (∫ ω, exp (W i ω) ∂μ) ≤ g • ∫ ω, (Z i ω) ^ 2 ∂μ := by
    have hZsq : Integrable (fun ω ↦ (Z i ω) ^ 2) μ := Integrable.of_bound
      ((hZ_meas i).pow_const 2).aestronglyMeasurable (b ^ 2) (by
        filter_upwards [hZ_bdd i hi] with ω hω
        exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
    have hWi : Integrable (fun ω ↦ exp (W i ω)) μ := Integrable.of_bound
      ((continuous_exp_real_local (d := d)).measurable.comp_aemeasurable
        (hW_m i)).aestronglyMeasurable (Real.exp (θ * b)) (by
        filter_upwards [hW_s i hi, hW_b i hi] with ω hs hb; exact norm_exp_le_of_symm hs hb)
    have h1 : Integrable (fun _ : Ω ↦ (1 : Matrix d d ℝ)) μ := integrable_const _
    have h2 : Integrable (fun ω ↦ θ • Z i ω) μ :=
      (Integrable.of_bound (hZ_meas i).aestronglyMeasurable b (hZ_bdd i hi)).smul θ
    have h3 : Integrable (fun ω ↦ g • (Z i ω) ^ 2) μ := hZsq.smul g
    have h12 : Integrable (fun ω ↦ (1 : Matrix d d ℝ) + θ • Z i ω) μ := h1.add h2
    have h123 : Integrable (fun ω ↦ (1 : Matrix d d ℝ) + θ • Z i ω + g • (Z i ω) ^ 2) μ :=
      h12.add h3
    have hint : ∫ ω, exp (W i ω) ∂μ ≤ 1 + g • ∫ ω, (Z i ω) ^ 2 ∂μ :=
      (integral_mono_loewner_ae hWi h123 (by
        filter_upwards [hZ_symm i hi, hZ_bdd i hi] with ω hs hbd
        exact exp_smul_le_one_add_add_sq hs hbd hθ hθb)).trans_eq (by
        rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, one_smul,
          integral_smul, integral_smul, hZ_mean i hi, smul_zero, add_zero])
    have hgsq := isHermitian_iff_isSymm.mpr ((isSymm_integral hZsq (by
      filter_upwards [hZ_symm i hi] with ω hω; rw [sq, IsSymm, transpose_mul, hω.eq])).smul g)
    exact (cfc_log_le_cfc_log_of_le (posDef_integral_exp_real (hW_m i) (hW_s i hi) (hW_b i hi))
      (hint.trans (one_add_le_exp_of_isHermitian hgsq))).trans_eq hgsq.cfc_log_exp
  have hsum_le : ∑ i ∈ s, cfc Real.log (∫ ω, exp (W i ω) ∂μ) ≤ g • V :=
    ((sum_le_sum hterm).trans_eq smul_sum.symm).trans (by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hV_le).smul (div_nonneg (sq_nonneg θ) (by linarith)))
  have hsum_s : (∑ i ∈ s, cfc Real.log (∫ ω, exp (W i ω) ∂μ)).IsSymm := isSymm_finsetSum fun _ _ ↦
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  have hint_exp : Integrable (fun ω ↦ (exp (∑ i ∈ s, W i ω)).trace) μ := by
    simpa only [zero_add] using integrable_trace_exp_add isSymm_zero
      (aemeasurable_finsetSum hW_m s) (isSymm_sum_ae s hW_s) (norm_sum_le_ae s hW_b)
  rw [show ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω) - 1).trace ∂μ =
      (∫ ω, (exp (∑ i ∈ s, W i ω)).trace ∂μ) - (1 : Matrix d d ℝ).trace by
    simp_rw [show ∀ ω, (exp (θ • ∑ i ∈ s, Z i ω) - 1).trace =
        (exp (∑ i ∈ s, W i ω)).trace - (1 : Matrix d d ℝ).trace from fun _ ↦ by
      rw [smul_sum, trace_sub]]
    rw [integral_sub hint_exp (integrable_const _), integral_const, probReal_univ, one_smul],
    trace_sub]
  exact sub_le_sub_right (hmaster.trans (trace_exp_le_of_le_real hsum_s hsum_le)) _

/-- **Intrinsic-dimension Matrix Bernstein MGF bound** combining `integral_trace_exp_sum_sub_one_le`
with `PosSemidef.trace_exp_smul_sub_one_le`. -/
theorem integral_trace_exp_sum_sub_one_le_intrinsicDim (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ}
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {θ : ℝ} (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω) - 1).trace ∂μ ≤
      V.intrinsicDim * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * ‖V‖) - 1) :=
  (integral_trace_exp_sum_sub_one_le hZ_ind hZ_meas hZ_symm hZ_mean hZ_bdd hV_le hθ hθb).trans
    (hV.trace_exp_smul_sub_one_le _)

end IndependentSums

/-! ### 4. Sharp Scalar Markov Ratio and Independent Intrinsic Matrix Bernstein -/

/-- Sharp scalar ratio inequality underlying Tropp's intrinsic-dimension factor of `2`:
for `u ≥ 2 / 5`, `exp u * (exp u - 1) ≤ 2 * (exp (2 * u) - 1 - 2 * u)`. -/
theorem exp_mul_exp_sub_one_le_two_mul_exp_two_mul {u : ℝ} (hu : 2 / 5 ≤ u) :
    Real.exp u * (Real.exp u - 1) ≤ 2 * (Real.exp (2 * u) - 1 - 2 * u) := by
  have hu0 : 0 ≤ u := by linarith
  have h1 := Real.sum_le_exp_of_nonneg hu0 3
  have h2 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * u) 3
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h1 h2
  have hexp2 : Real.exp u * Real.exp u = Real.exp (2 * u) := by rw [← Real.exp_add, two_mul]
  nlinarith [mul_nonneg hu0 (by linarith : 0 ≤ 5 / 2 * u - 1)]

private lemma two_div_five_lt_log_two : (2 / 5 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : (Real.exp (2 / 5 : ℝ)) ^ 5 < (2 : ℝ) ^ 5 := by
    rw [← Real.exp_natCast_mul, show Real.exp ((5 : ℕ) * (2 / 5 : ℝ)) = Real.exp 1 * Real.exp 1 by
      rw [← Real.exp_add]; norm_num]; nlinarith [Real.exp_pos 1]
  by_contra h; push Not at h; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 5]

private lemma trace_exp_sub_one_sub_eq_sum {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (exp (θ • A) - 1 - θ • A).trace =
      ∑ i : d, (Real.exp (θ * hA.eigenvalues i) - 1 - θ * hA.eigenvalues i) := by
  rw [trace_sub, trace_exp_sub_one_eq_sum hA θ, trace_smul, smul_eq_mul,
    hA.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, mul_sum, ← sum_sub_distrib]

private lemma exp_sub_one_sub_le_trace_of_lambdaMax_ge {A : Matrix d d ℝ} (hA : A.IsHermitian)
    {θ s : ℝ} (hθ : 0 ≤ θ) (hs : 0 < s) (hlam : s ≤ A.lambdaMax) :
    Real.exp (θ * s) - 1 - θ * s ≤ (exp (θ • A) - 1 - θ • A).trace := by
  have : Nonempty d := by
    by_contra h; have : IsEmpty d := not_nonempty_iff.mp h; rw [lambdaMax_empty] at hlam; linarith
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_sub_one_sub_eq_sum hA θ]
  have h1 : Real.exp (θ * hA.eigenvalues i₀) =
      Real.exp (θ * s) * Real.exp (θ * hA.eigenvalues i₀ - θ * s) := by
    rw [← Real.exp_add, add_sub_cancel]
  exact (by nlinarith [Real.add_one_le_exp (θ * hA.eigenvalues i₀ - θ * s),
      Real.one_le_exp (mul_nonneg hθ hs.le),
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hlam) hθ)] :
      Real.exp (θ * s) - 1 - θ * s ≤
        Real.exp (θ * hA.eigenvalues i₀) - 1 - θ * hA.eigenvalues i₀).trans
    (single_le_sum (f := fun i ↦ Real.exp (θ * hA.eigenvalues i) - 1 - θ * hA.eigenvalues i)
      (fun i _ ↦ by linarith [Real.add_one_le_exp (θ * hA.eigenvalues i)]) (mem_univ i₀))

private lemma measureReal_norm_ge_le_add_lambdaMax {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ} (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) (s : ℝ) :
    μ.real {ω | s ≤ ‖Y ω‖} ≤
      μ.real {ω | s ≤ (Y ω).lambdaMax} + μ.real {ω | s ≤ (-Y ω).lambdaMax} := by
  have hsub : {ω | s ≤ ‖Y ω‖} ⊆
      ({ω | s ≤ (Y ω).lambdaMax} ∪ {ω | s ≤ (-Y ω).lambdaMax}) ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
    if hsy : (Y ω).IsSymm then Or.inl (by
      dsimp only [mem_ofPred_eq] at hω; rwa [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω)
    else Or.inr hsy
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((by simp [Measure.real, ae_iff.mp hYs] : _ = _).trans_le (measureReal_union_le _ _)))

/-- **Abstract centered-MGF to one-sided tail bound**: if centered bounded symmetric `Y` satisfies
the intrinsic-dimension Matrix Bernstein MGF bound for `θ ∈ [0, 3 / b)`, then for `0 ≤ s` with
`0 < s ∨ V ≠ 0`, `μ.real {ω | s ≤ (Y ω).lambdaMax} ≤ 2 * V.intrinsicDim * exp (-u)`. -/
theorem probReal_lambdaMax_ge_le_of_trace_exp_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ}
    (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) (hYmean : ∫ ω, Y ω ∂μ = 0)
    {b : ℝ} (hb : 0 ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ → θ * b < 3 →
      ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ ≤
        V.intrinsicDim * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * ‖V‖) - 1))
    {s : ℝ} (hs : 0 ≤ s) (hnd : 0 < s ∨ V ≠ 0) :
    μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
      2 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have hY_int : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable B hYb
  have hmarkov {θ : ℝ} (hθ : 0 ≤ θ) (hθb : θ * b < 3) (hspos : 0 < s) :
      (Real.exp (θ * s) - 1 - θ * s) * μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
        V.intrinsicDim * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * ‖V‖) - 1) := by
    let f : Ω → ℝ := fun ω ↦ (exp (θ • Y ω) - 1 - θ • Y ω).trace
    have hexp_int : Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ := by
      simpa only [zero_add] using integrable_trace_exp_add isSymm_zero (Y := fun ω ↦ θ • Y ω)
        (hYm.const_smul θ) (by filter_upwards [hYs] with ω hω; exact hω.smul θ) (r := θ * B) (by
          filter_upwards [hYb] with ω hω
          simpa only [norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hω hθ)
    let trCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := Matrix.trace, map_add' := trace_add, map_smul' := fun _ _ ↦ by simp }
    have htrY : Integrable (fun ω ↦ (θ • Y ω).trace) μ := trCLM.integrable_comp (hY_int.smul θ)
    have h1_int : Integrable (fun ω ↦ (exp (θ • Y ω) - 1).trace) μ :=
      (hexp_int.sub (integrable_const (1 : Matrix d d ℝ).trace)).congr
        (Filter.Eventually.of_forall fun _ ↦ (trace_sub _ _).symm)
    set ε : ℝ := Real.exp (θ * s) - 1 - θ * s
    have hsub : {ω | s ≤ (Y ω).lambdaMax} ⊆ {ω | ε ≤ f ω} ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
      if hsy : (Y ω).IsSymm then Or.inl (exp_sub_one_sub_le_trace_of_lambdaMax_ge
        (isHermitian_iff_isSymm.mpr hsy) hθ hspos hω) else Or.inr hsy
    calc ε * μ.real {ω | s ≤ (Y ω).lambdaMax}
        ≤ ε * μ.real {ω | ε ≤ f ω} := mul_le_mul_of_nonneg_left
            ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
              (by simp [Measure.real, ae_iff.mp hYs]))) (by linarith [Real.add_one_le_exp (θ * s)])
      _ ≤ ∫ ω, f ω ∂μ := mul_meas_ge_le_integral_of_nonneg (by
            filter_upwards [hYs] with ω hω; change 0 ≤ (exp (θ • Y ω) - 1 - θ • Y ω).trace
            rw [trace_exp_sub_one_sub_eq_sum (isHermitian_iff_isSymm.mpr hω) θ]
            exact sum_nonneg fun i _ ↦ by
              linarith [Real.add_one_le_exp (θ * (isHermitian_iff_isSymm.mpr hω).eigenvalues i)])
            ((h1_int.sub htrY).congr (Filter.Eventually.of_forall fun _ ↦ (trace_sub _ _).symm)) ε
      _ = ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ := by
            have htr0 := trCLM.integral_comp_comm (hY_int.smul θ)
            change ∫ ω, (θ • Y ω).trace ∂μ = (∫ ω, θ • Y ω ∂μ).trace at htr0
            rw [show f = fun ω ↦ (exp (θ • Y ω) - 1).trace - (θ • Y ω).trace from
              funext fun _ ↦ trace_sub _ _, integral_sub h1_int htrY, htr0, integral_smul,
              hYmean, smul_zero, trace_zero, sub_zero]
      _ ≤ _ := hmgf θ hθ hθb
  by_cases hV0 : V = 0
  · subst hV0; have hspos := hnd.resolve_right (fun h ↦ h rfl)
    set θ : ℝ := 1 / (b + 1); have hθ_pos : 0 < θ := by positivity
    have hm := hmarkov hθ_pos.le (by
      have : b / (b + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      rw [show θ * b = b / (b + 1) by simp [θ, div_eq_mul_inv, mul_comm]]; linarith) hspos
    simp only [intrinsicDim_zero, zero_mul] at hm ⊢
    nlinarith [Real.add_one_lt_exp (ne_of_gt (mul_pos hθ_pos hspos)),
      measureReal_nonneg (μ := μ) (s := {ω | s ≤ (Y ω).lambdaMax})]
  · have hVn : 0 < ‖V‖ := norm_pos_iff.mpr hV0; have hd1 := hV.one_le_intrinsicDim_of_ne_zero hV0
    set denom : ℝ := ‖V‖ + b * s / 3; have hdp : 0 < denom := by positivity
    set u : ℝ := (s ^ 2 / 2) / denom; rw [neg_div denom (s ^ 2 / 2)]
    by_cases hu : u ≤ Real.log 2
    · have hexp : (1 / 2 : ℝ) ≤ Real.exp (-u) := by
        rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]]
        exact Real.exp_le_exp.mpr (neg_le_neg hu)
      nlinarith [measureReal_le_one (μ := μ) (s := {ω | s ≤ (Y ω).lambdaMax})]
    · push Not at hu; have hu25 : 2 / 5 ≤ u := (two_div_five_lt_log_two.trans hu).le
      have hspos : 0 < s := by
        by_contra hs0
        have hu0 : u = 0 := by simp [u, le_antisymm (not_lt.mp hs0) hs]
        linarith
      set θ : ℝ := s / denom
      have hm := hmarkov (div_pos hspos hdp).le (by
        rw [show θ * b = s * b / denom by simp [θ, div_mul_eq_mul_div], div_lt_iff₀ hdp]
        simp only [denom]; linarith) hspos
      have h1sub : 1 - θ * b / 3 = ‖V‖ / denom := by
        simp only [θ, denom]; field_simp [hdp.ne']; ring
      rw [show θ * s = 2 * u by simp only [θ, u]; field_simp [hdp.ne'],
        show (θ ^ 2 / (2 * (1 - θ * b / 3))) * ‖V‖ = u by
          rw [h1sub]; simp only [θ, u]; field_simp [hdp.ne', hVn.ne']] at hm
      have hmul : Real.exp u - 1 ≤ 2 * Real.exp (-u) * (Real.exp (2 * u) - 1 - 2 * u) := by
        rw [Real.exp_neg]; simpa only [div_eq_inv_mul, mul_assoc, mul_left_comm] using
          (le_div_iff₀' (Real.exp_pos u)).mpr (exp_mul_exp_sub_one_le_two_mul_exp_two_mul hu25)
      exact le_of_mul_le_mul_left (hm.trans ((mul_le_mul_of_nonneg_left hmul
        hV.intrinsicDim_nonneg).trans_eq (by ring)))
        (by linarith [Real.add_one_lt_exp (ne_of_gt (by linarith : 0 < 2 * u))])

section IndependentTail
variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ι → Ω → Matrix d d ℝ}

/-- **Intrinsic-dimension Matrix Bernstein inequality (one-sided `lambdaMax`)** for independent
centered bounded symmetric `Z i` (`i ∈ s_idx`), with prefactor `2 * V.intrinsicDim`. -/
theorem intrinsic_matrix_bernstein_lambdaMax (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {s : ℝ} (hs : 0 ≤ s) (hnd : 0 < s ∨ V ≠ 0) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      2 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) :=
  probReal_lambdaMax_ge_le_of_trace_exp_mgf (aemeasurable_finsetSum hZ_meas s_idx)
    (isSymm_sum_ae s_idx hZ_symm) (norm_sum_le_ae s_idx hZ_bdd) (by
      rw [integral_finsetSum s_idx fun i hi ↦
        Integrable.of_bound (hZ_meas i).aestronglyMeasurable b (hZ_bdd i hi)]
      exact sum_eq_zero hZ_mean) hb hV
    (fun _ hθ hθb ↦ integral_trace_exp_sum_sub_one_le_intrinsicDim hZ_ind hZ_meas
      hZ_symm hZ_mean hZ_bdd hV hV_le hθ hθb) hs hnd

/-- **Intrinsic-dimension Matrix Bernstein inequality (two-sided operator norm)** for independent
centered bounded symmetric `Z i` (`i ∈ s_idx`), with prefactor `4 * V.intrinsicDim`. -/
theorem intrinsic_matrix_bernstein_norm (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {s : ℝ} (hs : 0 ≤ s) (hnd : 0 < s ∨ V ≠ 0) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have hpos := intrinsic_matrix_bernstein_lambdaMax hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd
    hV hV_le hs hnd
  have hneg := intrinsic_matrix_bernstein_lambdaMax (Z := fun i ω ↦ -Z i ω)
    (hZ_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i ↦ (hZ_meas i).neg) hb
    (fun i hi ↦ by filter_upwards [hZ_symm i hi] with ω hω; exact hω.neg)
    (fun i hi ↦ by rw [integral_neg, hZ_mean i hi, neg_zero])
    (fun i hi ↦ by filter_upwards [hZ_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
    hV (by simpa only [neg_sq] using hV_le) hs hnd
  have hunion := measureReal_norm_ge_le_add_lambdaMax (μ := μ) (isSymm_sum_ae s_idx hZ_symm) s
  rw [show {ω | s ≤ (-(∑ i ∈ s_idx, Z i ω)).lambdaMax} =
      {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax} by ext ω; simp [sum_neg_distrib]] at hunion
  linarith

end IndependentTail

/-! ### 5. Without-Replacement Matrix Bernstein -/

/-- **Hoeffding–Gross–Nesme MGF comparison for symmetric matrices**: sampling without replacement
via uniform `π` has centered trace-exponential MGF at most that of i.i.d. uniform `σ`, for every
`θ : ℝ`. -/
theorem integral_trace_exp_sum_sub_one_withoutReplacement_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {n m : ℕ} (e : Fin m ↪ Fin n)
    (X : Fin n → Matrix d d ℝ) (hX : ∀ i : Fin n, (X i).IsSymm)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {σ : Fin m → Ω' → Fin n}
    (hind : iIndepFun σ μ') (hσ : ∀ i : Fin m, IsUniformFintype (σ i) μ') (θ : ℝ) :
    ∫ ω, (exp (θ • ∑ i : Fin m, X (π ω (e i))) - 1).trace ∂μ ≤
      ∫ ω', (exp (θ • ∑ i : Fin m, X (σ i ω')) - 1).trace ∂μ' := by
  simpa only [← smul_sum] using hoeffding_withoutReplacement_le_withReplacement_integral e
    (convexOn_trace_exp_sub_one_real (n := d)) (fun i ↦ θ • X i)
    (fun w _ ↦ isSymm_finsetSum fun i _ ↦ ((hX i).smul θ).smul (w i : ℝ)) hπ hind hσ

section WithoutReplacementTail
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m : ℕ}

/-- **Intrinsic-dimension Matrix Bernstein inequality without replacement (one-sided `lambdaMax`)**
with sharp prefactor `2 * V.intrinsicDim`, constructing the canonical i.i.d. product space
internally. -/
theorem probReal_lambdaMax_sum_withoutReplacement_ge_le (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {b : ℝ} (hb : 0 ≤ b)
    (X : Fin n → Matrix d d ℝ) (hX_symm : ∀ i : Fin n, (X i).IsSymm) (hX_sum : ∑ i : Fin n, X i = 0)
    (hX_bdd : ∀ i : Fin n, ‖X i‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ((m : ℝ) / (n : ℝ)) • ∑ i : Fin n, (X i) ^ 2 ≤ V) {s : ℝ} (hs : 0 ≤ s)
    (hnd : 0 < s ∨ V ≠ 0) :
    μ.real {ω | s ≤ (∑ i : Fin m, X (π ω (e i))).lambdaMax} ≤
      2 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [univ_eq_empty, sum_empty, lambdaMax_zero]
    rcases hs.eq_or_lt with rfl | hspos
    · have hd1 := hV.one_le_intrinsicDim_of_ne_zero (hnd.resolve_left (lt_irrefl 0))
      simp only [zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, mul_zero, add_zero,
        Real.exp_zero, mul_one]
      linarith [measureReal_le_one (μ := μ) (s := {ω : Ω | (0 : ℝ) ≤ 0})]
    · rw [show {ω : Ω | s ≤ 0} = ∅ by ext ω; simp [not_le.mpr hspos], measureReal_empty]
      exact mul_nonneg (mul_nonneg (by norm_num) hV.intrinsicDim_nonneg) (Real.exp_nonneg _)
  · have hn : 0 < n := lt_of_lt_of_le hm (by simpa using Fintype.card_le_of_injective e e.injective)
    have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let ν : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count
    have hν : IsUniformFintype (id : Fin n → Fin n) ν :=
      isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
    have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    let μ' : Measure (Fin m → Fin n) := Measure.pi fun _ : Fin m ↦ ν
    have _ : IsProbabilityMeasure μ' := inferInstance
    let σ : Fin m → (Fin m → Fin n) → Fin n := fun i f ↦ f i
    have hσ_ind : iIndepFun σ μ' :=
      iIndepFun_pi (X := fun (_ : Fin m) ↦ (id : Fin n → Fin n)) (fun _ ↦ aemeasurable_id)
    have hσ_unif (i : Fin m) : IsUniformFintype (σ i) μ' := isUniformFintype_iff.mpr
      ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
        rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
          (measurableSet_singleton a).nullMeasurableSet]
        simpa [Fintype.card_fin] using hν.measure_preimage_singleton a⟩
    let Z : Fin m → (Fin m → Fin n) → Matrix d d ℝ := fun i f ↦ X (f i)
    have hZ_var : ∑ i ∈ (univ : Finset (Fin m)), ∫ f, (Z i f) ^ 2 ∂μ' ≤ V := by
      have h1 (i : Fin m) : ∫ f, (Z i f) ^ 2 ∂μ' = (n : ℝ)⁻¹ • ∑ j : Fin n, (X j) ^ 2 := by
        simpa only [Fintype.card_fin] using (hσ_unif i).integral_comp (fun j ↦ (X j) ^ 2)
      simp_rw [h1, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        ← div_eq_mul_inv]; exact hV_le
    refine probReal_lambdaMax_ge_le_of_trace_exp_mgf (B := (m : ℝ) * b)
      (show Measurable (fun ω ↦ ∑ i : Fin m, X (π ω (e i))) from
        fun t _ ↦ hπ.measurable_preimage ((fun p ↦ ∑ i : Fin m, X (p (e i))) ⁻¹' t)).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ isSymm_finsetSum fun i _ ↦ hX_symm (π ω (e i)))
      (Filter.Eventually.of_forall fun ω ↦
        (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ hX_bdd _).trans_eq (by simp))) (by
        rw [hπ.integral_comp (fun p : Equiv.Perm (Fin n) ↦ ∑ i : Fin m, X (p (e i))), sum_comm]
        simp [sum_perm_apply_eq_zero hn X hX_sum]) hb hV (fun θ hθ hθb ↦
        (integral_trace_exp_sum_sub_one_withoutReplacement_le e X hX_symm hπ hσ_ind hσ_unif θ).trans
          (integral_trace_exp_sum_sub_one_le_intrinsicDim
            (hσ_ind.comp (fun _ ↦ X) (fun _ ↦ measurable_of_finite X))
            (fun i ↦ (measurable_of_finite (Z i)).aemeasurable)
            (fun i _ ↦ Filter.Eventually.of_forall fun f ↦ hX_symm (f i))
            (fun i _ ↦ by
              change ∫ f, X (σ i f) ∂μ' = 0; rw [(hσ_unif i).integral_comp X, hX_sum, smul_zero])
            (fun i _ ↦ Filter.Eventually.of_forall fun f ↦ hX_bdd (f i)) hV hZ_var hθ hθb)) hs hnd

/-- **Intrinsic-dimension Matrix Bernstein inequality without replacement (two-sided norm)**
with sharp prefactor `4 * V.intrinsicDim`. -/
theorem probReal_norm_sum_withoutReplacement_ge_le (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {b : ℝ} (hb : 0 ≤ b)
    (X : Fin n → Matrix d d ℝ) (hX_symm : ∀ i : Fin n, (X i).IsSymm) (hX_sum : ∑ i : Fin n, X i = 0)
    (hX_bdd : ∀ i : Fin n, ‖X i‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ((m : ℝ) / (n : ℝ)) • ∑ i : Fin n, (X i) ^ 2 ≤ V) {s : ℝ} (hs : 0 ≤ s)
    (hnd : 0 < s ∨ V ≠ 0) :
    μ.real {ω | s ≤ ‖∑ i : Fin m, X (π ω (e i))‖} ≤
      4 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  have hpos := probReal_lambdaMax_sum_withoutReplacement_ge_le e hπ hb X hX_symm hX_sum hX_bdd
    hV hV_le hs hnd
  have hneg := probReal_lambdaMax_sum_withoutReplacement_ge_le e hπ hb (fun i ↦ -X i)
    (fun i ↦ (hX_symm i).neg) (by rw [sum_neg_distrib, hX_sum, neg_zero])
    (fun i ↦ by simpa only [norm_neg] using hX_bdd i) hV (by simpa only [neg_sq] using hV_le) hs hnd
  have hunion := measureReal_norm_ge_le_add_lambdaMax (μ := μ)
    (Y := fun ω ↦ ∑ i : Fin m, X (π ω (e i)))
    (Filter.Eventually.of_forall fun ω ↦ isSymm_finsetSum fun i _ ↦ hX_symm (π ω (e i))) s
  rw [show {ω | s ≤ (-(∑ i : Fin m, X (π ω (e i)))).lambdaMax} =
      {ω | s ≤ (∑ i : Fin m, -X (π ω (e i))).lambdaMax} by ext ω; simp [sum_neg_distrib]] at hunion
  linarith

end WithoutReplacementTail

/-! ### 6. Concrete Positive and Negative Witnesses -/

private def permFin2Equiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun := ![1, Equiv.swap 0 1]
  invFun p := p 0
  left_inv i := by fin_cases i <;> decide
  right_inv p := by
    ext j
    have h0 : p 0 = 0 ∨ p 0 = 1 := by omega
    have hne : p 1 ≠ p 0 := fun h ↦ absurd (p.injective h) (by decide)
    rcases h0 with h | h
    · have h1 : p 1 = 1 := by omega
      fin_cases j <;> simp [h, h1]
    · have h1 : p 1 = 0 := by omega
      fin_cases j <;> simp [h, h1]

private lemma isUniformFintype_fin2 :
    let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    IsUniformFintype (id : Fin 2 → Fin 2) μ ∧
      IsUniformFintype (permFin2Equiv : Fin 2 → Equiv.Perm (Fin 2)) μ := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have h1 : IsUniformFintype (id : Fin 2 → Fin 2) μ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  exact ⟨h1, by simpa only [Function.comp_id] using h1.comp_equiv permFin2Equiv⟩

/-- Positive witness: `diagonal ![1, 0]` on `Fin 2` is positive semidefinite with intrinsic
dimension `1 < 2 = Fintype.card (Fin 2)`. -/
theorem intrinsicDim_witness_rank_one_fin_two :
    let V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    V.PosSemidef ∧ V.intrinsicDim = 1 ∧ V.intrinsicDim < (Fintype.card (Fin 2) : ℝ) := by
  intro V
  have hnorm : ‖V‖ = 1 := by
    rw [l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
  have hdim : V.intrinsicDim = 1 := by
    simp [intrinsicDim, V, trace_diagonal, Fin.sum_univ_two, hnorm]
  exact ⟨by rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num,
    hdim, by rw [hdim]; norm_num⟩

/-- Positive `Fin 2` Rademacher/permutation witness (`X = ![1, -1]`, `V = 1`, `m = 1`, `n = 2`):
verifies `intrinsicDim = 2`, `lambdaMax = 1`, exact tail probability `1 / 2`, and the bound. -/
theorem withoutReplacement_matrix_bernstein_witness_fin_two :
    ∃ (μ : Measure (Fin 2)) (π : Fin 2 → Equiv.Perm (Fin 2)),
      let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, -1]
      let e : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
      let V : Matrix (Fin 2) (Fin 2) ℝ := 1
      IsUniformFintype π μ ∧ V.PosSemidef ∧ V.intrinsicDim = 2 ∧ (X 0).lambdaMax = 1 ∧
        μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, X (π ω (e i))).lambdaMax} = 1 / 2 ∧
        μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, X (π ω (e i))).lambdaMax} ≤
          2 * V.intrinsicDim * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, -1]
  let e : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide); let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  obtain ⟨hμ_id, hπ⟩ := isUniformFintype_fin2
  have hlam : (X 0).lambdaMax = 1 := by simp [X]
  have hlam_neg : (X 1).lambdaMax ≤ -1 :=
    (isSymm_one.neg.lambdaMax_le_iff_le_smul_one (-1)).mpr (by simp)
  have hprob : μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, X (permFin2Equiv ω (e i))).lambdaMax} =
      1 / 2 := by
    rw [show {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, X (permFin2Equiv ω (e i))).lambdaMax} = {0} by
      ext ω; rw [mem_ofPred_eq, show ∑ i : Fin 1, X (permFin2Equiv ω (e i)) =
        X (permFin2Equiv ω 0) by simp [e], mem_singleton_iff]
      fin_cases ω
      · simp [permFin2Equiv, hlam]
      · simp [permFin2Equiv]; linarith]
    have h0 := hμ_id.measureReal_preimage_singleton (0 : Fin 2)
    simpa only [preimage_id_eq, id_eq, Fintype.card_fin, Nat.cast_ofNat, one_div] using h0
  have hXsq : ((1 : ℝ) / (2 : ℝ)) • ∑ i : Fin 2, (X i) ^ 2 ≤ V := by
    rw [show ∑ i : Fin 2, (X i) ^ 2 = (2 : ℝ) • V by
      rw [Fin.sum_univ_two]
      change (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 + (-1) ^ 2 = (2 : ℝ) • 1
      rw [neg_sq, one_pow, two_smul], smul_smul]; norm_num
  refine ⟨μ, permFin2Equiv, hπ, PosDef.one.posSemidef, by simp, hlam, hprob,
    probReal_lambdaMax_sum_withoutReplacement_ge_le e hπ zero_le_one X
      (fun i ↦ by fin_cases i <;> [exact isSymm_one; exact isSymm_one.neg])
      (by rw [Fin.sum_univ_two]; change (1 : Matrix (Fin 2) (Fin 2) ℝ) + (-1) = 0; abel)
      (fun i ↦ by fin_cases i
                  · exact l2_opNorm_one_le
                  · change ‖(-1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1; rw [norm_neg]
                    exact l2_opNorm_one_le)
      PosDef.one.posSemidef (by simpa using hXsq) zero_le_one (Or.inl zero_lt_one)⟩

/-- Negative sharpness witness at `(V = 0, s = 0)` on nontrivial `d = Fin 2` and `Ω = Fin 2`:
dropping `0 < s ∨ V ≠ 0` breaks the intrinsic-dimension Matrix Bernstein bound (`1 > 0`). -/
theorem not_matrix_bernstein_of_zero_variance_zero_threshold :
    ∃ (μ : Measure (Fin 2)) (π : Fin 2 → Equiv.Perm (Fin 2)),
      let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
      let e : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
      let V : Matrix (Fin 2) (Fin 2) ℝ := 0
      IsProbabilityMeasure μ ∧ IsUniformFintype π μ ∧
        (∀ i : Fin 2, (X i).IsSymm) ∧ ∑ i : Fin 2, X i = 0 ∧
        (∀ i : Fin 2, ‖X i‖ ≤ (0 : ℝ)) ∧ V.PosSemidef ∧
        ((1 : ℝ) / 2) • ∑ i : Fin 2, (X i) ^ 2 ≤ V ∧
        μ.real {ω : Fin 2 | (0 : ℝ) ≤ (∑ i : Fin 1, X (π ω (e i))).lambdaMax} = 1 ∧
        2 * V.intrinsicDim * Real.exp (-((0 : ℝ) ^ 2 / 2) / (‖V‖ + 0 * 0 / 3)) = 0 ∧
        ¬ (μ.real {ω : Fin 2 | (0 : ℝ) ≤ (∑ i : Fin 1, X (π ω (e i))).lambdaMax} ≤
          2 * V.intrinsicDim * Real.exp (-((0 : ℝ) ^ 2 / 2) / (‖V‖ + 0 * 0 / 3))) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  obtain ⟨hμ_id, hπ⟩ := isUniformFintype_fin2
  have _ : IsProbabilityMeasure μ := hμ_id.isProbabilityMeasure
  have hlhs : μ.real {ω : Fin 2 |
      (0 : ℝ) ≤ (∑ i : Fin 1, (0 : Matrix (Fin 2) (Fin 2) ℝ)).lambdaMax} = 1 := by
    simp [probReal_univ]
  exact ⟨μ, permFin2Equiv, inferInstance, hπ, fun _ ↦ isSymm_zero, by simp, fun _ ↦ by simp,
    PosSemidef.zero, by simp, hlhs, by simp, by rw [hlhs]; norm_num⟩

end Matrix
