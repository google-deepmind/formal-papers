module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Matrix Chernoff Inequalities

This module formalizes Tropp's (2012) Matrix Chernoff inequalities for finite sums of mutually
independent positive-semidefinite bounded real random matrices `Matrix d d ℝ` under the Euclidean
operator norm `Matrix.Norms.L2Operator` and the Loewner partial order `MatrixOrder`:

1. **Smallest eigenvalue (`Matrix.lambdaMin`)**: defined via `A.lambdaMin = -(-A).lambdaMax`, with
   definitional unfolding, eigenvalue extremality, Loewner characterization
   `t ≤ A.lambdaMin ↔ t • 1 ≤ A`, nonnegative scalar homogeneity, nonnegativity on PSD matrices,
   `A.lambdaMin ≤ A.lambdaMax`, and the two-sided isotropic Loewner/operator-norm equivalence
   `‖A - 1‖ ≤ δ ↔ (1 - δ) • 1 ≤ A ∧ A ≤ (1 + δ) • 1`.
2. **Chernoff rate functions (built on `ProbabilityTheory.bennettRate`)**:
   `Matrix.chernoffUpperRate δ = ProbabilityTheory.bennettRate δ = (1 + δ) * log (1 + δ) - δ` and
   `Matrix.chernoffLowerRate δ = ProbabilityTheory.bennettRate (-δ) = δ + (1 - δ) * log (1 - δ)`
   with bridge identities, monotonicity, and the rate asymmetry
   `chernoffUpperRate δ ≤ chernoffLowerRate δ` on `[0, 1)`.
3. **PSD exponential-convexity and Matrix Chernoff MGF bounds**: Tropp's Lemma 5.8
   `exp (θ • A) ≤ 1 + ((exp (θ * R) - 1) / R) • A` for `0 ≤ A`, `‖A‖ ≤ R` (`R > 0`) and all
   `θ : ℝ`, its logarithmic expectation corollary via operator monotonicity of `cfc Real.log`,
   and upper (`θ ≥ 0`) and lower (`θ ≤ 0`) trace-exponential MGF bounds via iterated Lieb
   concavity (`Matrix.integral_trace_exp_add_sum_le`).
4. **Matrix Chernoff tail inequalities (Tropp 2012, Theorem 1.1)**: upper-tail bound for
   `lambdaMax`, lower-tail bound for `lambdaMin`, and two-sided isotropic operator-norm and
   Loewner-interval concentration corollaries for empirical averages of independent isotropic PSD
   matrices.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses verifying nontrivial
   application of both tails, strict rate separation
   `chernoffUpperRate (1/2) < chernoffLowerRate (1/2)`, and failure of the bound when positive
   semidefiniteness or the norm upper bound is dropped.

## Main declarations

* `Matrix.lambdaMin`, `Matrix.lambdaMin_def`, `Matrix.lambdaMin_neg_eq_neg_lambdaMax`,
  `Matrix.lambdaMax_neg_eq_neg_lambdaMin`, `Matrix.lambdaMin_empty`, `Matrix.lambdaMin_zero`,
  `Matrix.lambdaMin_one`, `Matrix.IsHermitian.lambdaMin_le_eigenvalues`,
  `Matrix.IsHermitian.exists_eigenvalues_eq_lambdaMin`,
  `Matrix.IsHermitian.le_lambdaMin_iff_smul_one_le`,
  `Matrix.IsSymm.le_lambdaMin_iff_smul_one_le`, `Matrix.IsSymm.lambdaMin_smul`,
  `Matrix.PosSemidef.lambdaMin_nonneg`, `Matrix.IsSymm.lambdaMin_le_lambdaMax`,
  `Matrix.IsSymm.norm_sub_one_le_iff_loewner`, `Matrix.IsSymm.loewner_iff_norm_sub_one_le`
* `Matrix.chernoffUpperRate`, `Matrix.chernoffUpperRate_eq_bennettRate`,
  `Matrix.chernoffUpperRate_def`, `Matrix.chernoffUpperRate_zero`,
  `Matrix.chernoffUpperRate_nonneg`, `Matrix.chernoffUpperRate_pos`,
  `Matrix.monotoneOn_chernoffUpperRate`,
  `Matrix.chernoffLowerRate`, `Matrix.chernoffLowerRate_eq_bennettRate_neg`,
  `Matrix.chernoffLowerRate_def`, `Matrix.chernoffLowerRate_zero`,
  `Matrix.chernoffLowerRate_nonneg`, `Matrix.chernoffLowerRate_pos`,
  `Matrix.monotoneOn_chernoffLowerRate`, `Matrix.chernoffUpperRate_le_chernoffLowerRate`
* `Matrix.PosSemidef.exp_smul_le_one_add`,
  `Matrix.cfc_log_integral_exp_smul_le_of_posSemidef`,
  `Matrix.integral_trace_exp_smul_sum_le_upper`,
  `Matrix.integral_trace_exp_smul_sum_le_lower`
* `Matrix.matrix_chernoff_lambdaMax_ge`, `Matrix.matrix_chernoff_lambdaMin_le`,
  `Matrix.matrix_chernoff_norm_avg_sub_one_gt`, `Matrix.matrix_chernoff_loewner_avg`
* `Matrix.chernoffUpperRate_lt_chernoffLowerRate_half`,
  `Matrix.matrix_chernoff_witness_fin_two`,
  `Matrix.not_matrix_chernoff_without_norm_bound_fin_two`,
  `Matrix.not_matrix_chernoff_without_posSemidef_fin_two`

## References

* Felix Bartel, Lutz Kämmerer, Daniel Potts, Tino Ullrich, *On the reconstruction of functions
  from values at subsampled quadrature points*, arXiv:2208.13597 (2022) (source licensed under
  CC0 1.0).
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Smallest Eigenvalue (`Matrix.lambdaMin`) -/

section LambdaMin

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Smallest real eigenvalue of `A : Matrix d d ℝ`, defined as `-(-A).lambdaMax` (hence `0` if
`d` is empty or `A` is not Hermitian). -/
def lambdaMin (A : Matrix d d ℝ) : ℝ := -(-A).lambdaMax

/-- Definitional unfolding of `Matrix.lambdaMin`. -/
lemma lambdaMin_def (A : Matrix d d ℝ) : A.lambdaMin = -(-A).lambdaMax := by rfl

/-- Negating a matrix maps `lambdaMin` to `-lambdaMax`. -/
@[simp, grind =]
lemma lambdaMin_neg_eq_neg_lambdaMax (A : Matrix d d ℝ) : (-A).lambdaMin = -A.lambdaMax := by
  rw [lambdaMin_def, neg_neg]

/-- Negating a matrix maps `lambdaMax` to `-lambdaMin`. -/
lemma lambdaMax_neg_eq_neg_lambdaMin (A : Matrix d d ℝ) : (-A).lambdaMax = -A.lambdaMin := by
  rw [lambdaMin_def, neg_neg]

/-- On an empty index type, `lambdaMin` is `0`. -/
@[simp, grind =]
lemma lambdaMin_empty [IsEmpty d] (A : Matrix d d ℝ) : A.lambdaMin = 0 := by
  simp [lambdaMin_def]

/-- The smallest eigenvalue of `0` is `0`. -/
@[simp, grind =]
lemma lambdaMin_zero : (0 : Matrix d d ℝ).lambdaMin = 0 := by
  simp [lambdaMin_def]

/-- On nonempty `d`, a real Hermitian matrix satisfies `t ≤ A.lambdaMin` iff `t • 1 ≤ A`. -/
theorem IsHermitian.le_lambdaMin_iff_smul_one_le [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) (t : ℝ) : t ≤ A.lambdaMin ↔ t • (1 : Matrix d d ℝ) ≤ A := by
  rw [lambdaMin_def, le_neg, hA.neg.lambdaMax_le_iff_le_smul_one (-t), neg_smul, neg_le_neg_iff]

/-- Real symmetric specialization of `IsHermitian.le_lambdaMin_iff_smul_one_le`. -/
theorem IsSymm.le_lambdaMin_iff_smul_one_le [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) (t : ℝ) : t ≤ A.lambdaMin ↔ t • (1 : Matrix d d ℝ) ≤ A :=
  (isHermitian_iff_isSymm.mpr hA).le_lambdaMin_iff_smul_one_le t

/-- The smallest eigenvalue of `1` on nonempty `d` is `1`. -/
@[simp, grind =]
lemma lambdaMin_one [Nonempty d] : (1 : Matrix d d ℝ).lambdaMin = 1 := by
  refine le_antisymm ?_ ((isSymm_one.le_lambdaMin_iff_smul_one_le 1).mpr (by rw [one_smul]))
  have h1 : (1 : Matrix d d ℝ).lambdaMin • (1 : Matrix d d ℝ) ≤ 1 :=
    (isSymm_one.le_lambdaMin_iff_smul_one_le _).mp le_rfl
  have hle : (1 : Matrix d d ℝ).lambdaMin ≤ (1 : Matrix d d ℝ).lambdaMax := by
    obtain ⟨i⟩ := ‹Nonempty d›
    have hq := (Matrix.le_iff.mp h1).re_dotProduct_nonneg (Pi.single i 1)
    simp only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_single, Pi.single_eq_same,
      mul_one, smul_eq_mul, sub_nonneg] at hq
    simpa only [lambdaMax_one] using hq
  simpa only [lambdaMax_one] using hle

/-- Every eigenvalue of a real Hermitian matrix is at least `A.lambdaMin`. -/
lemma IsHermitian.lambdaMin_le_eigenvalues {A : Matrix d d ℝ} (hA : A.IsHermitian) (i : d) :
    A.lambdaMin ≤ hA.eigenvalues i := by
  have : Nonempty d := ⟨i⟩
  have hle : A.lambdaMin • (1 : Matrix d d ℝ) ≤ A :=
    (hA.le_lambdaMin_iff_smul_one_le _).mp le_rfl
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
  exact hq

/-- On a nonempty index type, some eigenvalue of a real Hermitian matrix attains `A.lambdaMin`. -/
lemma IsHermitian.exists_eigenvalues_eq_lambdaMin [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) : ∃ i : d, hA.eigenvalues i = A.lambdaMin := by
  obtain ⟨j, hj⟩ := hA.neg.exists_eigenvalues_eq_lambdaMax
  have hmem : -(-A).lambdaMax ∈ spectrum ℝ A := by
    have hmem' : (-A).lambdaMax ∈ spectrum ℝ (-A) := by
      rw [hA.neg.spectrum_real_eq_range_eigenvalues]; exact ⟨j, hj⟩
    rw [spectrum.mem_iff] at hmem' ⊢
    intro hu
    apply hmem'
    have heq : algebraMap ℝ (Matrix d d ℝ) (-A).lambdaMax - (-A) =
        -(algebraMap ℝ (Matrix d d ℝ) (-(-A).lambdaMax) - A) := by
      rw [map_neg]; abel
    rw [heq]
    exact hu.neg
  rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, by rw [hi, lambdaMin_def]⟩

/-- Nonnegative scalar multiplication scales `lambdaMin` linearly on symmetric matrices. -/
theorem IsSymm.lambdaMin_smul {A : Matrix d d ℝ} (hA : A.IsSymm) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).lambdaMin = c * A.lambdaMin := by
  rw [lambdaMin_def, lambdaMin_def, ← smul_neg, hA.neg.lambdaMax_smul hc, mul_neg]

/-- The smallest eigenvalue of a positive-semidefinite real matrix is nonnegative. -/
lemma PosSemidef.lambdaMin_nonneg {A : Matrix d d ℝ} (hA : A.PosSemidef) : 0 ≤ A.lambdaMin := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    rw [hA.isHermitian.le_lambdaMin_iff_smul_one_le, zero_smul]
    exact Matrix.le_iff.mpr (by simpa only [sub_zero] using hA)
  · have : IsEmpty d := not_nonempty_iff.mp hd; simp

/-- For every real symmetric matrix, `A.lambdaMin ≤ A.lambdaMax`. -/
lemma IsSymm.lambdaMin_le_lambdaMax {A : Matrix d d ℝ} (hA : A.IsSymm) :
    A.lambdaMin ≤ A.lambdaMax := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    obtain ⟨i⟩ := hd
    have hH := isHermitian_iff_isSymm.mpr hA
    exact (hH.lambdaMin_le_eigenvalues i).trans (hH.le_lambdaMax_eigenvalues i)
  · have : IsEmpty d := not_nonempty_iff.mp hd; simp

/-- On nonempty `d`, for real symmetric `A` and `δ : ℝ`, `‖A - 1‖ ≤ δ` iff
`(1 - δ) • 1 ≤ A ∧ A ≤ (1 + δ) • 1`. -/
theorem IsSymm.norm_sub_one_le_iff_loewner [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) (δ : ℝ) :
    ‖A - 1‖ ≤ δ ↔ (1 - δ) • (1 : Matrix d d ℝ) ≤ A ∧ A ≤ (1 + δ) • (1 : Matrix d d ℝ) := by
  have hsub : (A - 1).IsSymm := hA.sub isSymm_one
  rw [hsub.norm_le_iff_lambdaMax_le, hsub.lambdaMax_le_iff_le_smul_one,
    hsub.neg.lambdaMax_le_iff_le_smul_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff] at h2 ⊢
      have heq : A - (1 - δ) • (1 : Matrix d d ℝ) = δ • 1 - -(A - 1) := by
        rw [sub_smul, one_smul]; abel
      rwa [heq]
    · rw [Matrix.le_iff] at h1 ⊢
      have heq : (1 + δ) • (1 : Matrix d d ℝ) - A = δ • 1 - (A - 1) := by
        rw [add_smul, one_smul]; abel
      rwa [heq]
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff] at hhi ⊢
      have heq : δ • (1 : Matrix d d ℝ) - (A - 1) = (1 + δ) • 1 - A := by
        rw [add_smul, one_smul]; abel
      rwa [heq]
    · rw [Matrix.le_iff] at hlo ⊢
      have heq : δ • (1 : Matrix d d ℝ) - -(A - 1) = A - (1 - δ) • 1 := by
        rw [sub_smul, one_smul]; abel
      rwa [heq]

/-- Symmetric form of `IsSymm.norm_sub_one_le_iff_loewner`: two-sided Loewner sandwich around `1`
is equivalent to `‖A - 1‖ ≤ δ`. -/
theorem IsSymm.loewner_iff_norm_sub_one_le [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) (δ : ℝ) :
    ((1 - δ) • (1 : Matrix d d ℝ) ≤ A ∧ A ≤ (1 + δ) • (1 : Matrix d d ℝ)) ↔ ‖A - 1‖ ≤ δ :=
  (hA.norm_sub_one_le_iff_loewner δ).symm

end LambdaMin

/-! ### 2. Matrix Chernoff Rate Functions -/

section RateFunctions

/-- Upper-tail Matrix Chernoff rate function
`h₊(δ) = ProbabilityTheory.bennettRate δ = (1 + δ) * log (1 + δ) - δ`. -/
def chernoffUpperRate (δ : ℝ) : ℝ := ProbabilityTheory.bennettRate δ

/-- Bridge identifying `Matrix.chernoffUpperRate` with `ProbabilityTheory.bennettRate`. -/
lemma chernoffUpperRate_eq_bennettRate (δ : ℝ) :
    chernoffUpperRate δ = ProbabilityTheory.bennettRate δ := by rfl

/-- Definitional unfolding of `Matrix.chernoffUpperRate`. -/
lemma chernoffUpperRate_def (δ : ℝ) :
    chernoffUpperRate δ = (1 + δ) * Real.log (1 + δ) - δ :=
  ProbabilityTheory.bennettRate_def δ

/-- `chernoffUpperRate 0 = 0`. -/
@[simp, grind =]
lemma chernoffUpperRate_zero : chernoffUpperRate 0 = 0 :=
  ProbabilityTheory.bennettRate_zero

/-- Lower-tail Matrix Chernoff rate function
`h₋(δ) = ProbabilityTheory.bennettRate (-δ) = δ + (1 - δ) * log (1 - δ)`. -/
def chernoffLowerRate (δ : ℝ) : ℝ := ProbabilityTheory.bennettRate (-δ)

/-- Bridge identifying `Matrix.chernoffLowerRate δ` with `ProbabilityTheory.bennettRate (-δ)`. -/
lemma chernoffLowerRate_eq_bennettRate_neg (δ : ℝ) :
    chernoffLowerRate δ = ProbabilityTheory.bennettRate (-δ) := by rfl

/-- Definitional unfolding of `Matrix.chernoffLowerRate`. -/
lemma chernoffLowerRate_def (δ : ℝ) :
    chernoffLowerRate δ = δ + (1 - δ) * Real.log (1 - δ) := by
  rw [chernoffLowerRate_eq_bennettRate_neg, ProbabilityTheory.bennettRate_def]
  ring_nf

/-- `chernoffLowerRate 0 = 0`. -/
@[simp, grind =]
lemma chernoffLowerRate_zero : chernoffLowerRate 0 = 0 := by
  simp [chernoffLowerRate_eq_bennettRate_neg]

/-- For every `δ > -1`, `0 ≤ chernoffUpperRate δ`. -/
lemma chernoffUpperRate_nonneg {δ : ℝ} (hδ : -1 < δ) : 0 ≤ chernoffUpperRate δ :=
  ProbabilityTheory.bennettRate_nonneg_of_gt_neg_one hδ

/-- For every `δ > 0`, `0 < chernoffUpperRate δ`. -/
lemma chernoffUpperRate_pos {δ : ℝ} (hδ : 0 < δ) : 0 < chernoffUpperRate δ :=
  ProbabilityTheory.bennettRate_pos hδ

/-- `chernoffUpperRate` is monotone on `[0, ∞)`. -/
theorem monotoneOn_chernoffUpperRate : MonotoneOn chernoffUpperRate (Set.Ici 0) := by
  have hfun : chernoffUpperRate = fun t : ℝ ↦ (1 + t) * Real.log (1 + t) - t :=
    funext chernoffUpperRate_def
  rw [hfun]
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ continuousOn_id
    refine (continuousOn_const.add continuousOn_id).mul ?_
    exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun x hx ↦
      ne_of_gt (by linarith [hx.out])
  · intro x hx
    have h1 : 0 < 1 + x := by
      have hx0 : 0 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
      linarith
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    exact ((hadd.mul (hadd.log h1.ne')).sub
      (hasDerivAt_id x)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
    have h1 : 0 < 1 + x := by linarith
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t) - t) (Real.log (1 + x)) x := by
      have hraw := (hadd.mul (hadd.log h1.ne')).sub (hasDerivAt_id x)
      have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 = Real.log (1 + x) := by
        field_simp [h1.ne']; ring
      exact hval ▸ hraw
    rw [hd.deriv]
    exact Real.log_nonneg (by linarith)

/-- For every `δ < 1`, `0 ≤ chernoffLowerRate δ`. -/
lemma chernoffLowerRate_nonneg {δ : ℝ} (hδ : δ < 1) : 0 ≤ chernoffLowerRate δ :=
  ProbabilityTheory.bennettRate_nonneg_of_gt_neg_one (by linarith)

/-- For every `δ ∈ (0, 1)`, `0 < chernoffLowerRate δ`. -/
lemma chernoffLowerRate_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < chernoffLowerRate δ :=
  lt_of_lt_of_le (by positivity) (ProbabilityTheory.sq_div_two_le_bennettRate_neg hδ0.le hδ1)

/-- `chernoffLowerRate` is monotone on `[0, 1)`. -/
theorem monotoneOn_chernoffLowerRate : MonotoneOn chernoffLowerRate (Set.Ico 0 1) := by
  have hfun : chernoffLowerRate = fun t : ℝ ↦ t + (1 - t) * Real.log (1 - t) :=
    funext chernoffLowerRate_def
  rw [hfun]
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
  · refine ContinuousOn.add continuousOn_id ?_
    refine (continuousOn_const.sub continuousOn_id).mul ?_
    exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun x hx ↦
      ne_of_gt (sub_pos.mpr hx.2)
  · intro x hx
    rw [interior_Ico] at hx
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact ((hasDerivAt_id x).add
      (hsub.mul (hsub.log h1.ne'))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd : HasDerivAt (fun t : ℝ ↦ t + (1 - t) * Real.log (1 - t)) (-Real.log (1 - x)) x := by
      have hraw := (hasDerivAt_id x).add (hsub.mul (hsub.log h1.ne'))
      have hval : 1 + (-1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) =
          -Real.log (1 - x) := by
        field_simp [h1.ne']; ring
      exact hval ▸ hraw
    rw [hd.deriv, neg_nonneg]
    exact Real.log_nonpos h1.le (by linarith [hx.1])

/-- **Rate asymmetry**: for every `δ ∈ [0, 1)`, `chernoffUpperRate δ ≤ chernoffLowerRate δ`
(strict on `(0, 1)`), allowing a single `chernoffUpperRate` exponent in two-sided bounds. -/
theorem chernoffUpperRate_le_chernoffLowerRate {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    chernoffUpperRate δ ≤ chernoffLowerRate δ := by
  let g : ℝ → ℝ := fun t ↦ chernoffLowerRate t - chernoffUpperRate t
  have hg_eq : g = fun t : ℝ ↦
      (t + (1 - t) * Real.log (1 - t)) - ((1 + t) * Real.log (1 + t) - t) := by
    funext t; simp only [g, chernoffLowerRate_def, chernoffUpperRate_def]
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    rw [hg_eq]
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.add continuousOn_id ?_
        refine (continuousOn_const.sub continuousOn_id).mul ?_
        exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun x hx ↦
          ne_of_gt (sub_pos.mpr hx.2)
      · refine ContinuousOn.sub ?_ continuousOn_id
        refine (continuousOn_const.add continuousOn_id).mul ?_
        exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun x hx ↦
          ne_of_gt (by linarith [hx.1])
    · intro x hx
      rw [interior_Ico] at hx
      have h1 : 0 < 1 - x := sub_pos.mpr hx.2
      have h2 : 0 < 1 + x := by linarith [hx.1]
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      have hd1 := (hasDerivAt_id x).add (hsub.mul (hsub.log h1.ne'))
      have hd2 := (hadd.mul (hadd.log h2.ne')).sub (hasDerivAt_id x)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have h1 : 0 < 1 - x := sub_pos.mpr hx.2
      have h2 : 0 < 1 + x := by linarith [hx.1]
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      have hd1 : HasDerivAt (fun t : ℝ ↦ t + (1 - t) * Real.log (1 - t)) (-Real.log (1 - x)) x := by
        have hraw := (hasDerivAt_id x).add (hsub.mul (hsub.log h1.ne'))
        have hval : 1 + (-1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) =
            -Real.log (1 - x) := by
          field_simp [h1.ne']; ring
        exact hval ▸ hraw
      have hd2 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t) - t) (Real.log (1 + x)) x := by
        have hraw := (hadd.mul (hadd.log h2.ne')).sub (hasDerivAt_id x)
        have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 = Real.log (1 + x) := by
          field_simp [h2.ne']; ring
        exact hval ▸ hraw
      have hd : HasDerivAt
          (fun t : ℝ ↦ (t + (1 - t) * Real.log (1 - t)) - ((1 + t) * Real.log (1 + t) - t))
          (-Real.log (1 - x) - Real.log (1 + x)) x := hd1.sub hd2
      rw [hd.deriv]
      have hprod : (1 - x) * (1 + x) ≤ 1 := by nlinarith [sq_nonneg x]
      have hlog : Real.log ((1 - x) * (1 + x)) ≤ 0 :=
        Real.log_nonpos (mul_pos h1 h2).le hprod
      rw [Real.log_mul h1.ne' h2.ne'] at hlog
      linarith
  have hge := hmono (by simp : (0 : ℝ) ∈ Set.Ico 0 1) ⟨hδ0, hδ1⟩ hδ0
  dsimp only [g] at hge
  simp only [chernoffLowerRate_zero, chernoffUpperRate_zero, sub_self] at hge
  linarith

end RateFunctions

/-! ### 3. PSD Exponential Convexity and Matrix Chernoff MGF Bounds -/

section MGFBounds

private lemma isSymm_finsetSum_mc {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => exact isSymm_zero
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma aemeasurable_finsetSum_mc {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hZm a).add ih

private lemma continuous_trace_mc {d : Type*} [Fintype d] :
    Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
  change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma cfc_real_exp_eq_exp_mc {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma continuous_exp_real_mc : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_symm_mc {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← cfc_real_exp_eq_exp_mc hH]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

private lemma isSymm_integral_mc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ) (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) :
    (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ; rw [hT]; exact integral_congr_ae hf_symm

private lemma integral_mono_loewner_ae_mc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Matrix d d ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ᵐ ω ∂μ, (g ω - f ω).PosSemidef := by
    filter_upwards [hfg] with ω hω; exact Matrix.le_iff.mp hω
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (isSymm_integral_mc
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

private lemma trace_exp_smul_eq_sum_mc {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
  have hθA : (θ • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [← cfc_real_exp_eq_exp_mc hθA,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  rfl

private lemma scalar_exp_chord_bound {x R : ℝ} (hR : 0 < R) (hx0 : 0 ≤ x) (hxR : x ≤ R) (θ : ℝ) :
    Real.exp (θ * x) ≤ 1 + ((Real.exp (θ * R) - 1) / R) * x := by
  set t : ℝ := x / R
  have ht0 : 0 ≤ t := div_nonneg hx0 hR.le
  have ht1 : t ≤ 1 := (div_le_one hR).mpr hxR
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (θ * R)) (sub_nonneg.mpr ht1) ht0
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : t * (θ * R) = θ * x := by simp only [t]; field_simp [hR.ne']
  rw [harg] at hconv
  have halg : 1 - t + t * Real.exp (θ * R) = 1 + ((Real.exp (θ * R) - 1) / R) * x := by
    simp only [t]; field_simp [hR.ne']; ring
  linarith

/-- **PSD exponential chord bound (Tropp 2012, Lemma 5.8)**: for every positive-semidefinite real
matrix `A` with `‖A‖ ≤ R` (`R > 0`) and every real tilt `θ : ℝ` (positive, zero, or negative),
`exp (θ • A) ≤ 1 + ((exp (θ * R) - 1) / R) • A`. -/
theorem PosSemidef.exp_smul_le_one_add {A : Matrix d d ℝ} (hA : A.PosSemidef) {R : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ ≤ R) (θ : ℝ) :
    exp (θ • A) ≤ 1 + ((Real.exp (θ * R) - 1) / R) • A := by
  set c : ℝ := (Real.exp (θ * R) - 1) / R
  have hH := hA.isHermitian
  have hfin := A.finite_real_spectrum
  have hθH : (θ • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]
  rw [← cfc_real_exp_eq_exp_mc hθH,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hH.isSelfAdjoint,
    show (1 : Matrix d d ℝ) + c • A = cfc (fun x : ℝ ↦ 1 + c * x) A by
      rw [cfc_add A (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ c * x) (hfin.continuousOn _)
        (hfin.continuousOn _), cfc_const (1 : ℝ) A, map_one,
        cfc_const_mul c _ A (hfin.continuousOn _), cfc_id' ℝ A hH.isSelfAdjoint]]
  refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact scalar_exp_chord_bound hR (hA.eigenvalues_nonneg i)
    ((hH.le_lambdaMax_eigenvalues i).trans (hA.lambdaMax_eq_norm.symm ▸ hAR)) θ

section RandomMatrixMGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Logarithmic expectation MGF bound for a bounded PSD random matrix**: if `X` is a.e.
measurable, PSD, and bounded by `R > 0`, then for every `θ : ℝ`,
`cfc Real.log (∫ ω, exp (θ • X ω) ∂μ) ≤ ((exp (θ * R) - 1) / R) • ∫ ω, X ω ∂μ`. -/
theorem cfc_log_integral_exp_smul_le_of_posSemidef {X : Ω → Matrix d d ℝ}
    (hXm : AEMeasurable X μ) (hXpsd : ∀ᵐ ω ∂μ, (X ω).PosSemidef) {R : ℝ} (hR : 0 < R)
    (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ R) (θ : ℝ) :
    cfc Real.log (∫ ω, exp (θ • X ω) ∂μ) ≤
      ((Real.exp (θ * R) - 1) / R) • ∫ ω, X ω ∂μ := by
  set c : ℝ := (Real.exp (θ * R) - 1) / R
  have hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm := by
    filter_upwards [hXpsd] with ω hω; exact isHermitian_iff_isSymm.mp hω.isHermitian
  have hθm : AEMeasurable (fun ω ↦ θ • X ω) μ := hXm.const_smul θ
  have hθs : ∀ᵐ ω ∂μ, (θ • X ω).IsSymm := by
    filter_upwards [hXs] with ω hω; exact hω.smul θ
  have hθb : ∀ᵐ ω ∂μ, ‖θ • X ω‖ ≤ |θ| * R := by
    filter_upwards [hXb] with ω hω
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ)
  have hXint : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable R hXb
  have hexp_int : Integrable (fun ω ↦ exp (θ • X ω)) μ := Integrable.of_bound
    ((continuous_exp_real_mc (d := d)).measurable.comp_aemeasurable hθm).aestronglyMeasurable
    (Real.exp (|θ| * R)) (by
      filter_upwards [hθs, hθb] with ω hs hb; exact norm_exp_le_of_symm_mc hs hb)
  have h1 : Integrable (fun _ : Ω ↦ (1 : Matrix d d ℝ)) μ := integrable_const _
  have hcX : Integrable (fun ω ↦ c • X ω) μ := hXint.smul c
  have hrhs_int : Integrable (fun ω ↦ (1 : Matrix d d ℝ) + c • X ω) μ := h1.add hcX
  have hint_le : ∫ ω, exp (θ • X ω) ∂μ ≤ 1 + c • ∫ ω, X ω ∂μ :=
    (integral_mono_loewner_ae_mc hexp_int hrhs_int (by
      filter_upwards [hXpsd, hXb] with ω hpsd hbd
      exact hpsd.exp_smul_le_one_add hR hbd θ)).trans_eq (by
      rw [integral_add h1 hcX, integral_const, probReal_univ, one_smul, integral_smul])
  have hcE_herm : (c • ∫ ω, X ω ∂μ).IsHermitian :=
    isHermitian_iff_isSymm.mpr ((isSymm_integral_mc hXint hXs).smul c)
  exact (cfc_log_le_cfc_log_of_le (posDef_integral_exp_real hθm hθs hθb)
    (hint_le.trans (one_add_le_exp_of_isHermitian hcE_herm))).trans_eq hcE_herm.cfc_log_exp

private lemma trace_exp_smul_one_eq (c : ℝ) :
    (exp (c • (1 : Matrix d d ℝ))).trace = (Fintype.card d : ℝ) * Real.exp c := by
  have h1 : (1 : Matrix d d ℝ).IsHermitian := isHermitian_one
  rw [trace_exp_smul_eq_sum_mc h1 c]
  have heig (i : d) : h1.eigenvalues i = 1 := by
    have hmem : h1.eigenvalues i ∈ spectrum ℝ (1 : Matrix d d ℝ) := by
      rw [h1.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    by_cases hd : Nonempty d
    · have : Nontrivial (Matrix d d ℝ) := inferInstance
      simpa [spectrum.one_eq] using hmem
    · exact False.elim (hd ⟨i⟩)
  simp [heig]

private lemma integral_trace_exp_smul_sum_le_exp_sum {ι : Type*} {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_psd : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) {R : ℝ} (hR : 0 < R)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R) (θ : ℝ) :
    ∫ ω, (exp (θ • ∑ i ∈ s, X i ω)).trace ∂μ ≤
      (exp (((Real.exp (θ * R) - 1) / R) • ∑ i ∈ s, ∫ ω, X i ω ∂μ)).trace := by
  set c : ℝ := (Real.exp (θ * R) - 1) / R
  set W : ι → Ω → Matrix d d ℝ := fun i ω ↦ θ • X i ω
  have hW_ind : iIndepFun W μ := hX_ind.comp (fun _ M ↦ θ • M) (fun _ ↦ measurable_const_smul θ)
  have hW_m i : AEMeasurable (W i) μ := (hX_meas i).const_smul θ
  have hW_s i (hi : i ∈ s) : ∀ᵐ ω ∂μ, (W i ω).IsSymm := by
    filter_upwards [hX_psd i hi] with ω hω
    exact (isHermitian_iff_isSymm.mp hω.isHermitian).smul θ
  have hW_b i (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ |θ| * R := by
    filter_upwards [hX_bdd i hi] with ω hω
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ)
  have hmaster := integral_trace_exp_add_sum_le hW_ind hW_m hW_s hW_b isSymm_zero
  simp only [zero_add] at hmaster
  have hsum_le : ∑ i ∈ s, cfc Real.log (∫ ω, exp (W i ω) ∂μ) ≤
      c • ∑ i ∈ s, ∫ ω, X i ω ∂μ := by
    rw [smul_sum]
    exact sum_le_sum fun i hi ↦
      cfc_log_integral_exp_smul_le_of_posSemidef (hX_meas i) (hX_psd i hi) hR (hX_bdd i hi) θ
  have hsum_s : (∑ i ∈ s, cfc Real.log (∫ ω, exp (W i ω) ∂μ)).IsSymm :=
    isSymm_finsetSum_mc fun _ _ ↦
      isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  have hrew : (fun ω ↦ (exp (θ • ∑ i ∈ s, X i ω)).trace) =
      fun ω ↦ (exp (∑ i ∈ s, W i ω)).trace := by
    ext ω; simp [W, smul_sum]
  rw [hrew]
  exact hmaster.trans (trace_exp_le_of_le_real hsum_s hsum_le)

/-- **Upper-tail Matrix Chernoff trace-exponential MGF bound**: for independent bounded PSD
matrices `X i` (`i ∈ s`, `‖X i‖ ≤ R`, `R > 0`), `μ_max ≥ (∑ i ∈ s, ∫ X i).lambdaMax`, and
`θ ≥ 0`, `∫ (exp (θ • ∑ X i)).trace ≤ card d * exp (((exp (θ * R) - 1) / R) * μ_max)`. -/
theorem integral_trace_exp_smul_sum_le_upper {ι : Type*} {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_psd : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) {R : ℝ} (hR : 0 < R)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R) {μ_max : ℝ}
    (hμ_max : (∑ i ∈ s, ∫ ω, X i ω ∂μ).lambdaMax ≤ μ_max) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ω, (exp (θ • ∑ i ∈ s, X i ω)).trace ∂μ ≤
      (Fintype.card d : ℝ) * Real.exp (((Real.exp (θ * R) - 1) / R) * μ_max) := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    set E : Matrix d d ℝ := ∑ i ∈ s, ∫ ω, X i ω ∂μ
    set c : ℝ := (Real.exp (θ * R) - 1) / R
    have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ hR.le))) hR.le
    have hEs : E.IsSymm := isSymm_finsetSum_mc fun i hi ↦
      isSymm_integral_mc (Integrable.of_bound (hX_meas i).aestronglyMeasurable R (hX_bdd i hi))
        (by filter_upwards [hX_psd i hi] with ω hω; exact isHermitian_iff_isSymm.mp hω.isHermitian)
    have hEle : E ≤ μ_max • (1 : Matrix d d ℝ) :=
      (hEs.lambdaMax_le_iff_le_smul_one μ_max).mp hμ_max
    have hcE_le : c • E ≤ (c * μ_max) • (1 : Matrix d d ℝ) := by
      rw [mul_smul, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hEle).smul hc
    exact (integral_trace_exp_smul_sum_le_exp_sum hX_ind hX_meas hX_psd hR hX_bdd θ).trans
      ((trace_exp_le_of_le_real (hEs.smul c) hcE_le).trans_eq (trace_exp_smul_one_eq _))
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp [Fintype.card_eq_zero]

/-- **Lower-tail Matrix Chernoff trace-exponential MGF bound**: for independent bounded PSD
matrices `X i` (`i ∈ s`, `‖X i‖ ≤ R`, `R > 0`), `μ_min ≤ (∑ i ∈ s, ∫ X i).lambdaMin`, and
`θ ≤ 0`, `∫ (exp (θ • ∑ X i)).trace ≤ card d * exp (((exp (θ * R) - 1) / R) * μ_min)`. -/
theorem integral_trace_exp_smul_sum_le_lower {ι : Type*} {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_psd : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) {R : ℝ} (hR : 0 < R)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R) {μ_min : ℝ}
    (hμ_min : μ_min ≤ (∑ i ∈ s, ∫ ω, X i ω ∂μ).lambdaMin) {θ : ℝ} (hθ : θ ≤ 0) :
    ∫ ω, (exp (θ • ∑ i ∈ s, X i ω)).trace ∂μ ≤
      (Fintype.card d : ℝ) * Real.exp (((Real.exp (θ * R) - 1) / R) * μ_min) := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    set E : Matrix d d ℝ := ∑ i ∈ s, ∫ ω, X i ω ∂μ
    set c : ℝ := (Real.exp (θ * R) - 1) / R
    have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hθ hR.le))) hR.le
    have hEs : E.IsSymm := isSymm_finsetSum_mc fun i hi ↦
      isSymm_integral_mc (Integrable.of_bound (hX_meas i).aestronglyMeasurable R (hX_bdd i hi))
        (by filter_upwards [hX_psd i hi] with ω hω; exact isHermitian_iff_isSymm.mp hω.isHermitian)
    have hEle : μ_min • (1 : Matrix d d ℝ) ≤ E :=
      (hEs.le_lambdaMin_iff_smul_one_le μ_min).mp hμ_min
    have hcE_le : c • E ≤ (c * μ_min) • (1 : Matrix d d ℝ) := by
      rw [mul_smul, Matrix.le_iff]
      have heq : c • (μ_min • (1 : Matrix d d ℝ)) - c • E = (-c) • (E - μ_min • 1) := by
        rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]
      rw [heq]
      exact (Matrix.le_iff.mp hEle).smul (neg_nonneg.mpr hc)
    exact (integral_trace_exp_smul_sum_le_exp_sum hX_ind hX_meas hX_psd hR hX_bdd θ).trans
      ((trace_exp_le_of_le_real (hEs.smul c) hcE_le).trans_eq (trace_exp_smul_one_eq _))
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp [Fintype.card_eq_zero]

end RandomMatrixMGF

end MGFBounds

/-! ### 4. Matrix Chernoff Tail Inequalities (Tropp 2012, Theorem 1.1) -/

section TailBounds

variable {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private lemma integrable_trace_exp_smul_sum_mc {X : ι → Ω → Matrix d d ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_psd : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) {R : ℝ}
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R) (θ : ℝ) :
    Integrable (fun ω ↦ (exp (θ • ∑ i ∈ s, X i ω)).trace) μ := by
  have hY_meas := aemeasurable_finsetSum_mc hX_meas s
  have hc : Continuous fun M : Matrix d d ℝ ↦ (exp (θ • M)).trace :=
    (continuous_trace_mc (d := d)).comp
      ((continuous_exp_real_mc (d := d)).comp (continuous_const_smul θ))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hY_meas).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (|θ| * ((s.card : ℝ) * R))) ?_
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_psd,
    (ae_ball_iff s.countable_toSet).mpr hX_bdd] with ω hpsd hbdd
  have hYs : (θ • ∑ i ∈ s, X i ω).IsSymm :=
    (isSymm_finsetSum_mc fun i hi ↦ isHermitian_iff_isSymm.mp (hpsd i hi).isHermitian).smul θ
  have hYb : ‖θ • ∑ i ∈ s, X i ω‖ ≤ |θ| * ((s.card : ℝ) * R) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le s fun i ↦ X i ω).trans ((sum_le_sum fun i hi ↦ hbdd i hi).trans (by simp)))
      (abs_nonneg θ)
  exact (norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_exp_le_of_symm_mc hYs hYb) (Nat.cast_nonneg _))

private lemma exp_mul_le_trace_exp_of_lambdaMax_ge [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) {θ t : ℝ} (hθ : 0 ≤ θ) (ht : t ≤ A.lambdaMax) :
    Real.exp (θ * t) ≤ (exp (θ • A)).trace := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_smul_eq_sum_mc hA θ]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ ht) hθ)).trans
    (single_le_sum (f := fun i : d ↦ Real.exp (θ * hA.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀))

private lemma exp_mul_le_trace_exp_of_lambdaMin_le [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) {θ t : ℝ} (hθ : θ ≤ 0) (ht : A.lambdaMin ≤ t) :
    Real.exp (θ * t) ≤ (exp (θ • A)).trace := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMin
  rw [trace_exp_smul_eq_sum_mc hA θ]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hi₀ ▸ ht) hθ)).trans
    (single_le_sum (f := fun i : d ↦ Real.exp (θ * hA.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀))

/-- **Matrix Chernoff upper-tail inequality (Tropp 2012, Theorem 1.1)**: on nonempty `d`, for
independent bounded positive-semidefinite random matrices `X i` (`i ∈ s`, `‖X i‖ ≤ R` a.e. with
`R > 0`), `(∑ i ∈ s, ∫ X i).lambdaMax ≤ μ_max`, and every `δ ≥ 0`,
`μ.real {ω | (1 + δ) * μ_max ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
  card d * exp (-(μ_max / R) * chernoffUpperRate δ)`. -/
theorem matrix_chernoff_lambdaMax_ge [Nonempty d] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_psd : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) {R : ℝ} (hR : 0 < R)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R) {μ_max : ℝ}
    (hμ_max : (∑ i ∈ s, ∫ ω, X i ω ∂μ).lambdaMax ≤ μ_max) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * μ_max ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(μ_max / R) * chernoffUpperRate δ) := by
  have h1d : 0 < 1 + δ := by linarith
  set θ : ℝ := Real.log (1 + δ) / R
  have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg (by linarith)) hR.le
  set t : ℝ := (1 + δ) * μ_max
  set f : Ω → ℝ := fun ω ↦ (exp (θ • ∑ i ∈ s, X i ω)).trace
  have hYs : ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω).IsSymm := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_psd] with ω hω
    exact isSymm_finsetSum_mc fun i hi ↦ isHermitian_iff_isSymm.mp (hω i hi).isHermitian
  have hsub : {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ⊆
      {ω | Real.exp (θ * t) ≤ f ω} ∪ {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} := fun ω hω ↦
    if hsy : (∑ i ∈ s, X i ω).IsSymm then
      Or.inl (exp_mul_le_trace_exp_of_lambdaMax_ge (isHermitian_iff_isSymm.mpr hsy) hθ hω)
    else Or.inr hsy
  have hmeas_le : μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      μ.real {ω | Real.exp (θ * t) ≤ f ω} := by
    have hnull : μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} = 0 := by
      simp [Measure.real, ae_iff.mp hYs]
    calc μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax}
        ≤ μ.real ({ω | Real.exp (θ * t) ≤ f ω} ∪ {ω | ¬ (∑ i ∈ s, X i ω).IsSymm}) :=
          measureReal_mono hsub
      _ ≤ μ.real {ω | Real.exp (θ * t) ≤ f ω} + μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} :=
          measureReal_union_le _ _
      _ = μ.real {ω | Real.exp (θ * t) ≤ f ω} := by rw [hnull, add_zero]
  have hmarkov : Real.exp (θ * t) * μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      ∫ ω, f ω ∂μ :=
    (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg (by
        filter_upwards [hYs] with ω hω
        change 0 ≤ (exp (θ • ∑ i ∈ s, X i ω)).trace
        rw [trace_exp_smul_eq_sum_mc (isHermitian_iff_isSymm.mpr hω) θ]
        exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le)
        (integrable_trace_exp_smul_sum_mc hX_meas hX_psd hX_bdd θ) (Real.exp (θ * t)))
  have hmgf := integral_trace_exp_smul_sum_le_upper hX_ind hX_meas hX_psd hR hX_bdd hμ_max hθ
  have hmul : Real.exp (θ * t) * μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (((Real.exp (θ * R) - 1) / R) * μ_max) :=
    hmarkov.trans hmgf
  have hdiv := (le_div_iff₀' (Real.exp_pos (θ * t))).mpr hmul
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  have hθR : θ * R = Real.log (1 + δ) := div_mul_cancel₀ _ hR.ne'
  rw [hθR, Real.exp_log h1d, chernoffUpperRate_def]
  have hθt : θ * t = (μ_max / R) * ((1 + δ) * Real.log (1 + δ)) := by
    simp only [θ, t]; ring
  rw [hθt]; ring

/-- **Matrix Chernoff lower-tail inequality (Tropp 2012, Theorem 1.1)**: on nonempty `d`, for
independent bounded positive-semidefinite random matrices `X i` (`i ∈ s`, `‖X i‖ ≤ R` a.e. with
`R > 0`), `μ_min ≤ (∑ i ∈ s, ∫ X i).lambdaMin`, and every `δ ∈ [0, 1)`,
`μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ (1 - δ) * μ_min} ≤
  card d * exp (-(μ_min / R) * chernoffLowerRate δ)`. -/
theorem matrix_chernoff_lambdaMin_le [Nonempty d] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_psd : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) {R : ℝ} (hR : 0 < R)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R) {μ_min : ℝ}
    (hμ_min : μ_min ≤ (∑ i ∈ s, ∫ ω, X i ω ∂μ).lambdaMin) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ (1 - δ) * μ_min} ≤
      (Fintype.card d : ℝ) * Real.exp (-(μ_min / R) * chernoffLowerRate δ) := by
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  set θ : ℝ := Real.log (1 - δ) / R
  have hθ : θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h1d.le (by linarith)) hR.le
  set t : ℝ := (1 - δ) * μ_min
  set f : Ω → ℝ := fun ω ↦ (exp (θ • ∑ i ∈ s, X i ω)).trace
  have hYs : ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω).IsSymm := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_psd] with ω hω
    exact isSymm_finsetSum_mc fun i hi ↦ isHermitian_iff_isSymm.mp (hω i hi).isHermitian
  have hsub : {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ⊆
      {ω | Real.exp (θ * t) ≤ f ω} ∪ {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} := fun ω hω ↦
    if hsy : (∑ i ∈ s, X i ω).IsSymm then
      Or.inl (exp_mul_le_trace_exp_of_lambdaMin_le (isHermitian_iff_isSymm.mpr hsy) hθ hω)
    else Or.inr hsy
  have hmeas_le : μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
      μ.real {ω | Real.exp (θ * t) ≤ f ω} := by
    have hnull : μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} = 0 := by
      simp [Measure.real, ae_iff.mp hYs]
    calc μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t}
        ≤ μ.real ({ω | Real.exp (θ * t) ≤ f ω} ∪ {ω | ¬ (∑ i ∈ s, X i ω).IsSymm}) :=
          measureReal_mono hsub
      _ ≤ μ.real {ω | Real.exp (θ * t) ≤ f ω} + μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} :=
          measureReal_union_le _ _
      _ = μ.real {ω | Real.exp (θ * t) ≤ f ω} := by rw [hnull, add_zero]
  have hmarkov : Real.exp (θ * t) * μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
      ∫ ω, f ω ∂μ :=
    (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg (by
        filter_upwards [hYs] with ω hω
        change 0 ≤ (exp (θ • ∑ i ∈ s, X i ω)).trace
        rw [trace_exp_smul_eq_sum_mc (isHermitian_iff_isSymm.mpr hω) θ]
        exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le)
        (integrable_trace_exp_smul_sum_mc hX_meas hX_psd hX_bdd θ) (Real.exp (θ * t)))
  have hmgf := integral_trace_exp_smul_sum_le_lower hX_ind hX_meas hX_psd hR hX_bdd hμ_min hθ
  have hmul : Real.exp (θ * t) * μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
      (Fintype.card d : ℝ) * Real.exp (((Real.exp (θ * R) - 1) / R) * μ_min) :=
    hmarkov.trans hmgf
  have hdiv := (le_div_iff₀' (Real.exp_pos (θ * t))).mpr hmul
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  have hθR : θ * R = Real.log (1 - δ) := div_mul_cancel₀ _ hR.ne'
  rw [hθR, Real.exp_log h1d, chernoffLowerRate_def]
  have hθt : θ * t = (μ_min / R) * ((1 - δ) * Real.log (1 - δ)) := by
    simp only [θ, t]; ring
  rw [hθt]; ring

/-- **Two-sided isotropic operator-norm Matrix Chernoff inequality**: for `M > 0` independent
isotropic PSD random matrices `X i : Ω → Matrix d d ℝ` with `∫ ω, X i ω ∂μ = 1` and `‖X i ω‖ ≤ K`
(`K > 0`) a.e., and every `δ ∈ (0, 1)`,
`μ.real {ω | δ < ‖(M : ℝ)⁻¹ • (∑ i : Fin M, X i ω) - 1‖} ≤
  2 * card d * exp (-(M : ℝ) * chernoffUpperRate δ / K)`. -/
theorem matrix_chernoff_norm_avg_sub_one_gt {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    {K : ℝ} (hK : 0 < K) (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | δ < ‖((M : ℝ)⁻¹ • ∑ i : Fin M, X i ω) - 1‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(M : ℝ) * chernoffUpperRate δ / K) := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsum_mean :
        ∑ i ∈ (univ : Finset (Fin M)), ∫ ω, X i ω ∂μ = (M : ℝ) • (1 : Matrix d d ℝ) := by
      simp [hX_mean, Nat.cast_smul_eq_nsmul]
    have hlam_max : (∑ i ∈ (univ : Finset (Fin M)), ∫ ω, X i ω ∂μ).lambdaMax ≤ (M : ℝ) := by
      rw [hsum_mean, isSymm_one.lambdaMax_smul hMpos.le, lambdaMax_one, mul_one]
    have hlam_min : (M : ℝ) ≤ (∑ i ∈ (univ : Finset (Fin M)), ∫ ω, X i ω ∂μ).lambdaMin := by
      rw [hsum_mean, isSymm_one.lambdaMin_smul hMpos.le, lambdaMin_one, mul_one]
    have hup := matrix_chernoff_lambdaMax_ge hX_ind hX_meas (s := univ) (fun i _ ↦ hX_psd i)
      hK (fun i _ ↦ hX_bdd i) hlam_max hδ0.le
    have hlo := matrix_chernoff_lambdaMin_le hX_ind hX_meas (s := univ) (fun i _ ↦ hX_psd i)
      hK (fun i _ ↦ hX_bdd i) hlam_min hδ0.le hδ1
    have hlo' : μ.real {ω | (∑ i : Fin M, X i ω).lambdaMin ≤ (1 - δ) * (M : ℝ)} ≤
        (Fintype.card d : ℝ) * Real.exp (-((M : ℝ) / K) * chernoffUpperRate δ) :=
      hlo.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hrate := chernoffUpperRate_le_chernoffLowerRate hδ0.le hδ1
        have hMK : 0 ≤ (M : ℝ) / K := div_nonneg hMpos.le hK.le
        nlinarith)) (Nat.cast_nonneg _))
    have hYs : ∀ᵐ ω ∂μ, (∑ i : Fin M, X i ω).IsSymm := by
      filter_upwards [(ae_ball_iff (univ : Finset (Fin M)).countable_toSet).mpr
        (fun i _ ↦ hX_psd i)] with ω hω
      exact isSymm_finsetSum_mc fun i hi ↦ isHermitian_iff_isSymm.mp (hω i hi).isHermitian
    set E_up : Set Ω := {ω | (1 + δ) * (M : ℝ) ≤ (∑ i : Fin M, X i ω).lambdaMax}
    set E_lo : Set Ω := {ω | (∑ i : Fin M, X i ω).lambdaMin ≤ (1 - δ) * (M : ℝ)}
    have hsub : {ω | δ < ‖((M : ℝ)⁻¹ • ∑ i : Fin M, X i ω) - 1‖} ⊆
        (E_up ∪ E_lo) ∪ {ω | ¬ (∑ i : Fin M, X i ω).IsSymm} := by
      intro ω hω
      by_cases hsy : (∑ i : Fin M, X i ω).IsSymm
      · left
        have hnotle : ¬ ‖((M : ℝ)⁻¹ • ∑ i : Fin M, X i ω) - 1‖ ≤ δ := not_le.mpr hω
        rw [(hsy.smul (M : ℝ)⁻¹).norm_sub_one_le_iff_loewner δ, not_and_or] at hnotle
        rcases hnotle with h1 | h2
        · right
          rw [← (hsy.smul (M : ℝ)⁻¹).le_lambdaMin_iff_smul_one_le,
            hsy.lambdaMin_smul (inv_nonneg.mpr hMpos.le), not_le] at h1
          have hmul := (mul_lt_mul_of_pos_left h1 hMpos).le
          rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul, mul_comm] at hmul
          exact hmul
        · left
          rw [← (hsy.smul (M : ℝ)⁻¹).lambdaMax_le_iff_le_smul_one,
            hsy.lambdaMax_smul (inv_nonneg.mpr hMpos.le), not_le] at h2
          have hmul := (mul_lt_mul_of_pos_left h2 hMpos).le
          rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul, mul_comm] at hmul
          exact hmul
      · exact Or.inr hsy
    have hnull : μ.real {ω | ¬ (∑ i : Fin M, X i ω).IsSymm} = 0 := by
      simp [Measure.real, ae_iff.mp hYs]
    have hunion : μ.real {ω | δ < ‖((M : ℝ)⁻¹ • ∑ i : Fin M, X i ω) - 1‖} ≤
        μ.real E_up + μ.real E_lo := by
      calc μ.real {ω | δ < ‖((M : ℝ)⁻¹ • ∑ i : Fin M, X i ω) - 1‖}
          ≤ μ.real ((E_up ∪ E_lo) ∪ {ω | ¬ (∑ i : Fin M, X i ω).IsSymm}) :=
            measureReal_mono hsub
        _ ≤ μ.real (E_up ∪ E_lo) + μ.real {ω | ¬ (∑ i : Fin M, X i ω).IsSymm} :=
            measureReal_union_le _ _
        _ = μ.real (E_up ∪ E_lo) := by rw [hnull, add_zero]
        _ ≤ μ.real E_up + μ.real E_lo := measureReal_union_le _ _
    have hexp_eq : -((M : ℝ) / K) * chernoffUpperRate δ =
        -(M : ℝ) * chernoffUpperRate δ / K := by ring
    rw [hexp_eq] at hup hlo'
    linarith
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hempty : {ω : Ω | δ < ‖((M : ℝ)⁻¹ • ∑ i : Fin M, X i ω) - 1‖} = ∅ := by
      ext ω
      have h0 : ((M : ℝ)⁻¹ • ∑ i : Fin M, X i ω) - 1 = 0 := Subsingleton.elim _ _
      simp [h0, not_lt.mpr hδ0.le]
    rw [hempty, measureReal_empty, Fintype.card_eq_zero]; simp

/-- **High-probability two-sided Loewner sandwich for isotropic averages**: complement form of
`matrix_chernoff_norm_avg_sub_one_gt`, showing that `(M : ℝ)⁻¹ • ∑ i, X i` lies in the Loewner
interval `[(1 - δ) • 1, (1 + δ) • 1]` with probability at least
`1 - 2 * card d * exp (-(M : ℝ) * chernoffUpperRate δ / K)`. -/
theorem matrix_chernoff_loewner_avg {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    {K : ℝ} (hK : 0 < K) (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - 2 * (Fintype.card d : ℝ) * Real.exp (-(M : ℝ) * chernoffUpperRate δ / K) ≤
      μ.real {ω | (1 - δ) • (1 : Matrix d d ℝ) ≤ (M : ℝ)⁻¹ • ∑ i : Fin M, X i ω ∧
        (M : ℝ)⁻¹ • ∑ i : Fin M, X i ω ≤ (1 + δ) • (1 : Matrix d d ℝ)} := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have hgt := matrix_chernoff_norm_avg_sub_one_gt hM hX_ind hX_meas hX_psd hK hX_bdd hX_mean
      hδ0 hδ1
    set A : Ω → Matrix d d ℝ := fun ω ↦ (M : ℝ)⁻¹ • ∑ i : Fin M, X i ω
    set G : Set Ω := {ω | (1 - δ) • (1 : Matrix d d ℝ) ≤ A ω ∧ A ω ≤ (1 + δ) • (1 : Matrix d d ℝ)}
    set B : Set Ω := {ω | δ < ‖A ω - 1‖}
    have hAs : ∀ᵐ ω ∂μ, (A ω).IsSymm := by
      filter_upwards [(ae_ball_iff (univ : Finset (Fin M)).countable_toSet).mpr
        (fun i _ ↦ hX_psd i)] with ω hω
      exact (isSymm_finsetSum_mc fun i hi ↦ isHermitian_iff_isSymm.mp (hω i hi).isHermitian).smul _
    have huniv : (Set.univ : Set Ω) ⊆ (G ∪ B) ∪ {ω | ¬ (A ω).IsSymm} := by
      intro ω _
      by_cases hsy : (A ω).IsSymm
      · left
        by_cases hle : ‖A ω - 1‖ ≤ δ
        · exact Or.inl ((hsy.norm_sub_one_le_iff_loewner δ).mp hle)
        · exact Or.inr (lt_of_not_ge hle)
      · exact Or.inr hsy
    have hnull : μ.real {ω | ¬ (A ω).IsSymm} = 0 := by simp [Measure.real, ae_iff.mp hAs]
    have h1 : (1 : ℝ) ≤ μ.real G + μ.real B := by
      calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
        _ ≤ μ.real ((G ∪ B) ∪ {ω | ¬ (A ω).IsSymm}) := measureReal_mono huniv
        _ ≤ μ.real (G ∪ B) + μ.real {ω | ¬ (A ω).IsSymm} := measureReal_union_le _ _
        _ = μ.real (G ∪ B) := by rw [hnull, add_zero]
        _ ≤ μ.real G + μ.real B := measureReal_union_le _ _
    linarith
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hG : {ω : Ω | (1 - δ) • (1 : Matrix d d ℝ) ≤ (M : ℝ)⁻¹ • ∑ i : Fin M, X i ω ∧
        (M : ℝ)⁻¹ • ∑ i : Fin M, X i ω ≤ (1 + δ) • (1 : Matrix d d ℝ)} = Set.univ := by
      ext ω
      simp [Subsingleton.elim ((1 - δ) • (1 : Matrix d d ℝ)) ((M : ℝ)⁻¹ • ∑ i : Fin M, X i ω),
        Subsingleton.elim ((M : ℝ)⁻¹ • ∑ i : Fin M, X i ω) ((1 + δ) • (1 : Matrix d d ℝ))]
    rw [hG, probReal_univ, Fintype.card_eq_zero]; simp

end TailBounds

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma iIndepFun_fin1_mc {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin 1 → Ω → β) : iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
  · simp
  · have hs : s = {i} := by
      ext j; simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim j i, fun h ↦ h ▸ hi⟩
    subst hs; simp

private lemma prob_fin2_uniform_mc :
    IsProbabilityMeasure (((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 2))) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- **Strict rate separation**: at `δ = 1 / 2`,
`chernoffUpperRate (1 / 2) < chernoffLowerRate (1 / 2)`, showing that the lower tail strictly
dominates the upper tail for the same relative deviation. -/
theorem chernoffUpperRate_lt_chernoffLowerRate_half :
    chernoffUpperRate (1 / 2) < chernoffLowerRate (1 / 2) := by
  rw [chernoffUpperRate_def, chernoffLowerRate_def]
  have hdiff : ((1 / 2 : ℝ) + (1 - 1 / 2) * Real.log (1 - 1 / 2)) -
      ((1 + 1 / 2) * Real.log (1 + 1 / 2) - 1 / 2) =
      1 - Real.log (3 / 2 * Real.sqrt 3) := by
    have h1 : (1 - (1 / 2 : ℝ)) = 2⁻¹ := by norm_num
    have h2 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
    rw [h1, h2, Real.log_inv, Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hlt : 3 / 2 * Real.sqrt 3 < Real.exp 1 := by
    have hsq : (3 / 2 * Real.sqrt 3) ^ 2 < (Real.exp 1) ^ 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : (3 / 2 * Real.sqrt 3) ^ 2 = 27 / 4 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [h3]; nlinarith
    by_contra h
    push Not at h
    linarith [pow_le_pow_left₀ (Real.exp_pos 1).le h 2]
  have hlog_lt : Real.log (3 / 2 * Real.sqrt 3) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    exact hlt
  linarith

/-- **Non-vacuity witness on `Fin 2`**: on the two-point uniform probability space `Fin 2` with
`X 0 = ![2 • 1, 0]` (a single independent isotropic PSD summand with `K = 2` and mean `1`),
both `matrix_chernoff_lambdaMax_ge` and `matrix_chernoff_lambdaMin_le` apply with exact tail
probability `1 / 2` at `δ = 1 / 2`. -/
theorem matrix_chernoff_witness_fin_two :
    ∃ (μ : Measure (Fin 2)) (X : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, AEMeasurable (X i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) ∧ (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (2 : ℝ)) ∧
        (∀ i, ∫ ω, X i ω ∂μ = 1) ∧
        μ.real {ω : Fin 2 | (1 + (1 / 2 : ℝ)) * 1 ≤ (∑ i : Fin 1, X i ω).lambdaMax} = 1 / 2 ∧
        μ.real {ω : Fin 2 | (∑ i : Fin 1, X i ω).lambdaMin ≤ (1 - (1 / 2 : ℝ)) * 1} = 1 / 2 ∧
        μ.real {ω : Fin 2 | (1 + (1 / 2 : ℝ)) * 1 ≤ (∑ i : Fin 1, X i ω).lambdaMax} ≤
          (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 / 2 : ℝ) * chernoffUpperRate (1 / 2)) ∧
        μ.real {ω : Fin 2 | (∑ i : Fin 1, X i ω).lambdaMin ≤ (1 - (1 / 2 : ℝ)) * 1} ≤
          (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 / 2 : ℝ) * chernoffLowerRate (1 / 2)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ_prob : IsProbabilityMeasure μ := prob_fin2_uniform_mc
  let X : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦
    if ω = 0 then (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0
  have hX_ind : iIndepFun X μ := iIndepFun_fin1_mc X
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i ↦ (measurable_of_finite (X i)).aemeasurable
  have hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef := fun _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [X]; split_ifs
      · exact PosDef.one.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 2)
      · exact PosSemidef.zero
  have hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (2 : ℝ) := fun _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [X]; split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ)]
      · norm_num
  have hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 1 := fun _ ↦ by
    rw [integral_fintype Integrable.of_finite]
    simp [μ, X, Measure.real, smul_smul]
  have hsum_mean : ∑ i ∈ (univ : Finset (Fin 1)), ∫ ω, X i ω ∂μ = 1 := by simp [hX_mean]
  have hlamMax2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).lambdaMax = 2 := by
    rw [isSymm_one.lambdaMax_smul (by norm_num : (0 : ℝ) ≤ 2), lambdaMax_one, mul_one]
  have hlamMin2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).lambdaMin = 2 := by
    rw [isSymm_one.lambdaMin_smul (by norm_num : (0 : ℝ) ≤ 2), lambdaMin_one, mul_one]
  have hup_set : {ω : Fin 2 | (1 + (1 / 2 : ℝ)) * 1 ≤ (∑ i : Fin 1, X i ω).lambdaMax} = {0} := by
    ext ω; rw [mem_ofPred_eq, mem_singleton_iff]
    fin_cases ω
    · simp only [Fin.zero_eta, Finset.univ_unique, Fin.default_eq_zero, sum_singleton, X,
        ↓reduceIte, hlamMax2, iff_true]
      norm_num
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.mk_one, Finset.univ_unique, Fin.default_eq_zero, sum_singleton, X,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h10 h)), lambdaMax_zero, h10, iff_false, not_le]
      norm_num
  have hlo_set : {ω : Fin 2 | (∑ i : Fin 1, X i ω).lambdaMin ≤ (1 - (1 / 2 : ℝ)) * 1} = {1} := by
    ext ω; rw [mem_ofPred_eq, mem_singleton_iff]
    fin_cases ω
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [Fin.zero_eta, Finset.univ_unique, Fin.default_eq_zero, sum_singleton, X,
        ↓reduceIte, hlamMin2, h01, iff_false, not_le]
      norm_num
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.mk_one, Finset.univ_unique, Fin.default_eq_zero, sum_singleton, X,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h10 h)), lambdaMin_zero, iff_true]
      norm_num
  have hup_prob : μ.real {ω : Fin 2 | (1 + (1 / 2 : ℝ)) * 1 ≤ (∑ i : Fin 1, X i ω).lambdaMax} =
      1 / 2 := by
    rw [hup_set, Measure.real]; simp [μ]
  have hlo_prob : μ.real {ω : Fin 2 | (∑ i : Fin 1, X i ω).lambdaMin ≤ (1 - (1 / 2 : ℝ)) * 1} =
      1 / 2 := by
    rw [hlo_set, Measure.real]; simp [μ]
  refine ⟨μ, X, hμ_prob, hX_ind, hX_meas, hX_psd, hX_bdd, hX_mean, hup_prob, hlo_prob, ?_, ?_⟩
  · exact matrix_chernoff_lambdaMax_ge hX_ind hX_meas (s := univ) (fun i _ ↦ hX_psd i)
      (by norm_num : (0 : ℝ) < 2) (fun i _ ↦ hX_bdd i)
      (by rw [hsum_mean, lambdaMax_one]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · exact matrix_chernoff_lambdaMin_le hX_ind hX_meas (s := univ) (fun i _ ↦ hX_psd i)
      (by norm_num : (0 : ℝ) < 2) (fun i _ ↦ hX_bdd i)
      (by rw [hsum_mean, lambdaMin_one]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)

/-- **Sharpness of the norm bound `‖X i‖ ≤ R`**: on `Fin 2` with `X 0 = ![2 • 1, 0]` (mean `1`,
PSD, `‖X 0 0‖ = 2`), substituting the invalid smaller bound `R = 1 / 10` makes the Matrix Chernoff
upper-tail RHS strictly smaller than the true tail probability `1 / 2`. -/
theorem not_matrix_chernoff_without_norm_bound_fin_two :
    ∃ (μ : Measure (Fin 2)) (X : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) ∧
        (∑ i : Fin 1, ∫ ω, X i ω ∂μ).lambdaMax = 1 ∧
        (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 / (1 / 10 : ℝ)) * chernoffUpperRate 1) <
          μ.real {ω : Fin 2 | (1 + (1 : ℝ)) * 1 ≤ (∑ i : Fin 1, X i ω).lambdaMax} := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ_prob : IsProbabilityMeasure μ := prob_fin2_uniform_mc
  let X : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦
    if ω = 0 then (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0
  have hX_ind : iIndepFun X μ := iIndepFun_fin1_mc X
  have hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef := fun _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [X]; split_ifs
      · exact PosDef.one.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 2)
      · exact PosSemidef.zero
  have hmean : ∑ i : Fin 1, ∫ ω, X i ω ∂μ = 1 := by
    rw [Finset.univ_unique, Fin.default_eq_zero, sum_singleton,
      integral_fintype Integrable.of_finite]
    simp [μ, X, Measure.real, smul_smul]
  have hlamMax2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).lambdaMax = 2 := by
    rw [isSymm_one.lambdaMax_smul (by norm_num : (0 : ℝ) ≤ 2), lambdaMax_one, mul_one]
  have hprob : μ.real {ω : Fin 2 | (1 + (1 : ℝ)) * 1 ≤ (∑ i : Fin 1, X i ω).lambdaMax} = 1 / 2 := by
    rw [show {ω : Fin 2 | (1 + (1 : ℝ)) * 1 ≤ (∑ i : Fin 1, X i ω).lambdaMax} = {0} by
      ext ω; rw [mem_ofPred_eq, mem_singleton_iff]
      fin_cases ω
      · simp only [Fin.zero_eta, Finset.univ_unique, Fin.default_eq_zero, sum_singleton, X,
          ↓reduceIte, hlamMax2, iff_true]
        norm_num
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.mk_one, Finset.univ_unique, Fin.default_eq_zero, sum_singleton, X,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h10 h)), lambdaMax_zero, h10, iff_false, not_le]
        norm_num, Measure.real]
    simp [μ]
  refine ⟨μ, X, hμ_prob, hX_ind, hX_psd, by rw [hmean, lambdaMax_one], ?_⟩
  rw [hprob, Fintype.card_fin]
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hrate : (38 / 100 : ℝ) < chernoffUpperRate 1 := by
    rw [chernoffUpperRate_def]; norm_num; linarith
  have hexp_lt : Real.exp (-(1 / (1 / 10 : ℝ)) * chernoffUpperRate 1) < 1 / 4 := by
    have harg : -(1 / (1 / 10 : ℝ)) * chernoffUpperRate 1 < -3 := by linarith
    have he3 : (4 : ℝ) < Real.exp 3 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
      simp [sum_range_succ, Nat.factorial] at h1; linarith
    calc Real.exp (-(1 / (1 / 10 : ℝ)) * chernoffUpperRate 1)
        < Real.exp (-3) := Real.exp_lt_exp.mpr harg
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ < 1 / 4 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) he3
  have hcard : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcard]
  linarith

/-- **Sharpness of positive semidefiniteness**: dropping `PosSemidef` breaks the PSD exponential
chord bound (`PosSemidef.exp_smul_le_one_add`) at `A = -1` on `Fin 2` with `R = 1`, `θ = 1`. -/
theorem not_matrix_chernoff_without_posSemidef_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    A.IsSymm ∧ ¬ A.PosSemidef ∧ ‖A‖ ≤ 1 ∧
      ¬ (exp ((1 : ℝ) • A) ≤ 1 + ((Real.exp (1 * 1) - 1) / 1) • A) := by
  intro A
  have hsymm : A.IsSymm := isSymm_one.neg
  have hnotpsd : ¬ A.PosSemidef := fun hpsd ↦ by
    have hq := hpsd.re_dotProduct_nonneg (Pi.single 0 1)
    simp [A, dotProduct, mulVec, Pi.single_apply] at hq
    linarith
  have hnorm : ‖A‖ ≤ 1 := by
    change ‖(-1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1; rw [norm_neg]; exact l2_opNorm_one_le
  refine ⟨hsymm, hnotpsd, hnorm, fun hle ↦ ?_⟩
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (Pi.single 0 1)
  have hexp : exp ((1 : ℝ) • A) = Real.exp (-1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [one_smul, ← cfc_real_exp_eq_exp_mc (isHermitian_iff_isSymm.mpr hsymm),
      show A = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (-1) by
        rw [Algebra.algebraMap_eq_smul_one, neg_smul, one_smul],
      cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  rw [hexp] at hq
  simp only [A, RCLike.re_to_real, star_trivial, sub_mulVec, add_mulVec, smul_mulVec, neg_mulVec,
    one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_neg, dotProduct_single,
    Pi.single_eq_same, mul_one, smul_eq_mul, div_one] at hq
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  linarith [Real.exp_pos (-1)]

end Witnesses

end Matrix
