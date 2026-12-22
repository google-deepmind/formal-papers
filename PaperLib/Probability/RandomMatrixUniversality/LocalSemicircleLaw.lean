module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleProof
import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Optimal Local Semicircle Law, Eigenvector Delocalization, and Sharpness Witnesses

Under standard Lean axioms, local spectral domain and control scale (`localLawDomain`,
`localLawControl`),
upper-half-plane semicircle Stieltjes transform bounds, deterministic eigenvector localization and
mesoscopic eigenvalue counting inequalities, the (under standard Lean axioms)
Erdős--Schlein--Yau--Yin optimal local
semicircle law (`erdos_schlein_yau_local_semicircle_law`), its consequences in Lean with standard
axioms (pointwise
convergence in probability, complete eigenvector delocalization, mesoscopic counting bounds, GUE,
unrescaled GOE, and rescaled GOE specializations), and (under standard Lean axioms) `1 × 1`/`2 × 2`
GUE base cases and
independence/flatness sharpness counterexamples.

## Main declarations

* `localLawDomain`, `localLawControl`, `norm_resolventTransform_semicircleReal_zero_one_lt_one`,
  `norm_resolventTransform_semicircleReal_zero_one_le_one`, `localLawControl_le_of_im_pos`.
* `Matrix.IsHermitian.norm_sq_eigenvector_le_im_mul_im_resolvent_diag`,
  `Matrix.IsHermitian.norm_sq_eigenvector_le_im_mul_norm_resolvent_diag`,
  `Matrix.IsHermitian.card_eigenvalues_Icc_le_two_mul_im_resolvent`.
* `erdos_schlein_yau_local_semicircle_law`,
  `erdos_schlein_yau_pointwise_local_law`, `eigenvector_delocalization_of_local_semicircle_law`,
  `mesoscopic_eigenvalue_count_bound`, `gue_local_semicircle_law`, `goe_local_semicircle_law`,
  `rescaled_goe_local_semicircle_law`.
* `gue_one_resolvent_base_case`, `gue_two_resolvent_base_case`, `correlatedRankOneMatrix`,
  `correlated_rank_one_local_law_failure`, `rademacherDiagMatrix`,
  `rademacher_diagonal_local_law_failure`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Under standard Lean axioms, subexponential scaling helpers -/

/-- Multiplying a variable with `HasSubexpTail` by a scalar of modulus `≤ 1` preserves the tail. -/
theorem HasSubexpTail.const_mul_of_norm_le_one {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℂ} {P : Measure Ω} [IsFiniteMeasure P] {ϑ B : ℝ} (h : HasSubexpTail X P ϑ B)
    {c : ℂ} (hc : ‖c‖ ≤ 1) : HasSubexpTail (fun ω ↦ c * X ω) P ϑ B := by
  have ⟨hϑ, hB, htail⟩ := (hasSubexpTail_def X P ϑ B).mp h
  refine (hasSubexpTail_def _ P ϑ B).mpr ⟨hϑ, hB, fun t ht ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans (htail t ht)
  simp only [mem_ofPred_eq, norm_mul] at hω ⊢
  exact hω.trans (mul_le_of_le_one_left (norm_nonneg _) hc)

/-- Rescaled GOE entries `√N * (√(N / (N + 1)) * H_{ij})` satisfy uniform `HasSubexpTail`. -/
theorem hasSubexpTail_rescaled_gaussianEnsemble_one (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    HasSubexpTail
      (fun g ↦ ((Real.sqrt N : ℝ) : ℂ) *
        (((Real.sqrt ((N : ℝ) / (N + 1)) : ℝ) : ℂ) • gaussianEnsemble 1 N g) i j)
      (gaussianMatrixMeasure N) 1 (2 * Real.exp 1) := by
  have hle : ‖((Real.sqrt ((N : ℝ) / (N + 1)) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have ⟨h1, h2, h3⟩ := (hasSubexpTail_def _ _ _ _).mp
    ((hasSubexpTail_gaussianEnsemble_one N hN i j).const_mul_of_norm_le_one hle)
  refine (hasSubexpTail_def _ _ _ _).mpr ⟨h1, h2, fun t ht ↦ ?_⟩
  convert h3 t ht using 3; ext g; simp only [Matrix.smul_apply, smul_eq_mul]; ring_nf

/-! ### Under standard Lean axioms, local spectral domain, semicircle bounds, and control scale -/

/-- Local spectral domain `{z : ℂ | |z.re| ≤ E₀ ∧ N ^ (-1 + ε) ≤ z.im ∧ z.im ≤ η₀}`. -/
def localLawDomain (N : ℕ) (ε E₀ η₀ : ℝ) : Set ℂ :=
  {z : ℂ | |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ z.im ∧ z.im ≤ η₀}

/-- Definitional expansion of `ProbabilityTheory.localLawDomain`. -/
theorem localLawDomain_def (N : ℕ) (ε E₀ η₀ : ℝ) :
    localLawDomain N ε E₀ η₀ =
      {z : ℂ | |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ z.im ∧ z.im ≤ η₀} := (rfl)

/-- Membership characterization for `ProbabilityTheory.localLawDomain`. -/
@[simp, grind =] theorem mem_localLawDomain_iff {N : ℕ} {ε E₀ η₀ : ℝ} {z : ℂ} :
    z ∈ localLawDomain N ε E₀ η₀ ↔
      |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ z.im ∧ z.im ≤ η₀ := Iff.rfl

/-- Every point of `localLawDomain N ε E₀ η₀` (`0 < N`) lies strictly in the upper half-plane. -/
theorem im_pos_of_mem_localLawDomain {N : ℕ} (hN : 0 < N) {ε E₀ η₀ : ℝ} {z : ℂ}
    (hz : z ∈ localLawDomain N ε E₀ η₀) : 0 < z.im :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _) hz.2.1

/-- Constructing points `E + η * I` in `localLawDomain N ε E₀ η₀`. -/
theorem mem_localLawDomain_of_im_ge {N : ℕ} {ε E₀ η₀ E η : ℝ} (hE : |E| ≤ E₀)
    (hη_lo : (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ η) (hη_hi : η ≤ η₀) :
    (E : ℂ) + (η : ℂ) * Complex.I ∈ localLawDomain N ε E₀ η₀ :=
  ⟨by simpa using hE, by simpa using hη_lo, by simpa using hη_hi⟩

/-- For `1 ≤ N`, `ε ≤ 1`, `0 ≤ E₀`, and `1 ≤ η₀`, `I ∈ localLawDomain N ε E₀ η₀`. -/
theorem I_mem_localLawDomain {N : ℕ} (hN : 1 ≤ N) {ε E₀ η₀ : ℝ} (hε : ε ≤ 1)
    (hE₀ : 0 ≤ E₀) (hη₀ : 1 ≤ η₀) : Complex.I ∈ localLawDomain N ε E₀ η₀ :=
  ⟨by simpa using hE₀,
    by simpa using Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN) (by linarith),
    by simpa using hη₀⟩

/-- Non-emptiness witness for `localLawDomain N ε E₀ η₀`. -/
theorem localLawDomain_nonempty {N : ℕ} (hN : 1 ≤ N) {ε E₀ η₀ : ℝ} (hε : ε ≤ 1)
    (hE₀ : 0 ≤ E₀) (hη₀ : 1 ≤ η₀) : (localLawDomain N ε E₀ η₀).Nonempty :=
  ⟨Complex.I, I_mem_localLawDomain hN hε hE₀ hη₀⟩

/-- Non-tautology witness: for `0 < N`, `0` never belongs to `localLawDomain N ε E₀ η₀`. -/
theorem zero_notMem_localLawDomain {N : ℕ} (hN : 0 < N) (ε E₀ η₀ : ℝ) :
    (0 : ℂ) ∉ localLawDomain N ε E₀ η₀ := fun h0 ↦ by
  have him := im_pos_of_mem_localLawDomain hN h0; simp at him

/-- In the upper half-plane, the standard semicircle Stieltjes transform has modulus `< 1`. -/
theorem norm_resolventTransform_semicircleReal_zero_one_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ < 1 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm_im
  have hquad : m * m + z * m + 1 = 0 := by
    simpa [m] using resolventTransform_semicircleReal_quadratic_eq_zero (a := 0) (v := 1) (z := z)
      (by rintro ⟨x, -, rfl⟩; exact hz.ne' (by simp))
  have hz_eq : z = -(m + m⁻¹) := mul_right_cancel₀ hm_ne <| by
    rw [neg_mul, add_mul, inv_mul_cancel₀ hm_ne]; linear_combination hquad
  have him : z.im = m.im * ((Complex.normSq m)⁻¹ - 1) := by
    have h1 := congr_arg Complex.im hz_eq; rw [neg_im, add_im, Complex.inv_im] at h1
    rw [h1]; ring
  have hnsq_lt : Complex.normSq m < 1 :=
    (one_lt_inv₀ (Complex.normSq_pos.mpr hm_ne)).mp (by nlinarith)
  rw [Complex.normSq_eq_norm_sq] at hnsq_lt; nlinarith [norm_nonneg m]

/-- In the upper half-plane, the standard semicircle Stieltjes transform has modulus `≤ 1`. -/
theorem norm_resolventTransform_semicircleReal_zero_one_le_one {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
  (norm_resolventTransform_semicircleReal_zero_one_lt_one hz).le

/-- In the upper half-plane, the imaginary part of the standard semicircle transform is `< 1`. -/
theorem im_resolventTransform_semicircleReal_zero_one_lt_one {z : ℂ} (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im < 1 :=
  ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans_lt
    (norm_resolventTransform_semicircleReal_zero_one_lt_one hz)

/-- In the upper half-plane, the imaginary part of the standard semicircle transform is `≤ 1`. -/
theorem im_resolventTransform_semicircleReal_zero_one_le_one {z : ℂ} (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
  (im_resolventTransform_semicircleReal_zero_one_lt_one hz).le

/-- Entrywise local semicircle law control parameter
`Ψ_N(z) = √(Im m_sc(z) / (N * Im z)) + (N * Im z)⁻¹`. -/
def localLawControl (N : ℕ) (z : ℂ) : ℝ :=
  Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
    ((N : ℝ) * z.im)⁻¹

/-- Definitional expansion of `ProbabilityTheory.localLawControl`. -/
theorem localLawControl_def (N : ℕ) (z : ℂ) :
    localLawControl N z =
      Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
        ((N : ℝ) * z.im)⁻¹ := (rfl)

/-- `localLawControl N z` is nonnegative whenever `0 ≤ z.im`. -/
theorem localLawControl_nonneg {N : ℕ} {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ localLawControl N z :=
  add_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) hz))

/-- `localLawControl N z` is strictly positive whenever `0 < N` and `0 < z.im`. -/
theorem localLawControl_pos {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) :
    0 < localLawControl N z :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
    (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) hz))

/-- Upper bound on `localLawControl N z` in the upper half-plane using `Im m_sc(z) ≤ 1`. -/
theorem localLawControl_le_of_im_pos {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) :
    localLawControl N z ≤ Real.sqrt (((N : ℝ) * z.im)⁻¹) + ((N : ℝ) * z.im)⁻¹ := by
  rw [localLawControl_def]; gcongr; rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (im_resolventTransform_semicircleReal_zero_one_le_one hz)
    (mul_pos (Nat.cast_pos.mpr hN) hz).le

end ProbabilityTheory

/-! ### Under standard Lean axioms, deterministic eigenvector localization and mesoscopic counting
bounds -/

namespace Matrix.IsHermitian
section DeterministicBounds
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Deterministic eigenvector localization via the diagonal resolvent.** For any complex
Hermitian matrix `A`, unit eigenvector `v` with real eigenvalue `lam`, and `η > 0`, every
coordinate satisfies `‖v i‖² ≤ η * Im ((A - (lam + η * I) • 1)⁻¹ i i)`. -/
theorem norm_sq_eigenvector_le_im_mul_im_resolvent_diag {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {v : n → ℂ} {lam : ℝ} (hv : A *ᵥ v = (lam : ℂ) • v) (hnorm : ∑ i, ‖v i‖ ^ 2 = 1)
    {η : ℝ} (hη : 0 < η) (i : n) :
    ‖v i‖ ^ 2 ≤ η * ((A - ((lam : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ i i).im := by
  classical
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  set c : n → ℂ := Uᴴ *ᵥ v
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_hmul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUc : U *ᵥ c = v := by simp [c, Matrix.mulVec_mulVec, hU_mul]
  have hc_norm : ∑ k, ‖c k‖ ^ 2 = 1 := by
    have hdot : (star c ⬝ᵥ c : ℂ) = star v ⬝ᵥ v := by
      have hstar : star c = star v ᵥ* U := by
        simp [c, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    have hre (w : n → ℂ) : (star w ⬝ᵥ w : ℂ) = ((∑ k, ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow]
    rw [hre c, hre v] at hdot; exact (Complex.ofReal_injective hdot).trans hnorm
  have hc_zero : ∀ k, hA.eigenvalues k ≠ lam → c k = 0 := fun k hk ↦ by
    have hspec : Uᴴ * A = Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) * Uᴴ := by
      conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      change Uᴴ * (U * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) * Uᴴ) = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_hmul, Matrix.one_mul]
    have heig : Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) *ᵥ c = (lam : ℂ) • c := by
      calc Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) *ᵥ c
          = (Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) * Uᴴ) *ᵥ v :=
            Matrix.mulVec_mulVec _ _ _
        _ = (Uᴴ * A) *ᵥ v := by rw [hspec]
        _ = Uᴴ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (lam : ℂ) • c := by rw [hv, Matrix.mulVec_smul]
    have hcoord := congr_fun heig k
    simp only [Matrix.mulVec_diagonal, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    exact (mul_eq_zero.mp (show ((hA.eigenvalues k : ℂ) - (lam : ℂ)) * c k = 0 by
      linear_combination hcoord)).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hk))
  set S : Finset n := Finset.univ.filter fun k ↦ hA.eigenvalues k = lam
  have hvi : v i = ∑ k ∈ S, U i k * c k := by
    rw [← hUc, Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ S)]
    intro k _ hkS; rw [hc_zero k (by simpa [S] using hkS), mul_zero]
  have hvi_le : ‖v i‖ ^ 2 ≤ ∑ k ∈ S, ‖U i k‖ ^ 2 := by
    have h1 : ‖v i‖ ≤ ∑ k ∈ S, ‖U i k‖ * ‖c k‖ := by
      rw [hvi]; exact (norm_sum_le S _).trans (by simp)
    have hcle : ∑ k ∈ S, ‖c k‖ ^ 2 ≤ 1 :=
      hc_norm ▸ Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg _
    exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq S (fun k ↦ ‖U i k‖) (fun k ↦ ‖c k‖))).trans
      (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcle)
  set z : ℂ := (lam : ℂ) + (η : ℂ) * Complex.I
  have hz_re : z.re = lam := by simp [z]
  have hz_im : z.im = η := by simp [z]
  have hspec : z ∉ spectrum ℂ A := hA.notMem_spectrum_of_im_ne_zero (by simpa [hz_im] using hη.ne')
  have hres_im : ((A - z • 1)⁻¹ i i).im =
      ∑ k : n, ‖U i k‖ ^ 2 * (η / ((hA.eigenvalues k - lam) ^ 2 + η ^ 2)) := by
    rw [hA.inv_sub_smul_one_apply hspec i i, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : U i k * ((hA.eigenvalues k : ℂ) - z)⁻¹ * star (U i k) =
        ((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hA.eigenvalues k : ℂ) - z)⁻¹ := by
      rw [mul_right_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    change (U i k * ((hA.eigenvalues k : ℂ) - z)⁻¹ * star (U i k)).im = _
    rw [hterm, Complex.im_ofReal_mul]; congr 1
    simpa [resolvent, Ring.inverse_eq_inv', hz_re, hz_im] using
      Complex.im_resolvent_real z (hA.eigenvalues k)
  have hsum_le : η⁻¹ * ∑ k ∈ S, ‖U i k‖ ^ 2 ≤ ((A - z • 1)⁻¹ i i).im := by
    rw [hres_im, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity)
    rw [(Finset.mem_filter.mp hk).2, sub_self, zero_pow two_ne_zero, zero_add]
    field_simp [hη.ne']
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le hη.le
  rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at hmul_le
  exact hvi_le.trans hmul_le

/-- Norm form of deterministic eigenvector localization:
`‖v i‖² ≤ η * ‖(A - (lam + η * I) • 1)⁻¹ i i‖`. -/
theorem norm_sq_eigenvector_le_im_mul_norm_resolvent_diag {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {v : n → ℂ} {lam : ℝ} (hv : A *ᵥ v = (lam : ℂ) • v) (hnorm : ∑ i, ‖v i‖ ^ 2 = 1)
    {η : ℝ} (hη : 0 < η) (i : n) :
    ‖v i‖ ^ 2 ≤ η * ‖(A - ((lam : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ i i‖ :=
  (hA.norm_sq_eigenvector_le_im_mul_im_resolvent_diag hv hnorm hη i).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm _)) hη.le)

/-- **Deterministic mesoscopic eigenvalue counting upper bound.** For any complex Hermitian matrix
`A` of positive size, `E : ℝ`, and `η > 0`, the fraction of eigenvalues in `[E - η, E + η]` is
bounded above by `2 * η * Im m_A(E + η * I)`. -/
theorem card_eigenvalues_Icc_le_two_mul_im_resolvent [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (((Finset.univ.filter fun k : Fin (Fintype.card n) ↦
        |hA.eigenvalues₀ k - E| ≤ η).card : ℝ) / Fintype.card n) ≤
      2 * η * (MeasureTheory.resolventTransform (A.spectralMeasure hA : Measure ℝ)
        ((E : ℂ) + (η : ℂ) * Complex.I)).im := by
  classical
  set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  rw [MeasureTheory.im_resolventTransform, Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀,
    smul_eq_mul, show z.re = E by simp [z], show z.im = η by simp [z], div_eq_inv_mul, ← mul_assoc,
    mul_comm (2 * η), mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  set S := Finset.univ.filter fun k : Fin (Fintype.card n) ↦ |hA.eigenvalues₀ k - E| ≤ η
  calc (S.card : ℝ) = ∑ _k ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ S, 2 * η * (η / ((hA.eigenvalues₀ k - E) ^ 2 + η ^ 2)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hsq : (hA.eigenvalues₀ k - E) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Finset.mem_filter.mp hk).2 2
      rw [← mul_div_assoc, one_le_div (by positivity)]; nlinarith
    _ ≤ ∑ k : Fin (Fintype.card n), 2 * η * (η / ((hA.eigenvalues₀ k - E) ^ 2 + η ^ 2)) :=
      Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity

end DeterministicBounds
end Matrix.IsHermitian

namespace ProbabilityTheory

/-! ### Erdős--Schlein--Yau--Yin optimal local semicircle law (proved under standard Lean axioms)
-/

/-- **Erdős--Schlein--Yau--Yin Optimal Local Semicircle Law.** For any sequence of asymptotically
generalized Wigner matrices `H N` on probability spaces `(Ω N, P N)` with uniform flatness
parameters `0 < c₁ ≤ c₂`, row-sum defect bound `c₃ ≥ 0`, and uniform subexponential tails `(ϑ, B)`
on the rescaled entries `√N * H_{ij}`, both the averaged Stieltjes transform error and every
entrywise Green function error are uniformly controlled across `localLawDomain N ε E₀ η₀` with
probability `≥ 1 - C * N ^ (-D)`. -/
theorem erdos_schlein_yau_local_semicircle_law
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (htail : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {E₀ η₀ ε δ D : ℝ} (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hD : 0 < D) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      (P N).real {ω | ∃ z ∈ localLawDomain N ε E₀ η₀,
        (N : ℝ) ^ δ / ((N : ℝ) * z.im) <
          ‖resolventTransform
              ((H N ω).spectralMeasure ((hW N NeZero.one_le).isHermitian ω) : Measure ℝ) z -
            resolventTransform (semicircleReal 0 1) z‖} ≤ C * (N : ℝ) ^ (-D) ∧
      (P N).real {ω | ∃ z ∈ localLawDomain N ε E₀ η₀, ∃ i j : Fin N,
        (N : ℝ) ^ δ * localLawControl N z <
          ‖(H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i j -
            (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖} ≤
        C * (N : ℝ) ^ (-D) :=
  erdos_schlein_yau_local_semicircle_law_proof hW htail hE₀ hη₀ hε hδ hD

/-! ### Proved corollaries of the optimal local semicircle law -/

section GeneralCorollaries

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}

/-- **Pointwise local semicircle law and convergence in probability.** For any deterministic
sequence `z N ∈ localLawDomain N ε E₀ η₀`, both the pointwise averaged Stieltjes transform error
(`N ^ δ / (N * Im z_N)`) and the pointwise entrywise Green function error
(`N ^ δ * localLawControl N (z N)`) satisfy the `C * N ^ (-D)` tail bound, and the averaged error
converges in probability to `0`. -/
theorem erdos_schlein_yau_pointwise_local_law
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (htail : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {E₀ η₀ ε δ D : ℝ} (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hD : 0 < D)
    {z : ℕ → ℂ} (hz : ∀ N : ℕ, 1 ≤ N → z N ∈ localLawDomain N ε E₀ η₀) :
    (∃ C > 0, ∀ (N : ℕ) [NeZero N],
      (P N).real {ω | (N : ℝ) ^ δ / ((N : ℝ) * (z N).im) <
        ‖resolventTransform
            ((H N ω).spectralMeasure ((hW N NeZero.one_le).isHermitian ω) : Measure ℝ) (z N) -
          resolventTransform (semicircleReal 0 1) (z N)‖} ≤ C * (N : ℝ) ^ (-D) ∧
      (P N).real {ω | ∃ i j : Fin N, (N : ℝ) ^ δ * localLawControl N (z N) <
        ‖(H N ω - z N • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i j -
          (if i = j then resolventTransform (semicircleReal 0 1) (z N) else 0)‖} ≤
        C * (N : ℝ) ^ (-D)) ∧
    (∀ γ : ℝ, 0 < γ →
      Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω | γ <
        ‖resolventTransform ((H (N + 1) ω).spectralMeasure
            ((hW (N + 1) (Nat.succ_pos N)).isHermitian ω) : Measure ℝ) (z (N + 1)) -
          resolventTransform (semicircleReal 0 1) (z (N + 1))‖}) atTop (𝓝 0)) := by
  constructor
  · obtain ⟨C, hCpos, hC⟩ := erdos_schlein_yau_local_semicircle_law hW htail hE₀ hη₀ hε hδ hD
    refine ⟨C, hCpos, fun N _ ↦ ⟨(measureReal_mono ?_).trans (hC N).1,
      (measureReal_mono ?_).trans (hC N).2⟩⟩
    · exact fun ω hω ↦ ⟨z N, hz N NeZero.one_le, hω⟩
    · exact fun ω hω ↦ ⟨z N, hz N NeZero.one_le, hω⟩
  · intro γ hγ
    obtain ⟨C, _, hC⟩ := erdos_schlein_yau_local_semicircle_law hW htail hE₀ hη₀ hε
      (half_pos hε.1) zero_lt_one
    have htend_rhs : Tendsto (fun N : ℕ ↦ C * ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul C
    have htend_err : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (half_pos hε.1)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [(tendsto_order.mp htend_err).2 γ hγ] with N hNlt
    have hMpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hzm : z (N + 1) ∈ localLawDomain (N + 1) ε E₀ η₀ := hz (N + 1) (Nat.succ_pos N)
    have hprod_ge : ((N + 1 : ℕ) : ℝ) ^ ε ≤ ((N + 1 : ℕ) : ℝ) * (z (N + 1)).im := by
      calc ((N + 1 : ℕ) : ℝ) ^ ε = ((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) + ε)) := by ring_nf
        _ = ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) + ε) := by
            rw [Real.rpow_add hMpos, Real.rpow_one]
        _ ≤ ((N + 1 : ℕ) : ℝ) * (z (N + 1)).im := mul_le_mul_of_nonneg_left hzm.2.1 hMpos.le
    have hbound_le :
        ((N + 1 : ℕ) : ℝ) ^ (ε / 2) / (((N + 1 : ℕ) : ℝ) * (z (N + 1)).im) ≤ γ := by
      calc ((N + 1 : ℕ) : ℝ) ^ (ε / 2) / (((N + 1 : ℕ) : ℝ) * (z (N + 1)).im)
          ≤ ((N + 1 : ℕ) : ℝ) ^ (ε / 2) / ((N + 1 : ℕ) : ℝ) ^ ε :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hMpos.le _)
              (Real.rpow_pos_of_pos hMpos _) hprod_ge
        _ = ((N + 1 : ℕ) : ℝ) ^ (-(ε / 2)) := by rw [← Real.rpow_sub hMpos]; ring_nf
        _ ≤ γ := hNlt.le
    refine (measureReal_mono ?_).trans (hC (N + 1)).1
    exact fun ω hω ↦ ⟨z (N + 1), hzm, hbound_le.trans_lt hω⟩

/-- **Complete eigenvector delocalization.** With probability at least `1 - C * N ^ (-D)`, every
unit eigenvector `v` of `H N` associated with an eigenvalue `|lam| ≤ E₀` satisfies
`‖v i‖ ≤ √3 * N ^ (-1/2 + ε/2)` for all `i : Fin N`. -/
theorem eigenvector_delocalization_of_local_semicircle_law
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (htail : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {E₀ ε D : ℝ} (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hD : 0 < D) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      (P N).real {ω | ∃ (lam : ℝ) (v : Fin N → ℂ),
        |lam| ≤ E₀ ∧ H N ω *ᵥ v = (lam : ℂ) • v ∧ (∑ i : Fin N, ‖v i‖ ^ 2 = 1) ∧
        ∃ i : Fin N, Real.sqrt 3 * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε / 2) < ‖v i‖} ≤
        C * (N : ℝ) ^ (-D) := by
  obtain ⟨C, hCpos, hC⟩ := erdos_schlein_yau_local_semicircle_law hW htail hE₀ zero_lt_one hε
    (half_pos hε.1) hD
  refine ⟨C, hCpos, fun N _ ↦ (measureReal_mono ?_).trans (hC N).2⟩
  rintro ω ⟨lam, v, hlam, hv, hnorm, i, hvi⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set η : ℝ := (N : ℝ) ^ (-(1 : ℝ) + ε)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hNpos _
  set z : ℂ := (lam : ℂ) + (η : ℂ) * Complex.I
  have hz_im : z.im = η := by simp [z]
  have hz_mem : z ∈ localLawDomain N ε E₀ 1 :=
    mem_localLawDomain_of_im_ge hlam le_rfl
      (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hε.2]))
  have hloc := ((hW N NeZero.one_le).isHermitian ω).norm_sq_eigenvector_le_im_mul_im_resolvent_diag
    hv hnorm hη_pos i
  have hsq : 3 * η < ‖v i‖ ^ 2 := by
    have hpow := pow_lt_pow_left₀ hvi (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le] at hpow
    have hexp : (-(1 : ℝ) / 2 + ε / 2) * ((2 : ℕ) : ℝ) = -(1 : ℝ) + ε := by push_cast; ring
    rwa [hexp] at hpow
  have hres_gt : 3 < ((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i i).im := by nlinarith
  have hmsc_le : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
    im_resolventTransform_semicircleReal_zero_one_le_one (hz_im.symm ▸ hη_pos)
  have hdiff_gt : 2 < ‖(H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i i -
      resolventTransform (semicircleReal 0 1) z‖ :=
    (show 2 < ((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z).im by rw [Complex.sub_im]; linarith).trans_le
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hNη : (N : ℝ) * z.im = (N : ℝ) ^ ε := by
    calc (N : ℝ) * z.im = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + ε) := by
          rw [hz_im, Real.rpow_one]
      _ = (N : ℝ) ^ ε := by rw [← Real.rpow_add hNpos]; ring_nf
  have hctrl : (N : ℝ) ^ (ε / 2) * localLawControl N z ≤ 2 := by
    have hle := localLawControl_le_of_im_pos (z := z) (NeZero.pos N) (hz_im.symm ▸ hη_pos)
    rw [hNη] at hle
    have hsqrt : Real.sqrt (((N : ℝ) ^ ε)⁻¹) = (N : ℝ) ^ (-(ε / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le, ← Real.rpow_mul hNpos.le]; ring_nf
    calc (N : ℝ) ^ (ε / 2) * localLawControl N z
        ≤ (N : ℝ) ^ (ε / 2) * ((N : ℝ) ^ (-(ε / 2)) + (N : ℝ) ^ (-ε)) := by
          rw [hsqrt, ← Real.rpow_neg hNpos.le] at hle
          exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hNpos.le _)
      _ = 1 + (N : ℝ) ^ (-(ε / 2)) := by
          rw [mul_add, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
          ring_nf
      _ ≤ 2 := by
          linarith [Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hε.1] : -(ε / 2) ≤ 0)]
  exact ⟨z, hz_mem, i, i, by simpa using hctrl.trans_lt hdiff_gt⟩

/-- **Mesoscopic eigenvalue counting upper bound.** With probability at least `1 - C * N ^ (-D)`,
simultaneously for all `|E| ≤ E₀` and `N ^ (-1 + ε) ≤ η ≤ η₀`, the fraction of eigenvalues of
`H N` in `[E - η, E + η]` is at most `2 * η + 2 * N ^ (δ - 1)`. -/
theorem mesoscopic_eigenvalue_count_bound
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (htail : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {E₀ η₀ ε δ D : ℝ} (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hD : 0 < D) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      (P N).real {ω | ∃ E η : ℝ,
        |E| ≤ E₀ ∧ (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ η ∧ η ≤ η₀ ∧
        2 * η + 2 * (N : ℝ) ^ (δ - 1) <
          (((Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
            |((hW N NeZero.one_le).isHermitian ω).eigenvalues₀ k - E| ≤ η).card : ℝ) / N)} ≤
        C * (N : ℝ) ^ (-D) := by
  obtain ⟨C, hCpos, hC⟩ := erdos_schlein_yau_local_semicircle_law hW htail hE₀ hη₀ hε hδ hD
  refine ⟨C, hCpos, fun N _ ↦ (measureReal_mono ?_).trans (hC N).1⟩
  rintro ω ⟨E, η, hE, hη_lo, hη_hi, hcnt⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hη_lo
  set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  have hz_im : z.im = η := by simp [z]
  have hdet := ((hW N NeZero.one_le).isHermitian ω).card_eigenvalues_Icc_le_two_mul_im_resolvent
    E hη_pos
  rw [show (Fintype.card (Fin N) : ℝ) = (N : ℝ) by simp] at hdet
  have hmsc : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
    im_resolventTransform_semicircleReal_zero_one_le_one (hz_im.symm ▸ hη_pos)
  have hnorm_gt : 2 * (N : ℝ) ^ (δ - 1) < 2 * η * ‖resolventTransform
      ((H N ω).spectralMeasure ((hW N NeZero.one_le).isHermitian ω) : Measure ℝ) z -
    resolventTransform (semicircleReal 0 1) z‖ :=
    (show 2 * (N : ℝ) ^ (δ - 1) < 2 * η * (resolventTransform
        ((H N ω).spectralMeasure ((hW N NeZero.one_le).isHermitian ω) : Measure ℝ) z -
      resolventTransform (semicircleReal 0 1) z).im by rw [Complex.sub_im]; nlinarith).trans_le
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm _)) (by positivity))
  refine ⟨z, mem_localLawDomain_of_im_ge hE hη_lo hη_hi, ?_⟩
  rw [hz_im, div_lt_iff₀ (mul_pos hNpos hη_pos)]
  have hrpow : (N : ℝ) ^ δ = (N : ℝ) ^ (δ - 1) * (N : ℝ) := by
    calc (N : ℝ) ^ δ = (N : ℝ) ^ ((δ - 1) + 1) := by ring_nf
      _ = (N : ℝ) ^ (δ - 1) * (N : ℝ) := by rw [Real.rpow_add hNpos, Real.rpow_one]
  nlinarith

end GeneralCorollaries

/-- **GUE optimal local semicircle law.** Specialization of
`erdos_schlein_yau_local_semicircle_law` to `gaussianEnsemble 2 N` on `gaussianMatrixMeasure N`. -/
theorem gue_local_semicircle_law {E₀ η₀ ε δ D : ℝ} (hE₀ : 0 < E₀) (hη₀ : 0 < η₀)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      (gaussianMatrixMeasure N).real {g | ∃ z ∈ localLawDomain N ε E₀ η₀,
        (N : ℝ) ^ δ / ((N : ℝ) * z.im) <
          ‖resolventTransform ((gaussianEnsemble 2 N g).spectralMeasure
              (isHermitian_gaussianEnsemble 2 N g) : Measure ℝ) z -
            resolventTransform (semicircleReal 0 1) z‖} ≤ C * (N : ℝ) ^ (-D) ∧
      (gaussianMatrixMeasure N).real {g | ∃ z ∈ localLawDomain N ε E₀ η₀, ∃ i j : Fin N,
        (N : ℝ) ^ δ * localLawControl N z <
          ‖(gaussianEnsemble 2 N g - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i j -
            (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖} ≤
        C * (N : ℝ) ^ (-D) :=
  erdos_schlein_yau_local_semicircle_law
    (fun N hN ↦ (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN).isAsymptoticWignerMatrix)
    (fun N hN i j ↦ hasSubexpTail_gaussianEnsemble_two N hN i j) hE₀ hη₀ hε hδ hD

/-- **Unrescaled GOE optimal local semicircle law.** Specialization of
`erdos_schlein_yau_local_semicircle_law` directly to `gaussianEnsemble 1 N` (`c₃ = 1`) on
`gaussianMatrixMeasure N`. -/
theorem goe_local_semicircle_law {E₀ η₀ ε δ D : ℝ} (hE₀ : 0 < E₀) (hη₀ : 0 < η₀)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      (gaussianMatrixMeasure N).real {g | ∃ z ∈ localLawDomain N ε E₀ η₀,
        (N : ℝ) ^ δ / ((N : ℝ) * z.im) <
          ‖resolventTransform ((gaussianEnsemble 1 N g).spectralMeasure
              (isHermitian_gaussianEnsemble 1 N g) : Measure ℝ) z -
            resolventTransform (semicircleReal 0 1) z‖} ≤ C * (N : ℝ) ^ (-D) ∧
      (gaussianMatrixMeasure N).real {g | ∃ z ∈ localLawDomain N ε E₀ η₀, ∃ i j : Fin N,
        (N : ℝ) ^ δ * localLawControl N z <
          ‖(gaussianEnsemble 1 N g - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i j -
            (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖} ≤
        C * (N : ℝ) ^ (-D) :=
  erdos_schlein_yau_local_semicircle_law
    (fun N hN ↦ isAsymptoticWignerMatrix_gaussianEnsemble_one N hN)
    (fun N hN i j ↦ hasSubexpTail_gaussianEnsemble_one N hN i j) hE₀ hη₀ hε hδ hD

/-- **Rescaled GOE optimal local semicircle law.** Specialization of
`erdos_schlein_yau_local_semicircle_law` to `√(N / (N + 1)) • gaussianEnsemble 1 N` on
`gaussianMatrixMeasure N`. -/
theorem rescaled_goe_local_semicircle_law {E₀ η₀ ε δ D : ℝ} (hE₀ : 0 < E₀) (hη₀ : 0 < η₀)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N],
      (gaussianMatrixMeasure N).real {g | ∃ z ∈ localLawDomain N ε E₀ η₀,
        (N : ℝ) ^ δ / ((N : ℝ) * z.im) <
          ‖resolventTransform ((((Real.sqrt ((N : ℝ) / (N + 1)) : ℝ) : ℂ) •
              gaussianEnsemble 1 N g).spectralMeasure
              ((isHermitian_gaussianEnsemble 1 N g).smul (Complex.conj_ofReal _)) : Measure ℝ) z -
            resolventTransform (semicircleReal 0 1) z‖} ≤ C * (N : ℝ) ^ (-D) ∧
      (gaussianMatrixMeasure N).real {g | ∃ z ∈ localLawDomain N ε E₀ η₀, ∃ i j : Fin N,
        (N : ℝ) ^ δ * localLawControl N z <
          ‖(((Real.sqrt ((N : ℝ) / (N + 1)) : ℝ) : ℂ) • gaussianEnsemble 1 N g -
              z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i j -
            (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖} ≤
        C * (N : ℝ) ^ (-D) :=
  erdos_schlein_yau_local_semicircle_law
    (fun N hN ↦
      (isGeneralizedWignerMatrix_rescaled_gaussianEnsemble_one N hN).isAsymptoticWignerMatrix)
    (fun N hN i j ↦ hasSubexpTail_rescaled_gaussianEnsemble_one N hN i j) hE₀ hη₀ hε hδ hD

/-! ### Under standard Lean axioms, low-dimensional GUE base cases -/

/-- **standard Lean axioms `1 × 1` GUE base case.** `gaussianEnsemble 2 1` satisfies
`IsGeneralizedWignerMatrix ... 1 1` and `HasSubexpTail`, and its Stieltjes transform equals
`(g (0, 0) - z)⁻¹` for every `z` with `z.im ≠ 0` (in particular at `z = I`), satisfies the
deterministic bound `‖m_1(z) - m_sc(z)‖ ≤ z.im⁻¹ + 1` for `0 < z.im`, and has purely imaginary
expectation `I * ∫ η / (g (0, 0)² + η²)` along the positive imaginary axis `z = iη`. -/
theorem gue_one_resolvent_base_case :
    IsGeneralizedWignerMatrix (gaussianEnsemble 2 1) (gaussianMatrixMeasure 1) 1 1 ∧
    (∀ i j : Fin 1, HasSubexpTail
      (fun g ↦ ((Real.sqrt (1 : ℕ) : ℝ) : ℂ) * gaussianEnsemble 2 1 g i j)
      (gaussianMatrixMeasure 1) 1 (4 * Real.exp (1 / 2))) ∧
    (∀ (g : Fin 1 × Fin 1 → ℝ) (z : ℂ), z.im ≠ 0 →
      resolventTransform ((gaussianEnsemble 2 1 g).spectralMeasure
        (isHermitian_gaussianEnsemble 2 1 g) : Measure ℝ) z = ((g (0, 0) : ℂ) - z)⁻¹) ∧
    (∀ g : Fin 1 × Fin 1 → ℝ,
      resolventTransform ((gaussianEnsemble 2 1 g).spectralMeasure
        (isHermitian_gaussianEnsemble 2 1 g) : Measure ℝ) Complex.I =
        ((g (0, 0) : ℂ) - Complex.I)⁻¹) ∧
    (∀ (g : Fin 1 × Fin 1 → ℝ) (z : ℂ), 0 < z.im →
      ‖resolventTransform ((gaussianEnsemble 2 1 g).spectralMeasure
          (isHermitian_gaussianEnsemble 2 1 g) : Measure ℝ) z -
        resolventTransform (semicircleReal 0 1) z‖ ≤ z.im⁻¹ + 1) ∧
    (∀ η : ℝ, 0 < η →
      ∫ g : Fin 1 × Fin 1 → ℝ,
        resolventTransform ((gaussianEnsemble 2 1 g).spectralMeasure
          (isHermitian_gaussianEnsemble 2 1 g) : Measure ℝ) ((η : ℂ) * Complex.I)
        ∂gaussianMatrixMeasure 1 =
      Complex.I * ((∫ g : Fin 1 × Fin 1 → ℝ,
        η / (g (0, 0) ^ 2 + η ^ 2) ∂gaussianMatrixMeasure 1 : ℝ) : ℂ)) := by
  have hres (g : Fin 1 × Fin 1 → ℝ) (z : ℂ) (hz : z.im ≠ 0) :
      resolventTransform ((gaussianEnsemble 2 1 g).spectralMeasure
        (isHermitian_gaussianEnsemble 2 1 g) : Measure ℝ) z = ((g (0, 0) : ℂ) - z)⁻¹ := by
    rw [(isHermitian_gaussianEnsemble 2 1 g).resolventTransform_spectralMeasure_fin_one hz,
      gaussianEnsemble_apply_self_of_ne_one g (by decide) 0]; simp
  have hbd (g : Fin 1 × Fin 1 → ℝ) (z : ℂ) (hz : 0 < z.im) :
      ‖resolventTransform ((gaussianEnsemble 2 1 g).spectralMeasure
          (isHermitian_gaussianEnsemble 2 1 g) : Measure ℝ) z -
        resolventTransform (semicircleReal 0 1) z‖ ≤ z.im⁻¹ + 1 := by
    rw [hres g z hz.ne']
    have him : z.im ≤ ‖(g (0, 0) : ℂ) - z‖ := by
      simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((g (0, 0) : ℂ) - z)
    exact (norm_sub_le _ _).trans (add_le_add (by rw [norm_inv]; exact inv_anti₀ hz him)
      (norm_resolventTransform_semicircleReal_zero_one_le_one hz))
  have hexp (η : ℝ) (hη : 0 < η) :
      ∫ g : Fin 1 × Fin 1 → ℝ,
        resolventTransform ((gaussianEnsemble 2 1 g).spectralMeasure
          (isHermitian_gaussianEnsemble 2 1 g) : Measure ℝ) ((η : ℂ) * Complex.I)
        ∂gaussianMatrixMeasure 1 =
      Complex.I * ((∫ g : Fin 1 × Fin 1 → ℝ,
        η / (g (0, 0) ^ 2 + η ^ 2) ∂gaussianMatrixMeasure 1 : ℝ) : ℂ) := by
    let f₁ : ℝ → ℝ := fun x ↦ x / (x ^ 2 + η ^ 2)
    let f₂ : ℝ → ℝ := fun x ↦ η / (x ^ 2 + η ^ 2)
    have hsplit (x : ℝ) :
        ((x : ℂ) - (η : ℂ) * Complex.I)⁻¹ = (f₁ x : ℂ) + Complex.I * (f₂ x : ℂ) := by
      have hdenC : ((x : ℂ) ^ 2 + (η : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by positivity : 0 < x ^ 2 + η ^ 2).ne'
      apply inv_eq_of_mul_eq_one_right
      simp only [f₁, f₂, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow]
      field_simp [hdenC]
      linear_combination -(η : ℂ) ^ 2 * Complex.I_sq
    have hf₁_meas : Measurable f₁ :=
      measurable_id.div ((measurable_id.pow_const 2).add measurable_const)
    have hf₂_meas : Measurable f₂ :=
      measurable_const.div ((measurable_id.pow_const 2).add measurable_const)
    have hf₁_bd (x : ℝ) : ‖f₁ x‖ ≤ η⁻¹ := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < x ^ 2 + η ^ 2),
        div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hη]
      nlinarith [sq_nonneg (|x| - η), sq_abs x]
    have hf₂_bd (x : ℝ) : ‖f₂ x‖ ≤ η⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < η / (x ^ 2 + η ^ 2)),
        div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hη]
      nlinarith [sq_nonneg x]
    have hInt₁ : Integrable (fun g : Fin 1 × Fin 1 → ℝ ↦ (f₁ (g (0, 0)) : ℂ))
        (gaussianMatrixMeasure 1) :=
      (integrable_const η⁻¹).mono'
        (Complex.continuous_ofReal.measurable.comp
          (hf₁_meas.comp (measurable_pi_apply _))).aestronglyMeasurable
        (ae_of_all _ fun g ↦ by simpa using hf₁_bd (g (0, 0)))
    have hInt₂ : Integrable (fun g : Fin 1 × Fin 1 → ℝ ↦ Complex.I * (f₂ (g (0, 0)) : ℂ))
        (gaussianMatrixMeasure 1) :=
      (integrable_const η⁻¹).mono'
        ((continuous_const.mul Complex.continuous_ofReal).measurable.comp
          (hf₂_meas.comp (measurable_pi_apply _))).aestronglyMeasurable
        (ae_of_all _ fun g ↦ by simpa [norm_mul] using hf₂_bd (g (0, 0)))
    have hodd : ∫ g : Fin 1 × Fin 1 → ℝ, f₁ (g (0, 0)) ∂gaussianMatrixMeasure 1 = 0 := by
      have hcomp := (hasLaw_eval_gaussianMatrixMeasure 1 (0, 0)).integral_comp
        hf₁_meas.aestronglyMeasurable
      simp only [Function.comp_def] at hcomp
      rw [hcomp]
      have hneg : ∫ x : ℝ, f₁ x ∂gaussianReal 0 1 = -(∫ x : ℝ, f₁ x ∂gaussianReal 0 1) := by
        have hmap : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
          simpa using gaussianReal_map_neg (μ := 0) (v := 1)
        conv_lhs => rw [← hmap]
        rw [integral_map measurable_neg.aemeasurable hf₁_meas.aestronglyMeasurable,
          show (fun x : ℝ ↦ f₁ (-x)) = fun x ↦ -f₁ x from funext fun x ↦ by simp [f₁, neg_div],
          integral_neg]
      linarith
    simp_rw [hres _ ((η : ℂ) * Complex.I) (by simpa using hη.ne'), hsplit]
    rw [integral_add hInt₁ hInt₂, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal, hodd, Complex.ofReal_zero, zero_add]
  exact ⟨isGeneralizedWignerMatrix_gaussianEnsemble_two 1 zero_lt_one,
    fun i j ↦ hasSubexpTail_gaussianEnsemble_two 1 zero_lt_one i j,
    hres, fun g ↦ hres g Complex.I (by simp), hbd, hexp⟩

/-- **standard Lean axioms `2 × 2` GUE base case.** `gaussianEnsemble 2 2` satisfies
`IsGeneralizedWignerMatrix ... 1 1` and `HasSubexpTail`, its Stieltjes transform satisfies the
exact spectral Ward identity with closed-form eigenvalues, its expected normalized second spectral
moment equals `1`, and every unit vector in `ℂ²` satisfies the delocalization bound
`‖v i‖ < √3 * 2 ^ (-1 / 2 + ε / 2)` for all `0 < ε`. -/
theorem gue_two_resolvent_base_case :
    IsGeneralizedWignerMatrix (gaussianEnsemble 2 2) (gaussianMatrixMeasure 2) 1 1 ∧
    (∀ i j : Fin 2, HasSubexpTail
      (fun g ↦ ((Real.sqrt (2 : ℕ) : ℝ) : ℂ) * gaussianEnsemble 2 2 g i j)
      (gaussianMatrixMeasure 2) 1 (4 * Real.exp (1 / 2))) ∧
    (∀ (g : Fin 2 × Fin 2 → ℝ) (z : ℂ),
      (resolventTransform ((gaussianEnsemble 2 2 g).spectralMeasure
        (isHermitian_gaussianEnsemble 2 2 g) : Measure ℝ) z).im =
        (z.im / 2) *
          (‖((isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 : ℂ) - z‖⁻¹ ^ 2 +
            ‖((isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1 : ℂ) - z‖⁻¹ ^ 2)) ∧
    (∀ g : Fin 2 × Fin 2 → ℝ,
      (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 =
        ((gaussianEnsemble 2 2 g 0 0).re + (gaussianEnsemble 2 2 g 1 1).re +
          Real.sqrt (((gaussianEnsemble 2 2 g 0 0).re - (gaussianEnsemble 2 2 g 1 1).re) ^ 2 +
            4 * ‖gaussianEnsemble 2 2 g 0 1‖ ^ 2)) / 2 ∧
      (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1 =
        ((gaussianEnsemble 2 2 g 0 0).re + (gaussianEnsemble 2 2 g 1 1).re -
          Real.sqrt (((gaussianEnsemble 2 2 g 0 0).re - (gaussianEnsemble 2 2 g 1 1).re) ^ 2 +
            4 * ‖gaussianEnsemble 2 2 g 0 1‖ ^ 2)) / 2) ∧
    (∫ g : Fin 2 × Fin 2 → ℝ,
      ((2 : ℂ)⁻¹ * (gaussianEnsemble 2 2 g * gaussianEnsemble 2 2 g).trace).re
      ∂gaussianMatrixMeasure 2 = 1) ∧
    (∀ (ε : ℝ), 0 < ε → ∀ (v : Fin 2 → ℂ), (∑ i : Fin 2, ‖v i‖ ^ 2 = 1) →
      ∀ i : Fin 2, ‖v i‖ < Real.sqrt 3 * (2 : ℝ) ^ (-(1 : ℝ) / 2 + ε / 2)) := by
  have hW2 := isGeneralizedWignerMatrix_gaussianEnsemble_two 2 (by norm_num)
  have htrace :
      ∫ g : Fin 2 × Fin 2 → ℝ,
        ((2 : ℂ)⁻¹ * (gaussianEnsemble 2 2 g * gaussianEnsemble 2 2 g).trace).re
        ∂gaussianMatrixMeasure 2 = 1 := by
    have hW2' := (isGeneralizedWignerMatrix_def _ _ _ _).mp hW2
    have hmem : ∀ i j : Fin 2,
        Integrable (fun g ↦ ‖gaussianEnsemble 2 2 g i j‖ ^ 2) (gaussianMatrixMeasure 2) :=
      fun i j ↦ (hW2'.2.2.2.2.2.1 i j).integrable_norm_pow two_ne_zero
    have hpt (g : Fin 2 × Fin 2 → ℝ) :
        ((2 : ℂ)⁻¹ * (gaussianEnsemble 2 2 g * gaussianEnsemble 2 2 g).trace).re =
          (2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2, ‖gaussianEnsemble 2 2 g i j‖ ^ 2 := by
      have htr : (gaussianEnsemble 2 2 g * gaussianEnsemble 2 2 g).trace =
          ((∑ i : Fin 2, ∑ j : Fin 2, ‖gaussianEnsemble 2 2 g i j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum,
          Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hji : gaussianEnsemble 2 2 g j i = star (gaussianEnsemble 2 2 g i j) := by
          simpa [Matrix.conjTranspose_apply] using
            (congr_fun (congr_fun (isHermitian_gaussianEnsemble 2 2 g).eq j) i).symm
        rw [hji, Complex.star_def, Complex.mul_conj']
      rw [htr, show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hmem i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hmem _ j, hW2'.2.2.2.2.2.2.2.1]
    norm_num
  have hdeloc (ε : ℝ) (hε : 0 < ε) (v : Fin 2 → ℂ) (hnorm : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1)
      (i : Fin 2) : ‖v i‖ < Real.sqrt 3 * (2 : ℝ) ^ (-(1 : ℝ) / 2 + ε / 2) := by
    have hle1 : ‖v i‖ ^ 2 ≤ 1 :=
      hnorm ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)
    have hrhs_sq : (Real.sqrt 3 * (2 : ℝ) ^ (-(1 : ℝ) / 2 + ε / 2)) ^ 2 =
        3 * (2 : ℝ) ^ (-(1 : ℝ) + ε) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 2; push_cast; ring
    have hpow : (1 : ℝ) / 2 < (2 : ℝ) ^ (-(1 : ℝ) + ε) := by
      calc (1 : ℝ) / 2 = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
        _ < (2 : ℝ) ^ (-(1 : ℝ) + ε) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    have hgt : ‖v i‖ ^ 2 < (Real.sqrt 3 * (2 : ℝ) ^ (-(1 : ℝ) / 2 + ε / 2)) ^ 2 := by
      rw [hrhs_sq]; linarith
    have hrhs_nonneg : 0 ≤ Real.sqrt 3 * (2 : ℝ) ^ (-(1 : ℝ) / 2 + ε / 2) := by positivity
    nlinarith [norm_nonneg (v i)]
  refine ⟨hW2, fun i j ↦ hasSubexpTail_gaussianEnsemble_two 2 (by norm_num) i j, fun g z ↦ ?_,
    fun g ↦ ⟨(isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀_fin_two_zero,
      (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀_fin_two_one⟩, htrace, hdeloc⟩
  rw [im_resolventTransform, Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀,
    smul_eq_mul, show ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2 by simp]
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {0, 1} := by
    ext k; have hk : k.val < 2 := by simpa using k.isLt
    have h0 : (0 : Fin (Fintype.card (Fin 2))).val = 0 := rfl
    have h1 : (1 : Fin (Fintype.card (Fin 2))).val = 1 := by simp
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, h0, h1,
      true_iff]; omega
  rw [huniv, Finset.sum_pair (by decide)]
  have hterm (x : ℝ) : z.im / ((x - z.re) ^ 2 + z.im ^ 2) = z.im * ‖(x : ℂ) - z‖⁻¹ ^ 2 := by
    have hnsq : ‖(x : ℂ) - z‖ ^ 2 = (x - z.re) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [inv_pow, hnsq, div_eq_mul_inv]
  rw [hterm, hterm]; ring

/-! ### Sharpness counterexamples (under standard Lean axioms): independence failure and flatness
failure -/

private lemma measureReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    P.real {ω | p ω} = 1 := by
  have hnull : P {ω | ¬ p ω} = 0 := ae_iff.mp hp
  have hle : (1 : ℝ≥0∞) ≤ P {ω | p ω} := by
    calc (1 : ℝ≥0∞) = P univ := (measure_univ (μ := P)).symm
      _ ≤ P ({ω | p ω} ∪ {ω | ¬ p ω}) := measure_mono fun ω _ ↦ by
          by_cases h : p ω <;> simp [h]
      _ ≤ P {ω | p ω} + P {ω | ¬ p ω} := measure_union_le _ _
      _ = P {ω | p ω} := by rw [hnull, add_zero]
  rw [measureReal_def, le_antisymm prob_le_one hle, ENNReal.toReal_one]

private lemma ae_rademacher_one_or_neg_one :
    ∀ᵐ s : ℝ ∂rademacherMeasure, s = 1 ∨ s = -1 :=
  ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (by simp)

/-- Shared-sign rank-one matrix `(s / √N) J_N` with every entry equal to `s / √N`. -/
def correlatedRankOneMatrix (N : ℕ) (s : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun _ _ ↦ ((s / Real.sqrt N : ℝ) : ℂ)

/-- Definitional expansion of `ProbabilityTheory.correlatedRankOneMatrix`. -/
theorem correlatedRankOneMatrix_def (N : ℕ) (s : ℝ) :
    correlatedRankOneMatrix N s = Matrix.of fun _ _ ↦ ((s / Real.sqrt N : ℝ) : ℂ) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.correlatedRankOneMatrix`. -/
@[simp, grind =] theorem correlatedRankOneMatrix_apply (N : ℕ) (s : ℝ) (i j : Fin N) :
    correlatedRankOneMatrix N s i j = ((s / Real.sqrt N : ℝ) : ℂ) := (rfl)

/-- Every `correlatedRankOneMatrix N s` is complex Hermitian. -/
theorem isHermitian_correlatedRankOneMatrix (N : ℕ) (s : ℝ) :
    (correlatedRankOneMatrix N s).IsHermitian := by ext i j; simp [Matrix.conjTranspose_apply]

private lemma im_resolventTransform_correlatedRankOneMatrix_I {N : ℕ} [NeZero N] {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    (MeasureTheory.resolventTransform
      ((correlatedRankOneMatrix N s).spectralMeasure
        (isHermitian_correlatedRankOneMatrix N s) : Measure ℝ) Complex.I).im =
      (N : ℝ) / ((N : ℝ) + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  set c : ℝ := s / Real.sqrt N
  have hc_sq : c ^ 2 * (N : ℝ) = 1 := by
    simp only [c, div_pow, Real.sq_sqrt hNpos.le, hs_sq]; exact one_div_mul_cancel hNpos.ne'
  set α : ℂ := ((c : ℂ) - Complex.I) / ((N : ℂ) + 1)
  have hN1C : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne'
  have hα_eq : (c : ℂ) * Complex.I + ((N : ℂ) * (c : ℂ) - Complex.I) * α = 0 := by
    have hc_sqC : (c : ℂ) ^ 2 * (N : ℂ) = 1 := by exact_mod_cast hc_sq
    simp only [α]; field_simp [hN1C]; linear_combination hc_sqC + Complex.I_sq
  let B : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ (if i = j then Complex.I else 0) + α
  have hmul :
      (correlatedRankOneMatrix N s - Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      correlatedRankOneMatrix_apply, Matrix.one_apply, B, Matrix.of_apply]
    have hsplit (k : Fin N) :
        ((c : ℂ) - Complex.I * (if i = k then 1 else 0)) * ((if k = j then Complex.I else 0) + α) =
          (c : ℂ) * α + (if k = j then (c : ℂ) * Complex.I else 0) +
            (if i = k then -Complex.I * α else 0) +
            (if i = k ∧ k = j then (1 : ℂ) else 0) := by
      by_cases hik : i = k <;> by_cases hkj : k = j
      · subst hik; subst hkj; simp; linear_combination -Complex.I_sq
      · subst hik; simp [hkj]; ring
      · subst hkj; simp [hik]; ring
      · simp [hik, hkj]
    simp_rw [show ((s / Real.sqrt N : ℝ) : ℂ) = (c : ℂ) from rfl, hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdiag : (∑ k : Fin N, if i = k ∧ k = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
      have : (fun k : Fin N ↦ if i = k ∧ k = j then (1 : ℂ) else 0) =
          fun k : Fin N ↦ if k = i then (if i = j then 1 else 0) else 0 := by
        ext k; by_cases hki : k = i
        · subst hki; simp
        · simp [hki, Ne.symm hki]
      rw [this, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
    rw [hdiag]; linear_combination hα_eq
  have hspec : Complex.I ∉ spectrum ℂ (correlatedRankOneMatrix N s) :=
    (isHermitian_correlatedRankOneMatrix N s).notMem_spectrum_of_im_ne_zero (by simp)
  rw [Matrix.resolventTransform_spectralMeasure _ _ hspec, Matrix.normalizedResolventTrace_def,
    Fintype.card_fin, Matrix.inv_eq_right_inv hmul]
  have htr : B.trace = (N : ℂ) * (Complex.I + α) := by
    simp only [Matrix.trace, Matrix.diag_apply, B, Matrix.of_apply, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [htr, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul,
    Complex.add_im, Complex.I_im]
  have hα_im : α.im = -1 / ((N : ℝ) + 1) := by
    have hα' : α = ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ((c : ℂ) - Complex.I) := by
      simp only [α, div_eq_mul_inv, mul_comm]; push_cast; rfl
    rw [hα', Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, Complex.I_im]; ring
  rw [hα_im]; field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']; ring

/-- **Sharpness of entry independence (under standard Lean axioms).** On `rademacherMeasure`, the
shared-sign
rank-one matrix `correlatedRankOneMatrix N` (`1 ≤ N`) is Hermitian, measurable, centered, doubly
stochastic with flat variance `S_{ij} = 1 / N` (`c₁ = c₂ = 1`), and has uniform subexponential
rescaled tails `(1, exp 1)` — failing only upper-triangular independence for `2 ≤ N` — yet for
every `N ≥ 4`, with probability `1` its Stieltjes transform at `I` differs from the semicircle
transform by at least `9 / 50`. -/
theorem correlated_rank_one_local_law_failure (N : ℕ) [NeZero N] :
    (∀ s, (correlatedRankOneMatrix N s).IsHermitian) ∧
    (∀ i j : Fin N, Measurable fun s ↦ correlatedRankOneMatrix N s i j) ∧
    (∀ i j : Fin N, MemLp (fun s ↦ correlatedRankOneMatrix N s i j) 2 rademacherMeasure) ∧
    (∀ i j : Fin N, ∫ s, correlatedRankOneMatrix N s i j ∂rademacherMeasure = 0) ∧
    (∀ i j : Fin N, ∫ s, ‖correlatedRankOneMatrix N s i j‖ ^ 2 ∂rademacherMeasure = 1 / (N : ℝ)) ∧
    (∀ i : Fin N, ∑ j : Fin N,
      ∫ s, ‖correlatedRankOneMatrix N s i j‖ ^ 2 ∂rademacherMeasure = 1) ∧
    (∀ i j : Fin N, HasSubexpTail
      (fun s ↦ ((Real.sqrt N : ℝ) : ℂ) * correlatedRankOneMatrix N s i j)
      rademacherMeasure 1 (Real.exp 1)) ∧
    (2 ≤ N → ¬ iIndepFun
      (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
        fun s ↦ correlatedRankOneMatrix N s p.val.1 p.val.2) rademacherMeasure) ∧
    (4 ≤ N → rademacherMeasure.real {s | (9 : ℝ) / 50 ≤
      ‖resolventTransform ((correlatedRankOneMatrix N s).spectralMeasure
          (isHermitian_correlatedRankOneMatrix N s) : Measure ℝ) Complex.I -
        resolventTransform (semicircleReal 0 1) Complex.I‖} = 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hmeas (i j : Fin N) : Measurable fun s ↦ correlatedRankOneMatrix N s i j := by
    simp only [correlatedRankOneMatrix_apply]; fun_prop
  have hvar (i j : Fin N) :
      ∫ s, ‖correlatedRankOneMatrix N s i j‖ ^ 2 ∂rademacherMeasure = 1 / (N : ℝ) := by
    simp_rw [correlatedRankOneMatrix_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt hNpos.le, div_eq_mul_inv, integral_mul_const]
    have h2 : ∫ x : ℝ, x ^ 2 ∂rademacherMeasure = 1 := by simp
    rw [h2, one_mul]
  refine ⟨isHermitian_correlatedRankOneMatrix N, hmeas, fun i j ↦ ?_, fun _ _ ↦ ?_, hvar,
    fun i ↦ ?_, fun i j ↦ ?_, fun hN2 hind ↦ ?_, fun hN4 ↦ ?_⟩
  · refine MemLp.of_bound (hmeas i j).aestronglyMeasurable (Real.sqrt N)⁻¹
      (ae_rademacher_one_or_neg_one.mono fun s hs ↦ ?_)
    simp only [correlatedRankOneMatrix_apply, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hsqrt_pos]
    rcases hs with rfl | rfl <;> simp [one_div]
  · simp_rw [correlatedRankOneMatrix_apply, div_eq_mul_inv, Complex.ofReal_mul]
    rw [integral_mul_const, integral_complex_ofReal, integral_id_rademacherMeasure]; simp
  · simp_rw [hvar i _]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hNpos.ne']
  · have hbound : ∀ᵐ s : ℝ ∂rademacherMeasure,
        ‖((Real.sqrt N : ℝ) : ℂ) * correlatedRankOneMatrix N s i j‖ ≤ 1 :=
      ae_rademacher_one_or_neg_one.mono fun s hs ↦ by
        simp only [correlatedRankOneMatrix_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hsqrt_pos, abs_div, mul_div_cancel₀ _ hsqrt_pos.ne']
        rcases hs with rfl | rfl <;> norm_num
    simpa [Real.one_rpow] using hasSubexpTail_of_ae_norm_le hbound zero_lt_one
  · let p₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩
    let p₁ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    have hne : p₀ ≠ p₁ := fun h ↦ by
      have := congr_arg (fun p ↦ p.val.2.val) h; simp [p₀, p₁] at this
    set c₀ : ℂ := ((1 / Real.sqrt N : ℝ) : ℂ)
    have hpre : (fun s : ℝ ↦ ((s / Real.sqrt N : ℝ) : ℂ)) ⁻¹' {c₀} = {(1 : ℝ)} := by
      ext s; simp only [mem_preimage, mem_singleton_iff, c₀]
      rw [Complex.ofReal_inj, div_left_inj₀ hsqrt_pos.ne']
    have hprob := (hind.indepFun hne).measure_inter_preimage_eq_mul {c₀} {c₀}
      (measurableSet_singleton c₀) (measurableSet_singleton c₀)
    simp only [correlatedRankOneMatrix_apply, hpre, inter_self, rademacherMeasure_singleton,
      or_true, ↓reduceIte] at hprob
    have hR := congr_arg ENNReal.toReal hprob; norm_num at hR
  · refine measureReal_eq_one_of_ae ?_
    have hsqrt5 : Real.sqrt 5 < 56 / 25 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hmsc_im : (resolventTransform (semicircleReal 0 1) Complex.I).im =
        (Real.sqrt 5 - 1) / 2 := by rw [resolventTransform_semicircleReal_zero_one_I]; simp
    filter_upwards [ae_rademacher_one_or_neg_one] with s hs
    have hN4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have hfrac : (4 : ℝ) / 5 ≤ (N : ℝ) / ((N : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    refine (show (9 : ℝ) / 50 ≤ (resolventTransform ((correlatedRankOneMatrix N s).spectralMeasure
        (isHermitian_correlatedRankOneMatrix N s) : Measure ℝ) Complex.I -
        resolventTransform (semicircleReal 0 1) Complex.I).im by
      rw [Complex.sub_im, im_resolventTransform_correlatedRankOneMatrix_I hs, hmsc_im]; linarith
      ).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))

/-- Diagonal matrix `diag(x₀, ..., x_{N-1})` with real entries embedded in `ℂ`. -/
def rademacherDiagMatrix (N : ℕ) (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ (x i : ℂ)

/-- Definitional expansion of `ProbabilityTheory.rademacherDiagMatrix`. -/
theorem rademacherDiagMatrix_def (N : ℕ) (x : Fin N → ℝ) :
    rademacherDiagMatrix N x = Matrix.diagonal fun i ↦ (x i : ℂ) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.rademacherDiagMatrix`. -/
@[simp, grind =] theorem rademacherDiagMatrix_apply (N : ℕ) (x : Fin N → ℝ) (i j : Fin N) :
    rademacherDiagMatrix N x i j = if i = j then (x i : ℂ) else 0 := by
  simp [rademacherDiagMatrix_def, Matrix.diagonal_apply]

/-- Every `rademacherDiagMatrix N x` is complex Hermitian. -/
theorem isHermitian_rademacherDiagMatrix (N : ℕ) (x : Fin N → ℝ) :
    (rademacherDiagMatrix N x).IsHermitian := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]

private lemma im_resolventTransform_rademacherDiagMatrix_I {N : ℕ} [NeZero N]
    {x : Fin N → ℝ} (hx : ∀ i, |x i| = 1) :
    (resolventTransform ((rademacherDiagMatrix N x).spectralMeasure
      (isHermitian_rademacherDiagMatrix N x) : Measure ℝ) Complex.I).im = 1 / 2 := by
  let B : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i ↦ ((x i : ℂ) - Complex.I)⁻¹
  have hne (i : Fin N) : (x i : ℂ) - Complex.I ≠ 0 := fun h0 ↦ by
    have := congr_arg Complex.im h0; simp at this
  have hmul : (rademacherDiagMatrix N x - Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) * B = 1 := by
    have hdiag : rademacherDiagMatrix N x - Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.diagonal fun i ↦ (x i : ℂ) - Complex.I := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, mul_inv_cancel₀ (hne _)]
  have hspec : Complex.I ∉ spectrum ℂ (rademacherDiagMatrix N x) :=
    (isHermitian_rademacherDiagMatrix N x).notMem_spectrum_of_im_ne_zero (by simp)
  rw [Matrix.resolventTransform_spectralMeasure _ _ hspec, Matrix.normalizedResolventTrace_def,
    Fintype.card_fin, Matrix.inv_eq_right_inv hmul, Matrix.trace_diagonal,
    show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
    Complex.im_sum]
  have hterm (i : Fin N) : (((x i : ℂ) - Complex.I)⁻¹).im = 1 / 2 := by
    have h := Complex.im_resolvent_real Complex.I (x i)
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, Complex.I_re, Complex.I_im,
      sub_zero, one_pow] at h
    have hxsq : x i ^ 2 = 1 := by rw [← sq_abs, hx i, one_pow]
    rw [h, hxsq]; norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.mpr (NeZero.pos N)).ne']

/-- **Sharpness of variance flatness (under standard Lean axioms).** On the `N`-fold product of
`rademacherMeasure`,
the i.i.d. Rademacher diagonal matrix `rademacherDiagMatrix N` (`1 ≤ N`) is Hermitian, measurable,
has mutually independent upper-triangular entries, is centered, doubly stochastic
(`∑ j, S_{ij} = S_{ii} = 1`), and has uniform bounded entries (`HasSubexpTail ... 1 (exp 1)`) —
failing only variance flatness (`¬ IsAsymptoticWignerMatrix`) for `2 ≤ N` — yet for every `x` with
`∀ i, |x i| = 1`, its Stieltjes transform at `I` differs from the semicircle transform by at least
`1 / 10` (so the failure occurs with probability `1`), and every standard basis vector
`e_j = Pi.single j 1` is a completely localized unit eigenvector with `‖e_j j‖ = 1`. -/
theorem rademacher_diagonal_local_law_failure (N : ℕ) [NeZero N] :
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ rademacherMeasure
    (∀ x, (rademacherDiagMatrix N x).IsHermitian) ∧
    (∀ i j : Fin N, Measurable fun x ↦ rademacherDiagMatrix N x i j) ∧
    iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
      fun x ↦ rademacherDiagMatrix N x p.val.1 p.val.2) P ∧
    (∀ i j : Fin N, MemLp (fun x ↦ rademacherDiagMatrix N x i j) 2 P) ∧
    (∀ i j : Fin N, ∫ x, rademacherDiagMatrix N x i j ∂P = 0) ∧
    (∀ i : Fin N, ∑ j : Fin N, ∫ x, ‖rademacherDiagMatrix N x i j‖ ^ 2 ∂P = 1) ∧
    (∀ i j : Fin N, HasSubexpTail (fun x ↦ rademacherDiagMatrix N x i j) P 1 (Real.exp 1)) ∧
    (2 ≤ N → ∀ c₁ c₂ c₃ : ℝ, ¬ IsAsymptoticWignerMatrix (rademacherDiagMatrix N) P c₁ c₂ c₃) ∧
    (∀ x : Fin N → ℝ, (∀ i, |x i| = 1) → (1 : ℝ) / 10 ≤
      ‖resolventTransform ((rademacherDiagMatrix N x).spectralMeasure
          (isHermitian_rademacherDiagMatrix N x) : Measure ℝ) Complex.I -
        resolventTransform (semicircleReal 0 1) Complex.I‖) ∧
    (P.real {x | (1 : ℝ) / 10 ≤
      ‖resolventTransform ((rademacherDiagMatrix N x).spectralMeasure
          (isHermitian_rademacherDiagMatrix N x) : Measure ℝ) Complex.I -
        resolventTransform (semicircleReal 0 1) Complex.I‖} = 1) ∧
    (∀ (x : Fin N → ℝ) (j : Fin N),
      let ej : Fin N → ℂ := Pi.single j 1
      rademacherDiagMatrix N x *ᵥ ej = (x j : ℂ) • ej ∧
      (∑ i : Fin N, ‖ej i‖ ^ 2 = 1) ∧ ‖ej j‖ = 1) := by
  intro P
  have heval (i : Fin N) : HasLaw (fun x : Fin N → ℝ ↦ x i) rademacherMeasure P :=
    (measurePreserving_eval (fun _ : Fin N ↦ rademacherMeasure) i).hasLaw
  have hpi_indep : iIndepFun (fun i : Fin N ↦ fun x : Fin N → ℝ ↦ x i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hdiag_eq (i : Fin N) : (fun x : Fin N → ℝ ↦ rademacherDiagMatrix N x i i) =
      fun x ↦ (x i : ℂ) := by ext x; simp
  have hdiag_var (i j : Fin N) :
      ∫ x, ‖rademacherDiagMatrix N x i j‖ ^ 2 ∂P = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [rademacherDiagMatrix_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      have h := (heval i).integral_comp (f := fun t : ℝ ↦ t ^ 2)
        (measurable_id.pow_const 2).aestronglyMeasurable
      simpa [Function.comp_def] using h.trans (by simp)
    · simp [rademacherDiagMatrix_apply, hij]
  have hdet_lb (x : Fin N → ℝ) (hx : ∀ i, |x i| = 1) : (1 : ℝ) / 10 ≤
      ‖resolventTransform ((rademacherDiagMatrix N x).spectralMeasure
          (isHermitian_rademacherDiagMatrix N x) : Measure ℝ) Complex.I -
        resolventTransform (semicircleReal 0 1) Complex.I‖ := by
    have hsqrt5 : (11 : ℝ) / 5 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hmsc_im : (resolventTransform (semicircleReal 0 1) Complex.I).im =
        (Real.sqrt 5 - 1) / 2 := by rw [resolventTransform_semicircleReal_zero_one_I]; simp
    rw [norm_sub_rev]
    refine (show (1 : ℝ) / 10 ≤ (resolventTransform (semicircleReal 0 1) Complex.I -
        resolventTransform ((rademacherDiagMatrix N x).spectralMeasure
          (isHermitian_rademacherDiagMatrix N x) : Measure ℝ) Complex.I).im by
      rw [Complex.sub_im, hmsc_im, im_resolventTransform_rademacherDiagMatrix_I hx]; linarith
      ).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  refine ⟨isHermitian_rademacherDiagMatrix N, fun i j ↦ ?_, ?_, fun i j ↦ ?_, fun i j ↦ ?_,
    fun i ↦ ?_, fun i j ↦ ?_, fun hN2 c₁ c₂ c₃ hW ↦ ?_, hdet_lb, ?_, fun x j ↦ ?_⟩
  · simp_rw [rademacherDiagMatrix_apply]; split_ifs <;> fun_prop
  · let S : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Finset (Fin N) :=
      fun p ↦ if p.val.1 = p.val.2 then {p.val.1} else ∅
    have hdisj : Pairwise (Disjoint on S) := by
      rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨a, b⟩, hab⟩ hpq
      change Disjoint (S ⟨(i, j), hij⟩) (S ⟨(a, b), hab⟩); simp only [S]
      split_ifs with h1 h2
      · subst h1; subst h2; rw [Finset.disjoint_singleton]; intro hia; subst hia; exact hpq rfl
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    let φ : (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) → (S p → ℝ) → ℂ := fun p u ↦
      if h : p.val.1 = p.val.2 then (u ⟨p.val.1, by simp [S, h]⟩ : ℂ) else 0
    refine ((hpi_indep.finsets_comp (fun i ↦ (measurable_pi_apply i).aemeasurable) S hdisj).comp
      φ (fun p ↦ by dsimp only [φ]; split_ifs <;> fun_prop)).congr fun p ↦ .of_forall fun x ↦ ?_
    rcases p with ⟨⟨i, j⟩, hij⟩; dsimp only [Function.comp_def, φ]
    simp only [rademacherDiagMatrix_apply]; split_ifs <;> rfl
  · by_cases hij : i = j
    · subst hij; rw [hdiag_eq i]
      have hcoord : MemLp (fun x : Fin N → ℝ ↦ x i) 2 P :=
        (heval i).memLp (MemLp.of_bound measurable_id.aestronglyMeasurable 1
          (ae_rademacher_one_or_neg_one.mono fun s hs ↦ by rcases hs with rfl | rfl <;> norm_num))
      exact Complex.ofRealCLM.comp_memLp' hcoord
    · simp_rw [rademacherDiagMatrix_apply, ite_eq_right hij]; exact memLp_const 0
  · by_cases hij : i = j
    · subst hij; rw [hdiag_eq i]
      rw [integral_complex_ofReal, (heval i).integral_eq, integral_id_rademacherMeasure]; simp
    · simp [rademacherDiagMatrix_apply, hij]
  · simp_rw [hdiag_var i _]; simp
  · have hbound : ∀ᵐ x : Fin N → ℝ ∂P, ‖rademacherDiagMatrix N x i j‖ ≤ 1 := by
      by_cases hij : i = j
      · subst hij
        exact (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (heval i).map_eq).mono
          fun x hx ↦ by
            simp only [rademacherDiagMatrix_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
            rcases hx with hx | hx <;> simp [hx]
      · exact ae_of_all P fun _ ↦ by simp [rademacherDiagMatrix_apply, hij]
    simpa [Real.one_rpow] using hasSubexpTail_of_ae_norm_le hbound zero_lt_one
  · rcases (isAsymptoticWignerMatrix_def (rademacherDiagMatrix N) P c₁ c₂ c₃).mp hW with
      ⟨hc₁, -, -, -, -, -, -, -, -, hlow, -⟩
    let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hlow' := hlow i0 i1 hne
    rw [hdiag_var i0 i1, ite_eq_right hne] at hlow'
    linarith [div_pos hc₁ (Nat.cast_pos.mpr (NeZero.pos N))]
  · refine measureReal_eq_one_of_ae ?_
    have hae_all : ∀ᵐ x : Fin N → ℝ ∂P, ∀ i : Fin N, |x i| = 1 := by
      rw [ae_all_iff]; intro i
      exact (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (heval i).map_eq).mono
        fun x hx ↦ by rcases hx with hx | hx <;> simp [hx]
    exact hae_all.mono fun x hx ↦ hdet_lb x hx
  · intro ej
    refine ⟨?_, ?_, by simp [ej]⟩
    · ext i
      simp only [Matrix.mulVec, dotProduct, rademacherDiagMatrix_apply, Pi.smul_apply, smul_eq_mul,
        ej, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hi : i = j <;> simp [hi]
    · simp only [ej, Pi.single_apply]
      have : (fun i : Fin N ↦ ‖if i = j then (1 : ℂ) else 0‖ ^ 2) =
          fun i : Fin N ↦ if i = j then (1 : ℝ) else 0 := by
        ext i; split_ifs <;> simp
      rw [this, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]

end ProbabilityTheory
