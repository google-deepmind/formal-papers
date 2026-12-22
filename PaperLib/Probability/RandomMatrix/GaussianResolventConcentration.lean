module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.RandomMatrix.ComplexGaussianQuartic
import PaperLib.Probability.RandomMatrix.DeterministicEquivalent
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.McDiarmid.Independent
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Sample Covariance Resolvents, Complex McDiarmid Concentration, and Gaussian Quadratic Forms

Foundational random-matrix concentration estimates for sample covariance resolvents and
independent correlated proper complex Gaussian quadratic forms, proved under standard Lean
axioms:

1. Complex sample covariance matrix `sampleCovMatrix`, shifted resolvent `sampleCovResolvent`,
   and leave-one-out resolvent `leaveOneOutCovResolvent`, together with rank-one decomposition,
   definiteness, operator-norm bounds `σ²⁻¹`, measurability, and coordinate-vs-leave-one-out
   independence under product measures.
2. Complex-valued McDiarmid bounded-differences concentration (tail probability, `L²` variance
   bound, and almost-sure Borel--Cantelli convergence under summable `M n ⁻²`).
3. Conditional `L¹` and `L²` moment bounds for quadratic forms `hᴴ A h` when `h ~ CN(0, R)` is
   independent of a random bounded matrix `A`.

## Main definitions

* `PaperLib.ProbabilityTheory.sampleCovMatrix`: normalized sample covariance matrix
  `M⁻¹ ∑ i, v i (v i)ᴴ`.
* `PaperLib.ProbabilityTheory.sampleCovResolvent`: shifted sample covariance resolvent
  `(sampleCovMatrix v + S + σ² I)⁻¹`.
* `PaperLib.ProbabilityTheory.leaveOneOutCovResolvent`: leave-one-out resolvent obtained by
  omitting sample `i`.

## Main results

* `PaperLib.ProbabilityTheory.sampleCovMatrix_eq_leaveOneOut_add`,
  `PaperLib.ProbabilityTheory.sampleCovMatrix_posSemidef`,
  `PaperLib.ProbabilityTheory.sampleCovResolvent_posDef`,
  `PaperLib.ProbabilityTheory.leaveOneOutCovResolvent_posDef`,
  `PaperLib.ProbabilityTheory.opNorm_sampleCovResolvent_le`,
  `PaperLib.ProbabilityTheory.opNorm_leaveOneOutCovResolvent_le`,
  `PaperLib.ProbabilityTheory.measurable_sampleCovResolvent`,
  `PaperLib.ProbabilityTheory.measurable_leaveOneOutCovResolvent`,
  `PaperLib.ProbabilityTheory.indepFun_eval_leaveOneOutCovResolvent_pi`.
* `PaperLib.ProbabilityTheory.measureReal_norm_sub_mean_ge_le_of_bounded_differences`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_mean_sq_le_of_bounded_differences`,
  `PaperLib.ProbabilityTheory.ae_tendsto_complex_sub_mean_of_bounded_differences`.
* `PaperLib.ProbabilityTheory.integrable_quadForm_of_opNorm_le_properComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_quadForm_indep_properComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_norm_quadForm_sub_trace_sq_le_indep_properComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_norm_quadForm_sq_le_indep_properComplexGaussian`.

## References

* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 141 (1989),
  148--188.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, Theorem 6.2.
* Z. D. Bai and J. W. Silverstein, *No eigenvalues outside the support of the limiting spectral
  distribution of large-dimensional sample covariance matrices*, Ann. Probab. 26 (1998), 316--345,
  Lemma 2.7.
* J. Hoydis, S. ten Brink, and M. Debbah, *Massive MIMO in the UL/DL of cellular networks: how
  many antennas do we need?*, IEEE J. Sel. Areas Commun. 31 (2013), 160--171, Lemma 4.
* Anastasios Papazafeiropoulos, Cunhua Pan, Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, et
  al., *Asymptotic Analysis of Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware
  Impairments*, arXiv:2107.02626 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Sample Covariance Resolvent & Leave-One-Out Carriers -/

/-- Normalized complex sample covariance matrix `(1 / M) ∑ i, v i (v i)ᴴ`. -/
@[expose] def sampleCovMatrix {M K : ℕ} (v : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (((1 / (M : ℝ) : ℝ) : ℂ) • ∑ i : Fin K, Matrix.vecMulVec (v i) (star (v i)))

/-- Shifted sample covariance resolvent `(sampleCovMatrix v + S + σSq • 1)⁻¹`. -/
@[expose] def sampleCovResolvent {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ)
    (v : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (sampleCovMatrix v + S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹

/-- Leave-one-out sample covariance resolvent omitting index `i`. -/
@[expose] def leaveOneOutCovResolvent {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ)
    (i : Fin K) (v : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i,
      Matrix.vecMulVec (v j) (star (v j))) +
    S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹

private lemma ofReal_smul_eq_real_smul {M : ℕ} (c : ℝ) (A : Matrix (Fin M) (Fin M) ℂ) :
    (c : ℂ) • A = c • A := by
  ext i j; simp [Complex.real_smul]

private lemma posSemidef_ofReal_smul {M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  rw [ofReal_smul_eq_real_smul]; exact hA.smul hc

private lemma posDef_ofReal_smul_one {M : ℕ} {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
  rw [ofReal_smul_eq_real_smul]; exact Matrix.PosDef.one.smul hc

private lemma posSemidef_sum_vecMulVec {M K : ℕ} (s : Finset (Fin K)) (v : Fin K → Fin M → ℂ) :
    (((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j ∈ s, Matrix.vecMulVec (v j) (star (v j))).PosSemidef := by
  refine posSemidef_ofReal_smul (by positivity) ?_
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦ Matrix.posSemidef_vecMulVec_self_star (v j)

private lemma opNorm_inv_add_smul_one_le {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹‖ ≤
      σSq⁻¹ := by
  set X : Matrix (Fin M) (Fin M) ℂ := A + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hX_pd : X.PosDef := by
    dsimp only [X]
    rw [add_comm]
    exact (posDef_ofReal_smul_one hσ).add_posSemidef hA
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ.le) fun w ↦ ?_
  set v : EuclideanSpace ℂ (Fin M) := Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹ w
  have hXv : Matrix.toEuclideanCLM (𝕜 := ℂ) A v + (σSq : ℂ) • v = w := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) X v = w := by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) X * Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹) w = w
      rw [← map_mul, Matrix.mul_nonsing_inv _ hX_pd.det_pos.ne'.isUnit, map_one]; rfl
    simpa only [X, map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self] using h1
  have hAv_nn : 0 ≤ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ).re := by
    rw [show ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]]
    exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v.ofLp)).1
  have hinner :
      (⟪v, w⟫_ℂ).re = (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ).re + σSq * ‖v‖ ^ 2 := by
    rw [← hXv, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K]
    simp [sq]
  have hsq : σSq * ‖v‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
    linarith [(Complex.re_le_norm _).trans (norm_inner_le_norm v w)]
  by_cases hv : ‖v‖ = 0
  · rw [hv]; exact mul_nonneg (inv_nonneg.mpr hσ.le) (norm_nonneg w)
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    exact (le_inv_mul_iff₀ hσ).mpr (by nlinarith)

private lemma measurable_matrix_inv {M : ℕ} :
    Measurable (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A⁻¹) := by
  have hinv_eq : (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A⁻¹) =
      fun A ↦ (A.det)⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv_eq]
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hdet : Measurable (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A.det) := by
    simp_rw [Matrix.det_apply]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_pi_apply i).comp (measurable_pi_apply (σ i))).const_smul _
  have hadj : Measurable (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A.adjugate r c) :=
    ((continuous_apply c).comp
      ((continuous_apply r).comp (continuous_id.matrix_adjugate))).measurable
  exact (measurable_inv.comp hdet).mul hadj

private lemma measurable_sum_vecMulVec {α : Type*} [MeasurableSpace α] {M : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → α → Fin M → ℂ) (hf : ∀ j ∈ s, Measurable (f j)) :
    Measurable (fun v : α ↦ ∑ j ∈ s, Matrix.vecMulVec (f j v) (star (f j v))) := by
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  refine Finset.measurable_sum s fun j hj ↦ ?_
  have hr : Measurable (fun v ↦ f j v r) := (measurable_pi_apply r).comp (hf j hj)
  have hc : Measurable (fun v ↦ f j v c) := (measurable_pi_apply c).comp (hf j hj)
  exact hr.mul (Complex.continuous_conj.measurable.comp hc)

private lemma measurable_matrix_smul_add_add {α : Type*} [MeasurableSpace α] {M : ℕ}
    {f : α → Matrix (Fin M) (Fin M) ℂ} (hf : Measurable f) (c : ℂ)
    (S T : Matrix (Fin M) (Fin M) ℂ) :
    Measurable (fun x ↦ c • f x + S + T) := by
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun k ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (((measurable_pi_apply k).comp ((measurable_pi_apply r).comp hf)).const_mul c
    |>.add_const _).add_const _

/-- At the zero sample family, `sampleCovMatrix 0 = 0`. -/
@[simp] theorem sampleCovMatrix_zero (M K : ℕ) :
    sampleCovMatrix (M := M) (K := K) 0 = 0 := by
  simp [sampleCovMatrix]

/-- At the zero sample family, `sampleCovResolvent S σSq 0 = (S + σSq • 1)⁻¹`. -/
@[simp] theorem sampleCovResolvent_zero {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ) :
    sampleCovResolvent (K := K) S σSq 0 =
      (S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ := by
  simp [sampleCovResolvent]

/-- At the zero sample family, `leaveOneOutCovResolvent S σSq i 0 = (S + σSq • 1)⁻¹`. -/
@[simp] theorem leaveOneOutCovResolvent_zero {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ)
    (i : Fin K) :
    leaveOneOutCovResolvent S σSq i 0 =
      (S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ := by
  simp [leaveOneOutCovResolvent]

/-- Rank-one decomposition of the shifted sample covariance matrix relative to index `i`. -/
theorem sampleCovMatrix_eq_leaveOneOut_add {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ)
    (i : Fin K) (v : Fin K → Fin M → ℂ) :
    sampleCovMatrix v + S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
      ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i,
          Matrix.vecMulVec (v j) (star (v j))) +
        S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) +
        ((1 / (M : ℝ) : ℝ) : ℂ) • Matrix.vecMulVec (v i) (star (v i)) := by
  simp only [sampleCovMatrix]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Matrix.vecMulVec (v j) (star (v j)))
    (Finset.mem_univ i), smul_add]
  abel

/-- `sampleCovMatrix v` is Hermitian positive semidefinite for any sample vectors `v`. -/
theorem sampleCovMatrix_posSemidef {M K : ℕ} (v : Fin K → Fin M → ℂ) :
    (sampleCovMatrix v).PosSemidef :=
  posSemidef_sum_vecMulVec Finset.univ v

/-- For `S.PosSemidef` and `0 < σSq`, `sampleCovResolvent S σSq v` is positive definite. -/
theorem sampleCovResolvent_posDef {M K : ℕ} {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq) (v : Fin K → Fin M → ℂ) :
    (sampleCovResolvent S σSq v).PosDef := by
  rw [sampleCovResolvent, add_comm (sampleCovMatrix v + S)]
  exact (posDef_ofReal_smul_one hσ).add_posSemidef ((sampleCovMatrix_posSemidef v).add hS) |>.inv

/-- For `S.PosSemidef` and `0 < σSq`, `leaveOneOutCovResolvent S σSq i v` is positive definite. -/
theorem leaveOneOutCovResolvent_posDef {M K : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin K) (v : Fin K → Fin M → ℂ) :
    (leaveOneOutCovResolvent S σSq i v).PosDef := by
  rw [leaveOneOutCovResolvent,
    add_comm ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i,
      Matrix.vecMulVec (v j) (star (v j))) + S)]
  exact (posDef_ofReal_smul_one hσ).add_posSemidef
    ((posSemidef_sum_vecMulVec (Finset.univ.erase i) v).add hS) |>.inv

/-- The Euclidean operator norm of `sampleCovResolvent S σSq v` is at most `σSq⁻¹`. -/
theorem opNorm_sampleCovResolvent_le {M K : ℕ} {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq) (v : Fin K → Fin M → ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sampleCovResolvent S σSq v)‖ ≤ σSq⁻¹ :=
  opNorm_inv_add_smul_one_le ((sampleCovMatrix_posSemidef v).add hS) hσ

/-- The Euclidean operator norm of `leaveOneOutCovResolvent S σSq i v` is at most `σSq⁻¹`. -/
theorem opNorm_leaveOneOutCovResolvent_le {M K : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin K) (v : Fin K → Fin M → ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (leaveOneOutCovResolvent S σSq i v)‖ ≤ σSq⁻¹ :=
  opNorm_inv_add_smul_one_le ((posSemidef_sum_vecMulVec (Finset.univ.erase i) v).add hS) hσ

/-- `sampleCovMatrix` is measurable as a function of the sample vectors. -/
@[fun_prop]
theorem measurable_sampleCovMatrix (M K : ℕ) :
    Measurable (sampleCovMatrix (M := M) (K := K)) := by
  have hsum : Measurable (fun v : Fin K → Fin M → ℂ ↦
      ∑ j : Fin K, Matrix.vecMulVec (v j) (star (v j))) :=
    measurable_sum_vecMulVec (α := Fin K → Fin M → ℂ) Finset.univ
      (fun j v ↦ v j) (fun j _ ↦ measurable_pi_apply j)
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun k ↦ ?_
  simp only [sampleCovMatrix, Matrix.smul_apply, smul_eq_mul]
  exact ((measurable_pi_apply k).comp ((measurable_pi_apply r).comp hsum)).const_mul _

/-- `sampleCovResolvent S σSq` is measurable as a function of the sample vectors. -/
@[fun_prop]
theorem measurable_sampleCovResolvent (M K : ℕ) (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ) :
    Measurable (sampleCovResolvent (M := M) (K := K) S σSq) := by
  have hsum : Measurable (fun v : Fin K → Fin M → ℂ ↦
      ∑ j : Fin K, Matrix.vecMulVec (v j) (star (v j))) :=
    measurable_sum_vecMulVec (α := Fin K → Fin M → ℂ) Finset.univ
      (fun j v ↦ v j) (fun j _ ↦ measurable_pi_apply j)
  exact measurable_matrix_inv.comp
    (measurable_matrix_smul_add_add hsum (((1 / (M : ℝ) : ℝ) : ℂ)) S ((σSq : ℂ) • 1))

/-- `leaveOneOutCovResolvent S σSq i` is measurable as a function of the sample vectors. -/
@[fun_prop]
theorem measurable_leaveOneOutCovResolvent (M K : ℕ) (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ)
    (i : Fin K) :
    Measurable (leaveOneOutCovResolvent (M := M) (K := K) S σSq i) := by
  have hsum : Measurable (fun v : Fin K → Fin M → ℂ ↦
      ∑ j ∈ Finset.univ.erase i, Matrix.vecMulVec (v j) (star (v j))) :=
    measurable_sum_vecMulVec (α := Fin K → Fin M → ℂ) (Finset.univ.erase i)
      (fun j v ↦ v j) (fun j _ ↦ measurable_pi_apply j)
  exact measurable_matrix_inv.comp
    (measurable_matrix_smul_add_add hsum (((1 / (M : ℝ) : ℝ) : ℂ)) S ((σSq : ℂ) • 1))

/-- Under a product probability measure, coordinate `i` is independent of the leave-one-out
resolvent `leaveOneOutCovResolvent S σSq i`. -/
theorem indepFun_eval_leaveOneOutCovResolvent_pi {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ)
    (σSq : ℝ) (ν : Fin K → Measure (Fin M → ℂ)) [∀ j, IsProbabilityMeasure (ν j)]
    (i : Fin K) :
    IndepFun (fun v : Fin K → Fin M → ℂ ↦ v i) (fun v ↦ leaveOneOutCovResolvent S σSq i v)
      (Measure.pi ν) := by
  have hpi : iIndepFun (fun (j : Fin K) (v : Fin K → Fin M → ℂ) ↦ v j) (Measure.pi ν) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hfin : IndepFun (fun v (j : ({i} : Finset (Fin K))) ↦ v j.val)
      (fun v (j : Finset.univ.erase i) ↦ v j.val) (Measure.pi ν) :=
    hpi.indepFun_finset {i} (Finset.univ.erase i)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i Finset.univ))
      (fun j ↦ measurable_pi_apply j)
  let φ : (({i} : Finset (Fin K)) → Fin M → ℂ) → Fin M → ℂ :=
    fun g ↦ g ⟨i, Finset.mem_singleton_self i⟩
  let ψ : (Finset.univ.erase i → Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ := fun g ↦
    ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j : Finset.univ.erase i,
        Matrix.vecMulVec (g j) (star (g j))) +
      S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹
  have hφ : Measurable φ :=
    measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset (Fin K)))
  have hψ : Measurable ψ := by
    have hsum : Measurable (fun g : Finset.univ.erase i → Fin M → ℂ ↦
        ∑ j : Finset.univ.erase i, Matrix.vecMulVec (g j) (star (g j))) :=
      measurable_sum_vecMulVec (α := Finset.univ.erase i → Fin M → ℂ) Finset.univ
        (fun j g ↦ g j) (fun j _ ↦ measurable_pi_apply j)
    exact measurable_matrix_inv.comp
      (measurable_matrix_smul_add_add hsum (((1 / (M : ℝ) : ℝ) : ℂ)) S ((σSq : ℂ) • 1))
  have hcomp := hfin.comp hφ hψ
  have hL : (φ ∘ fun (v : Fin K → Fin M → ℂ) (j : ({i} : Finset (Fin K))) ↦ v j.val) =
      fun v ↦ v i := rfl
  have hR : (ψ ∘ fun (v : Fin K → Fin M → ℂ) (j : Finset.univ.erase i) ↦ v j.val) =
      fun v ↦ leaveOneOutCovResolvent S σSq i v := by
    funext v
    simp only [Function.comp_apply, ψ, leaveOneOutCovResolvent]
    congr 4
    exact Finset.sum_coe_sort (Finset.univ.erase i)
      (fun j ↦ Matrix.vecMulVec (v j) (star (v j)))
  rwa [hL, hR] at hcomp

/-! ### 2. Complex McDiarmid Tail, Variance, and Borel--Cantelli Convergence -/

/-- **Complex McDiarmid tail bound**: for independent coordinates `X i`, if changing any single
coordinate changes a measurable complex function `g` by at most `c > 0`, then
`P(‖g(X) - E[g(X)]‖ ≥ ε) ≤ 4 exp(-ε² / (K c²))`. -/
theorem measureReal_norm_sub_mean_ge_le_of_bounded_differences
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {α : Fin K → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hIndep : iIndepFun X P)
    {g : (∀ i, α i) → ℂ} (hg : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (fun i ↦ X i ω)) P)
    {c : ℝ} (hc : 0 < c)
    (hbd : ∀ (i : Fin K) (x x' : ∀ j, α j),
      (∀ l, l ≠ i → x l = x' l) → ‖g x - g x'‖ ≤ c)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ‖g (fun i ↦ X i ω) - ∫ ω', g (fun i ↦ X i ω') ∂P‖} ≤
      4 * Real.exp (-ε ^ 2 / ((K : ℝ) * c ^ 2)) := by
  by_cases hK : K = 0
  · subst hK
    simp only [Nat.cast_zero, zero_mul, div_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · set μ : ℂ := ∫ ω', g (fun i ↦ X i ω') ∂P
    let gre : (∀ i, α i) → ℝ := fun x ↦ (g x).re
    let gim : (∀ i, α i) → ℝ := fun x ↦ (g x).im
    have hgre_meas : Measurable gre := Complex.continuous_re.measurable.comp hg
    have hgim_meas : Measurable gim := Complex.continuous_im.measurable.comp hg
    have hμ_re : μ.re = ∫ ω', gre (fun i ↦ X i ω') ∂P := by
      simpa [μ, gre] using (Complex.reCLM.integral_comp_comm hg_int).symm
    have hμ_im : μ.im = ∫ ω', gim (fun i ↦ X i ω') ∂P := by
      simpa [μ, gim] using (Complex.imCLM.integral_comp_comm hg_int).symm
    let cNN : ℝ≥0 := ⟨c, hc.le⟩
    have hbd_re : ∀ (i : Fin K) (x x' : ∀ j, α j),
        (∀ l, l ≠ i → x l = x' l) → |gre x - gre x'| ≤ (cNN : ℝ) := fun i x x' hxx' ↦
      (Complex.abs_re_le_norm (g x - g x')).trans (hbd i x x' hxx')
    have hbd_im : ∀ (i : Fin K) (x x' : ∀ j, α j),
        (∀ l, l ≠ i → x l = x' l) → |gim x - gim x'| ≤ (cNN : ℝ) := fun i x x' hxx' ↦
      (Complex.abs_im_le_norm (g x - g x')).trans (hbd i x x' hxx')
    set δ : ℝ := ε / Real.sqrt 2
    have hδ : 0 ≤ δ := div_nonneg hε (Real.sqrt_nonneg 2)
    have hsub : {ω | ε ≤ ‖g (fun i ↦ X i ω) - μ‖} ⊆
        {ω | δ ≤ |gre (fun i ↦ X i ω) - ∫ ω', gre (fun i ↦ X i ω') ∂P|} ∪
          {ω | δ ≤ |gim (fun i ↦ X i ω) - ∫ ω', gim (fun i ↦ X i ω') ∂P|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, ← hμ_re, ← hμ_im] at hω ⊢
      by_contra hnot
      rw [not_or, not_le, not_le] at hnot
      have hsq_re : (gre (fun i ↦ X i ω) - μ.re) ^ 2 < δ ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (gre (fun i ↦ X i ω) - μ.re), hnot.1]) hnot.1
      have hsq_im : (gim (fun i ↦ X i ω) - μ.im) ^ 2 < δ ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (gim (fun i ↦ X i ω) - μ.im), hnot.2]) hnot.2
      have hnorm_sq : ‖g (fun i ↦ X i ω) - μ‖ ^ 2 =
          (gre (fun i ↦ X i ω) - μ.re) ^ 2 + (gim (fun i ↦ X i ω) - μ.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [gre, gim, sq]
      have hδ_sq : δ ^ 2 + δ ^ 2 = ε ^ 2 := by
        simp only [δ, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      have hε_sq : ε ^ 2 ≤ ‖g (fun i ↦ X i ω) - μ‖ ^ 2 :=
        pow_le_pow_left₀ hε hω 2
      linarith
    have hre_tail := hIndep.measureReal_abs_sub_integral_ge_le_of_bounded_differences
      hX gre hgre_meas (fun _ ↦ cNN) hbd_re hδ
    have him_tail := hIndep.measureReal_abs_sub_integral_ge_le_of_bounded_differences
      hX gim hgim_meas (fun _ ↦ cNN) hbd_im hδ
    have hexp_eq : -2 * δ ^ 2 / (∑ _ : Fin K, (cNN : ℝ) ^ 2) =
        -ε ^ 2 / ((K : ℝ) * c ^ 2) := by
      have hcNN : (cNN : ℝ) = c := rfl
      simp only [δ, hcNN, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hexp_eq] at hre_tail him_tail
    calc P.real {ω | ε ≤ ‖g (fun i ↦ X i ω) - μ‖}
        ≤ P.real ({ω | δ ≤ |gre (fun i ↦ X i ω) - ∫ ω', gre (fun i ↦ X i ω') ∂P|} ∪
            {ω | δ ≤ |gim (fun i ↦ X i ω) - ∫ ω', gim (fun i ↦ X i ω') ∂P|}) :=
          measureReal_mono hsub
      _ ≤ P.real {ω | δ ≤ |gre (fun i ↦ X i ω) - ∫ ω', gre (fun i ↦ X i ω') ∂P|} +
            P.real {ω | δ ≤ |gim (fun i ↦ X i ω) - ∫ ω', gim (fun i ↦ X i ω') ∂P|} :=
          measureReal_union_le _ _
      _ ≤ 4 * Real.exp (-ε ^ 2 / ((K : ℝ) * c ^ 2)) := by linarith

/-- **Complex McDiarmid `L²` variance bound**: under independent coordinates with coordinate
oscillation at most `c ≥ 0`, `E[‖g(X) - E[g(X)]‖²] ≤ K c² / 2`. -/
theorem integral_norm_sub_mean_sq_le_of_bounded_differences
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {α : Fin K → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hIndep : iIndepFun X P)
    {g : (∀ i, α i) → ℂ} (hg : Measurable g)
    (hg_lp : MemLp (fun ω ↦ g (fun i ↦ X i ω)) 2 P)
    {c : ℝ} (hc : 0 ≤ c)
    (hbd : ∀ (i : Fin K) (x x' : ∀ j, α j),
      (∀ l, l ≠ i → x l = x' l) → ‖g x - g x'‖ ≤ c) :
    ∫ ω, ‖g (fun i ↦ X i ω) - ∫ ω', g (fun i ↦ X i ω') ∂P‖ ^ 2 ∂P ≤
      (K : ℝ) * c ^ 2 / 2 := by
  have hg_int : Integrable (fun ω ↦ g (fun i ↦ X i ω)) P := hg_lp.integrable (by simp)
  set μ : ℂ := ∫ ω', g (fun i ↦ X i ω') ∂P
  let gre : (∀ i, α i) → ℝ := fun x ↦ (g x).re
  let gim : (∀ i, α i) → ℝ := fun x ↦ (g x).im
  have hgre_meas : Measurable gre := Complex.continuous_re.measurable.comp hg
  have hgim_meas : Measurable gim := Complex.continuous_im.measurable.comp hg
  have hμ_re : μ.re = ∫ ω', gre (fun i ↦ X i ω') ∂P := by
    simpa [μ, gre] using (Complex.reCLM.integral_comp_comm hg_int).symm
  have hμ_im : μ.im = ∫ ω', gim (fun i ↦ X i ω') ∂P := by
    simpa [μ, gim] using (Complex.imCLM.integral_comp_comm hg_int).symm
  let cNN : ℝ≥0 := ⟨c, hc⟩
  have hcNN : (cNN : ℝ) = c := rfl
  have hbd_re : ∀ (i : Fin K) (x x' : ∀ j, α j),
      (∀ l, l ≠ i → x l = x' l) → |gre x - gre x'| ≤ (cNN : ℝ) := fun i x x' hxx' ↦
    (Complex.abs_re_le_norm (g x - g x')).trans (hbd i x x' hxx')
  have hbd_im : ∀ (i : Fin K) (x x' : ∀ j, α j),
      (∀ l, l ≠ i → x l = x' l) → |gim x - gim x'| ≤ (cNN : ℝ) := fun i x x' hxx' ↦
    (Complex.abs_im_le_norm (g x - g x')).trans (hbd i x x' hxx')
  have hSub_re := hIndep.hasSubgaussianMGF_of_bounded_differences hX gre hgre_meas
    (fun _ ↦ cNN) hbd_re
  have hSub_im := hIndep.hasSubgaussianMGF_of_bounded_differences hX gim hgim_meas
    (fun _ ↦ cNN) hbd_im
  have hint_re : Integrable (fun ω ↦ (gre (fun i ↦ X i ω) - μ.re) ^ 2) P := by
    simpa [hμ_re] using (hSub_re.memLp 2).integrable_sq
  have hint_im : Integrable (fun ω ↦ (gim (fun i ↦ X i ω) - μ.im) ^ 2) P := by
    simpa [hμ_im] using (hSub_im.memLp 2).integrable_sq
  have hvar_re : ∫ ω, (gre (fun i ↦ X i ω) - μ.re) ^ 2 ∂P ≤ (K : ℝ) * c ^ 2 / 4 := by
    have h := hSub_re.integral_sq_le
    rw [← hμ_re, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    push_cast [hcNN] at h
    exact h.trans_eq (by ring)
  have hvar_im : ∫ ω, (gim (fun i ↦ X i ω) - μ.im) ^ 2 ∂P ≤ (K : ℝ) * c ^ 2 / 4 := by
    have h := hSub_im.integral_sq_le
    rw [← hμ_im, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    push_cast [hcNN] at h
    exact h.trans_eq (by ring)
  have hsplit : (fun ω ↦ ‖g (fun i ↦ X i ω) - μ‖ ^ 2) =
      fun ω ↦ (gre (fun i ↦ X i ω) - μ.re) ^ 2 + (gim (fun i ↦ X i ω) - μ.im) ^ 2 := by
    funext ω
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [gre, gim, sq]
  rw [hsplit, integral_add hint_re hint_im]
  linarith

/-- **Almost-sure Borel--Cantelli McDiarmid convergence** for complex-valued functions with
`O(M n⁻¹)` bounded differences and `K n / M n ≤ C_ratio` along a sequence with `∑ (M n)⁻² < ∞`. -/
theorem ae_tendsto_complex_sub_mean_of_bounded_differences
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M K : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n) (hM_sum : Summable (fun n ↦ ((M n : ℝ) ^ 2)⁻¹))
    {C_ratio C_diff : ℝ} (hRatio : ∀ n, (K n : ℝ) / (M n : ℝ) ≤ C_ratio)
    {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {X : ∀ n, Fin (K n) → Ω → α n} (hX : ∀ n i, AEMeasurable (X n i) P)
    (hIndep : ∀ n, iIndepFun (X n) P)
    {g : ∀ n, (Fin (K n) → α n) → ℂ} (hg : ∀ n, Measurable (g n))
    (hg_int : ∀ n, Integrable (fun ω ↦ g n (fun i ↦ X n i ω)) P)
    (hbd : ∀ n (i : Fin (K n)) (x x' : Fin (K n) → α n),
      (∀ l, l ≠ i → x l = x' l) → ‖g n x - g n x'‖ ≤ C_diff / (M n : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ g n (fun i ↦ X n i ω) - ∫ ω', g n (fun i ↦ X n i ω') ∂P) atTop (nhds 0) := by
  have hconst_zero (n : ℕ) (hKn : K n = 0 ∨ C_diff ≤ 0) (ω : Ω) :
      g n (fun i ↦ X n i ω) - ∫ ω', g n (fun i ↦ X n i ω') ∂P = 0 := by
    rcases hKn with hK0 | hC0
    · have : Subsingleton (Fin (K n) → α n) :=
        ⟨fun _ _ ↦ funext fun i ↦ absurd i.isLt (by omega)⟩
      have hfn : (fun ω' ↦ g n (fun i ↦ X n i ω')) = fun _ ↦ g n (fun i ↦ X n i ω) :=
        funext fun ω' ↦ congrArg (g n) (Subsingleton.elim _ _)
      rw [hfn, integral_const, probReal_univ, one_smul, sub_self]
    · have hM_pos' : (0 : ℝ) < M n := by exact_mod_cast hM_pos n
      have hbd0 : ∀ (i : Fin (K n)) (x x' : Fin (K n) → α n),
          (∀ l, l ≠ i → x l = x' l) → ‖g n x - g n x'‖ ≤ 0 := fun i x x' hxx' ↦
        (hbd n i x x' hxx').trans (div_nonpos_of_nonpos_of_nonneg hC0 hM_pos'.le)
      have hre := Measure.eq_integral_of_bounded_differences_of_sum_sq_eq_zero P
        (fun ω' i ↦ X n i ω') (fun x ↦ (g n x).re) (fun _ ↦ (0 : ℝ))
        (fun i x x' hxx' ↦ (Complex.abs_re_le_norm (g n x - g n x')).trans (hbd0 i x x' hxx'))
        (by simp) (fun i ↦ X n i ω)
      have him := Measure.eq_integral_of_bounded_differences_of_sum_sq_eq_zero P
        (fun ω' i ↦ X n i ω') (fun x ↦ (g n x).im) (fun _ ↦ (0 : ℝ))
        (fun i x x' hxx' ↦ (Complex.abs_im_le_norm (g n x - g n x')).trans (hbd0 i x x' hxx'))
        (by simp) (fun i ↦ X n i ω)
      have hμ_re : (∫ ω', g n (fun i ↦ X n i ω') ∂P).re =
          ∫ ω', (g n (fun i ↦ X n i ω')).re ∂P := by
        simpa using (Complex.reCLM.integral_comp_comm (hg_int n)).symm
      have hμ_im : (∫ ω', g n (fun i ↦ X n i ω') ∂P).im =
          ∫ ω', (g n (fun i ↦ X n i ω')).im ∂P := by
        simpa using (Complex.imCLM.integral_comp_comm (hg_int n)).symm
      apply sub_eq_zero.mpr
      apply Complex.ext
      · rw [hμ_re]; exact hre
      · rw [hμ_im]; exact him
  by_cases hpos : 0 < C_diff ∧ 0 < C_ratio
  · obtain ⟨hCdiff_pos, hCratio_pos⟩ := hpos
    have hε : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        ‖g n (fun i ↦ X n i ω) - ∫ ω', g n (fun i ↦ X n i ω') ∂P‖ < ((k : ℝ) + 1)⁻¹ := by
      intro k
      set ε : ℝ := ((k : ℝ) + 1)⁻¹
      have hε_pos : 0 < ε := by positivity
      set a : ℝ := ε ^ 2 / (C_ratio * C_diff ^ 2)
      have ha_pos : 0 < a := by positivity
      let E : ℕ → Set Ω := fun n ↦
        {ω | ε ≤ ‖g n (fun i ↦ X n i ω) - ∫ ω', g n (fun i ↦ X n i ω') ∂P‖}
      have hE_le : ∀ n, P (E n) ≤ ENNReal.ofReal ((16 / a ^ 2) * ((M n : ℝ) ^ 2)⁻¹) := by
        intro n
        have hM_pos' : (0 : ℝ) < M n := by exact_mod_cast hM_pos n
        by_cases hKn : K n = 0
        · have hE_empty : E n = ∅ := by
            ext ω
            simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
            rw [hconst_zero n (Or.inl hKn) ω, norm_zero]
            exact hε_pos
          rw [hE_empty, measure_empty]
          exact bot_le
        · have hKn_pos : 0 < (K n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hKn)
          have hcn_pos : 0 < C_diff / (M n : ℝ) := div_pos hCdiff_pos hM_pos'
          have htail := measureReal_norm_sub_mean_ge_le_of_bounded_differences
            (hX n) (hIndep n) (hg n) (hg_int n) hcn_pos (hbd n) hε_pos.le
          have hden_le : (K n : ℝ) * (C_diff / (M n : ℝ)) ^ 2 ≤
              C_ratio * C_diff ^ 2 / (M n : ℝ) := by
            have hK_le : (K n : ℝ) ≤ C_ratio * (M n : ℝ) := (div_le_iff₀ hM_pos').mp (hRatio n)
            calc (K n : ℝ) * (C_diff / (M n : ℝ)) ^ 2
                ≤ (C_ratio * (M n : ℝ)) * (C_diff / (M n : ℝ)) ^ 2 :=
                  mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
              _ = C_ratio * C_diff ^ 2 / (M n : ℝ) := by field_simp
          have hden_pos : 0 < (K n : ℝ) * (C_diff / (M n : ℝ)) ^ 2 :=
            mul_pos hKn_pos (sq_pos_of_pos hcn_pos)
          have hexp_le : -ε ^ 2 / ((K n : ℝ) * (C_diff / (M n : ℝ)) ^ 2) ≤
              -(a * (M n : ℝ)) := by
            have h1 : ε ^ 2 / (C_ratio * C_diff ^ 2 / (M n : ℝ)) ≤
                ε ^ 2 / ((K n : ℝ) * (C_diff / (M n : ℝ)) ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg ε) hden_pos hden_le
            have h2 : ε ^ 2 / (C_ratio * C_diff ^ 2 / (M n : ℝ)) = a * (M n : ℝ) := by
              simp only [a]; field_simp
            rw [neg_div]
            exact neg_le_neg (h2 ▸ h1)
          set y : ℝ := a * (M n : ℝ) / 2
          have hy_pos : 0 < y := by positivity
          have hy_exp : y ≤ Real.exp y := (lt_of_lt_of_le (lt_add_one y) (Real.add_one_le_exp y)).le
          have hy_sq : y ^ 2 ≤ Real.exp (a * (M n : ℝ)) := by
            calc y ^ 2 ≤ (Real.exp y) ^ 2 := pow_le_pow_left₀ hy_pos.le hy_exp 2
              _ = Real.exp (2 * y) := by rw [← Real.exp_natCast_mul]; simp
              _ = Real.exp (a * (M n : ℝ)) := by congr 1; simp only [y]; ring
          have hexp_inv : Real.exp (-(a * (M n : ℝ))) ≤ (y ^ 2)⁻¹ := by
            rw [Real.exp_neg]
            exact inv_anti₀ (pow_pos hy_pos 2) hy_sq
          have hy_inv : (y ^ 2)⁻¹ = 4 / a ^ 2 * ((M n : ℝ) ^ 2)⁻¹ := by
            simp only [y]; field_simp; ring
          have hreal_le : P.real (E n) ≤ (16 / a ^ 2) * ((M n : ℝ) ^ 2)⁻¹ := by
            calc P.real (E n)
                ≤ 4 * Real.exp (-ε ^ 2 / ((K n : ℝ) * (C_diff / (M n : ℝ)) ^ 2)) := htail
              _ ≤ 4 * Real.exp (-(a * (M n : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
              _ ≤ 4 * (y ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_inv (by norm_num)
              _ = (16 / a ^ 2) * ((M n : ℝ) ^ 2)⁻¹ := by rw [hy_inv]; ring
          rw [← ofReal_measureReal (s := E n)]
          exact ENNReal.ofReal_le_ofReal hreal_le
      have hsum_ne_top : (∑' n, P (E n)) ≠ ∞ := by
        have hfin : (∑' n, ENNReal.ofReal ((16 / a ^ 2) * ((M n : ℝ) ^ 2)⁻¹)) ≠ ∞ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
            (hM_sum.mul_left (16 / a ^ 2))]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hfin
          ((CompleteLattice.summable (f := fun n ↦ P (E n))).tsum_le_tsum hE_le
            CompleteLattice.summable)
      filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
      refine hω.mono fun n hn ↦ ?_
      simpa [E, Set.mem_ofPred_eq, not_le] using hn
    filter_upwards [ae_all_iff.mpr hε] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε_pos
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε_pos
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Complex.dist_eq, sub_zero]
    exact (hN n hn).trans (by simpa [one_div] using hk)
  · rw [not_and_or, not_lt, not_lt] at hpos
    refine ae_of_all _ fun ω ↦ ?_
    have hzero : (fun n ↦ g n (fun i ↦ X n i ω) - ∫ ω', g n (fun i ↦ X n i ω') ∂P) =
        fun _ ↦ 0 := by
      funext n
      rcases hpos with hCdiff | hCratio
      · exact hconst_zero n (Or.inr hCdiff) ω
      · have hM_pos' : (0 : ℝ) < M n := by exact_mod_cast hM_pos n
        have hKn0 : K n = 0 := by
          by_contra hne
          have hKn_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
          linarith [div_pos hKn_pos hM_pos', hRatio n]
        exact hconst_zero n (Or.inl hKn0) ω
    rw [hzero]
    exact tendsto_const_nhds

/-! ### 3. Conditional Complex Gaussian Quadratic-Form `L²` Moments -/

private lemma aemeasurable_quadForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {h : Ω → Fin M → ℂ} {A : Ω → Matrix (Fin M) (Fin M) ℂ}
    (hh : AEMeasurable h P) (hA : Measurable A) :
    AEMeasurable (fun ω ↦ star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) P := by
  have hh_i : ∀ i : Fin M, AEMeasurable (fun ω ↦ h ω i) P :=
    fun i ↦ (measurable_pi_apply i).comp_aemeasurable hh
  have hA_ij : ∀ i j : Fin M, AEMeasurable (fun ω ↦ A ω i j) P :=
    fun i j ↦ ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).aemeasurable
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (Complex.continuous_conj.measurable.comp_aemeasurable (hh_i i)).mul
      (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hA_ij i j).mul (hh_i j))

private lemma aemeasurable_trace_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (R : Matrix (Fin M) (Fin M) ℂ) {A : Ω → Matrix (Fin M) (Fin M) ℂ} (hA : Measurable A) :
    AEMeasurable (fun ω ↦ (A ω * R).trace) P := by
  have hA_ij : ∀ i j : Fin M, AEMeasurable (fun ω ↦ A ω i j) P :=
    fun i j ↦ ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).aemeasurable
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hA_ij i j).mul aemeasurable_const

private lemma norm_quadForm_le_opNorm {M : ℕ} (B : Matrix (Fin M) (Fin M) ℂ) (z : Fin M → ℂ) :
    ‖star z ⬝ᵥ (B *ᵥ z)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ * ∑ i : Fin M, ‖z i‖ ^ 2 := by
  let u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 z
  have hinner : star z ⬝ᵥ (B *ᵥ z) = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) B u⟫_ℂ := by
    simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin M, ‖z i‖ ^ 2 := by
    simp [u, EuclideanSpace.norm_sq_eq]
  calc ‖star z ⬝ᵥ (B *ᵥ z)‖
      = ‖⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) B u⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg u)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ * ‖u‖ ^ 2 := by ring
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ * ∑ i : Fin M, ‖z i‖ ^ 2 := by rw [hu_sq]

private lemma integrable_quadForm_dom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {C_A : ℝ} {R : Matrix (Fin M) (Fin M) ℂ}
    {h : Ω → Fin M → ℂ} (hLaw : HasLaw h (properComplexGaussianMeasure 0 R) P) :
    Integrable (fun ω ↦ C_A * ∑ i : Fin M, ‖h ω i‖ ^ 2) P := by
  refine Integrable.const_mul ?_ C_A
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hi : Integrable (fun z : Fin M → ℂ ↦ ‖z i‖ ^ 2) (properComplexGaussianMeasure 0 R) := by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin M → ℂ) R i
  have hcont : Continuous (fun z : Fin M → ℂ ↦ ‖z i‖ ^ 2) :=
    ((continuous_apply i).norm).pow 2
  rw [← hLaw.map_eq] at hi
  exact (integrable_map_measure hcont.aestronglyMeasurable hLaw.aemeasurable).mp hi

/-- Integrability of a complex Gaussian quadratic form with a norm-bounded measurable random
matrix `A`. -/
theorem integrable_quadForm_of_opNorm_le_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {C_A : ℝ} {R : Matrix (Fin M) (Fin M) ℂ}
    {A : Ω → Matrix (Fin M) (Fin M) ℂ} (hA_meas : Measurable A)
    (hA_norm : ∀ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ ≤ C_A)
    {h : Ω → Fin M → ℂ} (hLaw : HasLaw h (properComplexGaussianMeasure 0 R) P) :
    Integrable (fun ω ↦ star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) P := by
  refine (integrable_quadForm_dom (C_A := C_A) hLaw).mono'
    (aemeasurable_quadForm hLaw.aemeasurable hA_meas).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  calc ‖star (h ω) ⬝ᵥ (A ω *ᵥ h ω)‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ * ∑ i : Fin M, ‖h ω i‖ ^ 2 :=
        norm_quadForm_le_opNorm (A ω) (h ω)
    _ ≤ C_A * ∑ i : Fin M, ‖h ω i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hA_norm ω) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Conditional quadratic-form expectation**: for `h ~ CN(0, R)` independent of a norm-bounded
measurable matrix `A`, `E[hᴴ A h] = E[tr(A R)]`. -/
theorem integral_quadForm_indep_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {C_A : ℝ} {R : Matrix (Fin M) (Fin M) ℂ} (hR_psd : R.PosSemidef)
    {A : Ω → Matrix (Fin M) (Fin M) ℂ} (hA_meas : Measurable A)
    (hA_norm : ∀ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ ≤ C_A)
    {h : Ω → Fin M → ℂ} (hLaw : HasLaw h (properComplexGaussianMeasure 0 R) P)
    (hIndep : IndepFun h A P) :
    ∫ ω, star (h ω) ⬝ᵥ (A ω *ᵥ h ω) ∂P = ∫ ω, (A ω * R).trace ∂P := by
  let f : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ → ℂ := fun p ↦ star p.1 ⬝ᵥ (p.2 *ᵥ p.1)
  have hf_cont : Continuous f := by
    simp only [f, dotProduct, Matrix.mulVec, Pi.star_apply]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    refine (Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).mul ?_
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).mul
        ((continuous_apply j).comp continuous_fst))
  have hpair_law : P.map (fun ω ↦ (h ω, A ω)) =
      (properComplexGaussianMeasure 0 R).prod (P.map A) := by
    rw [← hLaw.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hLaw.aemeasurable hA_meas.aemeasurable).mp hIndep
  have hf_int_P : Integrable (fun ω ↦ f (h ω, A ω)) P :=
    integrable_quadForm_of_opNorm_le_properComplexGaussian hA_meas hA_norm hLaw
  have hf_int_prod : Integrable f ((properComplexGaussianMeasure 0 R).prod (P.map A)) := by
    rw [← hpair_law]
    exact (integrable_map_measure hf_cont.aestronglyMeasurable
      (hLaw.aemeasurable.prodMk hA_meas.aemeasurable)).mpr hf_int_P
  have hinner_eq : ∀ B : Matrix (Fin M) (Fin M) ℂ,
      ∫ z : Fin M → ℂ, f (z, B) ∂properComplexGaussianMeasure 0 R = (B * R).trace := by
    intro B
    calc ∫ z : Fin M → ℂ, f (z, B) ∂properComplexGaussianMeasure 0 R
        = (R * B).trace :=
          _root_.ProbabilityTheory.integral_quadForm_properComplexGaussianMeasure hR_psd B
      _ = (B * R).trace := Matrix.trace_mul_comm R B
  have hinner_aestr : AEStronglyMeasurable
      (fun B : Matrix (Fin M) (Fin M) ℂ ↦
        ∫ z : Fin M → ℂ, f (z, B) ∂properComplexGaussianMeasure 0 R) (P.map A) := by
    have htr_meas : Measurable (fun B : Matrix (Fin M) (Fin M) ℂ ↦ (B * R).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have hB_ij : ∀ i j : Fin M, Measurable (fun B : Matrix (Fin M) (Fin M) ℂ ↦ B i j) :=
        fun i j ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ (hB_ij i j).mul_const (R j i)
    simpa [hinner_eq] using htr_meas.aestronglyMeasurable
  calc ∫ ω, star (h ω) ⬝ᵥ (A ω *ᵥ h ω) ∂P
      = ∫ p, f p ∂(P.map (fun ω ↦ (h ω, A ω))) :=
        (integral_map (hLaw.aemeasurable.prodMk hA_meas.aemeasurable)
          hf_cont.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂((properComplexGaussianMeasure 0 R).prod (P.map A)) := by rw [hpair_law]
    _ = ∫ B, (∫ z, f (z, B) ∂properComplexGaussianMeasure 0 R) ∂(P.map A) :=
        integral_prod_symm f hf_int_prod
    _ = ∫ ω, (∫ z, f (z, A ω) ∂properComplexGaussianMeasure 0 R) ∂P :=
        integral_map hA_meas.aemeasurable hinner_aestr
    _ = ∫ ω, (A ω * R).trace ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ hinner_eq (A ω))

private lemma lintegral_quadForm_sub_trace_pow_four_le_local
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 1 ≤ M) {C_R C_A : ℝ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR_psd : R.PosSemidef)
    (hR_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ≤ C_R)
    {A : Ω → Matrix (Fin M) (Fin M) ℂ} (hA_meas : Measurable A)
    (hA_norm : ∀ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ ≤ C_A)
    {h : Ω → Fin M → ℂ} (hLaw : HasLaw h (properComplexGaussianMeasure 0 R) P)
    (hIndep : IndepFun h A P) :
    ∫⁻ ω, ENNReal.ofReal
        (‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) -
          ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖ ^ 4) ∂P ≤
      ENNReal.ofReal (36 * (max C_R 0) ^ 4 * (max C_A 0) ^ 4 / (M : ℝ) ^ 2) := by
  let g : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖((1 / (M : ℝ) : ℝ) : ℂ) * (star p.1 ⬝ᵥ (p.2 *ᵥ p.1)) -
      ((1 / (M : ℝ) : ℝ) : ℂ) * (p.2 * R).trace‖ ^ 4)
  have hg_meas : Measurable g := by
    have hfst : ∀ i : Fin M, Measurable fun p : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ ↦ p.1 i :=
      fun i ↦ (measurable_pi_apply i).comp measurable_fst
    have hsnd : ∀ i j : Fin M,
        Measurable fun p : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ ↦ p.2 i j :=
      fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    have hdot : Measurable fun p : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ ↦
        star p.1 ⬝ᵥ (p.2 *ᵥ p.1) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (Complex.continuous_conj.measurable.comp (hfst i)).mul
          (Finset.measurable_sum Finset.univ fun j _ ↦ (hsnd i j).mul (hfst j))
    have htr : Measurable fun p : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ ↦ (p.2 * R).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ (hsnd i j).mul measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((((hdot.const_mul _).sub (htr.const_mul _)).norm).pow_const 4)
  have hpair_law : P.map (fun ω ↦ (h ω, A ω)) =
      (properComplexGaussianMeasure 0 R).prod (P.map A) := by
    rw [← hLaw.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hLaw.aemeasurable hA_meas.aemeasurable).mp hIndep
  have hrew : ∫⁻ ω, ENNReal.ofReal
        (‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) -
          ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖ ^ 4) ∂P =
      ∫⁻ p, g p ∂((properComplexGaussianMeasure 0 R).prod (P.map A)) := by
    change ∫⁻ ω, g (h ω, A ω) ∂P = _
    rw [← hpair_law,
      lintegral_map' hg_meas.aemeasurable (hLaw.aemeasurable.prodMk hA_meas.aemeasurable)]
  rw [hrew, lintegral_prod_symm _ hg_meas.aemeasurable,
    lintegral_map' hg_meas.lintegral_prod_left'.aemeasurable hA_meas.aemeasurable]
  have hinner : ∀ ω, ∫⁻ v, g (v, A ω) ∂properComplexGaussianMeasure 0 R ≤
      ENNReal.ofReal (36 * (max C_R 0) ^ 4 * (max C_A 0) ^ 4 / (M : ℝ) ^ 2) := fun ω ↦ by
    have hscale : ∀ v, g (v, A ω) = ENNReal.ofReal ((1 / (M : ℝ)) ^ 4 *
        ‖star v ⬝ᵥ (A ω *ᵥ v) - (A ω * R).trace‖ ^ 4) := fun v ↦ by
      simp only [g]; congr 1
      rw [← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (M : ℝ)), mul_pow]
    have hint_B : Integrable (fun v : Fin M → ℂ ↦
        ‖star v ⬝ᵥ (A ω *ᵥ v) - (A ω * R).trace‖ ^ 4) (properComplexGaussianMeasure 0 R) := by
      have hm4 : MemLp (fun v : Fin M → ℂ ↦ star v ⬝ᵥ (A ω *ᵥ v) - (A ω * R).trace) 4
          (properComplexGaussianMeasure 0 R) := by
        have : ENNReal.HolderTriple (8 : ℝ≥0∞) 8 4 := ⟨by
          rw [← two_mul, show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
        have hmem_ij : ∀ i j : Fin M,
            MemLp (fun v : Fin M → ℂ ↦ star (v i) * A ω i j * v j) 4
              (properComplexGaussianMeasure 0 R) := fun i j ↦ by
          rw [show (fun v : Fin M → ℂ ↦ star (v i) * A ω i j * v j) =
            fun v ↦ A ω i j * (star (v i) * v j) from funext fun v ↦ by ring]
          exact (((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R i 8
            (by simp)).star).fun_mul
              (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R j 8
                (by simp))).const_mul (A ω i j)
        have hmem_dot : MemLp (fun v : Fin M → ℂ ↦ star v ⬝ᵥ (A ω *ᵥ v)) 4
            (properComplexGaussianMeasure 0 R) := by
          rw [show (fun v : Fin M → ℂ ↦ star v ⬝ᵥ (A ω *ᵥ v)) =
            fun v ↦ ∑ i : Fin M, ∑ j : Fin M, star (v i) * A ω i j * v j from funext fun v ↦ by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                simp [Pi.star_apply]; ring]
          exact memLp_finsetSum Finset.univ fun i _ ↦
            memLp_finsetSum Finset.univ fun j _ ↦ hmem_ij i j
        exact hmem_dot.sub (memLp_const _)
      exact hm4.integrable_norm_pow (by norm_num)
    simp_rw [hscale]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_B.const_mul _)
      (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 :=
      _root_.ProbabilityTheory.integral_norm_quadForm_sub_trace_pow_four_le_properComplexGaussian
        hR_psd (A ω)
    have hR4 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ^ 4 ≤ (max C_R 0) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (hR_norm.trans (le_max_left _ _)) 4
    have hA4 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ ^ 4 ≤ (max C_A 0) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hA_norm ω).trans (le_max_left _ _)) 4
    calc (1 / (M : ℝ)) ^ 4 *
          ∫ v, ‖star v ⬝ᵥ (A ω *ᵥ v) - (A ω * R).trace‖ ^ 4 ∂properComplexGaussianMeasure 0 R
        ≤ (1 / (M : ℝ)) ^ 4 * (36 * (M : ℝ) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ^ 4 *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ (1 / (M : ℝ)) ^ 4 * (36 * (M : ℝ) ^ 2 * (max C_R 0) ^ 4 * (max C_A 0) ^ 4) := by gcongr
      _ = 36 * (max C_R 0) ^ 4 * (max C_A 0) ^ 4 / (M : ℝ) ^ 2 := by field_simp
  exact (lintegral_mono hinner).trans_eq (by simp)

/-- **Conditional quadratic-form `L²` concentration bound**: for `h ~ CN(0, R)` independent of a
norm-bounded measurable matrix `A` and `1 ≤ M`, the normalized quadratic form `M⁻¹ hᴴ A h` satisfies
`E[‖M⁻¹ hᴴ A h - M⁻¹ tr(A R)‖²] ≤ 6 (max C_R 0)² (max C_A 0)² / M`. -/
theorem integral_norm_quadForm_sub_trace_sq_le_indep_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 1 ≤ M) {C_R C_A : ℝ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR_psd : R.PosSemidef)
    (hR_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ≤ C_R)
    {A : Ω → Matrix (Fin M) (Fin M) ℂ} (hA_meas : Measurable A)
    (hA_norm : ∀ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ ≤ C_A)
    {h : Ω → Fin M → ℂ} (hLaw : HasLaw h (properComplexGaussianMeasure 0 R) P)
    (hIndep : IndepFun h A P) :
    Integrable (fun ω ↦
        ‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) -
          ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖ ^ 2) P ∧
      ∫ ω, ‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) -
          ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖ ^ 2 ∂P ≤
        6 * (max C_R 0) ^ 2 * (max C_A 0) ^ 2 / (M : ℝ) := by
  let D : Ω → ℝ := fun ω ↦
    ‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) -
      ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖
  have hD_meas : AEMeasurable D P :=
    (((aemeasurable_quadForm hLaw.aemeasurable hA_meas).const_mul _).sub
      ((aemeasurable_trace_mul R hA_meas).const_mul _)).norm
  have h4_lint := lintegral_quadForm_sub_trace_pow_four_le_local
    hM hR_psd hR_norm hA_meas hA_norm hLaw hIndep
  have h4_int : Integrable (fun ω ↦ D ω ^ 4) P := by
    refine ⟨(hD_meas.pow_const 4).aestronglyMeasurable, ?_⟩
    have henorm : (fun ω ↦ ‖D ω ^ 4‖ₑ) = fun ω ↦ ENNReal.ofReal (D ω ^ 4) := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    rw [hasFiniteIntegral_def, henorm]
    exact h4_lint.trans_lt ENNReal.ofReal_lt_top
  have h4_le : ∫ ω, D ω ^ 4 ∂P ≤ 36 * (max C_R 0) ^ 4 * (max C_A 0) ^ 4 / (M : ℝ) ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal h4_int (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
    exact h4_lint
  have h2_memLp : MemLp (fun ω ↦ D ω ^ 2) 2 P :=
    memLp_two_iff_integrable_sq (hD_meas.pow_const 2).aestronglyMeasurable |>.mpr (by
      simpa [← pow_mul] using h4_int)
  have h2_int : Integrable (fun ω ↦ D ω ^ 2) P := h2_memLp.integrable (by simp)
  have hCS : (∫ ω, D ω ^ 2 ∂P) ^ 2 ≤ ∫ ω, D ω ^ 4 ∂P := by
    set μ2 : ℝ := ∫ ω, D ω ^ 2 ∂P
    have hnn : 0 ≤ ∫ ω, (D ω ^ 2 - μ2) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (D ω ^ 2 - μ2) ^ 2 ∂P = (∫ ω, D ω ^ 4 ∂P) - μ2 ^ 2 := by
      have hsub : (fun ω ↦ (D ω ^ 2 - μ2) ^ 2) =
          fun ω ↦ (D ω ^ 4 - 2 * μ2 * D ω ^ 2) + μ2 ^ 2 := by
        funext ω; ring
      have h1 : Integrable (fun ω ↦ D ω ^ 4 - 2 * μ2 * D ω ^ 2) P :=
        h4_int.sub (h2_int.const_mul (2 * μ2))
      rw [hsub, integral_add h1 (integrable_const (μ2 ^ 2)),
        integral_sub h4_int (h2_int.const_mul (2 * μ2)), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      simp only [μ2]; ring
    linarith
  have hB_nn : 0 ≤ 6 * (max C_R 0) ^ 2 * (max C_A 0) ^ 2 / (M : ℝ) := by positivity
  have h2_sq_le : (∫ ω, D ω ^ 2 ∂P) ^ 2 ≤
      (6 * (max C_R 0) ^ 2 * (max C_A 0) ^ 2 / (M : ℝ)) ^ 2 := by
    refine hCS.trans (h4_le.trans_eq ?_)
    ring
  refine ⟨h2_int, ?_⟩
  change ∫ ω, D ω ^ 2 ∂P ≤ _
  exact (abs_le_of_sq_le_sq' h2_sq_le hB_nn).2

/-- **Conditional quadratic-form `L²` second-moment bound**: under the hypotheses of
`integral_norm_quadForm_sub_trace_sq_le_indep_properComplexGaussian`,
`E[‖M⁻¹ hᴴ A h‖²] ≤ 14 (max C_R 0)² (max C_A 0)²`. -/
theorem integral_norm_quadForm_sq_le_indep_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 1 ≤ M) {C_R C_A : ℝ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR_psd : R.PosSemidef)
    (hR_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ≤ C_R)
    {A : Ω → Matrix (Fin M) (Fin M) ℂ} (hA_meas : Measurable A)
    (hA_norm : ∀ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ ≤ C_A)
    {h : Ω → Fin M → ℂ} (hLaw : HasLaw h (properComplexGaussianMeasure 0 R) P)
    (hIndep : IndepFun h A P) :
    Integrable (fun ω ↦
        ‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω))‖ ^ 2) P ∧
      ∫ ω, ‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω))‖ ^ 2 ∂P ≤
        14 * (max C_R 0) ^ 2 * (max C_A 0) ^ 2 := by
  obtain ⟨hdiff_int, hdiff_le⟩ :=
    integral_norm_quadForm_sub_trace_sq_le_indep_properComplexGaussian
      hM hR_psd hR_norm hA_meas hA_norm hLaw hIndep
  let Z : Ω → ℝ := fun ω ↦ ‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω))‖ ^ 2
  let D : Ω → ℝ := fun ω ↦
    ‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) -
      ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖ ^ 2
  have hZ_meas : AEStronglyMeasurable Z P :=
    ((((aemeasurable_quadForm hLaw.aemeasurable hA_meas).const_mul _).norm).pow_const
      2).aestronglyMeasurable
  have htr_le : ∀ ω, ‖((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖ ≤ max C_R 0 * max C_A 0 := by
    intro ω
    open scoped Matrix.Norms.L2Operator in
    have hnorm : ‖((Fintype.card (Fin M) : ℕ) : ℂ)⁻¹ * (A ω * R).trace‖ ≤ ‖A ω * R‖ :=
      Matrix.norm_normalized_trace_le_l2_opNorm (A ω * R)
    have hcoe : ((1 / (M : ℝ) : ℝ) : ℂ) = ((Fintype.card (Fin M) : ℕ) : ℂ)⁻¹ := by
      simp [Fintype.card_fin, one_div]
    rw [hcoe]
    refine hnorm.trans ?_
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_mul]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω) * Matrix.toEuclideanCLM (𝕜 := ℂ) R‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max C_A 0 * max C_R 0 :=
          mul_le_mul ((hA_norm ω).trans (le_max_left _ _))
            (hR_norm.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      _ = max C_R 0 * max C_A 0 := mul_comm _ _
  have hpt : ∀ ω, Z ω ≤ 2 * D ω + 2 * (max C_R 0 * max C_A 0) ^ 2 := fun ω ↦ by
    set u : ℂ := ((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω))
    set m : ℂ := ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace
    have htri : ‖u‖ ≤ ‖u - m‖ + ‖m‖ := by
      simpa [sub_add_cancel] using norm_add_le (u - m) m
    have hsq1 : ‖u‖ ^ 2 ≤ (‖u - m‖ + ‖m‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (‖u - m‖ + ‖m‖) ^ 2 ≤ 2 * ‖u - m‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u - m‖ - ‖m‖)]
    have hsq3 : ‖m‖ ^ 2 ≤ (max C_R 0 * max C_A 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (htr_le ω) 2
    dsimp only [Z, D]
    linarith
  have hdom_int : Integrable (fun ω ↦ 2 * D ω + 2 * (max C_R 0 * max C_A 0) ^ 2) P :=
    (hdiff_int.const_mul 2).add (integrable_const _)
  have hZ_int : Integrable Z P := by
    refine hdom_int.mono' hZ_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_div : 6 * (max C_R 0) ^ 2 * (max C_A 0) ^ 2 / (M : ℝ) ≤
      6 * (max C_R 0) ^ 2 * (max C_A 0) ^ 2 :=
    div_le_self (by positivity) hM_ge1
  refine ⟨hZ_int, ?_⟩
  calc ∫ ω, Z ω ∂P
      ≤ ∫ ω, (2 * D ω + 2 * (max C_R 0 * max C_A 0) ^ 2) ∂P :=
        integral_mono hZ_int hdom_int hpt
    _ = 2 * ∫ ω, D ω ∂P + 2 * (max C_R 0 * max C_A 0) ^ 2 := by
        rw [integral_add (hdiff_int.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ 2 * (6 * (max C_R 0) ^ 2 * (max C_A 0) ^ 2) +
          2 * (max C_R 0 * max C_A 0) ^ 2 := by linarith
    _ = 14 * (max C_R 0) ^ 2 * (max C_A 0) ^ 2 := by ring

example :
    ∫ z : Fin 2 → ℂ, star z ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ z)
      ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) := by
  have hA_norm : ∀ _ : Fin 2 → ℂ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := fun _ ↦ by
    rw [map_one]
    exact ContinuousLinearMap.norm_id_le
  have h := integral_quadForm_indep_properComplexGaussian
    (P := properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1)
    (R := (1 : Matrix (Fin 2) (Fin 2) ℂ)) Matrix.PosSemidef.one
    (A := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) measurable_const hA_norm
    (h := id) HasLaw.id (indepFun_const_right id (1 : Matrix (Fin 2) (Fin 2) ℂ))
  simpa using h.trans (by simp)

end PaperLib.ProbabilityTheory
