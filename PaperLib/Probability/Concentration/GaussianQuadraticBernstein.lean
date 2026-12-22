module

public import PaperLib.Probability.Concentration.GaussianQuadraticForm

import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Wang–So–Chang–Ma Bernstein Inequality for Gaussian Quadratic-Linear Forms

This module establishes the Wang–So–Chang–Ma (2014, Lemma 02) Bernstein-type sub-gamma
moment generating function and tail concentration inequalities for indefinite symmetric
quadratic-plus-linear forms $Z^T A Z + a^T Z$ of standard normal random vectors
$Z \sim \mathcal{N}(0, I_m)$:

1. **Positive-part spectral upper bound**: `Matrix.IsHermitian.posPartMaxEigenvalue`
   ($s^+(A) = \max(\lambda_{\max}(A), 0)$), nonnegativity, Frobenius domination
   $s^+(A) \le \|A\|_F$, and equivalence
   $(\lambda I_m - A) \succeq 0 \iff \forall i,\, \lambda_i(A) \le \lambda$.
2. **Sub-gamma MGF bound for indefinite Gaussian quadratic-linear forms**:
   `ProbabilityTheory.hasSubGammaMGF_quadForm_add_inner_stdGaussian`, showing that for any symmetric
   matrix $A \in \mathbb{R}^{m \times m}$, vector $a \in \mathbb{R}^m$, $\lambda \ge 0$ with
   $\lambda I_m - A \succeq 0$, and $\delta \ge \sqrt{\|A\|_F^2 + \frac{1}{2}\|a\|_2^2}$, the
   centered form $Z \mapsto Z^T A Z + a^T Z - \mathrm{tr}(A)$ satisfies `HasSubGammaMGF` with
   variance factor $2\delta^2$ and scale parameter $2\lambda$.
3. **Bernstein-type tail and quantile inequalities**: strict and weak right-tail bounds
   $$\mathbb{P}\!\left(Z^T A Z + a^T Z \ge \mathrm{tr}(A) + 2\sqrt{s}\,\delta + 2\lambda s\right)
     \le e^{-s}$$
   for all $s \ge 0$, `HasLaw` pushforwards, and sharpness witnesses under standard Lean axioms.

## Main declarations

* `Matrix.IsHermitian.posPartMaxEigenvalue`,
  `Matrix.IsHermitian.posPartMaxEigenvalue_nonneg`,
  `Matrix.IsHermitian.eigenvalues_le_posPartMaxEigenvalue`,
  `Matrix.IsHermitian.posPartMaxEigenvalue_le_frobenius`,
  `Matrix.IsHermitian.smul_one_sub_posSemidef_iff`,
  `Matrix.IsHermitian.smul_one_sub_posSemidef_posPartMaxEigenvalue`.
* `ProbabilityTheory.hasSubGammaMGF_quadForm_add_inner_stdGaussian`,
  `ProbabilityTheory.measureReal_quadForm_add_inner_gt_le_exp`,
  `ProbabilityTheory.measureReal_quadForm_add_inner_ge_le_exp`,
  `ProbabilityTheory.measureReal_quadForm_add_inner_ge_quantile_le`,
  `ProbabilityTheory.HasLaw.measureReal_quadForm_add_inner_gt_le_exp`,
  `ProbabilityTheory.HasLaw.measureReal_quadForm_add_inner_ge_le_exp`,
  `ProbabilityTheory.exists_gaussianQuadraticBernstein_witness_and_sharpness`.

## References

* Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni, Jiaying Li, Anthony Man-Cho So, *Quartic
  Perturbation-based Outage-constrained Robust Design in Two-hop One-way Relay Networks*,
  arXiv:2101.06907 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Matrix

section PosPartMaxEigenvalue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive part of the maximum eigenvalue of a real symmetric matrix `A`, defined via
`Finset.univ.fold max 0 hA.eigenvalues` (returning `0` on empty index types). -/
def IsHermitian.posPartMaxEigenvalue {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.fold max (0 : ℝ) hA.eigenvalues

/-- `hA.posPartMaxEigenvalue` is always nonnegative. -/
theorem IsHermitian.posPartMaxEigenvalue_nonneg {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    0 ≤ hA.posPartMaxEigenvalue := by
  rw [IsHermitian.posPartMaxEigenvalue]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.fold_insert_idem]
    exact le_max_of_le_right ih

private lemma le_fold_max_of_mem {α : Type*} {s : Finset α} {f : α → ℝ} {b : ℝ} {i : α}
    (hi : i ∈ s) : f i ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert a s ha ih =>
    rw [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih his)

private lemma fold_max_le_of_forall {α : Type*} {s : Finset α} {f : α → ℝ} {b c : ℝ}
    (hb : b ≤ c) (hf : ∀ i ∈ s, f i ≤ c) : s.fold max b f ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Every eigenvalue of a real symmetric matrix `A` is at most `hA.posPartMaxEigenvalue`. -/
theorem IsHermitian.eigenvalues_le_posPartMaxEigenvalue {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (i : ι) : hA.eigenvalues i ≤ hA.posPartMaxEigenvalue :=
  le_fold_max_of_mem (Finset.mem_univ i)

/-- `hA.posPartMaxEigenvalue` is bounded above by the Frobenius norm `√(A * A).trace`. -/
theorem IsHermitian.posPartMaxEigenvalue_le_frobenius {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.posPartMaxEigenvalue ≤ Real.sqrt (A * A).trace := by
  rw [IsHermitian.posPartMaxEigenvalue]
  refine fold_max_le_of_forall (Real.sqrt_nonneg _) fun i _ ↦ ?_
  rw [hA.trace_mul_self_eq_sum_eigenvalues_sq]
  calc hA.eigenvalues i
      ≤ |hA.eigenvalues i| := le_abs_self _
    _ = Real.sqrt (hA.eigenvalues i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ j : ι, hA.eigenvalues j ^ 2) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (hA.eigenvalues j))
          (Finset.mem_univ i))

/-- Spectral characterization of `λ • 1 - A ⪰ 0` for a real symmetric matrix `A`:
`(lam • (1 : Matrix ι ι ℝ) - A).PosSemidef ↔ ∀ i, hA.eigenvalues i ≤ lam`. -/
theorem IsHermitian.smul_one_sub_posSemidef_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (lam : ℝ) :
    (lam • (1 : Matrix ι ι ℝ) - A).PosSemidef ↔ ∀ i : ι, hA.eigenvalues i ≤ lam := by
  let U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hmul_U : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_conj : Uᴴ = star U := rfl
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hdiff : lam • (1 : Matrix ι ι ℝ) - A =
      U * Matrix.diagonal (fun i ↦ lam - hA.eigenvalues i) * star U := by
    have hone_diag : lam • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι ↦ lam) :=
      Matrix.smul_one_eq_diagonal lam
    have hone : lam • (1 : Matrix ι ι ℝ) = U * Matrix.diagonal (fun _ : ι ↦ lam) * star U := by
      calc lam • (1 : Matrix ι ι ℝ)
          = lam • (U * star U) := by rw [hU_mul]
        _ = (U * (lam • (1 : Matrix ι ι ℝ))) * star U := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        _ = U * Matrix.diagonal (fun _ : ι ↦ lam) * star U := by rw [hone_diag]
    rw [hone]
    conv_lhs => rhs; rw [hspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  constructor
  · intro hpsd
    have hdiag : (Matrix.diagonal (fun i : ι ↦ lam - hA.eigenvalues i)).PosSemidef := by
      have hconj := hpsd.conjTranspose_mul_mul_same U
      have heq : Uᴴ * (lam • (1 : Matrix ι ι ℝ) - A) * U =
          Matrix.diagonal (fun i : ι ↦ lam - hA.eigenvalues i) := by
        rw [hU_conj, hdiff]
        calc star U * (U * Matrix.diagonal (fun i ↦ lam - hA.eigenvalues i) * star U) * U
            = (star U * U) * Matrix.diagonal (fun i ↦ lam - hA.eigenvalues i) * (star U * U) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i ↦ lam - hA.eigenvalues i) := by
                rw [hmul_U, Matrix.one_mul, Matrix.mul_one]
      rwa [heq] at hconj
    rw [Matrix.posSemidef_diagonal_iff] at hdiag
    intro i
    linarith [hdiag i]
  · intro hle
    rw [hdiff]
    have hdiag : (Matrix.diagonal (fun i : ι ↦ lam - hA.eigenvalues i)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hle i)
    simpa only [hU_conj] using hdiag.mul_mul_conjTranspose_same U

/-- The canonical choice `lam = hA.posPartMaxEigenvalue` satisfies `lam • 1 - A ⪰ 0`. -/
theorem IsHermitian.smul_one_sub_posSemidef_posPartMaxEigenvalue {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) :
    (hA.posPartMaxEigenvalue • (1 : Matrix ι ι ℝ) - A).PosSemidef :=
  (hA.smul_one_sub_posSemidef_iff hA.posPartMaxEigenvalue).mpr
    hA.eigenvalues_le_posPartMaxEigenvalue

end PosPartMaxEigenvalue

end Matrix

namespace ProbabilityTheory

section BernsteinSubGamma

private lemma integrable_exp_sum_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hindY : iIndepFun Y P)
    (hmeas : ∀ i, AEMeasurable (Y i) P) {s : Finset ι}
    (hint : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (Y i ω)) P) :
    Integrable (fun ω ↦ Real.exp (∑ i ∈ s, Y i ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs_int := ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
    have hi_int := hint i (Finset.mem_insert_self i s)
    have hind_pair : IndepFun (Y i) (∑ j ∈ s, Y j) P :=
      (hindY.indepFun_finsetSum_of_notMem₀ hmeas hi).symm
    have hind_exp : IndepFun (fun ω ↦ Real.exp (Y i ω))
        (fun ω ↦ Real.exp (∑ j ∈ s, Y j ω)) P := by
      have hc := hind_pair.comp Real.measurable_exp Real.measurable_exp
      simpa only [Function.comp_def, Finset.sum_apply] using hc
    have hmul := IndepFun.integrable_mul hind_exp hi_int hs_int
    refine hmul.congr (.of_forall fun ω ↦ ?_)
    simp only [Pi.mul_apply, ← Real.exp_add, Finset.sum_insert hi]

private lemma neg_log_one_add_add_le_sq_div_two {w : ℝ} (hw : 0 ≤ w) :
    -Real.log (1 + w) + w ≤ w ^ 2 / 2 := by
  have hsg := (hasSubGammaMGF_const_sub_gammaMeasure (a := 1) (r := 1) zero_lt_one
    zero_lt_one).mgf_le (t := w) hw (by simp)
  simp only [NNReal.coe_one, div_one, one_pow, NNReal.coe_zero, zero_mul, sub_zero] at hsg
  have hm : mgf (fun x : ℝ ↦ 1 - x) (gammaMeasure 1 1) w = Real.exp (-Real.log (1 + w) + w) := by
    rw [show (fun x : ℝ ↦ 1 - x) = fun x : ℝ ↦ 1 + (-id) x from funext fun _ ↦ sub_eq_add_neg _ _,
      mgf_const_add, mgf_neg,
      TauCeti.Probability.mgf_id_gammaMeasure zero_lt_one zero_lt_one (by linarith),
      show 1 - -w / (1 : ℝ) = 1 + w by ring, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    congr 1; ring
  rw [hm] at hsg; linarith [Real.exp_le_exp.mp hsg]

private lemma neg_half_log_one_sub_two_mul_sub_le_of_le {u c t : ℝ} (hc : 0 ≤ c)
    (hu : u ≤ c) (ht : 0 ≤ t) (hct : 2 * c * t < 1) :
    -(1 / 2 : ℝ) * Real.log (1 - 2 * t * u) - t * u ≤ t ^ 2 * u ^ 2 / (1 - 2 * c * t) := by
  have hden : 0 < 1 - 2 * c * t := sub_pos.mpr hct
  rcases le_total 0 u with hu0 | hu0
  · have h2tu_lt : 2 * t * u < 1 := (by nlinarith : 2 * t * u ≤ 2 * c * t).trans_lt hct
    have hden_le : 1 - 2 * c * t ≤ 1 - 2 * t * u := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (Real.neg_log_one_sub_sub_le (x := 2 * t * u) (by positivity) h2tu_lt)
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hden hden_le)
    calc -(1 / 2 : ℝ) * Real.log (1 - 2 * t * u) - t * u
        = (1 / 2 : ℝ) * (-Real.log (1 - 2 * t * u) - 2 * t * u) := by ring
      _ ≤ (1 / 2 : ℝ) * ((2 * t * u) ^ 2 / (2 * (1 - 2 * t * u))) := hmul
      _ = t ^ 2 * u ^ 2 / (1 - 2 * t * u) := by field_simp
  · set w : ℝ := -(2 * t * u)
    have hden_le : 1 - 2 * c * t ≤ 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (neg_log_one_add_add_le_sq_div_two (w := w) (by dsimp [w]; nlinarith))
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    refine le_trans ?_ (le_div_self (by positivity) hden hden_le)
    calc -(1 / 2 : ℝ) * Real.log (1 - 2 * t * u) - t * u
        = (1 / 2 : ℝ) * (-Real.log (1 + w) + w) := by
          dsimp [w]; rw [show 1 - 2 * t * u = 1 + -(2 * t * u) by ring]; ring
      _ ≤ (1 / 2 : ℝ) * (w ^ 2 / 2) := hmul
      _ = t ^ 2 * u ^ 2 := by dsimp [w]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sub-gamma MGF bound for indefinite symmetric Gaussian quadratic-linear forms**:
for any real symmetric matrix `A : Matrix ι ι ℝ`, vector `a : EuclideanSpace ℝ ι`, `lam ≥ 0` with
`(lam • 1 - A).PosSemidef`, and `delta ≥ √((A * A).trace + ‖a‖ ^ 2 / 2)`, under
`stdGaussian (EuclideanSpace ℝ ι)` the centered random variable
`x ↦ ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫ - A.trace` satisfies `HasSubGammaMGF` with variance
factor `2 * Real.toNNReal (delta ^ 2)` and scale parameter `2 * Real.toNNReal lam`. -/
theorem hasSubGammaMGF_quadForm_add_inner_stdGaussian
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a : EuclideanSpace ℝ ι)
    {lam delta : ℝ} (hlam0 : 0 ≤ lam) (hlam : (lam • (1 : Matrix ι ι ℝ) - A).PosSemidef)
    (hdelta : Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) ≤ delta) :
    HasSubGammaMGF (fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫ - A.trace)
      (2 * Real.toNNReal (delta ^ 2)) (2 * Real.toNNReal lam)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := hA.eigenvectorBasis
  let μ : ι → ℝ := hA.eigenvalues
  let β : ι → ℝ := fun i ↦ inner ℝ a (b i)
  have hμ_le : ∀ i, μ i ≤ lam := (hA.smul_one_sub_posSemidef_iff lam).mp hlam
  have hμ_sum : ∑ i, μ i = A.trace := by
    have htr := hA.trace_eq_sum_eigenvalues
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using htr.symm
  have hμ_sq : ∑ i, μ i ^ 2 = (A * A).trace := hA.trace_mul_self_eq_sum_eigenvalues_sq.symm
  have hβ_sq : ∑ i, β i ^ 2 = ‖a‖ ^ 2 := by
    have hparse := b.sum_sq_inner_right a
    simpa only [β, real_inner_comm a, Real.norm_eq_abs, sq_abs] using hparse
  have hdelta_sq : (A * A).trace + ‖a‖ ^ 2 / 2 ≤ delta ^ 2 := by
    have hnn : 0 ≤ (A * A).trace + ‖a‖ ^ 2 / 2 :=
      add_nonneg hA.trace_mul_self_nonneg (by positivity)
    exact (Real.sqrt_le_iff.mp hdelta).2
  let μpi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let T : (ι → ℝ) → EuclideanSpace ℝ ι := fun y ↦ ∑ i, y i • b i
  have hstd : stdGaussian (EuclideanSpace ℝ ι) = μpi.map T :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hT_meas : Measurable T := by fun_prop
  have hquad : ∀ y : ι → ℝ,
      ⟪T y, A.toEuclideanLin (T y)⟫ + ⟪a, T y⟫ - A.trace =
        (∑ i, μ i * y i ^ 2 + ∑ i, β i * y i) - A.trace := fun y ↦ by
    have hAy : A *ᵥ (T y).ofLp = (∑ i, (y i * μ i) • b i).ofLp := by
      have hT_ofLp : (T y).ofLp = ∑ i, y i • (b i).ofLp := by ext k; simp [T]
      have hR_ofLp : (∑ i, (y i * μ i) • b i).ofLp = ∑ i, (y i * μ i) • (b i).ofLp := by
        ext k; simp
      have hlin : A *ᵥ ∑ i, y i • (b i).ofLp = ∑ i, y i • (A *ᵥ (b i).ofLp) := by
        change A.mulVecLin (∑ i, y i • (b i).ofLp) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
      have heig : ∀ i, A *ᵥ (b i).ofLp = μ i • (b i).ofLp := fun i ↦ by
        simpa [μ, b] using hA.mulVec_eigenvectorBasis i
      rw [hT_ofLp, hR_ofLp, hlin]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [heig, smul_smul]
    have hinner_A : ⟪T y, A.toEuclideanLin (T y)⟫ = ∑ i, μ i * y i ^ 2 := by
      have hdot : ⟪T y, A.toEuclideanLin (T y)⟫ =
          inner ℝ (T y) (∑ i, (y i * μ i) • b i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        have hL : (A.toEuclideanLin (T y)).ofLp = A *ᵥ (T y).ofLp := rfl
        rw [hL, hAy]
      rw [hdot]
      simp only [T, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hinner_a : ⟪a, T y⟫ = ∑ i, β i * y i := by
      simp only [T, inner_sum, real_inner_smul_right, β, mul_comm (y _)]
    rw [hinner_A, hinner_a]
  have hindep : iIndepFun (fun (i : ι) (y : ι → ℝ) ↦ y i) μpi :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hz_law : ∀ i : ι, HasLaw (fun y : ι → ℝ ↦ y i) (gaussianReal 0 1) μpi := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hpi_sg : HasSubGammaMGF
      (fun y : ι → ℝ ↦ (∑ i, μ i * y i ^ 2 + ∑ i, β i * y i) - A.trace)
      (2 * Real.toNNReal (delta ^ 2)) (2 * Real.toNNReal lam) μpi := by
    rw [hasSubGammaMGF_iff]
    refine ⟨fun t ht hct ↦ ?_, fun t ht hct ↦ ?_⟩
    · have hct' : 2 * lam * t < 1 := by
        push_cast at hct
        rwa [Real.coe_toNNReal lam hlam0] at hct
      have hti : ∀ i : ι, 2 * (t * μ i) * 1 < 1 := fun i ↦ by
        nlinarith [hμ_le i]
      let Y : ι → (ι → ℝ) → ℝ := fun i y ↦ 1 * (t * μ i) * (y i) ^ 2 + (t * β i) * (y i)
      have hindY : iIndepFun Y μpi :=
        hindep.comp (fun i x ↦ 1 * (t * μ i) * x ^ 2 + (t * β i) * x) (fun _ ↦ by fun_prop)
      have hY_meas : ∀ i, AEMeasurable (Y i) μpi := fun i ↦ by
        have hm := (hz_law i).aemeasurable
        exact ((hm.pow_const 2).const_mul (1 * (t * μ i))).add (hm.const_mul (t * β i))
      have hY_int : ∀ i ∈ (Finset.univ : Finset ι),
          Integrable (fun y ↦ Real.exp (Y i y)) μpi := fun i _ ↦ by
        have hi := PaperLib.ProbabilityTheory.integrable_exp_quad_add_linear_gaussianReal
          (α := t * μ i) (β := t * β i) (lam := 1) (hti i)
        have hcont : Continuous fun x : ℝ ↦ Real.exp (1 * (t * μ i) * x ^ 2 + (t * β i) * x) :=
          Real.continuous_exp.comp
            ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
        exact (integrable_map_measure hcont.aestronglyMeasurable (hz_law i).aemeasurable).mp
          (by rwa [(hz_law i).map_eq])
      have hint_sum : Integrable (fun y : ι → ℝ ↦
          Real.exp (t * (∑ i, μ i * y i ^ 2 + ∑ i, β i * y i))) μpi := by
        have hfn : (fun y : ι → ℝ ↦ Real.exp (t * (∑ i, μ i * y i ^ 2 + ∑ i, β i * y i))) =
            fun y : ι → ℝ ↦ Real.exp (∑ i : ι, Y i y) := by
          ext y
          congr 1
          simp only [Y, one_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfn]
        exact integrable_exp_sum_indep hindY hY_meas hY_int
      have hfn2 : (fun y : ι → ℝ ↦
          Real.exp (t * ((∑ i, μ i * y i ^ 2 + ∑ i, β i * y i) - A.trace))) =
          fun y : ι → ℝ ↦ Real.exp (-(t * A.trace)) *
            Real.exp (t * (∑ i, μ i * y i ^ 2 + ∑ i, β i * y i)) := by
        ext y
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hfn2]
      exact hint_sum.const_mul _
    · have hct' : 2 * lam * t < 1 := by
        push_cast at hct
        rwa [Real.coe_toNNReal lam hlam0] at hct
      have hden : 0 < 1 - 2 * lam * t := sub_pos.mpr hct'
      have hti : ∀ i : ι, 2 * μ i * t < 1 := fun i ↦ by
        nlinarith [hμ_le i]
      have hcgf_eq : cgf (fun y : ι → ℝ ↦
          (∑ i, μ i * y i ^ 2 + ∑ i, β i * y i) - A.trace) μpi t =
          cgf (fun y : ι → ℝ ↦ 1 * ∑ i, (t * μ i) * y i ^ 2 + ∑ i, (t * β i) * y i) μpi 1 -
            t * A.trace := by
        have hpt : (fun y : ι → ℝ ↦
            Real.exp (t * ((∑ i, μ i * y i ^ 2 + ∑ i, β i * y i) - A.trace))) =
            fun y : ι → ℝ ↦
              Real.exp (1 * (1 * ∑ i, (t * μ i) * y i ^ 2 + ∑ i, (t * β i) * y i)) *
                Real.exp (-(t * A.trace)) := by
          ext y
          rw [← Real.exp_add]
          congr 1
          rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
          simp only [one_mul, sub_eq_add_neg]
          congr 1
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [cgf, cgf, mgf, mgf, hpt, integral_mul_const, Real.log_mul, Real.log_exp]
        · ring
        · have hti1 : ∀ i : ι, 2 * (t * μ i) * 1 < 1 := fun i ↦ by nlinarith [hμ_le i]
          let Y : ι → (ι → ℝ) → ℝ := fun i y ↦ 1 * (t * μ i) * (y i) ^ 2 + (t * β i) * (y i)
          have hindY : iIndepFun Y μpi :=
            hindep.comp (fun i x ↦ 1 * (t * μ i) * x ^ 2 + (t * β i) * x) (fun _ ↦ by fun_prop)
          have hY_meas : ∀ i, AEMeasurable (Y i) μpi := fun i ↦
            (((hz_law i).aemeasurable.pow_const 2).const_mul _).add
              ((hz_law i).aemeasurable.const_mul _)
          have hY_int : ∀ i ∈ (Finset.univ : Finset ι),
              Integrable (fun y ↦ Real.exp (Y i y)) μpi := fun i _ ↦ by
            have hi := PaperLib.ProbabilityTheory.integrable_exp_quad_add_linear_gaussianReal
              (α := t * μ i) (β := t * β i) (lam := 1) (hti1 i)
            have hcont : Continuous fun x : ℝ ↦
                Real.exp (1 * (t * μ i) * x ^ 2 + (t * β i) * x) :=
              Real.continuous_exp.comp
                ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
            exact (integrable_map_measure hcont.aestronglyMeasurable (hz_law i).aemeasurable).mp
              (by rwa [(hz_law i).map_eq])
          have hint_prod : Integrable (fun y ↦ Real.exp (∑ i, Y i y)) μpi :=
            integrable_exp_sum_indep hindY hY_meas hY_int
          have hint1 : Integrable (fun y ↦
              Real.exp (1 * (1 * ∑ i, (t * μ i) * y i ^ 2 + ∑ i, (t * β i) * y i))) μpi := by
            refine hint_prod.congr (Filter.Eventually.of_forall fun y ↦ ?_)
            simp only [Y, one_mul, Finset.sum_add_distrib]
          exact (integral_exp_pos hint1).ne'
        · exact (Real.exp_pos _).ne'
      have hti1 : ∀ i : ι, 2 * (t * μ i) * 1 < 1 := fun i ↦ by nlinarith [hμ_le i]
      have hcgf_val := PaperLib.ProbabilityTheory.iIndepFun.cgf_sum_quad_add_linear_gaussianReal
        hindep (α := fun i ↦ t * μ i) (β := fun i ↦ t * β i) (lam := 1) hz_law hti1
      have h1 : (1 / 2 : ℝ) * ∑ i, (t * β i) ^ 2 / (1 - 2 * (t * μ i) * 1) ≤
          (t ^ 2 * (‖a‖ ^ 2 / 2)) / (1 - 2 * lam * t) := by
        have hrw : (t ^ 2 * (‖a‖ ^ 2 / 2)) / (1 - 2 * lam * t) =
            (1 / 2 : ℝ) * ∑ i, (t * β i) ^ 2 / (1 - 2 * lam * t) := by
          rw [← hβ_sq, ← Finset.sum_div]
          have hsq : ∑ i, (t * β i) ^ 2 = t ^ 2 * ∑ i, β i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsq]
          ring
        rw [hrw]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden (by nlinarith [hμ_le i])
      have h2 : -(1 / 2 : ℝ) * ∑ i, Real.log (1 - 2 * (t * μ i) * 1) - t * A.trace ≤
          (t ^ 2 * (A * A).trace) / (1 - 2 * lam * t) := by
        have hlhs : -(1 / 2 : ℝ) * ∑ i, Real.log (1 - 2 * (t * μ i) * 1) - t * A.trace =
            ∑ i, (-(1 / 2 : ℝ) * Real.log (1 - 2 * t * μ i) - t * μ i) := by
          rw [← hμ_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring_nf
        have hrhs : (t ^ 2 * (A * A).trace) / (1 - 2 * lam * t) =
            ∑ i, (t ^ 2 * μ i ^ 2 / (1 - 2 * lam * t)) := by
          rw [← hμ_sq, Finset.mul_sum, Finset.sum_div]
        rw [hlhs, hrhs]
        exact Finset.sum_le_sum fun i _ ↦
          neg_half_log_one_sub_two_mul_sub_le_of_le hlam0 (hμ_le i) ht hct'
      have hcgf_bound : cgf (fun y : ι → ℝ ↦
          (∑ i, μ i * y i ^ 2 + ∑ i, β i * y i) - A.trace) μpi t ≤
          ((2 * Real.toNNReal (delta ^ 2) : ℝ≥0) : ℝ) * t ^ 2 /
            (2 * (1 - ((2 * Real.toNNReal lam : ℝ≥0) : ℝ) * t)) := by
        rw [hcgf_eq, hcgf_val]
        calc (1 / 2 : ℝ) * ∑ i, (t * β i) ^ 2 / (1 - 2 * (t * μ i) * 1) -
              (1 / 2 : ℝ) * ∑ i, Real.log (1 - 2 * (t * μ i) * 1) - t * A.trace
            = ((1 / 2 : ℝ) * ∑ i, (t * β i) ^ 2 / (1 - 2 * (t * μ i) * 1)) +
                (-(1 / 2 : ℝ) * ∑ i, Real.log (1 - 2 * (t * μ i) * 1) - t * A.trace) := by ring
          _ ≤ (t ^ 2 * (‖a‖ ^ 2 / 2)) / (1 - 2 * lam * t) +
                (t ^ 2 * (A * A).trace) / (1 - 2 * lam * t) := add_le_add h1 h2
          _ = t ^ 2 * ((A * A).trace + ‖a‖ ^ 2 / 2) / (1 - 2 * lam * t) := by ring
          _ ≤ t ^ 2 * (delta ^ 2) / (1 - 2 * lam * t) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdelta_sq (sq_nonneg t))
                  hden.le
          _ = ((2 * Real.toNNReal (delta ^ 2) : ℝ≥0) : ℝ) * t ^ 2 /
                (2 * (1 - ((2 * Real.toNNReal lam : ℝ≥0) : ℝ) * t)) := by
                push_cast
                rw [Real.coe_toNNReal _ (sq_nonneg delta), Real.coe_toNNReal _ hlam0]
                field_simp [hden.ne']
      have hti1' : ∀ i : ι, 2 * (t * μ i) * 1 < 1 := fun i ↦ by nlinarith [hμ_le i]
      let Y : ι → (ι → ℝ) → ℝ := fun i y ↦ 1 * (t * μ i) * (y i) ^ 2 + (t * β i) * (y i)
      have hindY : iIndepFun Y μpi :=
        hindep.comp (fun i x ↦ 1 * (t * μ i) * x ^ 2 + (t * β i) * x) (fun _ ↦ by fun_prop)
      have hY_meas : ∀ i, AEMeasurable (Y i) μpi := fun i ↦
        (((hz_law i).aemeasurable.pow_const 2).const_mul _).add
          ((hz_law i).aemeasurable.const_mul _)
      have hY_int : ∀ i ∈ (Finset.univ : Finset ι),
          Integrable (fun y ↦ Real.exp (Y i y)) μpi := fun i _ ↦ by
        have hi := PaperLib.ProbabilityTheory.integrable_exp_quad_add_linear_gaussianReal
          (α := t * μ i) (β := t * β i) (lam := 1) (hti1' i)
        have hcont : Continuous fun x : ℝ ↦
            Real.exp (1 * (t * μ i) * x ^ 2 + (t * β i) * x) :=
          Real.continuous_exp.comp
            ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
        exact (integrable_map_measure hcont.aestronglyMeasurable (hz_law i).aemeasurable).mp
          (by rwa [(hz_law i).map_eq])
      have hint_all : Integrable (fun y : ι → ℝ ↦
          Real.exp (t * ((∑ i, μ i * y i ^ 2 + ∑ i, β i * y i) - A.trace))) μpi := by
        have hprod := integrable_exp_sum_indep hindY hY_meas hY_int
        have hfn : (fun y : ι → ℝ ↦
            Real.exp (t * ((∑ i, μ i * y i ^ 2 + ∑ i, β i * y i) - A.trace))) =
            fun y : ι → ℝ ↦ Real.exp (-(t * A.trace)) * Real.exp (∑ i, Y i y) := by
          ext y
          rw [← Real.exp_add]
          congr 1
          simp only [Y, one_mul, Finset.sum_add_distrib]
          rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, ← sub_eq_neg_add]
          congr 1
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfn]
        exact hprod.const_mul _
      have hmgf_pos : 0 < mgf (fun y : ι → ℝ ↦
          (∑ i, μ i * y i ^ 2 + ∑ i, β i * y i) - A.trace) μpi t :=
        mgf_pos hint_all
      have hexp := Real.exp_le_exp.mpr hcgf_bound
      rwa [cgf, Real.exp_log hmgf_pos] at hexp
  have hpi_quad : HasSubGammaMGF
      (fun y : ι → ℝ ↦ ⟪T y, A.toEuclideanLin (T y)⟫ + ⟪a, T y⟫ - A.trace)
      (2 * Real.toNNReal (delta ^ 2)) (2 * Real.toNNReal lam) μpi :=
    hpi_sg.congr (Filter.Eventually.of_forall fun y ↦ (hquad y).symm)
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦
      ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫ - A.trace) :=
    ((Continuous.inner continuous_id A.toEuclideanLin.toContinuousLinearMap.continuous).add
      (continuous_const.inner continuous_id)).sub continuous_const
  rw [hstd, hasSubGammaMGF_iff]
  refine ⟨fun t ht hct ↦ ?_, fun t ht hct ↦ ?_⟩
  · exact (integrable_map_measure (Real.continuous_exp.comp
      (continuous_const.mul hf_cont)).aestronglyMeasurable hT_meas.aemeasurable).mpr
      (hpi_quad.integrable_exp_mul ht hct)
  · rw [mgf_map hT_meas.aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul hf_cont)).aestronglyMeasurable]
    exact hpi_quad.mgf_le ht hct

/-- **Wang–So–Chang–Ma Bernstein Inequality (strict tail)**: for any real symmetric matrix
`A : Matrix ι ι ℝ`, vector `a : EuclideanSpace ℝ ι`, `lam ≥ 0` with `(lam • 1 - A).PosSemidef`,
`delta ≥ √((A * A).trace + ‖a‖ ^ 2 / 2)`, and any `s ≥ 0`,
$$\mathbb{P}_{Z \sim \mathcal{N}(0, I_\iota)}\!\left(
    \langle Z, A Z\rangle + \langle a, Z\rangle >
    \mathrm{tr}(A) + 2\sqrt{s}\,\delta + 2\lambda s\right) \le e^{-s}.$$ -/
theorem measureReal_quadForm_add_inner_gt_le_exp
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a : EuclideanSpace ℝ ι)
    {lam delta : ℝ} (hlam0 : 0 ≤ lam) (hlam : (lam • (1 : Matrix ι ι ℝ) - A).PosSemidef)
    (hdelta : Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) ≤ delta)
    {s : ℝ} (hs : 0 ≤ s) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {x : EuclideanSpace ℝ ι |
          A.trace + 2 * Real.sqrt s * delta + 2 * lam * s <
            ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫} ≤
      Real.exp (-s) := by
  have hdelta_nn : 0 ≤ delta := (Real.sqrt_nonneg _).trans hdelta
  have hsg := (hasSubGammaMGF_quadForm_add_inner_stdGaussian hA a hlam0 hlam hdelta
    ).measureReal_gt_quantile_le hs
  have hset : {x : EuclideanSpace ℝ ι |
      A.trace + 2 * Real.sqrt s * delta + 2 * lam * s < ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫} =
      {x : EuclideanSpace ℝ ι |
        Real.sqrt (2 * ((2 * Real.toNNReal (delta ^ 2) : ℝ≥0) : ℝ) * s) +
          ((2 * Real.toNNReal lam : ℝ≥0) : ℝ) * s <
          ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫ - A.trace} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg delta), Real.coe_toNNReal _ hlam0]
    have hsqrt : Real.sqrt (2 * (2 * delta ^ 2) * s) = 2 * Real.sqrt s * delta := by
      rw [show 2 * (2 * delta ^ 2) * s = (2 * delta) ^ 2 * s by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [hsqrt]
    constructor <;> intro h <;> linarith
  rwa [hset]

/-- **Wang–So–Chang–Ma Bernstein Inequality (weak tail)**: when `0 < delta ∨ 0 < lam`,
$$\mathbb{P}_{Z \sim \mathcal{N}(0, I_\iota)}\!\left(
    \langle Z, A Z\rangle + \langle a, Z\rangle \ge
    \mathrm{tr}(A) + 2\sqrt{s}\,\delta + 2\lambda s\right) \le e^{-s}$$
for every `s ≥ 0`. -/
theorem measureReal_quadForm_add_inner_ge_le_exp
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a : EuclideanSpace ℝ ι)
    {lam delta : ℝ} (hlam0 : 0 ≤ lam) (hlam : (lam • (1 : Matrix ι ι ℝ) - A).PosSemidef)
    (hdelta : Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) ≤ delta)
    (hpos : 0 < delta ∨ 0 < lam) {s : ℝ} (hs : 0 ≤ s) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {x : EuclideanSpace ℝ ι |
          A.trace + 2 * Real.sqrt s * delta + 2 * lam * s ≤
            ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫} ≤
      Real.exp (-s) := by
  have hdelta_nn : 0 ≤ delta := (Real.sqrt_nonneg _).trans hdelta
  have hvc : (0 : ℝ≥0) < 2 * Real.toNNReal (delta ^ 2) ∨ (0 : ℝ≥0) < 2 * Real.toNNReal lam := by
    rcases hpos with hd | hl
    · left
      exact mul_pos zero_lt_two (Real.toNNReal_pos.mpr (sq_pos_of_pos hd))
    · right
      exact mul_pos zero_lt_two (Real.toNNReal_pos.mpr hl)
  have hsg := (hasSubGammaMGF_quadForm_add_inner_stdGaussian hA a hlam0 hlam hdelta
    ).measureReal_ge_quantile_le hvc hs
  have hset : {x : EuclideanSpace ℝ ι |
      A.trace + 2 * Real.sqrt s * delta + 2 * lam * s ≤ ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫} =
      {x : EuclideanSpace ℝ ι |
        Real.sqrt (2 * ((2 * Real.toNNReal (delta ^ 2) : ℝ≥0) : ℝ) * s) +
          ((2 * Real.toNNReal lam : ℝ≥0) : ℝ) * s ≤
          ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫ - A.trace} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg delta), Real.coe_toNNReal _ hlam0]
    have hsqrt : Real.sqrt (2 * (2 * delta ^ 2) * s) = 2 * Real.sqrt s * delta := by
      rw [show 2 * (2 * delta ^ 2) * s = (2 * delta) ^ 2 * s by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [hsqrt]
    constructor <;> intro h <;> linarith
  rwa [hset]

/-- Probability-level Bernstein chance-constraint guarantee: for `0 < rho ≤ 1` with
`0 < delta ∨ 0 < lam`, if
`A.trace + 2 * √(Real.log (1 / rho)) * delta - 2 * Real.log rho * lam ≤ t`, then
`(stdGaussian (EuclideanSpace ℝ ι)).real {x | t ≤ ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫} ≤ rho`. -/
theorem measureReal_quadForm_add_inner_ge_quantile_le
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a : EuclideanSpace ℝ ι)
    {lam delta rho t : ℝ} (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam : (lam • (1 : Matrix ι ι ℝ) - A).PosSemidef)
    (hdelta : Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) ≤ delta)
    (hpos : 0 < delta ∨ 0 < lam)
    (ht : A.trace + 2 * Real.sqrt (Real.log (1 / rho)) * delta - 2 * Real.log rho * lam ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {x : EuclideanSpace ℝ ι | t ≤ ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫} ≤ rho := by
  set s : ℝ := -Real.log rho
  have hs : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos hrho0.le hrho1)
  have hlog_inv : Real.log (1 / rho) = s := by
    rw [one_div, Real.log_inv]
  have hthresh : A.trace + 2 * Real.sqrt s * delta + 2 * lam * s ≤ t := by
    calc A.trace + 2 * Real.sqrt s * delta + 2 * lam * s
        = A.trace + 2 * Real.sqrt (Real.log (1 / rho)) * delta - 2 * Real.log rho * lam := by
            rw [hlog_inv]; dsimp only [s]; ring
      _ ≤ t := ht
  have hsub : {x : EuclideanSpace ℝ ι | t ≤ ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫} ⊆
      {x : EuclideanSpace ℝ ι |
        A.trace + 2 * Real.sqrt s * delta + 2 * lam * s ≤ ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫} :=
    fun _ hx ↦ hthresh.trans hx
  refine (measureReal_mono hsub).trans ?_
  refine (measureReal_quadForm_add_inner_ge_le_exp hA a hlam0 hlam hdelta hpos hs).trans_eq ?_
  change Real.exp (-(-Real.log rho)) = rho
  rw [neg_neg, Real.exp_log hrho0]

/-- `HasLaw` pushforward (strict tail) of the Wang–So–Chang–Ma Bernstein inequality. -/
theorem HasLaw.measureReal_quadForm_add_inner_gt_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a : EuclideanSpace ℝ ι)
    {lam delta : ℝ} (hlam0 : 0 ≤ lam) (hlam : (lam • (1 : Matrix ι ι ℝ) - A).PosSemidef)
    (hdelta : Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) ≤ delta)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | A.trace + 2 * Real.sqrt s * delta + 2 * lam * s <
        ⟪Z ω, A.toEuclideanLin (Z ω)⟫ + ⟪a, Z ω⟫} ≤
      Real.exp (-s) := by
  let S : Set (EuclideanSpace ℝ ι) :=
    {x | A.trace + 2 * Real.sqrt s * delta + 2 * lam * s < ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_lt measurable_const ?_
    exact ((Continuous.inner continuous_id A.toEuclideanLin.toContinuousLinearMap.continuous).add
      (continuous_const.inner continuous_id)).measurable
  have hpre : Z ⁻¹' S = {ω | A.trace + 2 * Real.sqrt s * delta + 2 * lam * s <
      ⟪Z ω, A.toEuclideanLin (Z ω)⟫ + ⟪a, Z ω⟫} := rfl
  have hmeas_eq : P.real (Z ⁻¹' S) = (stdGaussian (EuclideanSpace ℝ ι)).real S := by
    rw [measureReal_def, measureReal_def, ← hZ.map_eq,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable hS_meas]
  rw [← hpre, hmeas_eq]
  exact ProbabilityTheory.measureReal_quadForm_add_inner_gt_le_exp hA a hlam0 hlam hdelta hs

/-- `HasLaw` pushforward (weak tail) of the Wang–So–Chang–Ma Bernstein inequality. -/
theorem HasLaw.measureReal_quadForm_add_inner_ge_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a : EuclideanSpace ℝ ι)
    {lam delta : ℝ} (hlam0 : 0 ≤ lam) (hlam : (lam • (1 : Matrix ι ι ℝ) - A).PosSemidef)
    (hdelta : Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) ≤ delta)
    (hpos : 0 < delta ∨ 0 < lam) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | A.trace + 2 * Real.sqrt s * delta + 2 * lam * s ≤
        ⟪Z ω, A.toEuclideanLin (Z ω)⟫ + ⟪a, Z ω⟫} ≤
      Real.exp (-s) := by
  let S : Set (EuclideanSpace ℝ ι) :=
    {x | A.trace + 2 * Real.sqrt s * delta + 2 * lam * s ≤ ⟪x, A.toEuclideanLin x⟫ + ⟪a, x⟫}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le measurable_const ?_
    exact ((Continuous.inner continuous_id A.toEuclideanLin.toContinuousLinearMap.continuous).add
      (continuous_const.inner continuous_id)).measurable
  have hpre : Z ⁻¹' S = {ω | A.trace + 2 * Real.sqrt s * delta + 2 * lam * s ≤
      ⟪Z ω, A.toEuclideanLin (Z ω)⟫ + ⟪a, Z ω⟫} := rfl
  have hmeas_eq : P.real (Z ⁻¹' S) = (stdGaussian (EuclideanSpace ℝ ι)).real S := by
    rw [measureReal_def, measureReal_def, ← hZ.map_eq,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable hS_meas]
  rw [← hpre, hmeas_eq]
  exact ProbabilityTheory.measureReal_quadForm_add_inner_ge_le_exp hA a hlam0 hlam hdelta hpos hs

/-- Non-vacuity and sharpness witness under standard Lean axioms: for `A = 0` and unit vector
`a = EuclideanSpace.single 0 1` on `Fin 1`, `s⁺(0) = 0` and `δ = 1 / √2` recover the exact Gaussian
tail `Φ(-√(2s)) ≤ exp(-s)`, while at `(A, a, lam, delta, s) = (0, 0, 0, 0, 1)` the weak event
`{0 ≤ 0}` has probability `1 > exp(-1)`, demonstrating necessity of `0 < delta ∨ 0 < lam` for the
weak-tail inequality. -/
theorem exists_gaussianQuadraticBernstein_witness_and_sharpness :
    (let A : Matrix (Fin 1) (Fin 1) ℝ := 0
     let hA : A.IsHermitian := Matrix.isHermitian_zero
     let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
     hA.posPartMaxEigenvalue = 0 ∧
       Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) = Real.sqrt (1 / 2) ∧
       ∀ s : ℝ, 0 ≤ s →
         (stdGaussian (EuclideanSpace ℝ (Fin 1))).real
           {x | Real.sqrt (2 * s) ≤ ⟪x, a⟫} ≤ Real.exp (-s)) ∧
    ((stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {x : EuclideanSpace ℝ (Fin 1) |
          (0 : Matrix (Fin 1) (Fin 1) ℝ).trace + 2 * Real.sqrt 1 * 0 + 2 * 0 * 1 ≤
            ⟪x, (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫ +
              ⟪(0 : EuclideanSpace ℝ (Fin 1)), x⟫} = 1 ∧
      Real.exp (-(1 : ℝ)) < 1) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have ha_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      simp
    have hsqrt_eq : Real.sqrt (((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0).trace +
        ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 / 2) =
        Real.sqrt (1 / 2) := by
      simp [ha_norm]
    have hpos : (Matrix.isHermitian_zero (n := Fin 1) (α := ℝ)).posPartMaxEigenvalue = 0 := by
      apply le_antisymm
      · simpa using
          (Matrix.isHermitian_zero (n := Fin 1) (α := ℝ)).posPartMaxEigenvalue_le_frobenius
      · exact (Matrix.isHermitian_zero (n := Fin 1) (α := ℝ)).posPartMaxEigenvalue_nonneg
    refine ⟨hpos, hsqrt_eq, fun s hs ↦ ?_⟩
    have hpsd0 : ((0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 0).PosSemidef := by
      simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef)
    have hbound := measureReal_quadForm_add_inner_ge_le_exp
      (A := (0 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.isHermitian_zero
      (EuclideanSpace.single 0 (1 : ℝ)) (lam := 0) (delta := Real.sqrt (1 / 2))
      le_rfl hpsd0 hsqrt_eq.le (Or.inl (Real.sqrt_pos.mpr (by positivity))) hs
    have hset : {x : EuclideanSpace ℝ (Fin 1) |
        Real.sqrt (2 * s) ≤ ⟪x, EuclideanSpace.single 0 (1 : ℝ)⟫} =
        {x : EuclideanSpace ℝ (Fin 1) |
          (0 : Matrix (Fin 1) (Fin 1) ℝ).trace + 2 * Real.sqrt s * Real.sqrt (1 / 2) + 2 * 0 * s ≤
            ⟪x, (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫ +
              ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫} := by
      ext x
      simp only [Set.mem_ofPred_eq, Matrix.trace_zero, map_zero, LinearMap.zero_apply,
        inner_zero_right, zero_add, mul_zero, real_inner_comm x]
      have h2s : 2 * Real.sqrt s * Real.sqrt (1 / 2) = Real.sqrt (2 * s) := by
        calc 2 * Real.sqrt s * Real.sqrt (1 / 2)
            = Real.sqrt (2 ^ 2) * Real.sqrt s * Real.sqrt (1 / 2) := by
                rw [Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (2 ^ 2 * s * (1 / 2)) := by
                rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
          _ = Real.sqrt (2 * s) := by congr 1; ring
      rw [h2s]
      simp
    rwa [hset]
  · refine ⟨?_, Real.exp_lt_one_iff.mpr (by norm_num)⟩
    have hset : {x : EuclideanSpace ℝ (Fin 1) |
        (0 : Matrix (Fin 1) (Fin 1) ℝ).trace + 2 * Real.sqrt 1 * 0 + 2 * 0 * 1 ≤
          ⟪x, (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫ +
            ⟪(0 : EuclideanSpace ℝ (Fin 1)), x⟫} = Set.univ := by
      ext x
      simp
    rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]

end BernsteinSubGamma

end ProbabilityTheory
