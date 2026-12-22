module

public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
import PaperLib.Probability.RandomMatrixUniversality.StrongLocalLaw
import PaperLib.Probability.RandomMatrixUniversality.EigenvalueRigidity
import PaperLib.Probability.RandomMatrixUniversality.IsotropicResolvent

/-!
# Optimal Isotropic Local Semicircle Law, Rigidity, and Kolmogorov--Smirnov Rate

Under standard Lean axioms, exterior spectral domains (`semicircleEdgeDist`,
`exteriorLocalLawDomain`,
`exteriorLocalLawControl`), orthonormal eigenbasis predicates (`IsHermitianEigenbasis`), and the
symmetric Rademacher Wigner ensemble (`rademacherWignerMeasure`, `rademacherWignerMatrix`); the
Erdős--Yau--Yin / Bloemendal--Erdős--Knowles--Yau--Yin optimal isotropic local semicircle law
(`erdos_yau_yin_isotropic_local_law`) in uniform stochastic domination form; its proved
consequences (clause projections, entrywise specialization, subexponential-tail transfer, optimal
`O_≺(N⁻¹)` Kolmogorov--Smirnov semicircle rate, uniform CDF fluctuation bound, and
GUE/GOE/Rademacher specializations); and (under standard Lean axioms) `1 × 1`/`2 × 2` base cases and
centering/flatness sharpness counterexamples.

## Main declarations

* `semicircleEdgeDist`, `semicircleEdgeDist_def`, `semicircleEdgeDist_nonneg`,
  `semicircleEdgeDist_neg`, `semicircleEdgeDist_two`, `semicircleEdgeDist_neg_two`,
  `exteriorLocalLawDomain`, `exteriorLocalLawDomain_def`, `mem_exteriorLocalLawDomain_iff`,
  `im_pos_of_mem_exteriorLocalLawDomain`, `exteriorLocalLawDomain_nonempty`,
  `zero_notMem_exteriorLocalLawDomain`, `exteriorLocalLawControl`, `exteriorLocalLawControl_def`,
  `exteriorLocalLawControl_nonneg`.
* `IsHermitianEigenbasis`, `isHermitianEigenbasis_iff`, `isHermitianEigenbasis_eigenvectorBasis`,
  `not_isHermitianEigenbasis_zero`.
* `rademacherWignerMeasure`, `rademacherWignerMeasure_def`, `rademacherWignerMatrix`,
  `rademacherWignerMatrix_def`, `rademacherWignerMatrix_apply`,
  `isHermitian_rademacherWignerMatrix`, `isRealSymmetricEnsemble_rademacherWignerMatrix`,
  `isGeneralizedWignerMatrix_rademacherWignerMatrix`, `hasSubexpTail_rademacherWignerMatrix`,
  `hasUniformMoments_rademacherWignerMatrix`.
* `erdos_yau_yin_isotropic_local_law`, `isotropic_local_law_of_wigner`,
  `averaged_local_law_of_wigner`, `exterior_local_law_of_wigner`,
  `isotropic_eigenvector_delocalization_of_wigner`,
  `eigenvectorBasis_isotropic_delocalization_of_wigner`, `eigenvalue_rigidity_of_wigner`,
  `entrywise_local_law_of_isotropic`, `erdos_yau_yin_isotropic_local_law_of_subexp_tail`,
  `semicircle_kolmogorov_rate`, `empirical_spectral_cdf_sub_semicircle_rate`,
  `gue_isotropic_local_law`, `goe_isotropic_local_law`, `rademacher_isotropic_local_law`,
  `gue_semicircle_kolmogorov_rate`, `goe_semicircle_kolmogorov_rate`,
  `rademacher_semicircle_kolmogorov_rate`.
* `one_by_one_isotropic_resolvent_identity`, `rademacherWignerMatrix_two_base_case`,
  `const_three_fails_averaged_local_law_and_ks`,
  `rademacher_diagonal_fails_isotropic_delocalization`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Under standard Lean axioms, exterior spectral domain, edge distance, and Hermitian
eigenbasis predicate -/

/-- Distance `||E| - 2|` from a real energy `E` to the semicircle spectral edges `±2`. -/
def semicircleEdgeDist (E : ℝ) : ℝ := |(|E| - 2)|

/-- Definitional expansion of `ProbabilityTheory.semicircleEdgeDist`. -/
theorem semicircleEdgeDist_def (E : ℝ) : semicircleEdgeDist E = |(|E| - 2)| := (rfl)

/-- `ProbabilityTheory.semicircleEdgeDist` is everywhere nonnegative. -/
theorem semicircleEdgeDist_nonneg (E : ℝ) : 0 ≤ semicircleEdgeDist E := abs_nonneg _

/-- `ProbabilityTheory.semicircleEdgeDist` is an even function of `E`. -/
@[simp, grind =] theorem semicircleEdgeDist_neg (E : ℝ) :
    semicircleEdgeDist (-E) = semicircleEdgeDist E := by
  simp [semicircleEdgeDist_def]

/-- The semicircle edge distance vanishes at the upper edge `2`. -/
@[simp, grind =] theorem semicircleEdgeDist_two : semicircleEdgeDist 2 = 0 := by
  norm_num [semicircleEdgeDist_def]

/-- The semicircle edge distance vanishes at the lower edge `-2`. -/
theorem semicircleEdgeDist_neg_two : semicircleEdgeDist (-2) = 0 := by
  norm_num [semicircleEdgeDist_def]

/-- Exterior spectral domain `{z : ℂ | 2 ≤ |z.re| ≤ τ⁻¹ ∧ N^(-2/3 + τ) ≤ z.im ≤ τ⁻¹}` outside
the classical semicircle support `[-2, 2]`. -/
def exteriorLocalLawDomain (N : ℕ) (τ : ℝ) : Set ℂ :=
  {z : ℂ | 2 ≤ |z.re| ∧ |z.re| ≤ τ⁻¹ ∧ (N : ℝ) ^ (-(2 : ℝ) / 3 + τ) ≤ z.im ∧ z.im ≤ τ⁻¹}

/-- Definitional expansion of `ProbabilityTheory.exteriorLocalLawDomain`. -/
theorem exteriorLocalLawDomain_def (N : ℕ) (τ : ℝ) :
    exteriorLocalLawDomain N τ =
      {z : ℂ | 2 ≤ |z.re| ∧ |z.re| ≤ τ⁻¹ ∧ (N : ℝ) ^ (-(2 : ℝ) / 3 + τ) ≤ z.im ∧ z.im ≤ τ⁻¹} :=
  (rfl)

/-- Membership characterization for `ProbabilityTheory.exteriorLocalLawDomain`. -/
@[simp, grind =] theorem mem_exteriorLocalLawDomain_iff {N : ℕ} {τ : ℝ} {z : ℂ} :
    z ∈ exteriorLocalLawDomain N τ ↔
      2 ≤ |z.re| ∧ |z.re| ≤ τ⁻¹ ∧ (N : ℝ) ^ (-(2 : ℝ) / 3 + τ) ≤ z.im ∧ z.im ≤ τ⁻¹ := Iff.rfl

/-- Every point of `exteriorLocalLawDomain N τ` (`0 < N`) lies strictly in the upper half-plane. -/
theorem im_pos_of_mem_exteriorLocalLawDomain {N : ℕ} (hN : 0 < N) {τ : ℝ} {z : ℂ}
    (hz : z ∈ exteriorLocalLawDomain N τ) : 0 < z.im :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _) hz.2.2.1

/-- Non-emptiness witness: for `1 ≤ N` and `0 < τ ≤ 1/2`, `2 + τ⁻¹ * I` belongs to
`exteriorLocalLawDomain N τ`. -/
theorem exteriorLocalLawDomain_nonempty {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) : (exteriorLocalLawDomain N τ).Nonempty := by
  refine ⟨(2 : ℂ) + (τ⁻¹ : ℂ) * Complex.I, ?_⟩
  have hinv_ge2 : 2 ≤ τ⁻¹ := (le_inv_comm₀ zero_lt_two hτ0).mpr (by linarith)
  have hpow_le : (N : ℝ) ^ (-(2 : ℝ) / 3 + τ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN) (by linarith)
  rw [mem_exteriorLocalLawDomain_iff]
  exact ⟨by norm_num, by simpa using hinv_ge2, by simpa using hpow_le.trans (by linarith), by simp⟩

/-- Non-tautology witness: `0` never belongs to `exteriorLocalLawDomain N τ`. -/
theorem zero_notMem_exteriorLocalLawDomain (N : ℕ) (τ : ℝ) :
    (0 : ℂ) ∉ exteriorLocalLawDomain N τ := fun h0 ↦ by
  have h := h0.1; norm_num at h

/-- Exterior averaged local law control scale
`(N * (κ(E) + η))⁻¹ + ((N * η)² * √(κ(E) + η))⁻¹`. -/
def exteriorLocalLawControl (N : ℕ) (z : ℂ) : ℝ :=
  ((N : ℝ) * (semicircleEdgeDist z.re + z.im))⁻¹ +
    (((N : ℝ) * z.im) ^ 2 * Real.sqrt (semicircleEdgeDist z.re + z.im))⁻¹

/-- Definitional expansion of `ProbabilityTheory.exteriorLocalLawControl`. -/
theorem exteriorLocalLawControl_def (N : ℕ) (z : ℂ) :
    exteriorLocalLawControl N z =
      ((N : ℝ) * (semicircleEdgeDist z.re + z.im))⁻¹ +
        (((N : ℝ) * z.im) ^ 2 * Real.sqrt (semicircleEdgeDist z.re + z.im))⁻¹ := (rfl)

/-- `ProbabilityTheory.exteriorLocalLawControl` is nonnegative whenever `0 ≤ z.im`. -/
theorem exteriorLocalLawControl_nonneg {N : ℕ} {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ exteriorLocalLawControl N z := by
  rw [exteriorLocalLawControl_def]
  have hκ : 0 ≤ semicircleEdgeDist z.re := semicircleEdgeDist_nonneg z.re
  positivity

/-- Predicate asserting that `u : Fin N → EuclideanSpace ℂ (Fin N)` is an orthonormal eigenbasis of
`A` with real eigenvalues. -/
def IsHermitianEigenbasis {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (u : Fin N → EuclideanSpace ℂ (Fin N)) : Prop :=
  Orthonormal ℂ u ∧ ∀ k : Fin N, ∃ lam : ℝ, Matrix.toEuclideanLin A (u k) = (lam : ℂ) • u k

/-- Definitional expansion of `ProbabilityTheory.IsHermitianEigenbasis`. -/
@[simp, grind =] theorem isHermitianEigenbasis_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (u : Fin N → EuclideanSpace ℂ (Fin N)) :
    IsHermitianEigenbasis A u ↔
      Orthonormal ℂ u ∧ ∀ k : Fin N, ∃ lam : ℝ, Matrix.toEuclideanLin A (u k) = (lam : ℂ) • u k :=
  Iff.rfl

/-- Positive witness: `Matrix.IsHermitian.eigenvectorBasis` satisfies `IsHermitianEigenbasis`. -/
theorem isHermitianEigenbasis_eigenvectorBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) : IsHermitianEigenbasis A (fun k ↦ hA.eigenvectorBasis k) := by
  refine ⟨hA.eigenvectorBasis.orthonormal, fun k ↦ ⟨hA.eigenvalues k, ?_⟩⟩
  ext i
  have hmv := congr_fun (hA.mulVec_eigenvectorBasis k) i
  simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul] using hmv

/-- Negative witness: the zero family is never a Hermitian eigenbasis for `1 ≤ N`. -/
theorem not_isHermitianEigenbasis_zero {N : ℕ} (hN : 1 ≤ N) (A : Matrix (Fin N) (Fin N) ℂ) :
    ¬ IsHermitianEigenbasis A (fun _ ↦ (0 : EuclideanSpace ℂ (Fin N))) := fun h ↦ by
  have h1 := h.1.1 ⟨0, hN⟩; simp at h1

/-! ### Under standard Lean axioms, symmetric Rademacher Wigner ensemble -/

/-- Canonical product probability measure of `N²` independent Rademacher variables on
`Fin N × Fin N → ℝ`. -/
def rademacherWignerMeasure (N : ℕ) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi fun _ : Fin N × Fin N ↦ rademacherMeasure

/-- Definitional expansion of `ProbabilityTheory.rademacherWignerMeasure`. -/
theorem rademacherWignerMeasure_def (N : ℕ) :
    rademacherWignerMeasure N = Measure.pi fun _ : Fin N × Fin N ↦ rademacherMeasure := (rfl)

/-- `rademacherWignerMeasure N` is a probability measure. -/
instance isProbabilityMeasure_rademacherWignerMeasure (N : ℕ) :
    IsProbabilityMeasure (rademacherWignerMeasure N) := by
  rw [rademacherWignerMeasure_def]; infer_instance

/-- Real symmetric Wigner matrix with i.i.d. `±1 / √N` upper-triangular Rademacher entries. -/
def rademacherWignerMatrix (N : ℕ) (x : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ ((x (min i j, max i j) / Real.sqrt N : ℝ) : ℂ)

/-- Definitional expansion of `ProbabilityTheory.rademacherWignerMatrix`. -/
theorem rademacherWignerMatrix_def (N : ℕ) (x : Fin N × Fin N → ℝ) :
    rademacherWignerMatrix N x =
      Matrix.of fun i j ↦ ((x (min i j, max i j) / Real.sqrt N : ℝ) : ℂ) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.rademacherWignerMatrix`. -/
@[simp, grind =] theorem rademacherWignerMatrix_apply (N : ℕ) (x : Fin N × Fin N → ℝ)
    (i j : Fin N) :
    rademacherWignerMatrix N x i j = ((x (min i j, max i j) / Real.sqrt N : ℝ) : ℂ) := (rfl)

/-- Every `rademacherWignerMatrix N x` is complex Hermitian. -/
theorem isHermitian_rademacherWignerMatrix (N : ℕ) (x : Fin N × Fin N → ℝ) :
    (rademacherWignerMatrix N x).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, min_comm, max_comm]

/-- `rademacherWignerMatrix N` belongs to the real symmetric symmetry class. -/
theorem isRealSymmetricEnsemble_rademacherWignerMatrix (N : ℕ) :
    IsRealSymmetricEnsemble (rademacherWignerMatrix N) :=
  (isRealSymmetricEnsemble_def _).mpr fun _ _ _ ↦ by simp

private lemma hasLaw_eval_rademacherWignerMeasure (N : ℕ) (p : Fin N × Fin N) :
    HasLaw (fun x : Fin N × Fin N → ℝ ↦ x p) rademacherMeasure (rademacherWignerMeasure N) :=
  (measurePreserving_eval (fun _ : Fin N × Fin N ↦ rademacherMeasure) p).hasLaw

private lemma ae_abs_eval_rademacherWignerMeasure (N : ℕ) (p : Fin N × Fin N) :
    ∀ᵐ x : Fin N × Fin N → ℝ ∂rademacherWignerMeasure N, |x p| = 1 :=
  (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (hasLaw_eval_rademacherWignerMeasure N p).map_eq).mono fun _ h ↦ by
      rcases h with h | h <;> simp [h]

/-- **The symmetric Rademacher Wigner matrix is a generalized Wigner matrix** with exact flat
variance bounds `c₁ = c₂ = 1`. -/
theorem isGeneralizedWignerMatrix_rademacherWignerMatrix (N : ℕ) (hN : 0 < N) :
    IsGeneralizedWignerMatrix (rademacherWignerMatrix N) (rademacherWignerMeasure N) 1 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hmeas (i j : Fin N) : Measurable fun x ↦ rademacherWignerMatrix N x i j := by
    simp only [rademacherWignerMatrix_apply]; fun_prop
  have hvar (i j : Fin N) :
      ∫ x, ‖rademacherWignerMatrix N x i j‖ ^ 2 ∂rademacherWignerMeasure N = 1 / (N : ℝ) := by
    simp_rw [rademacherWignerMatrix_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt hN_pos.le, div_eq_mul_inv, integral_mul_const]
    have hsq := (hasLaw_eval_rademacherWignerMeasure N (min i j, max i j)).integral_comp
      (f := fun t : ℝ ↦ t ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
    simp only [Function.comp_def] at hsq
    rw [hsq, show ∫ t : ℝ, t ^ 2 ∂rademacherMeasure = 1 by simp, one_mul]
  refine (isGeneralizedWignerMatrix_def _ _ _ _).mpr
    ⟨zero_lt_one, le_rfl, isHermitian_rademacherWignerMatrix N, hmeas, ?_, fun i j ↦ ?_,
      fun i j ↦ ?_, fun i ↦ ?_, fun i j _ ↦ (hvar i j).ge, fun i j ↦ (hvar i j).le⟩
  · have hpi : iIndepFun (fun p : Fin N × Fin N ↦ fun x : Fin N × Fin N → ℝ ↦ x p)
        (rademacherWignerMeasure N) :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    refine ((hpi.precomp
      (g := Subtype.val (p := fun ij : Fin N × Fin N ↦ ij.1 ≤ ij.2)) Subtype.val_injective).comp
      (fun _ s ↦ ((s / Real.sqrt N : ℝ) : ℂ)) (fun _ ↦ by fun_prop)).congr fun p ↦ .of_forall
      fun x ↦ ?_
    rcases p with ⟨⟨i, j⟩, hij⟩
    simp only [Function.comp_def, rademacherWignerMatrix_apply, min_eq_left hij, max_eq_right hij]
  · refine MemLp.of_bound (hmeas i j).aestronglyMeasurable (Real.sqrt N)⁻¹
      ((ae_abs_eval_rademacherWignerMeasure N (min i j, max i j)).mono fun x hx ↦ ?_)
    simp only [rademacherWignerMatrix_apply, Complex.norm_real, Real.norm_eq_abs, abs_div, hx,
      abs_of_pos hsqrt_pos, one_div, le_refl]
  · simp_rw [rademacherWignerMatrix_apply, div_eq_mul_inv, Complex.ofReal_mul]
    rw [integral_mul_const, integral_complex_ofReal,
      (hasLaw_eval_rademacherWignerMeasure N (min i j, max i j)).integral_eq,
      integral_id_rademacherMeasure]; simp
  · simp_rw [hvar i _]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hN_pos.ne']

/-- Rescaled Rademacher Wigner entries `√N * H_{ij}` satisfy uniform `HasSubexpTail` with
parameters `(1, exp 1)`. -/
theorem hasSubexpTail_rademacherWignerMatrix (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    HasSubexpTail (fun x ↦ ((Real.sqrt N : ℝ) : ℂ) * rademacherWignerMatrix N x i j)
      (rademacherWignerMeasure N) 1 (Real.exp 1) := by
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hbound : ∀ᵐ x ∂rademacherWignerMeasure N,
      ‖((Real.sqrt N : ℝ) : ℂ) * rademacherWignerMatrix N x i j‖ ≤ 1 :=
    (ae_abs_eval_rademacherWignerMeasure N (min i j, max i j)).mono fun x hx ↦ by
      simp only [rademacherWignerMatrix_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsqrt_pos, abs_div, mul_div_cancel₀ _ hsqrt_pos.ne', hx, le_refl]
  simpa [Real.one_rpow] using hasSubexpTail_of_ae_norm_le hbound zero_lt_one

/-- The symmetric Rademacher Wigner ensemble has uniform finite moments of all orders `p ≥ 1`. -/
theorem hasUniformMoments_rademacherWignerMatrix :
    HasUniformMoments rademacherWignerMatrix rademacherWignerMeasure
      (fun p ↦ Real.exp 1 * Real.Gamma ((p : ℝ) + 1)) := by
  simpa only [div_one] using hasUniformMoments_of_hasSubexpTail (H := rademacherWignerMatrix)
    (P := rademacherWignerMeasure) (ϑ := 1) (B := Real.exp 1)
    (fun N hN i j ↦ (((isGeneralizedWignerMatrix_def _ _ _ _).mp
      (isGeneralizedWignerMatrix_rademacherWignerMatrix N hN)).2.2.2.1 i j).aemeasurable)
    (fun N hN i j ↦ hasSubexpTail_rademacherWignerMatrix N hN i j)

/-! ### Under standard Lean axioms, linear-algebra and measure helpers -/

private lemma inner_single_toEuclideanLin_single {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) :
    ⟪EuclideanSpace.single i (1 : ℂ),
      Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℂ))⟫_ℂ = M i j := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct]

private lemma measureReal_iUnion_fintype_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] (s : ι → Set Ω) :
    P.real (⋃ i : ι, s i) ≤ ∑ i : ι, P.real (s i) := by
  simp_rw [measureReal_def]
  rw [← ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (s i)]
  exact ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top P (s i)).ne
    (measure_iUnion_fintype_le P s)

/-! ### Erdős--Yau--Yin optimal isotropic local semicircle law -/

/-- **Erdős--Yau--Yin / Bloemendal--Erdős--Knowles--Yau--Yin Optimal Isotropic Local Semicircle
Law.** For any sequence of asymptotically generalized Wigner matrices `H N` on probability spaces
`(Ω N, P N)` with uniform flatness parameters `0 < c₁ ≤ c₂`, row-sum defect bound `c₃ ≥ 0`, and
uniform finite moments `HasUniformMoments H P μ`:
1. (Isotropic local law) `⟪v, ((H_N - zI)⁻¹ - m_sc(z)I) w⟫ ≺ localLawControl N z` uniformly on
   `localLawDomain N τ τ⁻¹ τ⁻¹` and unit vectors `v, w`;
2. (Averaged trace local law) `N⁻¹ tr (H_N - zI)⁻¹ - m_sc(z) ≺ (N Im z)⁻¹` uniformly on
   `localLawDomain N τ τ⁻¹ τ⁻¹`;
3. (Exterior averaged local law) `N⁻¹ tr (H_N - zI)⁻¹ - m_sc(z) ≺ exteriorLocalLawControl N z`
   uniformly on `exteriorLocalLawDomain N τ`;
4. (Isotropic complete eigenvector delocalization) `‖⟪v, u_{N,k}⟫‖² ≺ N⁻¹` uniformly over ranks
   `k : Fin N` and unit vectors `v` for every a.s. orthonormal eigenbasis `u`;
5. (Optimal eigenvalue rigidity) `λ_k(H_N) - γ_{N,k} ≺ N^(-2/3) (min(k + 1, N - k))^(-1/3)`
   uniformly over all `k : Fin N`. -/
theorem erdos_yau_yin_isotropic_local_law
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) :
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated P
        (fun N ↦ {p : ℂ × EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) |
          p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹ ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1})
        (fun N p ω ↦ ⟪p.2.1, Matrix.toEuclideanLin
          ((H N ω - p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ -
            resolventTransform (semicircleReal 0 1) p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))
          p.2.2⟫_ℂ)
        (fun N p _ ↦ localLawControl N p.1)) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated P (fun N ↦ localLawDomain N τ τ⁻¹ τ⁻¹)
        (fun N z ω ↦ (N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ ((N : ℝ) * z.im)⁻¹)) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated P (fun N ↦ exteriorLocalLawDomain N τ)
        (fun N z ω ↦ (N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ exteriorLocalLawControl N z)) ∧
    (∀ u : ∀ N, Ω N → Fin N → EuclideanSpace ℂ (Fin N),
      (∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂(P N), IsHermitianEigenbasis (H N ω) (u N ω)) →
      IsAsymptoticallyDominated P
        (fun N ↦ {kv : Fin N × EuclideanSpace ℂ (Fin N) | ‖kv.2‖ = 1})
        (fun N kv ω ↦ ‖⟪kv.2, u N ω kv.1⟫_ℂ‖ ^ 2)
        (fun N _ _ ↦ (N : ℝ)⁻¹)) ∧
    IsAsymptoticallyDominated P (fun N ↦ (Set.univ : Set (Fin N)))
      (fun N k ω ↦ ((hW N k.pos).isHermitian ω).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k)
      (fun N k _ ↦ (N : ℝ) ^ (-(2 : ℝ) / 3) * (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) :=
  ⟨fun _ hτ ↦ isAsymptoticallyDominated_isotropic_local_law hW hmom hτ,
   fun _ hτ ↦ isAsymptoticallyDominated_averaged_local_law hW hmom hτ,
   fun _ hτ ↦ isAsymptoticallyDominated_exterior_local_law hW hmom hτ,
   fun u hu ↦ isAsymptoticallyDominated_isotropic_delocalization hW hmom u
     (fun N hN ↦ (hu N hN).mono fun _ h ↦ (isHermitianEigenbasis_iff _ _).mp h),
   isAsymptoticallyDominated_eigenvalue_rigidity hW hmom⟩

/-! ### Proved corollaries -/

section Corollaries

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}

/-- Clause 1 projection: isotropic local semicircle law uniformly on `localLawDomain N τ τ⁻¹ τ⁻¹`
and unit vectors `v, w`. -/
theorem isotropic_local_law_of_wigner
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P
      (fun N ↦ {p : ℂ × EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) |
        p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹ ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1})
      (fun N p ω ↦ ⟪p.2.1, Matrix.toEuclideanLin
        ((H N ω - p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ -
          resolventTransform (semicircleReal 0 1) p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))
        p.2.2⟫_ℂ)
      (fun N p _ ↦ localLawControl N p.1) :=
  (erdos_yau_yin_isotropic_local_law hW hmom).1 τ hτ

/-- Clause 2 projection: averaged trace local semicircle law uniformly on
`localLawDomain N τ τ⁻¹ τ⁻¹`. -/
theorem averaged_local_law_of_wigner
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P (fun N ↦ localLawDomain N τ τ⁻¹ τ⁻¹)
      (fun N z ω ↦ (N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
        resolventTransform (semicircleReal 0 1) z)
      (fun N z _ ↦ ((N : ℝ) * z.im)⁻¹) :=
  (erdos_yau_yin_isotropic_local_law hW hmom).2.1 τ hτ

/-- Clause 3 projection: exterior averaged trace local semicircle law uniformly on
`exteriorLocalLawDomain N τ`. -/
theorem exterior_local_law_of_wigner
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P (fun N ↦ exteriorLocalLawDomain N τ)
      (fun N z ω ↦ (N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
        resolventTransform (semicircleReal 0 1) z)
      (fun N z _ ↦ exteriorLocalLawControl N z) :=
  (erdos_yau_yin_isotropic_local_law hW hmom).2.2.1 τ hτ

/-- Clause 4 projection: isotropic complete eigenvector delocalization for any a.s. orthonormal
eigenbasis `u` of `H N`. -/
theorem isotropic_eigenvector_delocalization_of_wigner
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) (u : ∀ N, Ω N → Fin N → EuclideanSpace ℂ (Fin N))
    (hu : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂(P N), IsHermitianEigenbasis (H N ω) (u N ω)) :
    IsAsymptoticallyDominated P
      (fun N ↦ {kv : Fin N × EuclideanSpace ℂ (Fin N) | ‖kv.2‖ = 1})
      (fun N kv ω ↦ ‖⟪kv.2, u N ω kv.1⟫_ℂ‖ ^ 2)
      (fun N _ _ ↦ (N : ℝ)⁻¹) :=
  (erdos_yau_yin_isotropic_local_law hW hmom).2.2.2.1 u hu

/-- Complete isotropic delocalization of the canonical Hermitian eigenbasis
`((hW N k.pos).isHermitian ω).eigenvectorBasis`. -/
theorem eigenvectorBasis_isotropic_delocalization_of_wigner
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) :
    IsAsymptoticallyDominated P
      (fun N ↦ {kv : Fin N × EuclideanSpace ℂ (Fin N) | ‖kv.2‖ = 1})
      (fun N kv ω ↦ ‖⟪kv.2, ((hW N kv.1.pos).isHermitian ω).eigenvectorBasis kv.1⟫_ℂ‖ ^ 2)
      (fun N _ _ ↦ (N : ℝ)⁻¹) :=
  isotropic_eigenvector_delocalization_of_wigner hW hmom
    (fun N ω k ↦ ((hW N k.pos).isHermitian ω).eigenvectorBasis k)
    (fun N hN ↦ ae_of_all _ fun ω ↦
      isHermitianEigenbasis_eigenvectorBasis ((hW N hN).isHermitian ω))

/-- Clause 5 projection: optimal bulk-and-edge eigenvalue rigidity uniformly over `k : Fin N`. -/
theorem eigenvalue_rigidity_of_wigner
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) :
    IsAsymptoticallyDominated P (fun N ↦ (Set.univ : Set (Fin N)))
      (fun N k ω ↦ ((hW N k.pos).isHermitian ω).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k)
      (fun N k _ ↦ (N : ℝ) ^ (-(2 : ℝ) / 3) * (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) :=
  (erdos_yau_yin_isotropic_local_law hW hmom).2.2.2.2

/-- **Entrywise local semicircle law from the isotropic local law.** Specializing `v = e_i` and
`w = e_j` yields `((H_N - zI)⁻¹)_{ij} - δ_{ij} m_sc(z) ≺ localLawControl N z` uniformly on
`localLawDomain N τ τ⁻¹ τ⁻¹` and `i, j : Fin N`. -/
theorem entrywise_local_law_of_isotropic
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P
      (fun N ↦ {p : ℂ × Fin N × Fin N | p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹})
      (fun N p ω ↦ (H N ω - p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ p.2.1 p.2.2 -
        if p.2.1 = p.2.2 then resolventTransform (semicircleReal 0 1) p.1 else 0)
      (fun N p _ ↦ localLawControl N p.1) := by
  have hcomp := (isotropic_local_law_of_wigner hW hmom hτ).comp_index
    (U' := fun N ↦ {p : ℂ × Fin N × Fin N | p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹})
    (fun N (p : ℂ × Fin N × Fin N) ↦
      (p.1, EuclideanSpace.single p.2.1 (1 : ℂ), EuclideanSpace.single p.2.2 (1 : ℂ)))
    (fun N p hp ↦ ⟨hp, by simp [PiLp.norm_single], by simp [PiLp.norm_single]⟩)
  refine hcomp.congr_ae (fun N p _ ↦ .of_forall fun ω ↦ ?_) (fun _ _ _ ↦ .of_forall fun _ ↦ rfl)
  dsimp only
  rw [inner_single_toEuclideanLin_single]
  simp [Matrix.one_apply]

/-- **Subexponential-tail transfer for the isotropic local semicircle law.** Any asymptotically
generalized Wigner sequence with uniform subexponential tails `(ϑ, B)` on `√N H_{ij}` satisfies all
five conclusions of `erdos_yau_yin_isotropic_local_law`. -/
theorem erdos_yau_yin_isotropic_local_law_of_subexp_tail {ϑ B : ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (htail : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B) :
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated P
        (fun N ↦ {p : ℂ × EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) |
          p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹ ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1})
        (fun N p ω ↦ ⟪p.2.1, Matrix.toEuclideanLin
          ((H N ω - p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ -
            resolventTransform (semicircleReal 0 1) p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))
          p.2.2⟫_ℂ)
        (fun N p _ ↦ localLawControl N p.1)) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated P (fun N ↦ localLawDomain N τ τ⁻¹ τ⁻¹)
        (fun N z ω ↦ (N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ ((N : ℝ) * z.im)⁻¹)) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated P (fun N ↦ exteriorLocalLawDomain N τ)
        (fun N z ω ↦ (N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ exteriorLocalLawControl N z)) ∧
    (∀ u : ∀ N, Ω N → Fin N → EuclideanSpace ℂ (Fin N),
      (∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂(P N), IsHermitianEigenbasis (H N ω) (u N ω)) →
      IsAsymptoticallyDominated P
        (fun N ↦ {kv : Fin N × EuclideanSpace ℂ (Fin N) | ‖kv.2‖ = 1})
        (fun N kv ω ↦ ‖⟪kv.2, u N ω kv.1⟫_ℂ‖ ^ 2)
        (fun N _ _ ↦ (N : ℝ)⁻¹)) ∧
    IsAsymptoticallyDominated P (fun N ↦ (Set.univ : Set (Fin N)))
      (fun N k ω ↦ ((hW N k.pos).isHermitian ω).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k)
      (fun N k _ ↦ (N : ℝ) ^ (-(2 : ℝ) / 3) * (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) :=
  erdos_yau_yin_isotropic_local_law hW (hasUniformMoments_of_hasSubexpTail
    (fun N hN i j ↦
      (((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.1 i j).aemeasurable)
    htail)

/-- **Optimal `O_≺(N⁻¹)` Kolmogorov--Smirnov convergence rate for the Wigner semicircle law.**
Combining optimal eigenvalue rigidity (`eigenvalue_rigidity_of_wigner`) with a union bound over
`Fin N` and the deterministic transfer `semicircleKolmogorovDist_le_of_eigenvalue_rigidity` yields
`sup_{x ∈ ℝ} |F_{H_N}(x) - F_sc(x)| ≺ N⁻¹`. -/
theorem semicircle_kolmogorov_rate
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) :
    IsAsymptoticallyDominated P (fun _ ↦ ({()} : Set Unit))
      (fun N _ ω ↦ if hN : 1 ≤ N then
        have : NeZero N := ⟨Nat.ne_of_gt hN⟩
        semicircleKolmogorovDist (H N ω) ((hW N hN).isHermitian ω)
      else 0)
      (fun N _ _ ↦ (N : ℝ)⁻¹) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  obtain ⟨N₁, hN₁⟩ := (isAsymptoticallyDominated_iff _ _ _ _).mp
    (eigenvalue_rigidity_of_wigner hW hmom) (ε / 3) (by positivity) (D + 1) (by positivity)
  set C : ℝ := 2 * semicircleKolmogorovRigidityConst
  have hC_pos : 0 < C := mul_pos zero_lt_two semicircleKolmogorovRigidityConst_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C ^ (3 / ε))
  refine ⟨max 1 (max N₁ N₂), fun N hN _ _ ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hle₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hle₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have : NeZero N := ⟨Nat.ne_of_gt hN1⟩
  have hC_le : C * (N : ℝ) ^ (2 * ε / 3) ≤ (N : ℝ) ^ ε := by
    have hpow := Real.rpow_le_rpow (by positivity)
      (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hle₂)).le (by positivity : (0 : ℝ) ≤ ε / 3)
    rw [← Real.rpow_mul hC_pos.le, show 3 / ε * (ε / 3) = 1 by field_simp, Real.rpow_one] at hpow
    calc C * (N : ℝ) ^ (2 * ε / 3)
        ≤ (N : ℝ) ^ (ε / 3) * (N : ℝ) ^ (2 * ε / 3) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (N : ℝ) ^ ε := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hsub :
      {ω : Ω N | (N : ℝ) ^ ε * (N : ℝ)⁻¹ < ‖if hN : 1 ≤ N then
          have : NeZero N := ⟨Nat.ne_of_gt hN⟩
          semicircleKolmogorovDist (H N ω) ((hW N hN).isHermitian ω)
        else 0‖} ⊆
        ⋃ k : Fin N, {ω : Ω N |
          (N : ℝ) ^ (ε / 3) * ((N : ℝ) ^ (-(2 : ℝ) / 3) *
            (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) <
          ‖((hW N k.pos).isHermitian ω).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N k‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, dite_eq_left hN1, mem_iUnion] at hω ⊢
    rw [Real.norm_of_nonneg (semicircleKolmogorovDist_nonneg (H N ω) ((hW N hN1).isHermitian ω))]
      at hω
    by_contra hnot; push Not at hnot
    have hrig : ∀ k : Fin N,
        |((hW N hN1).isHermitian ω).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k| ≤
          (N : ℝ) ^ (ε / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) *
            (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3) := fun k ↦ by
      simpa only [Real.norm_eq_abs, mul_assoc] using hnot k
    have hks := semicircleKolmogorovDist_le_of_eigenvalue_rigidity hε (H N ω)
      ((hW N hN1).isHermitian ω) hrig
    have hbd : C * (N : ℝ) ^ (2 * ε / 3) * (N : ℝ)⁻¹ ≤ (N : ℝ) ^ ε * (N : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hC_le (by positivity)
    linarith
  calc (P N).real {ω : Ω N | (N : ℝ) ^ ε * (N : ℝ)⁻¹ < ‖if hN : 1 ≤ N then
          have : NeZero N := ⟨Nat.ne_of_gt hN⟩
          semicircleKolmogorovDist (H N ω) ((hW N hN).isHermitian ω)
        else 0‖}
      ≤ (P N).real (⋃ k : Fin N, {ω : Ω N |
          (N : ℝ) ^ (ε / 3) * ((N : ℝ) ^ (-(2 : ℝ) / 3) *
            (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) <
          ‖((hW N k.pos).isHermitian ω).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N k‖}) := measureReal_mono hsub
    _ ≤ ∑ k : Fin N, (P N).real {ω : Ω N |
          (N : ℝ) ^ (ε / 3) * ((N : ℝ) ^ (-(2 : ℝ) / 3) *
            (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) <
          ‖((hW N k.pos).isHermitian ω).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N k‖} := measureReal_iUnion_fintype_le (P N) _
    _ ≤ ∑ _k : Fin N, (N : ℝ) ^ (-(D + 1)) :=
        Finset.sum_le_sum fun k _ ↦ hN₁ N hle₁ k (mem_univ k)
    _ = (N : ℝ) ^ (-D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show (N : ℝ) * (N : ℝ) ^ (-(D + 1)) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(D + 1)) by
            rw [Real.rpow_one], ← Real.rpow_add hN_pos]; congr 1; ring

/-- **Uniform empirical spectral CDF fluctuation bound.** Uniformly over `x ∈ ℝ`,
`F_{H_N}(x) - F_sc(x) ≺ N⁻¹`. -/
theorem empirical_spectral_cdf_sub_semicircle_rate
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) :
    IsAsymptoticallyDominated P (fun _ ↦ (Set.univ : Set ℝ))
      (fun N x ω ↦ if hN : 1 ≤ N then
        have : NeZero N := ⟨Nat.ne_of_gt hN⟩
        cdf ((H N ω).spectralMeasure ((hW N hN).isHermitian ω) : Measure ℝ) x -
          cdf (semicircleReal 0 1) x
      else 0)
      (fun N _ _ ↦ (N : ℝ)⁻¹) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  obtain ⟨N₀, hN₀⟩ := (isAsymptoticallyDominated_iff _ _ _ _).mp
    (semicircle_kolmogorov_rate hW hmom) ε hε D hD
  refine ⟨N₀, fun N hN x _ ↦ (measureReal_mono fun ω hω ↦ ?_).trans
    (hN₀ N hN () (mem_singleton ()))⟩
  simp only [mem_ofPred_eq] at hω ⊢
  split_ifs at hω ⊢ with hN1
  · have : NeZero N := ⟨Nat.ne_of_gt hN1⟩
    rw [Real.norm_eq_abs] at hω
    rw [Real.norm_of_nonneg (semicircleKolmogorovDist_nonneg (H N ω) ((hW N hN1).isHermitian ω))]
    exact hω.trans_le (abs_cdf_spectralMeasure_sub_le_semicircleKolmogorovDist
      (H N ω) ((hW N hN1).isHermitian ω) x)
  · exact hω

end Corollaries

/-! ### Concrete GUE, GOE, and Rademacher Wigner specializations -/

/-- **GUE optimal isotropic local semicircle law.** Specialization of
`erdos_yau_yin_isotropic_local_law` to `gaussianEnsemble 2` on `gaussianMatrixMeasure`. -/
theorem gue_isotropic_local_law :
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated gaussianMatrixMeasure
        (fun N ↦ {p : ℂ × EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) |
          p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹ ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1})
        (fun N p g ↦ ⟪p.2.1, Matrix.toEuclideanLin
          ((gaussianEnsemble 2 N g - p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ -
            resolventTransform (semicircleReal 0 1) p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))
          p.2.2⟫_ℂ)
        (fun N p _ ↦ localLawControl N p.1)) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated gaussianMatrixMeasure (fun N ↦ localLawDomain N τ τ⁻¹ τ⁻¹)
        (fun N z g ↦ (N : ℂ)⁻¹ *
          (gaussianEnsemble 2 N g - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ ((N : ℝ) * z.im)⁻¹)) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated gaussianMatrixMeasure (fun N ↦ exteriorLocalLawDomain N τ)
        (fun N z g ↦ (N : ℂ)⁻¹ *
          (gaussianEnsemble 2 N g - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ exteriorLocalLawControl N z)) ∧
    (∀ u : ∀ N, (Fin N × Fin N → ℝ) → Fin N → EuclideanSpace ℂ (Fin N),
      (∀ N : ℕ, 1 ≤ N → ∀ᵐ g ∂gaussianMatrixMeasure N,
        IsHermitianEigenbasis (gaussianEnsemble 2 N g) (u N g)) →
      IsAsymptoticallyDominated gaussianMatrixMeasure
        (fun N ↦ {kv : Fin N × EuclideanSpace ℂ (Fin N) | ‖kv.2‖ = 1})
        (fun N kv g ↦ ‖⟪kv.2, u N g kv.1⟫_ℂ‖ ^ 2)
        (fun N _ _ ↦ (N : ℝ)⁻¹)) ∧
    IsAsymptoticallyDominated gaussianMatrixMeasure (fun N ↦ (Set.univ : Set (Fin N)))
      (fun N k g ↦ (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
        (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k)
      (fun N k _ ↦ (N : ℝ) ^ (-(2 : ℝ) / 3) * (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) :=
  erdos_yau_yin_isotropic_local_law
    (fun N hN ↦ (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN).isAsymptoticWignerMatrix)
    hasUniformMoments_gaussianEnsemble_two

/-- **GOE optimal isotropic local semicircle law.** Specialization of
`erdos_yau_yin_isotropic_local_law` to `gaussianEnsemble 1` on `gaussianMatrixMeasure`. -/
theorem goe_isotropic_local_law :
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated gaussianMatrixMeasure
        (fun N ↦ {p : ℂ × EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) |
          p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹ ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1})
        (fun N p g ↦ ⟪p.2.1, Matrix.toEuclideanLin
          ((gaussianEnsemble 1 N g - p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ -
            resolventTransform (semicircleReal 0 1) p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))
          p.2.2⟫_ℂ)
        (fun N p _ ↦ localLawControl N p.1)) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated gaussianMatrixMeasure (fun N ↦ localLawDomain N τ τ⁻¹ τ⁻¹)
        (fun N z g ↦ (N : ℂ)⁻¹ *
          (gaussianEnsemble 1 N g - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ ((N : ℝ) * z.im)⁻¹)) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated gaussianMatrixMeasure (fun N ↦ exteriorLocalLawDomain N τ)
        (fun N z g ↦ (N : ℂ)⁻¹ *
          (gaussianEnsemble 1 N g - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ exteriorLocalLawControl N z)) ∧
    (∀ u : ∀ N, (Fin N × Fin N → ℝ) → Fin N → EuclideanSpace ℂ (Fin N),
      (∀ N : ℕ, 1 ≤ N → ∀ᵐ g ∂gaussianMatrixMeasure N,
        IsHermitianEigenbasis (gaussianEnsemble 1 N g) (u N g)) →
      IsAsymptoticallyDominated gaussianMatrixMeasure
        (fun N ↦ {kv : Fin N × EuclideanSpace ℂ (Fin N) | ‖kv.2‖ = 1})
        (fun N kv g ↦ ‖⟪kv.2, u N g kv.1⟫_ℂ‖ ^ 2)
        (fun N _ _ ↦ (N : ℝ)⁻¹)) ∧
    IsAsymptoticallyDominated gaussianMatrixMeasure (fun N ↦ (Set.univ : Set (Fin N)))
      (fun N k g ↦ (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
        (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k)
      (fun N k _ ↦ (N : ℝ) ^ (-(2 : ℝ) / 3) * (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) :=
  erdos_yau_yin_isotropic_local_law
    (fun N hN ↦ isAsymptoticWignerMatrix_gaussianEnsemble_one N hN)
    hasUniformMoments_gaussianEnsemble_one

/-- **Symmetric Rademacher Wigner optimal isotropic local semicircle law.** Specialization of
`erdos_yau_yin_isotropic_local_law` to `rademacherWignerMatrix` on `rademacherWignerMeasure`. -/
theorem rademacher_isotropic_local_law :
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated rademacherWignerMeasure
        (fun N ↦ {p : ℂ × EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) |
          p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹ ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1})
        (fun N p x ↦ ⟪p.2.1, Matrix.toEuclideanLin
          ((rademacherWignerMatrix N x - p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ -
            resolventTransform (semicircleReal 0 1) p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))
          p.2.2⟫_ℂ)
        (fun N p _ ↦ localLawControl N p.1)) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated rademacherWignerMeasure (fun N ↦ localLawDomain N τ τ⁻¹ τ⁻¹)
        (fun N z x ↦ (N : ℂ)⁻¹ *
          (rademacherWignerMatrix N x - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ ((N : ℝ) * z.im)⁻¹)) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated rademacherWignerMeasure (fun N ↦ exteriorLocalLawDomain N τ)
        (fun N z x ↦ (N : ℂ)⁻¹ *
          (rademacherWignerMatrix N x - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ exteriorLocalLawControl N z)) ∧
    (∀ u : ∀ N, (Fin N × Fin N → ℝ) → Fin N → EuclideanSpace ℂ (Fin N),
      (∀ N : ℕ, 1 ≤ N → ∀ᵐ x ∂rademacherWignerMeasure N,
        IsHermitianEigenbasis (rademacherWignerMatrix N x) (u N x)) →
      IsAsymptoticallyDominated rademacherWignerMeasure
        (fun N ↦ {kv : Fin N × EuclideanSpace ℂ (Fin N) | ‖kv.2‖ = 1})
        (fun N kv x ↦ ‖⟪kv.2, u N x kv.1⟫_ℂ‖ ^ 2)
        (fun N _ _ ↦ (N : ℝ)⁻¹)) ∧
    IsAsymptoticallyDominated rademacherWignerMeasure (fun N ↦ (Set.univ : Set (Fin N)))
      (fun N k x ↦ (isHermitian_rademacherWignerMatrix N x).eigenvalues₀
        (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k)
      (fun N k _ ↦ (N : ℝ) ^ (-(2 : ℝ) / 3) * (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) :=
  erdos_yau_yin_isotropic_local_law
    (fun N hN ↦ (isGeneralizedWignerMatrix_rademacherWignerMatrix N hN).isAsymptoticWignerMatrix)
    hasUniformMoments_rademacherWignerMatrix

/-- **GUE optimal `O_≺(N⁻¹)` Kolmogorov--Smirnov semicircle rate.** -/
theorem gue_semicircle_kolmogorov_rate :
    IsAsymptoticallyDominated gaussianMatrixMeasure (fun _ ↦ ({()} : Set Unit))
      (fun N _ g ↦ if hN : 1 ≤ N then
        have : NeZero N := ⟨Nat.ne_of_gt hN⟩
        semicircleKolmogorovDist (gaussianEnsemble 2 N g) (isHermitian_gaussianEnsemble 2 N g)
      else 0)
      (fun N _ _ ↦ (N : ℝ)⁻¹) :=
  semicircle_kolmogorov_rate
    (fun N hN ↦ (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN).isAsymptoticWignerMatrix)
    hasUniformMoments_gaussianEnsemble_two

/-- **GOE optimal `O_≺(N⁻¹)` Kolmogorov--Smirnov semicircle rate.** -/
theorem goe_semicircle_kolmogorov_rate :
    IsAsymptoticallyDominated gaussianMatrixMeasure (fun _ ↦ ({()} : Set Unit))
      (fun N _ g ↦ if hN : 1 ≤ N then
        have : NeZero N := ⟨Nat.ne_of_gt hN⟩
        semicircleKolmogorovDist (gaussianEnsemble 1 N g) (isHermitian_gaussianEnsemble 1 N g)
      else 0)
      (fun N _ _ ↦ (N : ℝ)⁻¹) :=
  semicircle_kolmogorov_rate
    (fun N hN ↦ isAsymptoticWignerMatrix_gaussianEnsemble_one N hN)
    hasUniformMoments_gaussianEnsemble_one

/-- **Rademacher Wigner optimal `O_≺(N⁻¹)` Kolmogorov--Smirnov semicircle rate.** -/
theorem rademacher_semicircle_kolmogorov_rate :
    IsAsymptoticallyDominated rademacherWignerMeasure (fun _ ↦ ({()} : Set Unit))
      (fun N _ x ↦ if hN : 1 ≤ N then
        have : NeZero N := ⟨Nat.ne_of_gt hN⟩
        semicircleKolmogorovDist (rademacherWignerMatrix N x)
          (isHermitian_rademacherWignerMatrix N x)
      else 0)
      (fun N _ _ ↦ (N : ℝ)⁻¹) :=
  semicircle_kolmogorov_rate
    (fun N hN ↦ (isGeneralizedWignerMatrix_rademacherWignerMatrix N hN).isAsymptoticWignerMatrix)
    hasUniformMoments_rademacherWignerMatrix

/-! ### Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

private lemma eigenvalues₀_ofReal_smul_one {N : ℕ} (c : ℝ) (k : Fin (Fintype.card (Fin N))) :
    ((Matrix.isHermitian_one (n := Fin N) (α := ℂ)).smul (Complex.conj_ofReal c)).eigenvalues₀ k =
      c := by
  set hA := (Matrix.isHermitian_one (n := Fin N) (α := ℂ)).smul (Complex.conj_ofReal c)
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heig : hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hmv := hA.mulVec_eigenvectorBasis (e k)
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, heig] at hmv
  have hne : (⇑(hA.eigenvectorBasis (e k)) : Fin N → ℂ) ≠ 0 := by
    intro h0
    have hnorm := hA.eigenvectorBasis.orthonormal.1 (e k)
    have hzero : hA.eigenvectorBasis (e k) = 0 := by ext i; exact congr_fun h0 i
    rw [hzero, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hsmul : (c : ℂ) • (⇑(hA.eigenvectorBasis (e k)) : Fin N → ℂ) =
      (hA.eigenvalues₀ k : ℂ) • (⇑(hA.eigenvectorBasis (e k)) : Fin N → ℂ) := by
    simpa [Complex.real_smul] using hmv
  exact (Complex.ofReal_injective (smul_left_injective ℂ hne hsmul)).symm

private lemma cdf_spectralMeasure_ofReal_smul_one {N : ℕ} [NeZero N] (c x : ℝ) :
    cdf (((c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).spectralMeasure
      ((Matrix.isHermitian_one (n := Fin N) (α := ℂ)).smul (Complex.conj_ofReal c)) : Measure ℝ) x =
      if c ≤ x then 1 else 0 := by
  rw [cdf_eq_real, Matrix.IsHermitian.spectralMeasure_real_Iic]
  simp_rw [eigenvalues₀_ofReal_smul_one c]
  split_ifs with hcx
  · rw [Finset.filter_true_of_mem fun _ _ ↦ hcx, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, div_self (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  · rw [Finset.filter_false_of_mem fun _ _ ↦ hcx, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **standard Lean axioms `1 × 1` isotropic resolvent and Kolmogorov--Smirnov base case.** For
every `1 × 1`
complex Hermitian matrix `A`, `z` with `z.im ≠ 0`, and unit vectors `v, w ∈ ℂ¹`, the isotropic
resolvent satisfies the exact identity
`⟪v, (A - zI)⁻¹ w⟫ = (A 0 0 - z)⁻¹ * ⟪v, w⟫` and
`‖⟪v, ((A - zI)⁻¹ - m_sc(z)I) w⟫‖ = ‖(A 0 0 - z)⁻¹ - m_sc(z)‖`; moreover, the zero `1 × 1` matrix
has exact semicircle Kolmogorov--Smirnov distance `1 / 2`. -/
theorem one_by_one_isotropic_resolvent_identity :
    (∀ (A : Matrix (Fin 1) (Fin 1) ℂ), A.IsHermitian → ∀ (z : ℂ), z.im ≠ 0 →
      ∀ (v w : EuclideanSpace ℂ (Fin 1)), ‖v‖ = 1 → ‖w‖ = 1 →
        ⟪v, Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ w⟫_ℂ =
          (A 0 0 - z)⁻¹ * ⟪v, w⟫_ℂ ∧
        ‖⟪v, Matrix.toEuclideanLin
          ((A - z • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ -
            resolventTransform (semicircleReal 0 1) z • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          w⟫_ℂ‖ = ‖(A 0 0 - z)⁻¹ - resolventTransform (semicircleReal 0 1) z‖) ∧
    semicircleKolmogorovDist (0 : Matrix (Fin 1) (Fin 1) ℂ) Matrix.isHermitian_zero = 1 / 2 := by
  constructor
  · intro A hA z hz v w hv hw
    have hdiag_im : (A 0 0).im = 0 := by
      have := congr_arg Complex.im (congr_fun (congr_fun hA.eq 0) 0)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
      linarith
    have hne : A 0 0 - z ≠ 0 := fun h0 ↦ by
      have him := congr_arg Complex.im h0
      simp only [sub_im, hdiag_im, zero_sub, zero_im, neg_eq_zero] at him
      exact hz him
    have hinv : (A - z • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
        (A 0 0 - z)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, mul_inv_cancel₀ hne]
    have hlin_one (x : EuclideanSpace ℂ (Fin 1)) :
        Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℂ) x = x := by
      ext i; simp
    have hid : ⟪v, Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ w⟫_ℂ =
        (A 0 0 - z)⁻¹ * ⟪v, w⟫_ℂ := by
      rw [hinv, map_smul, LinearMap.smul_apply, hlin_one, inner_smul_right]
    refine ⟨hid, ?_⟩
    have hdiff : (A - z • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ -
        resolventTransform (semicircleReal 0 1) z • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        ((A 0 0 - z)⁻¹ - resolventTransform (semicircleReal 0 1) z) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ) := by rw [hinv, sub_smul]
    rw [hdiff, map_smul, LinearMap.smul_apply, hlin_one, inner_smul_right, norm_mul]
    have hvw : ‖⟪v, w⟫_ℂ‖ = 1 := by
      have hv0 : ‖v 0‖ = 1 := by
        simpa [EuclideanSpace.norm_eq, Real.sqrt_sq (norm_nonneg _)] using hv
      have hw0 : ‖w 0‖ = 1 := by
        simpa [EuclideanSpace.norm_eq, Real.sqrt_sq (norm_nonneg _)] using hw
      rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        RCLike.inner_apply, norm_mul, norm_conj, hv0, hw0, mul_one]
    rw [hvw, mul_one]
  · have hcdf0 (x : ℝ) :
        cdf ((0 : Matrix (Fin 1) (Fin 1) ℂ).spectralMeasure Matrix.isHermitian_zero : Measure ℝ) x =
          if (0 : ℝ) ≤ x then 1 else 0 := by
      simpa using cdf_spectralMeasure_ofReal_smul_one (N := 1) 0 x
    refine le_antisymm ((semicircleKolmogorovDist_le_iff _ _).mpr fun x ↦ ?_) ?_
    · rw [hcdf0 x]; split_ifs with hx
      · have hge : 1 / 2 ≤ cdf (semicircleReal 0 1) x := by
          simpa only [cdf_semicircleReal_zero_one_zero] using monotone_cdf (semicircleReal 0 1) hx
        have hle : cdf (semicircleReal 0 1) x ≤ 1 := cdf_le_one _ x
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hle : cdf (semicircleReal 0 1) x ≤ 1 / 2 := by
          simpa only [cdf_semicircleReal_zero_one_zero] using
            monotone_cdf (semicircleReal 0 1) (le_of_not_ge hx)
        have hge : 0 ≤ cdf (semicircleReal 0 1) x := cdf_nonneg _ x
        rw [zero_sub, abs_neg, abs_of_nonneg hge]; exact hle
    · have h0 := abs_cdf_spectralMeasure_sub_le_semicircleKolmogorovDist
        (0 : Matrix (Fin 1) (Fin 1) ℂ) Matrix.isHermitian_zero 0
      rw [hcdf0 0, ite_eq_left le_rfl, cdf_semicircleReal_zero_one_zero] at h0
      norm_num at h0; exact h0

/-- **standard Lean axioms `2 × 2` Rademacher Wigner base case.** `rademacherWignerMatrix 2`
satisfies
`IsGeneralizedWignerMatrix ... 1 1`, uniform `HasSubexpTail` and `HasUniformMoments`, and every
`±1` configuration has deterministic normalized second moment `(2 : ℂ)⁻¹ * tr (H²) = 1` (hence
expected normalized second moment `1`). -/
theorem rademacherWignerMatrix_two_base_case :
    IsGeneralizedWignerMatrix (rademacherWignerMatrix 2) (rademacherWignerMeasure 2) 1 1 ∧
    (∀ i j : Fin 2, HasSubexpTail
      (fun x ↦ ((Real.sqrt (2 : ℕ) : ℝ) : ℂ) * rademacherWignerMatrix 2 x i j)
      (rademacherWignerMeasure 2) 1 (Real.exp 1)) ∧
    HasUniformMoments rademacherWignerMatrix rademacherWignerMeasure
      (fun p ↦ Real.exp 1 * Real.Gamma ((p : ℝ) + 1)) ∧
    (∀ x : Fin 2 × Fin 2 → ℝ, (∀ p, |x p| = 1) →
      (2 : ℂ)⁻¹ * (rademacherWignerMatrix 2 x * rademacherWignerMatrix 2 x).trace = 1) ∧
    (∫ x : Fin 2 × Fin 2 → ℝ,
      (2 : ℂ)⁻¹ * (rademacherWignerMatrix 2 x * rademacherWignerMatrix 2 x).trace
      ∂rademacherWignerMeasure 2 = 1) := by
  have hdet (x : Fin 2 × Fin 2 → ℝ) (hx : ∀ p, |x p| = 1) :
      (2 : ℂ)⁻¹ * (rademacherWignerMatrix 2 x * rademacherWignerMatrix 2 x).trace = 1 := by
    have hsq (p : Fin 2 × Fin 2) : x p ^ 2 = 1 := by rw [← sq_abs, hx p, one_pow]
    have htr : (rademacherWignerMatrix 2 x * rademacherWignerMatrix 2 x).trace = 2 := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        rademacherWignerMatrix_apply, Nat.cast_ofNat]
      have hterm (p : Fin 2 × Fin 2) :
          ((x p / Real.sqrt 2 : ℝ) : ℂ) * ((x p / Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, show (x p / Real.sqrt 2) * (x p / Real.sqrt 2) =
            x p ^ 2 / (Real.sqrt 2) ^ 2 by ring, hsq p, Real.sq_sqrt zero_le_two]
        push_cast; rw [one_div]
      have h01 : min (0 : Fin 2) 1 = 0 ∧ max (0 : Fin 2) 1 = 1 ∧
          min (1 : Fin 2) 0 = 0 ∧ max (1 : Fin 2) 0 = 1 := by decide
      simp only [min_self, max_self, h01.1, h01.2.1, h01.2.2.1, h01.2.2.2, hterm]
      ring
    rw [htr]; norm_num
  have hae : ∀ᵐ x : Fin 2 × Fin 2 → ℝ ∂rademacherWignerMeasure 2,
      (2 : ℂ)⁻¹ * (rademacherWignerMatrix 2 x * rademacherWignerMatrix 2 x).trace = 1 := by
    have hall : ∀ᵐ x : Fin 2 × Fin 2 → ℝ ∂rademacherWignerMeasure 2, ∀ p, |x p| = 1 :=
      ae_all_iff.mpr fun p ↦ ae_abs_eval_rademacherWignerMeasure 2 p
    exact hall.mono fun x hx ↦ hdet x hx
  refine ⟨isGeneralizedWignerMatrix_rademacherWignerMatrix 2 (by norm_num),
    fun i j ↦ hasSubexpTail_rademacherWignerMatrix 2 (by norm_num) i j,
    hasUniformMoments_rademacherWignerMatrix, hdet, ?_⟩
  rw [integral_congr_ae hae, integral_const]; simp

/-- **Sharpness of centering/variance scaling (under standard Lean axioms).** The deterministic
scalar-shift ensemble
`3 • 1` is Hermitian with mutually independent upper-triangular entries and uniformly bounded
unscaled `L^p` moments (`≤ 3 ^ p`), yet it fails BOTH the averaged trace local law (tested at
`z₀ = 3 + (1/2) * I` on `localLawDomain N (1/4) 4 4`) AND the `O_≺(N⁻¹)` Kolmogorov--Smirnov
semicircle rate (having exact `semicircleKolmogorovDist (3 • 1) = 1` for every `N ≥ 1`). -/
theorem const_three_fails_averaged_local_law_and_ks :
    (∀ N (_ : Fin N × Fin N → ℝ), ((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian) ∧
    (∀ N, iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
      fun _ : Fin N × Fin N → ℝ ↦ ((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) p.val.1 p.val.2)
      (rademacherWignerMeasure N)) ∧
    (∀ p : ℕ, 1 ≤ p → ∀ N (i j : Fin N),
      MemLp (fun _ : Fin N × Fin N → ℝ ↦ ((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j) p
        (rademacherWignerMeasure N) ∧
      ∫ _ : Fin N × Fin N → ℝ, ‖((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j‖ ^ p
        ∂rademacherWignerMeasure N ≤ (3 : ℝ) ^ p) ∧
    ¬ (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      IsAsymptoticallyDominated rademacherWignerMeasure (fun N ↦ localLawDomain N τ τ⁻¹ τ⁻¹)
        (fun N z _ ↦ (N : ℂ)⁻¹ *
          ((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z)
        (fun N z _ ↦ ((N : ℝ) * z.im)⁻¹)) ∧
    (∀ (N : ℕ) [NeZero N],
      semicircleKolmogorovDist ((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
        ((Matrix.isHermitian_one (n := Fin N) (α := ℂ)).smul (Complex.conj_ofReal 3)) = 1) ∧
    ¬ IsAsymptoticallyDominated rademacherWignerMeasure (fun _ ↦ ({()} : Set Unit))
      (fun N _ _ ↦ if hN : 1 ≤ N then
        have : NeZero N := ⟨Nat.ne_of_gt hN⟩
        semicircleKolmogorovDist ((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
          ((Matrix.isHermitian_one (n := Fin N) (α := ℂ)).smul (Complex.conj_ofReal 3))
      else 0)
      (fun N _ _ ↦ (N : ℝ)⁻¹) := by
  have hks (N : ℕ) [NeZero N] :
      semicircleKolmogorovDist ((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
        ((Matrix.isHermitian_one (n := Fin N) (α := ℂ)).smul (Complex.conj_ofReal 3)) = 1 := by
    set μ : Measure ℝ := (((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).spectralMeasure
      ((Matrix.isHermitian_one (n := Fin N) (α := ℂ)).smul (Complex.conj_ofReal 3)) : Measure ℝ)
    refine le_antisymm ((semicircleKolmogorovDist_le_iff _ _).mpr fun x ↦ ?_) ?_
    · rw [abs_le]
      exact ⟨by linarith [cdf_nonneg μ x, cdf_le_one (semicircleReal 0 1) x],
        by linarith [cdf_le_one μ x, cdf_nonneg (semicircleReal 0 1) x]⟩
    · have h2 := abs_cdf_spectralMeasure_sub_le_semicircleKolmogorovDist
        ((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
        ((Matrix.isHermitian_one (n := Fin N) (α := ℂ)).smul (Complex.conj_ofReal 3)) 2
      have hcdf3 : cdf μ 2 = 0 := by
        simpa [μ] using (cdf_spectralMeasure_ofReal_smul_one (N := N) 3 2).trans
          (ite_eq_right (by norm_num))
      rw [show cdf (((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).spectralMeasure _ : Measure ℝ) 2 =
          0 from hcdf3, cdf_semicircleReal_zero_one_of_two_le le_rfl] at h2
      norm_num at h2; exact h2
  refine ⟨fun N _ ↦ (Matrix.isHermitian_one (n := Fin N) (α := ℂ)).smul (Complex.conj_ofReal 3),
    fun N ↦ ?_, fun p _ N i j ↦ ⟨memLp_const _, ?_⟩, ?_, hks, ?_⟩
  · have hpi : iIndepFun (fun p : Fin N × Fin N ↦ fun x : Fin N × Fin N → ℝ ↦ x p)
        (rademacherWignerMeasure N) :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    exact (hpi.precomp
      (g := Subtype.val (p := fun ij : Fin N × Fin N ↦ ij.1 ≤ ij.2)) Subtype.val_injective).comp
      (fun p _ ↦ ((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) p.val.1 p.val.2)
      (fun _ ↦ measurable_const)
  · rw [integral_const]; simp only [probReal_univ, one_smul]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, norm_zero]
      exact pow_le_pow_left₀ le_rfl (by norm_num) p
  · intro h
    let z₀ : ℂ := (3 : ℂ) + ((2 : ℝ)⁻¹ : ℂ) * Complex.I
    have hz₀_im : z₀.im = (2 : ℝ)⁻¹ := by simp [z₀]
    have hz₀_im_pos : 0 < z₀.im := by rw [hz₀_im]; norm_num
    obtain ⟨N₀, hN₀⟩ := (isAsymptoticallyDominated_iff _ _ _ _).mp
      (h (4⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩) (2⁻¹ : ℝ) (by norm_num) 1 zero_lt_one
    let N : ℕ := max N₀ 16
    have hN_ge0 : N₀ ≤ N := le_max_left _ _
    have hN_ge16 : 16 ≤ N := le_max_right _ _
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hz_mem : z₀ ∈ localLawDomain N (4⁻¹ : ℝ) (4⁻¹ : ℝ)⁻¹ (4⁻¹ : ℝ)⁻¹ := by
      rw [mem_localLawDomain_iff]
      refine ⟨by simp [z₀]; norm_num, ?_, by rw [hz₀_im]; norm_num⟩
      rw [hz₀_im]
      have h4_le : (4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
        have hsqrt : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := hsqrt
          _ ≤ (16 : ℝ) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN_ge16) (by norm_num)
      rw [show -(1 : ℝ) + (4⁻¹ : ℝ) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hN_pos.le]
      exact (inv_anti₀ (by positivity) h4_le).trans (by norm_num)
    have hdom := hN₀ N hN_ge0 z₀ hz_mem
    have hres_eq : (N : ℂ)⁻¹ *
        ((3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - z₀ • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace =
        2 * Complex.I := by
      have hsub : (3 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - z₀ • (1 : Matrix (Fin N) (Fin N) ℂ) =
          (-((2 : ℝ)⁻¹ : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        rw [← sub_smul]; congr 1; simp [z₀]
      have hinv : ((-((2 : ℝ)⁻¹ : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ =
          (2 * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        have hc : (-((2 : ℝ)⁻¹ : ℂ) * Complex.I) * (2 * Complex.I) = 1 := by
          rw [Complex.ofReal_ofNat]; linear_combination -Complex.I_sq
        rw [hc, one_smul]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsub, hinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp [hN_ne]
    have hnorm_gt : (N : ℝ) ^ (2⁻¹ : ℝ) * ((N : ℝ) * z₀.im)⁻¹ <
        ‖(2 * Complex.I : ℂ) - resolventTransform (semicircleReal 0 1) z₀‖ := by
      have hm_lt : ‖resolventTransform (semicircleReal 0 1) z₀‖ < 1 :=
        norm_resolventTransform_semicircleReal_zero_one_lt_one hz₀_im_pos
      have htri := norm_sub_norm_le (2 * Complex.I : ℂ) (resolventTransform (semicircleReal 0 1) z₀)
      have h2I : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
      have hlhs_le : (N : ℝ) ^ (2⁻¹ : ℝ) * ((N : ℝ) * z₀.im)⁻¹ ≤ (2 : ℝ)⁻¹ := by
        rw [hz₀_im]
        have hsq : (N : ℝ) ^ (2⁻¹ : ℝ) * ((N : ℝ) * (2 : ℝ)⁻¹)⁻¹ = 2 * (N : ℝ) ^ (-(2⁻¹ : ℝ)) := by
          rw [show ((N : ℝ) * (2 : ℝ)⁻¹)⁻¹ = 2 * (N : ℝ)⁻¹ by field_simp [hN_pos.ne'],
            ← Real.rpow_neg_one (N : ℝ), ← mul_left_comm, ← Real.rpow_add hN_pos]; norm_num
        rw [hsq, Real.rpow_neg hN_pos.le, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        have h4_sqrt : (4 : ℝ) ≤ Real.sqrt N := by
          calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ^ 2 ≤ N))
        linarith [inv_anti₀ (by positivity : (0 : ℝ) < 4) h4_sqrt]
      linarith
    simp only [hres_eq, hnorm_gt, Set.ofPred_true, probReal_univ, Real.rpow_neg_one] at hdom
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 16) (by exact_mod_cast hN_ge16 : (16 : ℝ) ≤ N)]
  · intro h
    obtain ⟨N₀, hN₀⟩ := (isAsymptoticallyDominated_iff _ _ _ _).mp h (1 / 2 : ℝ) (by norm_num)
      1 zero_lt_one
    let N : ℕ := max 2 N₀
    have hN2 : 2 ≤ N := le_max_left 2 N₀
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have : NeZero N := ⟨Nat.ne_of_gt hN1⟩
    have hbound := hN₀ N (le_max_right 2 N₀) () (mem_singleton ())
    have hlt1 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ)⁻¹ < 1 := by
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos,
        show (1 / 2 : ℝ) + -1 = -(1 / 2 : ℝ) by norm_num]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < N)) (by norm_num)
    simp only [dite_eq_left hN1, hks N, norm_one, hlt1, Set.ofPred_true, probReal_univ,
      Real.rpow_neg_one] at hbound
    linarith [inv_anti₀ zero_lt_two (by exact_mod_cast hN2 : (2 : ℝ) ≤ N)]

/-- **Sharpness of variance flatness for isotropic delocalization (under standard Lean axioms).**
On the `N`-fold
product of `rademacherMeasure`, the diagonal ensemble `rademacherDiagMatrix N` violates variance
flatness (`¬ IsAsymptoticWignerMatrix`) for all `2 ≤ N`, admits the standard basis
`k ↦ EuclideanSpace.single k 1` as a deterministic `IsHermitianEigenbasis` with
`‖⟪e_k, e_k⟫‖² = 1`, and thereby refutes isotropic eigenvector delocalization `≺ N⁻¹`. -/
theorem rademacher_diagonal_fails_isotropic_delocalization :
    let P : ∀ N, Measure (Fin N → ℝ) := fun N ↦ Measure.pi fun _ : Fin N ↦ rademacherMeasure
    (∀ N, 2 ≤ N → ∀ c₁ c₂ c₃ : ℝ,
      ¬ IsAsymptoticWignerMatrix (rademacherDiagMatrix N) (P N) c₁ c₂ c₃) ∧
    (∀ N (x : Fin N → ℝ), IsHermitianEigenbasis (rademacherDiagMatrix N x)
      (fun k ↦ EuclideanSpace.single k (1 : ℂ))) ∧
    (∀ N (k : Fin N),
      ‖⟪EuclideanSpace.single k (1 : ℂ), EuclideanSpace.single k (1 : ℂ)⟫_ℂ‖ ^ 2 = 1) ∧
    ¬ IsAsymptoticallyDominated P
      (fun N ↦ {kv : Fin N × EuclideanSpace ℂ (Fin N) | ‖kv.2‖ = 1})
      (fun _ kv _ ↦ ‖⟪kv.2, EuclideanSpace.single kv.1 (1 : ℂ)⟫_ℂ‖ ^ 2)
      (fun N _ _ ↦ (N : ℝ)⁻¹) := by
  intro P
  have hinner {N : ℕ} (k : Fin N) :
      ‖⟪EuclideanSpace.single k (1 : ℂ), EuclideanSpace.single k (1 : ℂ)⟫_ℂ‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, PiLp.norm_single]; simp
  refine ⟨fun N hN2 c₁ c₂ c₃ ↦ ?_,
    fun N x ↦ ⟨EuclideanSpace.orthonormal_single, fun k ↦ ⟨x k, ?_⟩⟩, fun _ ↦ hinner, ?_⟩
  · have : NeZero N := ⟨by omega⟩
    exact (rademacher_diagonal_local_law_failure N).2.2.2.2.2.2.2.1 hN2 c₁ c₂ c₃
  · ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rademacherDiagMatrix_apply,
      PiLp.smul_apply, smul_eq_mul]
    change ∑ j : Fin N, (if i = j then (x i : ℂ) else 0) * (Pi.single k (1 : ℂ) : Fin N → ℂ) j =
      (x k : ℂ) * (Pi.single k (1 : ℂ) : Fin N → ℂ) i
    by_cases hik : i = k <;> simp [hik, Pi.single_apply]
  · intro h
    obtain ⟨N₀, hN₀⟩ := (isAsymptoticallyDominated_iff _ _ _ _).mp h (1 / 2 : ℝ) (by norm_num)
      1 zero_lt_one
    let N : ℕ := max 2 N₀
    have hN2 : 2 ≤ N := le_max_left 2 N₀
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let k0 : Fin N := ⟨0, by omega⟩
    let v0 : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single k0 (1 : ℂ)
    have hbound := hN₀ N (le_max_right 2 N₀) (k0, v0) (by simp [v0, PiLp.norm_single])
    have hlt1 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ)⁻¹ < 1 := by
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos,
        show (1 / 2 : ℝ) + -1 = -(1 / 2 : ℝ) by norm_num]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < N)) (by norm_num)
    simp only [v0, hinner k0, norm_one, hlt1, Set.ofPred_true, probReal_univ,
      Real.rpow_neg_one] at hbound
    linarith [inv_anti₀ zero_lt_two (by exact_mod_cast hN2 : (2 : ℝ) ≤ N)]

end ProbabilityTheory
