module


public import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
public import PaperLib.Probability.Concentration.TalagrandCorollaries
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Gaussian Supremum Concentration and Median Sign Bounds

This module develops sign properties of medians (`ProbabilityTheory.IsMedian` from
`PaperLib.Probability.Concentration.TalagrandCorollaries`), mean-square increment variances and
moduli of continuity for stochastic processes on `[0, 1]`, and unconditional Borell–TIS
concentration around the mean for finite-dimensional and sample-continuous Gaussian processes,
all proved under standard Lean axioms.

## Main declarations

- **Median sign and uniqueness properties**:
  `ProbabilityTheory.IsMedian.nonneg_of_ae_nonneg`,
  `ProbabilityTheory.IsMedian.eq_zero_of_ae_eq_zero`.
- **Gaussian increment variance and modulus of continuity**:
  `ProbabilityTheory.gaussianIncrementVar`, `ProbabilityTheory.gaussianIncrementVar_def`,
  `ProbabilityTheory.gaussianIncrementVar_apply`, `ProbabilityTheory.gaussianIncrementVar_nonneg`,
  `ProbabilityTheory.gaussianIncrementVar_self`, `ProbabilityTheory.gaussianIncrementVar_symm`,
  `ProbabilityTheory.supGaussianIncrementVar`, `ProbabilityTheory.supGaussianIncrementVar_def`,
  `ProbabilityTheory.supGaussianIncrementVar_nonneg`,
  `ProbabilityTheory.gaussianIncrementVar_le_supGaussianIncrementVar`,
  `ProbabilityTheory.supGaussianIncrementVar_mono`,
  `ProbabilityTheory.IsGaussianProcess.variance_sub_eq_gaussianIncrementVar`.
- **Finite-dimensional and sample-continuous Borell–TIS mean concentration**:
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_finset_sup_abs`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_finset_sup_abs_le`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_finset_sup`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_finset_sup_le`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_sup_abs_of_separable`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_sup_of_separable`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_sup_abs`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_sup_abs_le`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_sup`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_sup_le`.
- **Base cases and variance-sharpness witness**:
  `ProbabilityTheory.gaussianReal_abs_gt_le_two_exp`,
  `ProbabilityTheory.singleton_mean_sup_abs_le`,
  `ProbabilityTheory.exists_not_borell_tis_of_underestimated_var`.

## References

* Michael B. Marcus, Jay Rosen, *Local and uniform moduli of continuity of chi--square
  processes*, arXiv:2106.00542 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real
open scoped ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Median Sign Properties -/

section Median

/-- If `X ≥ 0` almost surely under `P`, then every median of `X` is nonnegative. -/
theorem IsMedian.nonneg_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} (hX : ∀ᵐ ω ∂P, 0 ≤ X ω) (hm : IsMedian P X m) : 0 ≤ m := by
  by_contra hlt; push Not at hlt
  have hsub : {ω | X ω ≤ m} ⊆ {ω | ¬ (0 ≤ X ω)} := fun _ hω h0 ↦
    not_lt_of_ge h0 (lt_of_le_of_lt hω hlt)
  have hreal0 : P.real {ω | X ω ≤ m} = 0 := by
    simp [Measure.real, measure_mono_null hsub (ae_iff.mp hX)]
  linarith [((isMedian_iff P X m).mp hm).1]

/-- If `X = 0` almost surely under `P`, then `0` is the unique median of `X`. -/
theorem IsMedian.eq_zero_of_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} (hX : ∀ᵐ ω ∂P, X ω = 0) (hm : IsMedian P X m) : m = 0 := by
  have hge : 0 ≤ m := hm.nonneg_of_ae_nonneg (hX.mono fun _ h ↦ h.ge)
  have hle : m ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hsub : {ω | m ≤ X ω} ⊆ {ω | X ω ≠ 0} := fun _ (hω : m ≤ X _) (h0 : X _ = 0) ↦ by
      linarith
    have hreal0 : P.real {ω | m ≤ X ω} = 0 := by
      simp [Measure.real, measure_mono_null hsub (ae_iff.mp hX)]
    linarith [((isMedian_iff P X m).mp hm).2]
  exact le_antisymm hle hge

end Median

/-! ### 2. Gaussian Increment Variance and Modulus of Continuity -/

section IncrementVariance

/-- The mean-square increment `𝔼[(X u - X v)^2]` of a real-valued stochastic process `X` under
`P`. For a centered process, this coincides with the increment variance `Var[X u - X v; P]`. -/
@[expose] noncomputable def gaussianIncrementVar {Ω T : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) (u v : T) : ℝ :=
  ∫ ω, (X u ω - X v ω) ^ 2 ∂P

/-- Unfolding characterization of `gaussianIncrementVar`. -/
theorem gaussianIncrementVar_def {Ω T : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) :
    gaussianIncrementVar X P = fun u v ↦ ∫ ω, (X u ω - X v ω) ^ 2 ∂P :=
  rfl

@[simp, grind =] theorem gaussianIncrementVar_apply {Ω T : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) (u v : T) :
    gaussianIncrementVar X P u v = ∫ ω, (X u ω - X v ω) ^ 2 ∂P :=
  rfl

/-- Mean-square increments are always nonnegative. -/
theorem gaussianIncrementVar_nonneg {Ω T : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) (u v : T) :
    0 ≤ gaussianIncrementVar X P u v :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Diagonal mean-square increment vanishes. -/
theorem gaussianIncrementVar_self {Ω T : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) (u : T) :
    gaussianIncrementVar X P u u = 0 := by
  simp [gaussianIncrementVar_apply]

/-- Symmetry of mean-square increments in the two index arguments. -/
theorem gaussianIncrementVar_symm {Ω T : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) (u v : T) :
    gaussianIncrementVar X P u v = gaussianIncrementVar X P v u := by
  simp only [gaussianIncrementVar_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  ring

/-- For a Gaussian process whose coordinates at `u` and `v` have zero mean, the increment
variance `Var[X u - X v; P]` equals `gaussianIncrementVar X P u v`. -/
theorem IsGaussianProcess.variance_sub_eq_gaussianIncrementVar
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {u v : T}
    (hu : ∫ ω, X u ω ∂P = 0) (hv : ∫ ω, X v ω ∂P = 0) :
    Var[X u - X v; P] = gaussianIncrementVar X P u v := by
  have hint_u : Integrable (X u) P := (hX.hasGaussianLaw_eval u).integrable
  have hint_v : Integrable (X v) P := (hX.hasGaussianLaw_eval v).integrable
  have hmean : ∫ ω, (X u - X v) ω ∂P = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub hint_u hint_v, hu, hv, sub_zero]
  rw [variance_eq_integral (hX.hasGaussianLaw_sub (s := u) (t := v)).aemeasurable, hmean]
  simp [gaussianIncrementVar_apply]

/-- Supremum of mean-square increments `gaussianIncrementVar X P u v` over pairs `u, v ∈ [0, 1]`
at distance `|u - v| ≤ x`. -/
@[expose] noncomputable def supGaussianIncrementVar {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (P : Measure Ω) (x : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
    |u - v| ≤ x ∧ r = gaussianIncrementVar X P u v}

/-- Unfolding characterization of `supGaussianIncrementVar`. -/
theorem supGaussianIncrementVar_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    supGaussianIncrementVar X P = fun x ↦
      sSup {r : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
        |u - v| ≤ x ∧ r = gaussianIncrementVar X P u v} :=
  rfl

/-- For `x ≥ 0`, `supGaussianIncrementVar X P x ≥ 0` because the diagonal pair `(0, 0)` belongs
to the feasible set with increment variance `0`. -/
theorem supGaussianIncrementVar_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (P : Measure Ω) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ supGaussianIncrementVar X P x := by
  have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      |u - v| ≤ x ∧ r = gaussianIncrementVar X P u v} :=
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, 0, Set.left_mem_Icc.mpr zero_le_one,
      by simpa using hx, (gaussianIncrementVar_self X P 0).symm⟩
  exact Real.sSup_nonneg' ⟨0, hmem, le_rfl⟩

/-- Upper bound on a single increment variance in `[0, 1]^2` by `supGaussianIncrementVar`,
provided increment variances on `[0, 1]^2` are uniformly bounded above. -/
theorem gaussianIncrementVar_le_supGaussianIncrementVar {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (P : Measure Ω) {u v x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : |u - v| ≤ x)
    (hbdd : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      gaussianIncrementVar X P s t ≤ M) :
    gaussianIncrementVar X P u v ≤ supGaussianIncrementVar X P x := by
  obtain ⟨M, hM⟩ := hbdd
  refine le_csSup ?_ ⟨u, hu, v, hv, huv, rfl⟩
  refine ⟨M, ?_⟩
  rintro r ⟨s, hs, t, ht, -, rfl⟩
  exact hM s hs t ht

/-- Monotonicity of `supGaussianIncrementVar X P x` in `x ≥ 0` when increment variances on
`[0, 1]^2` are uniformly bounded above. -/
theorem supGaussianIncrementVar_mono {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (P : Measure Ω) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hbdd : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      gaussianIncrementVar X P s t ≤ M) :
    supGaussianIncrementVar X P x ≤ supGaussianIncrementVar X P y := by
  obtain ⟨M, hM⟩ := hbdd
  refine csSup_le_csSup ?_ ?_ ?_
  · refine ⟨M, ?_⟩
    rintro r ⟨s, hs, t, ht, -, rfl⟩
    exact hM s hs t ht
  · exact ⟨0, 0, Set.left_mem_Icc.mpr zero_le_one, 0, Set.left_mem_Icc.mpr zero_le_one,
      by simpa using hx, (gaussianIncrementVar_self X P 0).symm⟩
  · rintro r ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨u, hu, v, hv, huv.trans hxy, rfl⟩

end IncrementVariance

/-! ### 3. Borell–TIS Concentration Around the Mean -/

section BorellTISMean

private lemma tendsto_measureReal_iUnion_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (hE : Monotone E) :
    Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 (P.real (⋃ n : ℕ, E n))) := by
  simpa [Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top P (⋃ n : ℕ, E n))).comp
      (tendsto_measure_iUnion_atTop (μ := P) hE)

private lemma tendsto_measureReal_iInter_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (hE_meas : ∀ n, NullMeasurableSet (E n) P)
    (hE : Antitone E) :
    Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 (P.real (⋂ n : ℕ, E n))) := by
  simpa [Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top P (⋂ n : ℕ, E n))).comp
      (tendsto_measure_iInter_atTop hE_meas hE ⟨0, measure_ne_top P (E 0)⟩)

private def finsetUnivToEuclidean (ι : Type*) [Fintype ι] :
    (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] EuclideanSpace ℝ ι where
  toFun v := (WithLp.toLp 2 (fun i : ι ↦ v ⟨i, Finset.mem_univ i⟩) : EuclideanSpace ℝ ι)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  cont := by
    refine Continuous.comp ?_
      (continuous_pi fun i : ι ↦
        continuous_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset ι)))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous

private lemma IsGaussianProcess.ae_eq_zero_of_var_eq_zero
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX_gauss : IsGaussianProcess X P) {i : ι}
    (hmean : ∫ ω, X i ω ∂P = 0) (hvar : Var[X i; P] = 0) :
    X i =ᵐ[P] 0 := by
  have hlaw := (hX_gauss.hasGaussianLaw_eval i).map_eq_gaussianReal
  rw [hmean, hvar, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  rw [Filter.EventuallyEq, ae_iff]
  change P {ω | X i ω ≠ 0} = 0
  have hmap0 : P {ω | X i ω ≠ 0} = (P.map (X i)) {x | x ≠ 0} :=
    (Measure.map_apply_of_aemeasurable (hX_gauss.aemeasurable i)
      (measurableSet_singleton (0 : ℝ)).compl).symm
  rw [hmap0, hlaw]
  simp

private lemma abs_lipschitzWith : LipschitzWith 1 (abs : ℝ → ℝ) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simpa [Real.dist_eq] using abs_sub_le_iff.mpr
      ⟨abs_sub_abs_le_abs_sub x y, by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub y x⟩

private lemma continuous_finset_sup'_apply {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq :
        (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) := by
      ext x; exact Finset.sup'_cons (H := hs) (f := fun i ↦ f i x)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma finset_univ_sup'_subtype {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    have : Nonempty s := hs.to_subtype
    (Finset.univ.sup' Finset.univ_nonempty fun i : s ↦ f i.val) = s.sup' hs f := by
  have : Nonempty s := hs.to_subtype
  exact le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' f i.property)
    (Finset.sup'_le hs _ fun i hi ↦ Finset.le_sup' (fun j : s ↦ f j.val) (Finset.mem_univ ⟨i, hi⟩))

private lemma lipschitzWith_finset_sup' {α ι : Type*} [PseudoMetricSpace α]
    {s : Finset ι} (hs : s.Nonempty) {K : ℝ≥0} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, LipschitzWith K (f i)) :
    LipschitzWith K (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff]
  have hone : ∀ a b : α,
      s.sup' hs (fun i ↦ f i a) - s.sup' hs (fun i ↦ f i b) ≤ (K : ℝ) * dist a b := by
    intro a b
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    have hfi : dist (f i a) (f i b) ≤ (K : ℝ) * dist a b :=
      (lipschitzWith_iff_dist_le_mul.mp (hf i hi)) a b
    rw [Real.dist_eq] at hfi
    have hle_b : f i b ≤ s.sup' hs (fun j ↦ f j b) := Finset.le_sup' (fun j ↦ f j b) hi
    linarith [(abs_sub_le_iff.mp hfi).1]
  exact ⟨hone x y, by rw [dist_comm]; exact hone y x⟩

private lemma lipschitzWith_sqrt_cov_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σ : ℝ} (hσ_nonneg : 0 ≤ σ)
    {i : ι} (hi : S i i ≤ σ ^ 2) :
    LipschitzWith (Real.toNNReal σ)
      (fun z : EuclideanSpace ℝ ι ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) i) := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let e := EuclideanSpace.basisFun ι ℝ i
  have hA_sa : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have hnorm_sq : ‖A e‖ ^ 2 ≤ σ ^ 2 := by
    have hinner : ‖A e‖ ^ 2 = ⟪e, (A * A) e⟫ := by
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hA_sa.adjoint_eq,
        real_inner_comm]
    have hAA : A * A = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
      rw [← map_mul, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    rw [hinner, hAA, Matrix.inner_toEuclideanCLM]
    simpa [e] using hi
  have hnorm_le : ‖A e‖ ≤ σ := by nlinarith [norm_nonneg (A e)]
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.coe_toNNReal σ hσ_nonneg]
  have hcoord : (A x) i - (A y) i = ⟪A e, x - y⟫ := by
    have h1 : (A (x - y)) i = ⟪e, A (x - y)⟫ := by simp [e, PiLp.inner_apply]
    rw [← PiLp.sub_apply, ← map_sub, h1, ← ContinuousLinearMap.adjoint_inner_left, hA_sa.adjoint_eq]
  rw [hcoord]
  exact (abs_real_inner_le_norm (A e) (x - y)).trans
    (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))

private lemma borell_tis_mean_finset_general
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_gauss : IsGaussianProcess X P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {s : Finset ι} (hs : s.Nonempty)
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ i ∈ s, Var[X i; P] ≤ σ ^ 2)
    (sgn : ℝ → ℝ) (hsgn_lip : LipschitzWith 1 sgn) (hsgn_zero : sgn 0 = 0) :
    let M : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ sgn (X i ω))
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) := by
  classical
  intro M
  have : Nonempty s := hs.to_subtype
  let Xs : s → Ω → ℝ := fun i ω ↦ X i.val ω
  have hXs_gauss : IsGaussianProcess Xs P := hX_gauss.comp_right Subtype.val
  have hXs_mean : ∀ i : s, ∫ ω, Xs i ω ∂P = 0 := fun i ↦ hX_mean i.val
  let S : Matrix s s ℝ := Matrix.of fun i j ↦ cov[Xs i, Xs j; P]
  let Y : Ω → EuclideanSpace ℝ s := fun ω ↦ WithLp.toLp 2 (fun i : s ↦ Xs i ω)
  have hY_gauss : HasGaussianLaw Y P := by
    have hY_eq : Y = finsetUnivToEuclidean s ∘ (fun ω ↦ Finset.univ.restrict (Xs · ω)) := by
      ext ω i; rfl
    rw [hY_eq]
    exact (hXs_gauss.hasGaussianLaw Finset.univ).map (finsetUnivToEuclidean s)
  have hY_aem : AEMeasurable Y P := hY_gauss.aemeasurable
  have : IsGaussian (P.map Y) := hY_gauss.isGaussian_map
  have hS_pos : S.PosSemidef := by
    have hcov : TauCeti.covMatrix (P.map Y) = S := by
      ext i j
      rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hY_aem]
      rfl
    exact hcov ▸ TauCeti.posSemidef_covMatrix (P.map Y)
      (IsGaussian.hasGaussianLaw_id (μ := P.map Y)).memLp_two
  have hY_law : P.map Y = multivariateGaussian 0 S := by
    rw [show Y = fun ω ↦ WithLp.toLp 2 fun i : s ↦ Xs (id i) ω from rfl,
      hXs_gauss.map_toLp_eq_multivariateGaussian (id : s → s)]
    congr 1
    ext i
    simp [hXs_mean i]
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let ψ : EuclideanSpace ℝ s → ℝ :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ sgn (x i))
  let φ : EuclideanSpace ℝ s → ℝ := fun z ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ sgn ((A z) i))
  have hψ_cont : Continuous ψ := continuous_finset_sup'_apply Finset.univ_nonempty fun i _ ↦
    hsgn_lip.continuous.comp (EuclideanSpace.proj i : EuclideanSpace ℝ s →L[ℝ] ℝ).continuous
  have hφ_lip : LipschitzWith (Real.toNNReal σ) φ := by
    refine lipschitzWith_finset_sup' Finset.univ_nonempty fun i _ ↦ ?_
    have hSii : S i i ≤ σ ^ 2 := by
      dsimp [S]; rw [covariance_self (hXs_gauss.aemeasurable i)]; exact hσ_bound i.val i.property
    have hc : LipschitzWith (Real.toNNReal σ) (fun z : EuclideanSpace ℝ s ↦ (A z) i) :=
      lipschitzWith_sqrt_cov_coord hS_pos hσ_nonneg hSii
    have hcomp :
        LipschitzWith (1 * Real.toNNReal σ) (fun z : EuclideanSpace ℝ s ↦ sgn ((A z) i)) :=
      hsgn_lip.comp hc
    rwa [one_mul] at hcomp
  have hM_eq : M = ψ ∘ Y := by
    ext ω; exact (finset_univ_sup'_subtype s hs (fun i ↦ sgn (X i ω))).symm
  have h0A : (fun x : EuclideanSpace ℝ s ↦ (0 : EuclideanSpace ℝ s) + A x) = A := by ext x; simp
  have hP_map_M : P.map M = (stdGaussian (EuclideanSpace ℝ s)).map φ := by
    rw [hM_eq, ← AEMeasurable.map_map_of_aemeasurable hψ_cont.aemeasurable hY_aem, hY_law,
      multivariateGaussian, h0A, Measure.map_map hψ_cont.measurable A.measurable]
    rfl
  have hφ_int : Integrable φ (stdGaussian (EuclideanSpace ℝ s)) :=
    (logSobolevInequality_stdGaussian (EuclideanSpace ℝ s)).integrable_of_lipschitzWith
      (C := 1) hφ_lip
  have hM_aem : AEMeasurable M P := by
    rw [hM_eq]; exact hψ_cont.aemeasurable.comp_aemeasurable hY_aem
  have hM_int : Integrable M P := by
    rw [hM_eq, ← integrable_map_measure hψ_cont.aestronglyMeasurable hY_aem, hY_law,
      multivariateGaussian, h0A,
      integrable_map_measure hψ_cont.aestronglyMeasurable A.continuous.aemeasurable]
    exact hφ_int
  have hM_mean : ∫ ω, M ω ∂P = ∫ z, φ z ∂stdGaussian (EuclideanSpace ℝ s) := by
    calc ∫ ω, M ω ∂P
        = ∫ y, y ∂(P.map M) := (integral_map hM_aem measurable_id.aestronglyMeasurable).symm
      _ = ∫ y, y ∂((stdGaussian (EuclideanSpace ℝ s)).map φ) := by rw [hP_map_M]
      _ = ∫ z, φ z ∂stdGaussian (EuclideanSpace ℝ s) :=
          integral_map hφ_lip.continuous.aemeasurable measurable_id.aestronglyMeasurable
  have hzero_case : σ = 0 → M =ᵐ[P] 0 := by
    intro hσ0
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, X i ω = 0 := (ae_ball_iff s.countable_toSet).mpr fun i hi ↦
      hX_gauss.ae_eq_zero_of_var_eq_zero (hX_mean i)
        (le_antisymm (by simpa [hσ0] using hσ_bound i hi) (variance_nonneg _ _))
    filter_upwards [hall] with ω hω
    dsimp [M]
    refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ by rw [hω i hi, hsgn_zero]) ?_
    have ⟨i₀, hi₀⟩ := hs
    calc (0 : ℝ) = sgn (X i₀ ω) := by rw [hω i₀ hi₀, hsgn_zero]
      _ ≤ s.sup' hs (fun i ↦ sgn (X i ω)) := Finset.le_sup' (fun i ↦ sgn (X i ω)) hi₀
  have htail_side : ∀ {g : ℝ → ℝ}, LipschitzWith 1 g →
      ∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', g (M ω') ∂P) + σ * u < g (M ω)} ≤
        Real.exp (-u ^ 2 / 2) := by
    intro g hg_lip u hu
    rcases eq_or_lt_of_le hσ_nonneg with rfl | hσ_pos
    · have hae0 : M =ᵐ[P] 0 := hzero_case rfl
      have hint0 : ∫ ω', g (M ω') ∂P = g 0 := by
        calc ∫ ω', g (M ω') ∂P
            = ∫ _ : Ω, g 0 ∂P := integral_congr_ae (hae0.mono fun _ h ↦ by simp [h])
          _ = g 0 := by simp
      have hsub : {ω | (∫ ω', g (M ω') ∂P) + 0 * u < g (M ω)} ⊆ {ω | M ω ≠ 0} := by
        intro ω (hω : (∫ ω', g (M ω') ∂P) + 0 * u < g (M ω))
        rw [hint0, zero_mul, add_zero] at hω
        intro h0; rw [h0] at hω; exact lt_irrefl _ hω
      simp only [Measure.real]
      rw [measure_mono_null hsub (ae_iff.mp hae0), ENNReal.toReal_zero]
      exact Real.exp_nonneg _
    · have hgφ_lip : LipschitzWith (Real.toNNReal σ) (g ∘ φ) := by
        have hcomp : LipschitzWith (1 * Real.toNNReal σ) (g ∘ φ) := hg_lip.comp hφ_lip
        rwa [one_mul] at hcomp
      have htail := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hgφ_lip
        (mul_nonneg hσ_pos.le hu)
      have hexp : -(σ * u) ^ 2 / (2 * (Real.toNNReal σ : ℝ) ^ 2) = -u ^ 2 / 2 := by
        rw [Real.coe_toNNReal σ hσ_pos.le]; have hσ_ne : σ ≠ 0 := hσ_pos.ne'; field_simp
      rw [hexp] at htail
      have hgm_aem : AEMeasurable (g ∘ M) P :=
        hg_lip.continuous.aemeasurable.comp_aemeasurable hM_aem
      have hgφ_aem : AEMeasurable (g ∘ φ) (stdGaussian (EuclideanSpace ℝ s)) :=
        hg_lip.continuous.aemeasurable.comp_aemeasurable hφ_lip.continuous.aemeasurable
      have hP_map_gM : P.map (g ∘ M) = (stdGaussian (EuclideanSpace ℝ s)).map (g ∘ φ) := by
        rw [← AEMeasurable.map_map_of_aemeasurable hg_lip.continuous.aemeasurable hM_aem,
          hP_map_M, AEMeasurable.map_map_of_aemeasurable hg_lip.continuous.aemeasurable
          hφ_lip.continuous.aemeasurable]
      have hg_mean : ∫ ω, g (M ω) ∂P = ∫ z, (g ∘ φ) z ∂stdGaussian (EuclideanSpace ℝ s) := by
        calc ∫ ω, g (M ω) ∂P
            = ∫ y, y ∂(P.map (g ∘ M)) :=
                (integral_map hgm_aem measurable_id.aestronglyMeasurable).symm
          _ = ∫ y, y ∂((stdGaussian (EuclideanSpace ℝ s)).map (g ∘ φ)) := by rw [hP_map_gM]
          _ = ∫ z, (g ∘ φ) z ∂stdGaussian (EuclideanSpace ℝ s) :=
                integral_map hgφ_aem measurable_id.aestronglyMeasurable
      have hset : P.real {ω | (∫ ω', g (M ω') ∂P) + σ * u ≤ g (M ω)} =
          (stdGaussian (EuclideanSpace ℝ s)).real
            {z | σ * u ≤ (g ∘ φ) z - ∫ z', (g ∘ φ) z' ∂stdGaussian (EuclideanSpace ℝ s)} := by
        have hpre1 : {ω | (∫ ω', g (M ω') ∂P) + σ * u ≤ g (M ω)} =
            (g ∘ M) ⁻¹' Set.Ici ((∫ ω', g (M ω') ∂P) + σ * u) := rfl
        have hpre2 :
            {z | σ * u ≤ (g ∘ φ) z - ∫ z', (g ∘ φ) z' ∂stdGaussian (EuclideanSpace ℝ s)} =
            (g ∘ φ) ⁻¹' Set.Ici
              ((∫ z', (g ∘ φ) z' ∂stdGaussian (EuclideanSpace ℝ s)) + σ * u) := by
          ext z; simp [le_sub_iff_add_le, add_comm]
        rw [hpre1, hpre2, Measure.real,
          ← Measure.map_apply_of_aemeasurable hgm_aem measurableSet_Ici, hP_map_gM,
          Measure.map_apply_of_aemeasurable hgφ_aem measurableSet_Ici, Measure.real, hg_mean]
      have hsub_le : {ω | (∫ ω', g (M ω') ∂P) + σ * u < g (M ω)} ⊆
          {ω | (∫ ω', g (M ω') ∂P) + σ * u ≤ g (M ω)} := fun _ (h : _ < _) ↦ le_of_lt h
      exact ((measureReal_mono hsub_le (measure_ne_top P _)).trans hset.le).trans htail
  refine ⟨hM_int, fun hu ↦ htail_side LipschitzWith.id hu, fun {u} hu ↦ ?_⟩
  have hneg_lip : LipschitzWith 1 (fun x : ℝ ↦ -x) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by simp [Real.dist_eq]
  have h := htail_side hneg_lip hu
  have heq : {ω | (∫ ω', -M ω' ∂P) + σ * u < -M ω} =
      {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [integral_neg]; constructor <;> intro h <;> linarith
  rwa [heq] at h

private lemma strict_upper_tail_to_le_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_aem : AEMeasurable Y P) {μ σ : ℝ} (hσ_pos : 0 < σ)
    (hupper : ∀ {u : ℝ}, 0 ≤ u → P.real {ω | μ + σ * u < Y ω} ≤ Real.exp (-u ^ 2 / 2))
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | μ + σ * u ≤ Y ω} ≤ Real.exp (-u ^ 2 / 2) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · calc P.real {ω | μ + σ * 0 ≤ Y ω}
        ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top P _)
      _ = 1 := probReal_univ
      _ = Real.exp (-(0 : ℝ) ^ 2 / 2) := by norm_num
  · have hk_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hinv
      refine hinv.congr fun k ↦ ?_
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    let E : ℕ → Set Ω := fun k ↦ {ω | μ + σ * (u * ((k : ℝ) / ((k : ℝ) + 1))) < Y ω}
    have hE_anti : Antitone E := by
      intro j k hjk ω (hω : μ + σ * (u * ((k : ℝ) / ((k : ℝ) + 1))) < Y ω)
      change μ + σ * (u * ((j : ℝ) / ((j : ℝ) + 1))) < Y ω
      have hfrac : (j : ℝ) / ((j : ℝ) + 1) ≤ (k : ℝ) / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hjk' : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
        nlinarith
      have hmul : σ * (u * ((j : ℝ) / ((j : ℝ) + 1))) ≤ σ * (u * ((k : ℝ) / ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac hu) hσ_pos.le
      linarith
    have hsub_inter : {ω | μ + σ * u ≤ Y ω} ⊆ ⋂ k : ℕ, E k := by
      intro ω (hω : μ + σ * u ≤ Y ω)
      refine Set.mem_iInter.mpr fun k ↦ ?_
      change μ + σ * (u * ((k : ℝ) / ((k : ℝ) + 1))) < Y ω
      have hlt_one : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hmul_lt : σ * (u * ((k : ℝ) / ((k : ℝ) + 1))) < σ * u :=
        mul_lt_mul_of_pos_left (by simpa using mul_lt_mul_of_pos_left hlt_one hu_pos) hσ_pos
      linarith
    have hE_meas : ∀ k : ℕ, NullMeasurableSet (E k) P := fun k ↦
      hY_aem.nullMeasurable (measurableSet_Ioi (a := μ + σ * (u * ((k : ℝ) / ((k : ℝ) + 1)))))
    have ht_real := tendsto_measureReal_iInter_atTop (P := P) hE_meas hE_anti
    have huk : Tendsto (fun k : ℕ ↦ u * ((k : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 (u * 1)) :=
      tendsto_const_nhds.mul hk_tend
    rw [mul_one] at huk
    have ht_exp : Tendsto (fun k : ℕ ↦ Real.exp (-(u * ((k : ℝ) / ((k : ℝ) + 1))) ^ 2 / 2))
        atTop (𝓝 (Real.exp (-u ^ 2 / 2))) :=
      (Real.continuous_exp.tendsto _).comp (((huk.pow 2).neg).div_const 2)
    have hle_inter : P.real (⋂ k : ℕ, E k) ≤ Real.exp (-u ^ 2 / 2) :=
      le_of_tendsto_of_tendsto' ht_real ht_exp fun k ↦
        hupper (mul_nonneg hu (div_nonneg (Nat.cast_nonneg k) (by positivity)))
    exact (measureReal_mono hsub_inter (measure_ne_top P _)).trans hle_inter

private lemma strict_tails_to_le_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hM_aem : AEMeasurable M P) {σ : ℝ} (hσ_pos : 0 < σ)
    (hupper : ∀ {u : ℝ}, 0 ≤ u →
      P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2))
    (hlower : ∀ {u : ℝ}, 0 ≤ u →
      P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) :
    (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u ≤ M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω ≤ (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) := by
  refine ⟨fun hu ↦ strict_upper_tail_to_le_tail hM_aem hσ_pos hupper hu, fun {u} hu ↦ ?_⟩
  have hneg_upper : ∀ {u : ℝ}, 0 ≤ u →
      P.real {ω | -(∫ ω', M ω' ∂P) + σ * u < (-M) ω} ≤ Real.exp (-u ^ 2 / 2) := by
    intro u' hu'
    have heq : {ω | -(∫ ω', M ω' ∂P) + σ * u' < (-M) ω} =
        {ω | M ω < (∫ ω', M ω' ∂P) - σ * u'} := by
      ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; constructor <;> intro h <;> linarith
    rw [heq]; exact hlower hu'
  have hle := strict_upper_tail_to_le_tail hM_aem.neg hσ_pos hneg_upper hu
  have heq : {ω | -(∫ ω', M ω' ∂P) + σ * u ≤ (-M) ω} =
      {ω | M ω ≤ (∫ ω', M ω' ∂P) - σ * u} := by
    ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; constructor <;> intro h <;> linarith
  rwa [heq] at hle

/-- **Finite-dimensional Borell–TIS mean concentration for absolute maxima**: for a centered
Gaussian process `X : ι → Ω → ℝ` and a nonempty finite subset `s : Finset ι` with
`Var[X i; P] ≤ σ ^ 2` (`σ ≥ 0`), `M ω := s.sup' hs (fun i ↦ |X i ω|)` is integrable and
satisfies one-sided upper and lower Gaussian tail bounds around `𝔼[M]`. -/
theorem IsGaussianProcess.borell_tis_mean_finset_sup_abs
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_gauss : IsGaussianProcess X P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {s : Finset ι} (hs : s.Nonempty)
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ i ∈ s, Var[X i; P] ≤ σ ^ 2) :
    let M : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ |X i ω|)
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) :=
  borell_tis_mean_finset_general hX_gauss hX_mean hs hσ_nonneg hσ_bound abs
    abs_lipschitzWith abs_zero

/-- Non-strict finite-dimensional Borell–TIS mean concentration for absolute maxima when `0 < σ`. -/
theorem IsGaussianProcess.borell_tis_mean_finset_sup_abs_le
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_gauss : IsGaussianProcess X P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {s : Finset ι} (hs : s.Nonempty)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_bound : ∀ i ∈ s, Var[X i; P] ≤ σ ^ 2) :
    let M : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ |X i ω|)
    (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u ≤ M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω ≤ (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) :=
  have h := hX_gauss.borell_tis_mean_finset_sup_abs hX_mean hs hσ_pos.le hσ_bound
  strict_tails_to_le_tails h.1.aemeasurable hσ_pos h.2.1 h.2.2

/-- **Finite-dimensional Borell–TIS mean concentration for signed maxima**: for a centered
Gaussian process `X : ι → Ω → ℝ` and a nonempty finite subset `s : Finset ι` with
`Var[X i; P] ≤ σ ^ 2` (`σ ≥ 0`), `M⁺ ω := s.sup' hs (fun i ↦ X i ω)` is integrable and
satisfies one-sided upper and lower Gaussian tail bounds around `𝔼[M⁺]`. -/
theorem IsGaussianProcess.borell_tis_mean_finset_sup
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_gauss : IsGaussianProcess X P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {s : Finset ι} (hs : s.Nonempty)
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ i ∈ s, Var[X i; P] ≤ σ ^ 2) :
    let M : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ X i ω)
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) :=
  borell_tis_mean_finset_general hX_gauss hX_mean hs hσ_nonneg hσ_bound id
    LipschitzWith.id rfl

/-- Non-strict finite-dimensional Borell–TIS mean concentration for signed maxima when `0 < σ`. -/
theorem IsGaussianProcess.borell_tis_mean_finset_sup_le
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_gauss : IsGaussianProcess X P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {s : Finset ι} (hs : s.Nonempty)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_bound : ∀ i ∈ s, Var[X i; P] ≤ σ ^ 2) :
    let M : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ X i ω)
    (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u ≤ M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω ≤ (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) :=
  have h := hX_gauss.borell_tis_mean_finset_sup hX_mean hs hσ_pos.le hσ_bound
  strict_tails_to_le_tails h.1.aemeasurable hσ_pos h.2.1 h.2.2

private lemma exists_dense_seq_of_separable {T : Type*} [TopologicalSpace T]
    {S : Set T} (hS_ne : S.Nonempty) (hS_sep : TopologicalSpace.SeparableSpace S) :
    ∃ (d : ℕ → T) (hd_mem : ∀ n, d n ∈ S),
      DenseRange (fun n : ℕ ↦ (⟨d n, hd_mem n⟩ : S)) := by
  obtain ⟨D, hD_count, hD_sub, hS_clos⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hD_ne : D.Nonempty := by
    obtain ⟨x, hxS⟩ := hS_ne
    have hx_cl := hS_clos hxS
    rw [_root_.mem_closure_iff] at hx_cl
    obtain ⟨y, _, hyD⟩ := hx_cl Set.univ isOpen_univ trivial
    exact ⟨y, hyD⟩
  obtain ⟨f, hf_range⟩ := hD_count.exists_eq_range hD_ne
  refine ⟨f, fun n ↦ hD_sub (hf_range ▸ Set.mem_range_self n), ?_⟩
  rw [denseRange_iff_closure_range]
  ext ⟨x, hxS⟩
  simp only [Set.mem_univ, iff_true]
  rw [_root_.mem_closure_iff]
  intro U hU hxU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  have hx_cl := hS_clos hxS
  rw [_root_.mem_closure_iff] at hx_cl
  obtain ⟨y, hyV, hyD⟩ := hx_cl V hV hxU
  rw [hf_range] at hyD
  obtain ⟨n, rfl⟩ := hyD
  exact ⟨⟨f n, hD_sub (hf_range ▸ Set.mem_range_self n)⟩, hyV, ⟨n, rfl⟩⟩

private lemma tendsto_finset_sup'_sSup {T : Type*} [TopologicalSpace T] [DecidableEq T]
    {S : Set T} (hS_ne : S.Nonempty) {d : ℕ → T} (hd_mem : ∀ n, d n ∈ S)
    (hd_dense : DenseRange (fun n ↦ (⟨d n, hd_mem n⟩ : S)))
    {f : T → ℝ} (hf_cont : ContinuousOn f S) (hf_bdd : BddAbove (f '' S)) :
    let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image d
    have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ ⟨d 0, Finset.mem_image_of_mem d (by simp)⟩
    Tendsto (fun n ↦ (F n).sup' (hF_ne n) f) atTop (𝓝 (sSup (f '' S))) := by
  intro F hF_ne
  have hF_sub : ∀ n, ↑(F n) ⊆ S := by
    intro n t ht; rw [Finset.mem_coe, Finset.mem_image] at ht
    obtain ⟨k, -, rfl⟩ := ht; exact hd_mem k
  have hMn_le : ∀ n, (F n).sup' (hF_ne n) f ≤ sSup (f '' S) := fun n ↦
    Finset.sup'_le (hF_ne n) _ fun t ht ↦ le_csSup hf_bdd ⟨t, hF_sub n ht, rfl⟩
  have hMn_mono : Monotone (fun n ↦ (F n).sup' (hF_ne n) f) := fun m _ hmn ↦
    Finset.sup'_mono f
      (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))) (hF_ne m)
  have hbdd_r : BddAbove (Set.range fun n ↦ (F n).sup' (hF_ne n) f) :=
    ⟨_, Set.forall_mem_range.mpr hMn_le⟩
  have hsup : (⨆ n, (F n).sup' (hF_ne n) f) = sSup (f '' S) := by
    refine le_antisymm (ciSup_le hMn_le) (csSup_le (hS_ne.image _) ?_)
    rintro _ ⟨t, htS, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := hd_dense.exists_mem_open
      (isOpen_lt (continuous_const : Continuous fun _ : S ↦ f t - ε) hf_cont.domRestrict)
      ⟨⟨t, htS⟩, by simp [hε]⟩
    have hdn : f (d n) ≤ (F n).sup' (hF_ne n) f :=
      Finset.le_sup' f (Finset.mem_image_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    change f t - ε < f (d n) at hn
    linarith [le_ciSup hbdd_r n]
  rw [← hsup]
  exact tendsto_atTop_ciSup hMn_mono hbdd_r

private lemma exists_finset_exhaustion_of_separable {T : Type*} [TopologicalSpace T]
    {S : Set T} (hS_ne : S.Nonempty) (hS_sep : TopologicalSpace.SeparableSpace S) :
    ∃ (F : ℕ → Finset T) (hF_ne : ∀ n, (F n).Nonempty),
      (∀ n, ↑(F n) ⊆ S) ∧
      (∀ {f : T → ℝ}, ContinuousOn f S → BddAbove (f '' S) →
        Monotone (fun n ↦ (F n).sup' (hF_ne n) f) ∧
        (∀ n, (F n).sup' (hF_ne n) f ≤ sSup (f '' S)) ∧
        Tendsto (fun n ↦ (F n).sup' (hF_ne n) f) atTop (𝓝 (sSup (f '' S)))) := by
  classical
  obtain ⟨d, hd_mem, hd_dense⟩ := exists_dense_seq_of_separable hS_ne hS_sep
  let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image d
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ ⟨d 0, Finset.mem_image_of_mem d (by simp)⟩
  have hF_sub : ∀ n, ↑(F n) ⊆ S := by
    intro n t ht; rw [Finset.mem_coe, Finset.mem_image] at ht
    obtain ⟨k, -, rfl⟩ := ht; exact hd_mem k
  refine ⟨F, hF_ne, hF_sub, fun {f} hf_cont hf_bdd ↦ ⟨?_, ?_, ?_⟩⟩
  · intro m _ hmn
    exact Finset.sup'_mono f
      (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))) (hF_ne m)
  · intro n
    exact Finset.sup'_le (hF_ne n) _ fun t ht ↦ le_csSup hf_bdd ⟨t, hF_sub n ht, rfl⟩
  · exact tendsto_finset_sup'_sSup hS_ne hd_mem hd_dense hf_cont hf_bdd

private lemma pass_tail_to_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M_n : ℕ → Ω → ℝ} {M : Ω → ℝ}
    (hMn_mono : ∀ ω, Monotone (fun n ↦ M_n n ω))
    (hMn_le : ∀ n ω, M_n n ω ≤ M ω)
    (hMn_tendsto : ∀ ω, Tendsto (fun n ↦ M_n n ω) atTop (𝓝 (M ω)))
    (hMn_mean_tendsto : Tendsto (fun n ↦ ∫ ω, M_n n ω ∂P) atTop (𝓝 (∫ ω, M ω ∂P)))
    {σ u : ℝ}
    (hMn_upper : ∀ n, P.real {ω | (∫ ω', M_n n ω' ∂P) + σ * u < M_n n ω} ≤ Real.exp (-u ^ 2 / 2))
    (hMn_lower : ∀ n, P.real {ω | M_n n ω < (∫ ω', M_n n ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) :
    P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2) ∧
      P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2) := by
  have hlimit_inv : ∀ (f : Ω → ℝ),
      (∀ δ > 0, P.real {ω | δ ≤ f ω} ≤ Real.exp (-u ^ 2 / 2)) →
      P.real {ω | 0 < f ω} ≤ Real.exp (-u ^ 2 / 2) := by
    intro f hfδ
    let E : ℕ → Set Ω := fun k ↦ {ω | 1 / ((k : ℝ) + 1) ≤ f ω}
    have hE_mono : Monotone E := by
      intro j k hjk ω (hω : 1 / ((j : ℝ) + 1) ≤ f ω)
      change 1 / ((k : ℝ) + 1) ≤ f ω
      have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
      linarith
    have hE_union : (⋃ k : ℕ, E k) = {ω | 0 < f ω} := by
      ext ω; simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
      refine ⟨fun ⟨k, hk⟩ ↦ lt_of_lt_of_le (by positivity) hk, fun hpos ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (f ω)⁻¹
      refine ⟨k, ?_⟩
      have hinv : 1 / ((k : ℝ) + 1) < f ω := by
        rw [one_div, inv_lt_comm₀ (by positivity) hpos]; linarith
      exact hinv.le
    have ht_real := tendsto_measureReal_iUnion_atTop (P := P) hE_mono
    rw [hE_union] at ht_real
    exact le_of_tendsto' ht_real fun k ↦ hfδ (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨?_, ?_⟩
  · have hpos_eq : {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} =
        {ω | 0 < M ω - ((∫ ω', M ω' ∂P) + σ * u)} := by ext ω; simp [sub_pos]
    rw [hpos_eq]
    refine hlimit_inv _ fun δ hδ_pos ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hMn_mean_tendsto.eventually
      (Iio_mem_nhds (lt_add_of_pos_right (∫ ω', M ω' ∂P) (half_pos hδ_pos))))
    let B : ℕ → Set Ω := fun k ↦ {ω | (∫ ω', M ω' ∂P) + σ * u + δ / 2 ≤ M_n (N + k) ω}
    have hB_mono : Monotone B := fun _ _ hjk _ hω ↦
      hω.trans (hMn_mono _ (Nat.add_le_add_left hjk N))
    have hsub_union : {ω | δ ≤ M ω - ((∫ ω', M ω' ∂P) + σ * u)} ⊆ ⋃ k : ℕ, B k := by
      intro ω (hω : δ ≤ M ω - ((∫ ω', M ω' ∂P) + σ * u))
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((hMn_tendsto ω).eventually
        (Ioi_mem_nhds (sub_lt_self (M ω) (half_pos hδ_pos))))
      refine Set.mem_iUnion.mpr ⟨K, ?_⟩
      change (∫ ω', M ω' ∂P) + σ * u + δ / 2 ≤ M_n (N + K) ω
      have hle_K := hK (N + K) (Nat.le_add_left K N); linarith
    have hB_le : ∀ k : ℕ, P.real (B k) ≤ Real.exp (-u ^ 2 / 2) := by
      intro k
      have hmean_k : ∫ ω', M_n (N + k) ω' ∂P < (∫ ω', M ω' ∂P) + δ / 2 :=
        hN (N + k) (Nat.le_add_right N k)
      have hsub_k : B k ⊆ {ω | (∫ ω', M_n (N + k) ω' ∂P) + σ * u < M_n (N + k) ω} := by
        intro ω (hω : (∫ ω', M ω' ∂P) + σ * u + δ / 2 ≤ M_n (N + k) ω)
        change (∫ ω', M_n (N + k) ω' ∂P) + σ * u < M_n (N + k) ω
        linarith
      exact (measureReal_mono hsub_k (measure_ne_top P _)).trans (hMn_upper (N + k))
    have ht_real := tendsto_measureReal_iUnion_atTop (P := P) hB_mono
    exact (measureReal_mono hsub_union (measure_ne_top P _)).trans (le_of_tendsto' ht_real hB_le)
  · have hpos_eq : {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} =
        {ω | 0 < ((∫ ω', M ω' ∂P) - σ * u) - M ω} := by ext ω; simp [sub_pos]
    rw [hpos_eq]
    refine hlimit_inv _ fun δ hδ_pos ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hMn_mean_tendsto.eventually
      (Ioi_mem_nhds (sub_lt_self (∫ ω', M ω' ∂P) hδ_pos)))
    have hsub : {ω | δ ≤ ((∫ ω', M ω' ∂P) - σ * u) - M ω} ⊆
        {ω | M_n N ω < (∫ ω', M_n N ω' ∂P) - σ * u} := by
      intro ω (hω : δ ≤ ((∫ ω', M ω' ∂P) - σ * u) - M ω)
      change M_n N ω < (∫ ω', M_n N ω' ∂P) - σ * u
      have hmean_N : (∫ ω', M ω' ∂P) - δ < ∫ ω', M_n N ω' ∂P := hN N le_rfl
      have hle_N := hMn_le N ω; linarith
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (hMn_lower N)

private lemma borell_tis_mean_finset_subset
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} {S : Set T} (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    {F : Finset T} (hF_ne : F.Nonempty) (hF_sub : ↑F ⊆ S)
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2)
    (sgn : ℝ → ℝ) (hsgn_lip : LipschitzWith 1 sgn) (hsgn_zero : sgn 0 = 0) :
    let M : Ω → ℝ := fun ω ↦ F.sup' hF_ne (fun t ↦ sgn (X t ω))
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) := by
  intro M
  have : Nonempty F := hF_ne.to_subtype
  let XF : F → Ω → ℝ := fun t ω ↦ X t.val ω
  have hXF_gauss : IsGaussianProcess XF P := hX_gauss.comp_right Subtype.val
  have hres := borell_tis_mean_finset_general hXF_gauss (fun t ↦ hX_mean t.val (hF_sub t.property))
    Finset.univ_nonempty hσ_nonneg (fun t _ ↦ hσ_bound t.val
        (hF_sub t.property)) sgn hsgn_lip hsgn_zero
  have hM_eq : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun t : F ↦ sgn (XF t ω))) = M := by
    ext ω; exact finset_univ_sup'_subtype F hF_ne (fun t ↦ sgn (X t ω))
  rwa [hM_eq] at hres

private lemma borell_tis_mean_sup_abs_integrable_of_separable
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace T] {X : T → Ω → ℝ} {S : Set T}
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    (hS_ne : S.Nonempty) (hS_sep : TopologicalSpace.SeparableSpace S)
    (hX_bdd : ∀ ω, BddAbove ((fun t ↦ |X t ω|) '' S))
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2) :
    Integrable (fun ω ↦ sSup ((fun t ↦ |X t ω|) '' S)) P := by
  classical
  let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' S)
  obtain ⟨F, hF_ne, hF_sub, hF_prop⟩ := exists_finset_exhaustion_of_separable hS_ne hS_sep
  let M_n : ℕ → Ω → ℝ := fun n ω ↦ (F n).sup' (hF_ne n) (fun t ↦ |X t ω|)
  have hMn_nonneg : ∀ n ω, 0 ≤ M_n n ω := fun n ω ↦
    let ⟨t₀, ht₀⟩ := hF_ne n; (abs_nonneg _).trans (Finset.le_sup' (fun t ↦ |X t ω|) ht₀)
  have hMn_mono : ∀ ω, Monotone (fun n ↦ M_n n ω) :=
    fun ω ↦ (hF_prop (hX_cont ω).abs (hX_bdd ω)).1
  have hMn_le : ∀ n ω, M_n n ω ≤ M ω := fun n ω ↦ (hF_prop (hX_cont ω).abs (hX_bdd ω)).2.1 n
  have hMn_tendsto : ∀ ω, Tendsto (fun n ↦ M_n n ω) atTop (𝓝 (M ω)) :=
    fun ω ↦ (hF_prop (hX_cont ω).abs (hX_bdd ω)).2.2
  have hMn_fin := fun n ↦ borell_tis_mean_finset_subset hX_gauss hX_mean (hF_ne n) (hF_sub n)
    hσ_nonneg hσ_bound abs abs_lipschitzWith abs_zero
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 / 2 : ℝ) < P.real {ω | M ω ≤ (K : ℝ)} := by
    let E : ℕ → Set Ω := fun k ↦ {ω | M ω ≤ (k : ℝ)}
    have hE_union : (⋃ k : ℕ, E k) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, E, Set.mem_ofPred_eq]
      obtain ⟨k, hk⟩ := exists_nat_gt (M ω); exact ⟨k, hk.le⟩
    have hE_mono : Monotone E := fun _ _ hjk _ (hω : M _ ≤ _) ↦
      le_trans hω (Nat.cast_le.mpr hjk)
    have ht_real := tendsto_measureReal_iUnion_atTop (P := P) hE_mono
    change Tendsto (fun k ↦ P.real (E k)) atTop (𝓝 (P.real (⋃ k : ℕ, E k))) at ht_real
    rw [hE_union, probReal_univ] at ht_real
    exact (ht_real.eventually (Ioi_mem_nhds (by norm_num))).exists
  have hmean_bdd : ∀ n : ℕ, ∫ ω, M_n n ω ∂P ≤ (K : ℝ) + σ * 2 := by
    intro n; by_contra hgt; push Not at hgt
    have hsub : {ω | M ω ≤ (K : ℝ)} ⊆ {ω | M_n n ω < (∫ ω', M_n n ω' ∂P) - σ * 2} := by
      intro ω (hω : M ω ≤ (K : ℝ))
      change M_n n ω < (∫ ω', M_n n ω' ∂P) - σ * 2
      have hle_n := hMn_le n ω; linarith
    have hle1 := measureReal_mono hsub (measure_ne_top P _)
    have hle2 : P.real {ω | M_n n ω < (∫ ω', M_n n ω' ∂P) - σ * 2} ≤ Real.exp (-(2 : ℝ) ^ 2 / 2) :=
      (hMn_fin n).2.2 (by norm_num)
    have hexp2 : Real.exp (-(2 : ℝ) ^ 2 / 2) < 1 / 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2) 3
      have hnum : (2 : ℝ) < ∑ i ∈ Finset.range 3, (2 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have h2lt : (2 : ℝ) < Real.exp 2 := lt_of_lt_of_le hnum hsum
      have heq : -(2 : ℝ) ^ 2 / 2 = -2 := by norm_num
      rw [heq, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
    linarith
  have hM_aem : AEStronglyMeasurable M P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hMn_fin n).1.aestronglyMeasurable)
      (Filter.Eventually.of_forall hMn_tendsto)
  refine ⟨hM_aem, ?_⟩
  have hlint := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hMn_fin n).1.aemeasurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun ω _ _ hmn ↦ ENNReal.ofReal_le_ofReal (hMn_mono ω hmn))
    (Filter.Eventually.of_forall fun ω ↦ ENNReal.tendsto_ofReal (hMn_tendsto ω))
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (M ω) ∂P ≤ ENNReal.ofReal ((K : ℝ) + σ * 2) := by
    refine le_of_tendsto' hlint fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hMn_fin n).1
      (Filter.Eventually.of_forall (hMn_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hmean_bdd n)
  have hM_nonneg : ∀ ω, 0 ≤ M ω := fun ω ↦ (hMn_nonneg 0 ω).trans (hMn_le 0 ω)
  have hen : (fun ω ↦ ‖M ω‖ₑ) = fun ω ↦ ENNReal.ofReal (M ω) := by
    ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hM_nonneg ω)]
  rw [HasFiniteIntegral, hen]
  exact hlint_le.trans_lt ENNReal.ofReal_lt_top

private lemma borell_tis_mean_sup_general_of_separable
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace T] {X : T → Ω → ℝ} {S : Set T}
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    (hS_ne : S.Nonempty) (hS_sep : TopologicalSpace.SeparableSpace S)
    (hX_abs_bdd : ∀ ω, BddAbove ((fun t ↦ |X t ω|) '' S))
    (hMabs_int : Integrable (fun ω ↦ sSup ((fun t ↦ |X t ω|) '' S)) P)
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2)
    (sgn : ℝ → ℝ) (hsgn_lip : LipschitzWith 1 sgn) (hsgn_zero : sgn 0 = 0)
    (hX_bdd : ∀ ω, BddAbove ((fun t ↦ sgn (X t ω)) '' S)) :
    let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ sgn (X t ω)) '' S)
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) := by
  classical
  intro M
  obtain ⟨F, hF_ne, hF_sub, hF_prop⟩ := exists_finset_exhaustion_of_separable hS_ne hS_sep
  let M_n : ℕ → Ω → ℝ := fun n ω ↦ (F n).sup' (hF_ne n) (fun t ↦ sgn (X t ω))
  have hMn_mono : ∀ ω, Monotone (fun n ↦ M_n n ω) :=
    fun ω ↦ (hF_prop (hsgn_lip.continuous.comp_continuousOn (hX_cont ω)) (hX_bdd ω)).1
  have hMn_le : ∀ n ω, M_n n ω ≤ M ω :=
    fun n ω ↦ (hF_prop (hsgn_lip.continuous.comp_continuousOn (hX_cont ω)) (hX_bdd ω)).2.1 n
  have hMn_tendsto : ∀ ω, Tendsto (fun n ↦ M_n n ω) atTop (𝓝 (M ω)) :=
    fun ω ↦ (hF_prop (hsgn_lip.continuous.comp_continuousOn (hX_cont ω)) (hX_bdd ω)).2.2
  have hMn_fin := fun n ↦ borell_tis_mean_finset_subset hX_gauss hX_mean (hF_ne n) (hF_sub n)
    hσ_nonneg hσ_bound sgn hsgn_lip hsgn_zero
  have hsgn_abs : ∀ x : ℝ, |sgn x| ≤ |x| := fun x ↦ by
    have h := lipschitzWith_iff_dist_le_mul.mp hsgn_lip x 0
    simpa [Real.dist_eq, hsgn_zero] using h
  have hMn_abs_le : ∀ n ω, |M_n n ω| ≤ sSup ((fun t ↦ |X t ω|) '' S) := by
    intro n ω
    have h1 : |M_n n ω| ≤ (F n).sup' (hF_ne n) (fun t ↦ |X t ω|) := by
      rw [abs_le]; refine ⟨?_, ?_⟩
      · obtain ⟨t₀, ht₀⟩ := hF_ne n
        have hneg : -(F n).sup' (hF_ne n) (fun t ↦ |X t ω|) ≤ sgn (X t₀ ω) := by
          have := (abs_le.mp (hsgn_abs (X t₀ ω))).1
          linarith [Finset.le_sup' (fun t ↦ |X t ω|) ht₀]
        exact hneg.trans (Finset.le_sup' (fun t ↦ sgn (X t ω)) ht₀)
      · exact Finset.sup'_le (hF_ne n) _ fun t ht ↦
          (le_abs_self _).trans ((hsgn_abs _).trans (Finset.le_sup' (fun s ↦ |X s ω|) ht))
    exact h1.trans (Finset.sup'_le (hF_ne n) _ fun t ht ↦
      le_csSup (hX_abs_bdd ω) ⟨t, hF_sub n ht, rfl⟩)
  have hM_aem : AEStronglyMeasurable M P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hMn_fin n).1.aestronglyMeasurable)
      (Filter.Eventually.of_forall hMn_tendsto)
  have hM_int : Integrable M P := by
    refine hMabs_int.mono' hM_aem (Filter.Eventually.of_forall fun ω ↦ ?_)
    have habs : |M ω| ≤ sSup ((fun t ↦ |X t ω|) '' S) :=
      le_of_tendsto' ((continuous_abs.tendsto (M ω)).comp (hMn_tendsto ω))
        (fun n ↦ hMn_abs_le n ω)
    simpa [Real.norm_eq_abs] using habs
  have hMn_mean_tendsto : Tendsto (fun n ↦ ∫ ω, M_n n ω ∂P) atTop (𝓝 (∫ ω, M ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ sSup ((fun t ↦ |X t ω|) '' S))
      (fun n ↦ (hMn_fin n).1.aestronglyMeasurable) hMabs_int
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hMn_abs_le n ω)
      (Filter.Eventually.of_forall hMn_tendsto)
  have hM_tails := fun {u : ℝ} (hu : 0 ≤ u) ↦
    pass_tail_to_limit hMn_mono hMn_le hMn_tendsto hMn_mean_tendsto
      (fun n ↦ (hMn_fin n).2.1 hu) (fun n ↦ (hMn_fin n).2.2 hu)
  exact ⟨hM_int, fun hu ↦ (hM_tails hu).1, fun hu ↦ (hM_tails hu).2⟩

/-- **Borell–TIS concentration around the mean on separable bounded subsets**: let `X : T → Ω → ℝ`
be a centered Gaussian process sample-continuous on a nonempty separable subset `S ⊆ T` with
`Var[X t; P] ≤ σ ^ 2` (`σ ≥ 0`) and `|X · ω| '' S` bounded above for all `ω`. Then
`M ω := sSup ((fun t ↦ |X t ω|) '' S)` is `P`-integrable and satisfies both upper and lower
one-sided Gaussian tail bounds around `𝔼[M]`. -/
theorem IsGaussianProcess.borell_tis_mean_sup_abs_of_separable
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace T] {X : T → Ω → ℝ} {S : Set T}
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    (hS_ne : S.Nonempty) (hS_sep : TopologicalSpace.SeparableSpace S)
    (hX_bdd : ∀ ω, BddAbove ((fun t ↦ |X t ω|) '' S))
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2) :
    let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' S)
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) :=
  let hint := borell_tis_mean_sup_abs_integrable_of_separable hX_gauss hX_mean hX_cont
    hS_ne hS_sep hX_bdd hσ_nonneg hσ_bound
  borell_tis_mean_sup_general_of_separable hX_gauss hX_mean hX_cont hS_ne hS_sep
    hX_bdd hint hσ_nonneg hσ_bound abs abs_lipschitzWith abs_zero hX_bdd

/-- **Borell–TIS concentration around the mean for signed suprema on separable bounded subsets**:
under the hypotheses of `borell_tis_mean_sup_abs_of_separable`,
`M⁺ ω := sSup ((fun t ↦ X t ω) '' S)` is `P`-integrable and satisfies one-sided Gaussian tail
bounds around `𝔼[M⁺]`. -/
theorem IsGaussianProcess.borell_tis_mean_sup_of_separable
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace T] {X : T → Ω → ℝ} {S : Set T}
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    (hS_ne : S.Nonempty) (hS_sep : TopologicalSpace.SeparableSpace S)
    (hX_bdd : ∀ ω, BddAbove ((fun t ↦ |X t ω|) '' S))
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2) :
    let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ X t ω) '' S)
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) := by
  have hint := borell_tis_mean_sup_abs_integrable_of_separable hX_gauss hX_mean hX_cont
    hS_ne hS_sep hX_bdd hσ_nonneg hσ_bound
  have hX_plus_bdd : ∀ ω, BddAbove ((fun t ↦ X t ω) '' S) := fun ω ↦ by
    obtain ⟨B, hB⟩ := hX_bdd ω
    exact ⟨B, by rintro _ ⟨t, htS, rfl⟩; exact (le_abs_self _).trans (hB ⟨t, htS, rfl⟩)⟩
  exact borell_tis_mean_sup_general_of_separable hX_gauss hX_mean hX_cont hS_ne hS_sep
    hX_bdd hint hσ_nonneg hσ_bound id LipschitzWith.id rfl hX_plus_bdd

/-- **Borell–TIS concentration inequality around the mean for sample-continuous Gaussian
processes on compact subsets**: let `X : T → Ω → ℝ` be a centered sample-continuous Gaussian
process on a pseudometric space `T` over a probability space `(Ω, P)`, and let `S ⊆ T` be a
nonempty compact subset with `Var[X t; P] ≤ σ ^ 2` for all `t ∈ S` (`σ ≥ 0`). Then
`M ω := sSup ((fun t ↦ |X t ω|) '' S)` is `P`-integrable and satisfies both upper and lower
one-sided Gaussian tail bounds around `𝔼[M]`. -/
theorem IsGaussianProcess.borell_tis_mean_sup_abs
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace T] {X : T → Ω → ℝ} {S : Set T}
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2) :
    let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' S)
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  exact hX_gauss.borell_tis_mean_sup_abs_of_separable hX_mean hX_cont hS_ne inferInstance
    (fun ω ↦ hS_comp.bddAbove_image (hX_cont ω).abs) hσ_nonneg hσ_bound

/-- Non-strict Borell–TIS mean concentration for `sSup ((fun t ↦ |X t ω|) '' S)` when `0 < σ`. -/
theorem IsGaussianProcess.borell_tis_mean_sup_abs_le
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace T] {X : T → Ω → ℝ} {S : Set T}
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2) :
    let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' S)
    (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u ≤ M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω ≤ (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) :=
  have h := hX_gauss.borell_tis_mean_sup_abs hX_mean hX_cont hS_ne hS_comp hσ_pos.le hσ_bound
  strict_tails_to_le_tails h.1.aemeasurable hσ_pos h.2.1 h.2.2

/-- **Borell–TIS concentration inequality around the mean for signed suprema**: under the
hypotheses of `borell_tis_mean_sup_abs`, `M⁺ ω := sSup ((fun t ↦ X t ω) '' S)` is `P`-integrable
and satisfies one-sided upper and lower Gaussian tail bounds around `𝔼[M⁺]`. -/
theorem IsGaussianProcess.borell_tis_mean_sup
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace T] {X : T → Ω → ℝ} {S : Set T}
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2) :
    let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ X t ω) '' S)
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  exact hX_gauss.borell_tis_mean_sup_of_separable hX_mean hX_cont hS_ne inferInstance
    (fun ω ↦ hS_comp.bddAbove_image (hX_cont ω).abs) hσ_nonneg hσ_bound

/-- Non-strict Borell–TIS mean concentration for signed suprema when `0 < σ`. -/
theorem IsGaussianProcess.borell_tis_mean_sup_le
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace T] {X : T → Ω → ℝ} {S : Set T}
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2) :
    let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ X t ω) '' S)
    (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u ≤ M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω ≤ (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) :=
  have h := hX_gauss.borell_tis_mean_sup hX_mean hX_cont hS_ne hS_comp hσ_pos.le hσ_bound
  strict_tails_to_le_tails h.1.aemeasurable hσ_pos h.2.1 h.2.2

end BorellTISMean

/-! ### 4. Unmarked Base Cases and Variance-Sharpness Witnesses -/

section Witnesses

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    (∫ ω, |Y ω| ∂P) ^ 2 ≤ ∫ ω, Y ω ^ 2 ∂P := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 + 2 * t * (∫ ω, |Y ω| ∂P) + ∫ ω, Y ω ^ 2 ∂P := by
    intro t
    have hpos : 0 ≤ ∫ ω, (t + |Y ω|) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (t + |Y ω|) ^ 2 = t ^ 2 + 2 * t * |Y ω| + Y ω ^ 2 := fun ω ↦ by
      rw [← sq_abs (Y ω)]; ring
    simp_rw [hexp] at hpos
    have hnorm_int : Integrable (fun ω ↦ |Y ω|) P := hY.norm.integrable (by norm_num)
    have h1 : Integrable (fun ω ↦ t ^ 2 + 2 * t * |Y ω|) P :=
      (integrable_const (t ^ 2)).add (hnorm_int.const_mul (2 * t))
    rw [integral_add h1 hY.integrable_sq,
      integral_add (integrable_const (t ^ 2)) (hnorm_int.const_mul (2 * t)),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hpos
    exact hpos
  have hq := hquad (-(∫ ω, |Y ω| ∂P)); nlinarith

/-- **Two-sided strict Gaussian tail bound**: if `X` has centered Gaussian law `gaussianReal 0 v`
with `v ≤ σ ^ 2` (`σ ≥ 0`), then for every `u ≥ 0`,
`P.real {ω | σ * u < |X ω|} ≤ 2 * Real.exp (-u ^ 2 / 2)`. -/
theorem gaussianReal_abs_gt_le_two_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : (v : ℝ) ≤ σ ^ 2)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | σ * u < |X ω|} ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmono : P.real {ω | σ * u < |X ω|} ≤ P.real {ω | σ * u ≤ |X ω|} :=
    measureReal_mono (fun _ (h : _ < _) ↦ le_of_lt h) (measure_ne_top P _)
  rcases eq_or_lt_of_le hσ_nonneg with rfl | hσ_pos
  · have hv0 : v = 0 := NNReal.eq (le_antisymm (by simpa using hσ_bound) v.coe_nonneg)
    subst hv0
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · calc P.real {ω | 0 * 0 < |X ω|}
          ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top P _)
        _ = 1 := probReal_univ
        _ ≤ 2 * Real.exp (-(0 : ℝ) ^ 2 / 2) := by norm_num
    · have hae0 : X =ᵐ[P] 0 :=
        hX.hasSubgaussianMGF_gaussianReal_zero.ae_eq_zero_of_hasSubgaussianMGF_zero
      have hsub : {ω | 0 * u < |X ω|} ⊆ {ω | ¬ X ω = 0} := fun ω (hω : 0 * u < |X ω|) h0 ↦ by
        rw [h0, abs_zero] at hω; norm_num at hω
      have h0 : P.real {ω | 0 * u < |X ω|} = 0 := by
        simp only [Measure.real]
        rw [measure_mono_null hsub (ae_iff.mp hae0), ENNReal.toReal_zero]
      rw [h0]; positivity
  · let Vnn : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hVnn_pos : 0 < (Vnn : ℝ) := sq_pos_of_pos hσ_pos
    have hsubg : HasSubgaussianMGF X Vnn P :=
      { integrable_exp_mul := hX.hasSubgaussianMGF_gaussianReal_zero.integrable_exp_mul
        mgf_le := fun t ↦ (hX.hasSubgaussianMGF_gaussianReal_zero.mgf_le t).trans
          (Real.exp_le_exp.mpr (by
            have hnonneg : 0 ≤ t ^ 2 / 2 := by positivity
            calc (v : ℝ) * t ^ 2 / 2 = (v : ℝ) * (t ^ 2 / 2) := by ring
              _ ≤ (Vnn : ℝ) * (t ^ 2 / 2) := mul_le_mul_of_nonneg_right hσ_bound hnonneg
              _ = (Vnn : ℝ) * t ^ 2 / 2 := by ring)) }
    have hε : 0 ≤ σ * u := mul_nonneg hσ_pos.le hu
    have h1 := hsubg.measure_ge_le hε
    have h2 := hsubg.neg.measure_ge_le hε
    have hunion : {ω | σ * u ≤ |X ω|} ⊆ {ω | σ * u ≤ X ω} ∪ {ω | σ * u ≤ (-X) ω} := by
      intro ω (hω : σ * u ≤ |X ω|)
      rcases le_abs.mp hω with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hexp : -(σ * u) ^ 2 / (2 * (Vnn : ℝ)) = -u ^ 2 / 2 := by
      have hσ_ne : σ ≠ 0 := hσ_pos.ne'
      have hVnn : (Vnn : ℝ) = σ ^ 2 := rfl
      rw [hVnn]; field_simp
    rw [hexp] at h1 h2
    calc P.real {ω | σ * u < |X ω|}
        ≤ P.real {ω | σ * u ≤ |X ω|} := hmono
      _ ≤ P.real ({ω | σ * u ≤ X ω} ∪ {ω | σ * u ≤ (-X) ω}) :=
          measureReal_mono hunion (measure_ne_top P _)
      _ ≤ P.real {ω | σ * u ≤ X ω} + P.real {ω | σ * u ≤ (-X) ω} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-u ^ 2 / 2) + Real.exp (-u ^ 2 / 2) := add_le_add h1 h2
      _ = 2 * Real.exp (-u ^ 2 / 2) := by ring

/-- **Singleton specialization of Borell–TIS mean concentration**: when `S = {t₀}`,
`M ω := sSup ((fun t ↦ |X t ω|) '' {t₀})` reduces to `|X t₀ ω|`, whose expectation satisfies
`0 ≤ 𝔼[M] ≤ σ` and whose upper deviations satisfy
`P.real {ω | 𝔼[M] + σ * u < M ω} ≤ exp (-u^2 / 2)`. -/
theorem singleton_mean_sup_abs_le
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace T] {X : T → Ω → ℝ} (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (t₀ : T)
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ)
    (hσ_bound : Var[X t₀; P] ≤ σ ^ 2)
    {u : ℝ} (hu : 0 ≤ u) :
    let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' ({t₀} : Set T))
    0 ≤ ∫ ω, M ω ∂P ∧
      (∫ ω, M ω ∂P) ≤ σ ∧
      P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2) := by
  intro M
  have hM_eq : M = fun ω ↦ |X t₀ ω| := by ext ω; simp [M]
  have hbt := hX_gauss.borell_tis_mean_sup_abs (fun t _ ↦ hX_mean t)
    (fun _ ↦ continuousOn_singleton _ _) ⟨t₀, Set.mem_singleton t₀⟩
    isCompact_singleton hσ_nonneg
    (fun t ht ↦ by rcases Set.mem_singleton_iff.mp ht with rfl; exact hσ_bound)
  refine ⟨?_, ?_, hbt.2.1 hu⟩
  · rw [hM_eq]; exact integral_nonneg fun _ ↦ abs_nonneg _
  · rw [hM_eq]
    have hvar_eq : ∫ ω, (X t₀ ω) ^ 2 ∂P = Var[X t₀; P] := by
      rw [variance_eq_integral (hX_gauss.aemeasurable t₀), hX_mean t₀]; simp
    have hcs := integral_abs_le_sqrt_integral_sq (hX_gauss.hasGaussianLaw_eval t₀).memLp_two
    have hnonneg : 0 ≤ ∫ ω, |X t₀ ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
    nlinarith

/-- **Variance-bound sharpness counterexample**: on `(ℝ, gaussianReal 0 4)` with `T = Unit`,
`S = Set.univ`, `X := fun _ x ↦ x`, `σ = 1`, and `u = 5`, every hypothesis of
`borell_tis_mean_sup_abs` holds except `Var[X (); gaussianReal 0 4] ≤ σ ^ 2` (since
`Var[X (); gaussianReal 0 4] = 4 > 1 = σ ^ 2`), and the Borell–TIS mean tail inequality fails
strictly. -/
theorem exists_not_borell_tis_of_underestimated_var :
    let P : Measure ℝ := gaussianReal 0 4
    let X : Unit → ℝ → ℝ := fun _ x ↦ x
    let S : Set Unit := Set.univ
    let M : ℝ → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' S)
    IsGaussianProcess X P ∧
      (∀ t ∈ S, ∫ ω, X t ω ∂P = 0) ∧
      (∀ ω, ContinuousOn (fun t ↦ X t ω) S) ∧
      S.Nonempty ∧
      IsCompact S ∧
      Real.exp (-(5 : ℝ) ^ 2 / 2) <
        P.real {ω : ℝ | (∫ ω', M ω' ∂P) + 1 * 5 < M ω} := by
  dsimp only
  have hv4 : (4 : ℝ≥0) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, Set.univ_nonempty, isCompact_univ, ?_⟩
  · refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 4)).map_fun L
  · intro _ _; exact integral_id_gaussianReal
  · intro _; exact continuousOn_const
  · have hM_eq : ∀ ω : ℝ, sSup ((fun _ : Unit ↦ |ω|) '' (Set.univ : Set Unit)) = |ω| := by
      intro ω; have himg : (fun _ : Unit ↦ |ω|) '' (Set.univ : Set Unit) = {|ω|} := by ext y; simp
      rw [himg, csSup_singleton]
    simp_rw [hM_eq]
    have hmean_le : ∫ ω : ℝ, |ω| ∂gaussianReal 0 4 ≤ 2 := by
      have hvar4 : ∫ ω : ℝ, ω ^ 2 ∂gaussianReal 0 4 = 4 := by
        have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 4)
        rw [variance_eq_integral aemeasurable_id] at hv
        simpa [integral_id_gaussianReal] using hv
      have hcs : (∫ ω : ℝ, |ω| ∂gaussianReal 0 4) ^ 2 ≤ ∫ ω : ℝ, ω ^ 2 ∂gaussianReal 0 4 := by
        simpa using integral_abs_le_sqrt_integral_sq
          (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 4)).memLp_two
      nlinarith [integral_nonneg (μ := gaussianReal 0 4) fun ω : ℝ ↦ abs_nonneg ω]
    have hsub : Set.Ioo (7 : ℝ) 8 ⊆
        {ω : ℝ | (∫ ω' : ℝ, |ω'| ∂gaussianReal 0 4) + 1 * 5 < |ω|} := by
      intro x hx
      change (∫ ω' : ℝ, |ω'| ∂gaussianReal 0 4) + 1 * 5 < |x|
      exact lt_of_lt_of_le (by linarith [hx.1]) (le_abs_self x)
    have hmono := measureReal_mono hsub (measure_ne_top (gaussianReal 0 4) _)
    have hpdf_lower : ∀ x ∈ Set.Ioo (7 : ℝ) 8,
        (6 : ℝ)⁻¹ * Real.exp (-8) ≤ gaussianPDFReal 0 4 x := by
      intro x hx; rw [gaussianPDFReal_def]; dsimp only
      have hsqrt_pos : 0 < √(2 * π * ((4 : ℝ≥0) : ℝ)) := by positivity
      have hsqrt_lt : √(2 * π * ((4 : ℝ≥0) : ℝ)) < 6 := by
        rw [Real.sqrt_lt' (by norm_num)]; have hpi := Real.pi_le_four; norm_num at hpi ⊢; linarith
      have hinv_le := (inv_le_inv₀ (by norm_num) hsqrt_pos).mpr hsqrt_lt.le
      have hx_sq : x ^ 2 ≤ 64 := by nlinarith [hx.1, hx.2]
      have hexp_le : Real.exp (-8) ≤ Real.exp (-(x - 0) ^ 2 / (2 * ((4 : ℝ≥0) : ℝ))) := by
        rw [Real.exp_le_exp]; norm_num; linarith
      exact mul_le_mul hinv_le hexp_le (Real.exp_pos _).le (by norm_num)
    have hint_lower : Real.exp (-8) / 6 ≤ (gaussianReal 0 4).real (Set.Ioo 7 8) := by
      rw [Measure.real, gaussianReal_apply_eq_integral 0 hv4,
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 4 x)]
      have hle := setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_gaussianPDFReal 0 4).integrableOn measurableSet_Ioo hpdf_lower
      rw [setIntegral_const, Measure.real, Real.volume_Ioo] at hle; norm_num at hle; linarith
    have hexp_gap : Real.exp (-(5 : ℝ) ^ 2 / 2) < Real.exp (-8) / 6 := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 9 / 2) 4
      have hnum : (6 : ℝ) < ∑ i ∈ Finset.range 4, (9 / 2 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have h6 : (6 : ℝ) < Real.exp (9 / 2) := lt_of_lt_of_le hnum hsum
      have hsplit : Real.exp (-8) = Real.exp (-(5 : ℝ) ^ 2 / 2) * Real.exp (9 / 2) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]; nlinarith [Real.exp_pos (-(5 : ℝ) ^ 2 / 2)]
    exact hexp_gap.trans_le (hint_lower.trans hmono)

end Witnesses

end ProbabilityTheory
