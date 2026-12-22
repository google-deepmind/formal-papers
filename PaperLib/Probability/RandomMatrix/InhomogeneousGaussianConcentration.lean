module

public import PaperLib.Probability.LogSobolev.Gaussian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Finset.Sym
public import Mathlib.Probability.HasLaw

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Inhomogeneous Symmetric Gaussian Random Matrices and Spectral Norm Concentration

This module defines canonical carriers and dispersion parameters for inhomogeneous symmetric
Gaussian random matrices $X_{i,j} = b_{i,j} g_{\{i,j\}}$ indexed by unordered pairs in `Sym2 ι`,
establishes the Euclidean $\sqrt{2}\,\sigma_*$-Lipschitz continuity of the spectral norm and the
resulting sharp sub-Gaussian concentration inequality (A. S. Bandeira and R. van Handel, *Ann.
Probab.* **44**(4) (2016), 2479--2506, Corollary 3.9), provides law-transfer bridges for general
probability spaces and zero-diagonal strict-upper-triangular ensembles, and proves unconditional
low-dimensional base cases together with logarithmic-factor sharpness for diagonal Gaussian
ensembles.

## Main declarations

* `ProbabilityTheory.symmGaussianMeasure`, `ProbabilityTheory.symmGaussianMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureSymmGaussianMeasure`,
  `ProbabilityTheory.hasLaw_eval_symmGaussianMeasure`,
  `ProbabilityTheory.iIndepFun_eval_symmGaussianMeasure`: canonical product standard Gaussian
  probability measure on `Sym2 ι → ℝ` and coordinate independence.
* `ProbabilityTheory.symmGaussianMatrix`, `ProbabilityTheory.symmGaussianMatrix_def`,
  `ProbabilityTheory.symmGaussianMatrix_apply`, `ProbabilityTheory.isSymm_symmGaussianMatrix`,
  `ProbabilityTheory.hasLaw_symmGaussianMatrix_apply`,
  `ProbabilityTheory.hasLaw_symmGaussianMatrix_of_strictUpper`: inhomogeneous Gaussian matrix
  construction, algebraic and symmetry properties, and strict-upper-triangular law identification.
* `ProbabilityTheory.inhomogeneousRowStd`, `ProbabilityTheory.inhomogeneousMaxEntry`: maximum
  row $\ell_2$ standard deviation $\sigma$ and maximum entrywise scale $\sigma_*$.
* `ProbabilityTheory.opNorm_symmGaussianMatrix_le`,
  `ProbabilityTheory.lipschitzWith_opNorm_symmGaussianMatrix`,
  `ProbabilityTheory.integrable_opNorm_symmGaussianMatrix`,
  `ProbabilityTheory.hasSubgaussianMGF_opNorm_symmGaussianMatrix_sub_integral`,
  `ProbabilityTheory.measureReal_opNorm_symmGaussianMatrix_ge_integral_add_le`,
  `ProbabilityTheory.measureReal_abs_opNorm_symmGaussianMatrix_sub_integral_le`,
  `ProbabilityTheory.measureReal_opNorm_symmGaussianMatrix_of_maxEntry_eq_zero`,
  `ProbabilityTheory.integrable_opNorm_of_hasLaw_symmGaussianMatrix`,
  `ProbabilityTheory.integral_opNorm_eq_of_hasLaw_symmGaussianMatrix`,
  `ProbabilityTheory.measureReal_opNorm_ge_le_of_hasLaw_symmGaussianMatrix`: Lipschitz spectral
  norm control, sub-Gaussian concentration, and law-invariance transfer.
* `ProbabilityTheory.integral_opNorm_symmGaussianMatrix_le_of_card_le_one`,
  `ProbabilityTheory.counterexample_symmGaussianMatrix_without_log_factor`: unconditional
  `card ι ≤ 1` spectral norm bound and sharpness of the $\sqrt{\log n}$ factor on `Fin n`.

## References

* Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, arXiv:2604.25535 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator NNReal Sym2 Topology

namespace ProbabilityTheory

/-! ### 1. Product Gaussian Law on Unordered Pairs and Symmetric Matrix Carrier -/

section Ensemble

/-- Product standard Gaussian probability measure `⨂_{e : Sym2 ι} N(0, 1)` on unordered pairs
of `ι`, driving the independent entries of a symmetric Gaussian random matrix. -/
def symmGaussianMeasure (ι : Type*) [Fintype ι] : Measure (Sym2 ι → ℝ) :=
  Measure.pi fun _ : Sym2 ι ↦ gaussianReal 0 1

/-- Definitional unfolding of `symmGaussianMeasure`. -/
theorem symmGaussianMeasure_def (ι : Type*) [Fintype ι] :
    symmGaussianMeasure ι = Measure.pi fun _ : Sym2 ι ↦ gaussianReal 0 1 := by
  rfl

/-- `symmGaussianMeasure ι` is a probability measure for every finite index type `ι`. -/
instance instIsProbabilityMeasureSymmGaussianMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (symmGaussianMeasure ι) := by
  rw [symmGaussianMeasure_def]
  infer_instance

/-- Every unordered-pair coordinate `g ↦ g e` has standard normal law `gaussianReal 0 1` under
`symmGaussianMeasure ι`. -/
theorem hasLaw_eval_symmGaussianMeasure {ι : Type*} [Fintype ι] (e : Sym2 ι) :
    HasLaw (fun g : Sym2 ι → ℝ ↦ g e) (gaussianReal 0 1) (symmGaussianMeasure ι) := by
  rw [symmGaussianMeasure_def]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Sym2 ι ↦ gaussianReal 0 1) e).hasLaw

/-- The unordered-pair coordinate projections `(g ↦ g e)_{e : Sym2 ι}` are mutually independent
under `symmGaussianMeasure ι`. -/
theorem iIndepFun_eval_symmGaussianMeasure (ι : Type*) [Fintype ι] :
    iIndepFun (fun (e : Sym2 ι) (g : Sym2 ι → ℝ) ↦ g e) (symmGaussianMeasure ι) := by
  rw [symmGaussianMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

/-- Inhomogeneous symmetric Gaussian matrix `(symmGaussianMatrix B g)_{i,j} = B_{i,j} g_{s(i,j)}`
associated to an amplitude matrix `B : Matrix ι ι ℝ` and an unordered-pair sample
`g : Sym2 ι → ℝ`. -/
def symmGaussianMatrix {ι : Type*} (B : Matrix ι ι ℝ) (g : Sym2 ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ B i j * g s(i, j)

/-- Definitional unfolding of `symmGaussianMatrix`. -/
theorem symmGaussianMatrix_def {ι : Type*} (B : Matrix ι ι ℝ) (g : Sym2 ι → ℝ) :
    symmGaussianMatrix B g = Matrix.of fun i j ↦ B i j * g s(i, j) := by
  rfl

@[simp]
theorem symmGaussianMatrix_apply {ι : Type*} (B : Matrix ι ι ℝ) (g : Sym2 ι → ℝ) (i j : ι) :
    symmGaussianMatrix B g i j = B i j * g s(i, j) := by
  rfl

/-- When the amplitude matrix `B` is symmetric, every realization `symmGaussianMatrix B g` is
symmetric. -/
theorem isSymm_symmGaussianMatrix {ι : Type*} {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (g : Sym2 ι → ℝ) : (symmGaussianMatrix B g).IsSymm :=
  Matrix.IsSymm.ext_iff.mpr fun i j ↦ by simp [hB.apply i j, Sym2.eq_swap]

@[simp]
theorem symmGaussianMatrix_zero_left {ι : Type*} (g : Sym2 ι → ℝ) :
    symmGaussianMatrix (0 : Matrix ι ι ℝ) g = 0 := by
  ext i j; simp

@[simp]
theorem symmGaussianMatrix_zero_right {ι : Type*} (B : Matrix ι ι ℝ) :
    symmGaussianMatrix B 0 = 0 := by
  ext i j; simp

/-- `symmGaussianMatrix B` is additive in the Gaussian realization `g`. -/
theorem symmGaussianMatrix_add {ι : Type*} (B : Matrix ι ι ℝ) (g₁ g₂ : Sym2 ι → ℝ) :
    symmGaussianMatrix B (g₁ + g₂) = symmGaussianMatrix B g₁ + symmGaussianMatrix B g₂ := by
  ext i j; simp [mul_add]

/-- `symmGaussianMatrix B` preserves differences in `g`. -/
theorem symmGaussianMatrix_sub {ι : Type*} (B : Matrix ι ι ℝ) (g₁ g₂ : Sym2 ι → ℝ) :
    symmGaussianMatrix B (g₁ - g₂) = symmGaussianMatrix B g₁ - symmGaussianMatrix B g₂ := by
  ext i j; simp [mul_sub]

/-- `symmGaussianMatrix B` commutes with negation in `g`. -/
theorem symmGaussianMatrix_neg {ι : Type*} (B : Matrix ι ι ℝ) (g : Sym2 ι → ℝ) :
    symmGaussianMatrix B (-g) = -symmGaussianMatrix B g := by
  ext i j; simp

/-- `symmGaussianMatrix B` is homogeneous under real scalar multiplication in `g`. -/
theorem symmGaussianMatrix_smul {ι : Type*} (B : Matrix ι ι ℝ) (c : ℝ) (g : Sym2 ι → ℝ) :
    symmGaussianMatrix B (c • g) = c • symmGaussianMatrix B g := by
  ext i j; simp [mul_left_comm]

/-- When `B` has zero diagonal, every realization `symmGaussianMatrix B g` has zero diagonal. -/
theorem symmGaussianMatrix_diag_eq_zero {ι : Type*} {B : Matrix ι ι ℝ}
    (hB : ∀ i, B i i = 0) (g : Sym2 ι → ℝ) (i : ι) :
    symmGaussianMatrix B g i i = 0 := by
  simp [hB i]

/-- For the identity amplitude matrix `1`, `symmGaussianMatrix 1 g` is the diagonal matrix with
diagonal entries `i ↦ g s(i, i)`. -/
theorem symmGaussianMatrix_one {ι : Type*} [DecidableEq ι] (g : Sym2 ι → ℝ) :
    symmGaussianMatrix (1 : Matrix ι ι ℝ) g = Matrix.diagonal fun i ↦ g s(i, i) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- `symmGaussianMatrix B` is continuous from `Sym2 ι → ℝ` to `Matrix ι ι ℝ`. -/
@[fun_prop]
theorem continuous_symmGaussianMatrix {ι : Type*} (B : Matrix ι ι ℝ) :
    Continuous (symmGaussianMatrix B) :=
  continuous_matrix fun i j ↦ continuous_const.mul (continuous_apply s(i, j))

/-- `symmGaussianMatrix B` is Borel measurable. -/
@[fun_prop]
theorem measurable_symmGaussianMatrix {ι : Type*} (B : Matrix ι ι ℝ) :
    Measurable (symmGaussianMatrix B) :=
  Measurable.of_eval_matrix _ fun i j ↦ measurable_const.mul (measurable_pi_apply s(i, j))

/-- Under `symmGaussianMeasure ι`, entry `(i, j)` of `symmGaussianMatrix B` has centered Gaussian
law `gaussianReal 0 ⟨(B i j) ^ 2, sq_nonneg _⟩`. -/
theorem hasLaw_symmGaussianMatrix_apply {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (i j : ι) :
    HasLaw (fun g : Sym2 ι → ℝ ↦ symmGaussianMatrix B g i j)
      (gaussianReal 0 ⟨(B i j) ^ 2, sq_nonneg _⟩) (symmGaussianMeasure ι) := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ B i j * x) =
      gaussianReal 0 ⟨(B i j) ^ 2, sq_nonneg _⟩ := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq; simp; rfl
  exact (HasLaw.mk (by fun_prop) hmap).fun_comp (hasLaw_eval_symmGaussianMeasure s(i, j))

private def symmMatrixOfStrictUpper {ι : Type*} [LinearOrder ι]
    (u : {p : ι × ι // p.1 < p.2} → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if hij : i < j then u ⟨(i, j), hij⟩
    else if hji : j < i then u ⟨(j, i), hji⟩
    else 0

private lemma measurable_symmMatrixOfStrictUpper {ι : Type*} [LinearOrder ι] :
    Measurable (symmMatrixOfStrictUpper (ι := ι)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  by_cases hij : i < j
  · simpa [symmMatrixOfStrictUpper, hij] using
      (measurable_pi_apply (⟨(i, j), hij⟩ : {p : ι × ι // p.1 < p.2}))
  · by_cases hji : j < i
    · simpa [symmMatrixOfStrictUpper, hij, hji] using
        (measurable_pi_apply (⟨(j, i), hji⟩ : {p : ι × ι // p.1 < p.2}))
    · simp [symmMatrixOfStrictUpper, hij, hji]

private lemma strictUpperToSym2_injective {ι : Type*} [LinearOrder ι] :
    Function.Injective (fun p : {p : ι × ι // p.1 < p.2} ↦ s(p.val.1, p.val.2)) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (lt_asymm hab hcd)

/-- **Law identification for zero-diagonal symmetric Gaussian matrices.** On any measurable space
`(Ω, P)` and finite linearly ordered index type `ι`, if `W : Ω → Matrix ι ι ℝ` is symmetric with
zero diagonal and mutually independent strict-upper-triangular entries
`W ω i j ~ N(0, B_{i,j}²)` (`i < j`) for a symmetric zero-diagonal matrix `B`, then `W` has law
`(symmGaussianMeasure ι).map (symmGaussianMatrix B)`. -/
theorem hasLaw_symmGaussianMatrix_of_strictUpper {ι : Type*} [Fintype ι] [LinearOrder ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Matrix ι ι ℝ} (hB_symm : B.IsSymm) (hB_diag : ∀ i, B i i = 0)
    {W : Ω → Matrix ι ι ℝ} (hW_symm : ∀ ω, (W ω).IsSymm) (hW_diag : ∀ ω i, W ω i i = 0)
    (hindep : iIndepFun (fun (p : {p : ι × ι // p.1 < p.2}) ω ↦ W ω p.val.1 p.val.2) P)
    (hlaw : ∀ p : {p : ι × ι // p.1 < p.2},
      HasLaw (fun ω ↦ W ω p.val.1 p.val.2)
          (gaussianReal 0 ⟨(B p.val.1 p.val.2) ^ 2, sq_nonneg _⟩) P) :
    HasLaw W ((symmGaussianMeasure ι).map (symmGaussianMatrix B)) P := by
  let U := {p : ι × ι // p.1 < p.2}
  let ν : U → Measure ℝ := fun p ↦ gaussianReal 0 ⟨(B p.val.1 p.val.2) ^ 2, sq_nonneg _⟩
  have hU_W : HasLaw (fun ω (p : U) ↦ W ω p.val.1 p.val.2) (Measure.pi ν) P := hindep.hasLaw_pi hlaw
  have hW_eq : W = fun ω ↦ symmMatrixOfStrictUpper (fun p : U ↦ W ω p.val.1 p.val.2) := by
    funext ω
    refine Matrix.ext fun i j ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [symmMatrixOfStrictUpper, hij]
    · simp [symmMatrixOfStrictUpper, hW_diag ω i]
    · have hnot : ¬ i < j := lt_asymm hji
      simp [symmMatrixOfStrictUpper, hnot, hji, (hW_symm ω).apply j i]
  let emb : U ↪ Sym2 ι := ⟨fun p ↦ s(p.val.1, p.val.2), strictUpperToSym2_injective⟩
  have hindep_G : iIndepFun (fun (p : U) (g : Sym2 ι → ℝ) ↦ B p.val.1 p.val.2 * g (emb p))
      (symmGaussianMeasure ι) := by
    rw [symmGaussianMeasure_def]
    exact ((iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).precomp
      emb.injective).comp (fun p x ↦ B p.val.1 p.val.2 * x) fun _ ↦ by fun_prop
  have hlaw_G : ∀ p : U, HasLaw (fun g : Sym2 ι → ℝ ↦ B p.val.1 p.val.2 * g (emb p))
      (ν p) (symmGaussianMeasure ι) := fun p ↦ hasLaw_symmGaussianMatrix_apply B p.val.1 p.val.2
  have hU_G : HasLaw (fun (g : Sym2 ι → ℝ) (p : U) ↦ B p.val.1 p.val.2 * g (emb p))
      (Measure.pi ν) (symmGaussianMeasure ι) := hindep_G.hasLaw_pi hlaw_G
  have hG_eq : symmGaussianMatrix B =
      fun g ↦ symmMatrixOfStrictUpper (fun p : U ↦ B p.val.1 p.val.2 * g (emb p)) := by
    funext g
    refine Matrix.ext fun i j ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [symmMatrixOfStrictUpper, hij, emb]
    · simp [symmMatrixOfStrictUpper, hB_diag i]
    · have hnot : ¬ i < j := lt_asymm hji
      simp [symmMatrixOfStrictUpper, hnot, hji, emb, hB_symm.apply j i, Sym2.eq_swap]
  have hG_law : HasLaw (symmGaussianMatrix B) ((Measure.pi ν).map symmMatrixOfStrictUpper)
      (symmGaussianMeasure ι) :=
    hG_eq ▸ (hasLaw_map measurable_symmMatrixOfStrictUpper.aemeasurable).fun_comp hU_G
  exact hG_law.map_eq ▸ hW_eq.symm ▸
    (hasLaw_map measurable_symmMatrixOfStrictUpper.aemeasurable).fun_comp hU_W

end Ensemble

/-! ### 2. Row Standard Deviation and Maximum Entry Scale Parameters -/

section Parameters

variable {ι : Type*} [Fintype ι]

/-- Maximum Euclidean row standard deviation `σ = max_i (∑_j B_{i,j}²)^{1/2}` of an inhomogeneous
amplitude matrix `B : Matrix ι ι ℝ`. -/
def inhomogeneousRowStd (B : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt ((Finset.univ.sup fun i : ι ↦ ∑ j : ι, (⟨(B i j) ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `inhomogeneousRowStd`. -/
theorem inhomogeneousRowStd_def (B : Matrix ι ι ℝ) :
    inhomogeneousRowStd B =
      Real.sqrt
        ((Finset.univ.sup fun i : ι ↦ ∑ j : ι, (⟨(B i j) ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by
  rfl

/-- `inhomogeneousRowStd B` is always nonnegative. -/
theorem inhomogeneousRowStd_nonneg (B : Matrix ι ι ℝ) : 0 ≤ inhomogeneousRowStd B :=
  Real.sqrt_nonneg _

@[simp]
theorem inhomogeneousRowStd_of_isEmpty [IsEmpty ι] (B : Matrix ι ι ℝ) :
    inhomogeneousRowStd B = 0 := by
  simp [inhomogeneousRowStd_def]

@[simp]
theorem inhomogeneousRowStd_zero : inhomogeneousRowStd (0 : Matrix ι ι ℝ) = 0 := by
  have hsup : (Finset.univ.sup fun i : ι ↦
      ∑ j : ι, (⟨((0 : Matrix ι ι ℝ) i j) ^ 2, sq_nonneg _⟩ : ℝ≥0)) = 0 := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) zero_le
    refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
    exact NNReal.eq (by simp; rfl)
  calc inhomogeneousRowStd (0 : Matrix ι ι ℝ)
      = Real.sqrt ((0 : ℝ≥0) : ℝ) := congrArg (fun x : ℝ≥0 ↦ Real.sqrt (x : ℝ)) hsup
    _ = 0 := by rw [NNReal.coe_zero, Real.sqrt_zero]

/-- Every row sum of squared entries `∑_j B_{i,j}²` is bounded above by
`inhomogeneousRowStd B ^ 2`. -/
theorem sum_sq_le_inhomogeneousRowStd_sq (B : Matrix ι ι ℝ) (i : ι) :
    ∑ j : ι, (B i j) ^ 2 ≤ inhomogeneousRowStd B ^ 2 := by
  have hle : (∑ j : ι, (⟨(B i j) ^ 2, sq_nonneg _⟩ : ℝ≥0)) ≤
      Finset.univ.sup fun k : ι ↦ ∑ j : ι, (⟨(B k j) ^ 2, sq_nonneg _⟩ : ℝ≥0) :=
    Finset.le_sup (f := fun k : ι ↦ ∑ j : ι, (⟨(B k j) ^ 2, sq_nonneg _⟩ : ℝ≥0))
      (Finset.mem_univ i)
  have h1 : ∑ j : ι, (B i j) ^ 2 =
      NNReal.toReal (∑ j : ι, (⟨(B i j) ^ 2, sq_nonneg _⟩ : ℝ≥0)) :=
    (NNReal.coe_sum Finset.univ fun j : ι ↦ (⟨(B i j) ^ 2, sq_nonneg _⟩ : ℝ≥0)).symm
  exact (h1.trans_le (NNReal.coe_le_coe.mpr hle)).trans_eq
    (Real.sq_sqrt (NNReal.coe_nonneg _)).symm

/-- If every row sum of squares of `B` is at most `M`, then `inhomogeneousRowStd B ≤ √M`. -/
theorem inhomogeneousRowStd_le_sqrt {B : Matrix ι ι ℝ} {M : ℝ}
    (hM : ∀ i, ∑ j : ι, (B i j) ^ 2 ≤ M) :
    inhomogeneousRowStd B ≤ Real.sqrt M := by
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · simp [Real.sqrt_nonneg M]
  · have hM0 : 0 ≤ M := (Finset.sum_nonneg fun j _ ↦ sq_nonneg (B i₀ j)).trans (hM i₀)
    refine Real.sqrt_le_sqrt ?_
    have hsup : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, (⟨(B i j) ^ 2, sq_nonneg _⟩ : ℝ≥0)) ≤
        ⟨M, hM0⟩ := Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp (by
      exact (NNReal.coe_sum Finset.univ fun j : ι ↦
        (⟨(B i j) ^ 2, sq_nonneg _⟩ : ℝ≥0)).trans_le (hM i))
    exact NNReal.coe_le_coe.mpr hsup

/-- `inhomogeneousRowStd B = 0` if and only if `B = 0`. -/
@[simp]
theorem inhomogeneousRowStd_eq_zero_iff {B : Matrix ι ι ℝ} :
    inhomogeneousRowStd B = 0 ↔ B = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hB ↦ hB ▸ inhomogeneousRowStd_zero⟩
  ext i j
  have hrow : ∑ k : ι, (B i k) ^ 2 ≤ 0 := by
    simpa [h0] using sum_sq_le_inhomogeneousRowStd_sq B i
  have hsq : (B i j) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (B i k)) (Finset.mem_univ j)).trans hrow
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

@[simp]
theorem inhomogeneousRowStd_one [DecidableEq ι] [Nonempty ι] :
    inhomogeneousRowStd (1 : Matrix ι ι ℝ) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using inhomogeneousRowStd_le_sqrt (B := (1 : Matrix ι ι ℝ)) (M := 1) fun i ↦ by
      simp [Matrix.one_apply]
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 : (1 : ℝ) ≤ inhomogeneousRowStd (1 : Matrix ι ι ℝ) ^ 2 := by
      simpa [Matrix.one_apply] using sum_sq_le_inhomogeneousRowStd_sq (1 : Matrix ι ι ℝ) i₀
    nlinarith [inhomogeneousRowStd_nonneg (1 : Matrix ι ι ℝ)]

/-- Maximum entrywise magnitude `σ_* = max_{i,j} |B_{i,j}|` of an inhomogeneous amplitude matrix
`B : Matrix ι ι ℝ`. -/
def inhomogeneousMaxEntry (B : Matrix ι ι ℝ) : ℝ :=
  ((Finset.univ.sup fun p : ι × ι ↦ (⟨|B p.1 p.2|, abs_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `inhomogeneousMaxEntry`. -/
theorem inhomogeneousMaxEntry_def (B : Matrix ι ι ℝ) :
    inhomogeneousMaxEntry B =
      ((Finset.univ.sup fun p : ι × ι ↦ (⟨|B p.1 p.2|, abs_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by
  rfl

/-- `inhomogeneousMaxEntry B` is always nonnegative. -/
theorem inhomogeneousMaxEntry_nonneg (B : Matrix ι ι ℝ) : 0 ≤ inhomogeneousMaxEntry B :=
  NNReal.coe_nonneg _

@[simp]
theorem inhomogeneousMaxEntry_of_isEmpty [IsEmpty ι] (B : Matrix ι ι ℝ) :
    inhomogeneousMaxEntry B = 0 := by
  have hsup : (Finset.univ.sup fun p : ι × ι ↦ (⟨|B p.1 p.2|, abs_nonneg _⟩ : ℝ≥0)) = 0 :=
    le_antisymm (Finset.sup_le fun p _ ↦ isEmptyElim p.1) zero_le
  exact (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hsup).trans NNReal.coe_zero

@[simp]
theorem inhomogeneousMaxEntry_zero : inhomogeneousMaxEntry (0 : Matrix ι ι ℝ) = 0 := by
  have hsup : (Finset.univ.sup fun p : ι × ι ↦
      (⟨|(0 : Matrix ι ι ℝ) p.1 p.2|, abs_nonneg _⟩ : ℝ≥0)) = 0 := by
    refine le_antisymm (Finset.sup_le fun p _ ↦ ?_) zero_le
    exact le_of_eq (NNReal.eq (by simp; rfl))
  exact (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hsup).trans NNReal.coe_zero

/-- Every entry of `B` satisfies `|B i j| ≤ inhomogeneousMaxEntry B`. -/
theorem abs_apply_le_inhomogeneousMaxEntry (B : Matrix ι ι ℝ) (i j : ι) :
    |B i j| ≤ inhomogeneousMaxEntry B := by
  rw [inhomogeneousMaxEntry_def]
  have hle : (⟨|B i j|, abs_nonneg _⟩ : ℝ≥0) ≤
      Finset.univ.sup fun p : ι × ι ↦ (⟨|B p.1 p.2|, abs_nonneg _⟩ : ℝ≥0) :=
    Finset.le_sup (f := fun p : ι × ι ↦ (⟨|B p.1 p.2|, abs_nonneg _⟩ : ℝ≥0))
      (Finset.mem_univ (i, j))
  exact NNReal.coe_le_coe.mpr hle

/-- If `0 ≤ M` and `|B i j| ≤ M` for all `i, j`, then `inhomogeneousMaxEntry B ≤ M`. -/
theorem inhomogeneousMaxEntry_le {B : Matrix ι ι ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i j, |B i j| ≤ M) :
    inhomogeneousMaxEntry B ≤ M := by
  rw [inhomogeneousMaxEntry_def]
  have hsup : (Finset.univ.sup fun p : ι × ι ↦ (⟨|B p.1 p.2|, abs_nonneg _⟩ : ℝ≥0)) ≤ ⟨M, hM0⟩ :=
    Finset.sup_le fun p _ ↦ NNReal.coe_le_coe.mp (hM p.1 p.2)
  exact NNReal.coe_le_coe.mpr hsup

/-- `inhomogeneousMaxEntry B = 0` if and only if `B = 0`. -/
@[simp]
theorem inhomogeneousMaxEntry_eq_zero_iff {B : Matrix ι ι ℝ} :
    inhomogeneousMaxEntry B = 0 ↔ B = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hB ↦ hB ▸ inhomogeneousMaxEntry_zero⟩
  ext i j
  have habs : |B i j| ≤ 0 := by simpa [h0] using abs_apply_le_inhomogeneousMaxEntry B i j
  exact abs_nonpos_iff.mp habs

/-- `inhomogeneousMaxEntry B` never exceeds `inhomogeneousRowStd B`. -/
theorem inhomogeneousMaxEntry_le_inhomogeneousRowStd (B : Matrix ι ι ℝ) :
    inhomogeneousMaxEntry B ≤ inhomogeneousRowStd B := by
  refine inhomogeneousMaxEntry_le (inhomogeneousRowStd_nonneg B) fun i j ↦ ?_
  have hsq : |B i j| ^ 2 ≤ inhomogeneousRowStd B ^ 2 := by
    rw [sq_abs]
    exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg (B i k)) (Finset.mem_univ j)).trans
      (sum_sq_le_inhomogeneousRowStd_sq B i)
  exact (sq_le_sq₀ (abs_nonneg _) (inhomogeneousRowStd_nonneg B)).mp hsq

@[simp]
theorem inhomogeneousMaxEntry_one [DecidableEq ι] [Nonempty ι] :
    inhomogeneousMaxEntry (1 : Matrix ι ι ℝ) = 1 := by
  refine le_antisymm ?_ ?_
  · refine inhomogeneousMaxEntry_le zero_le_one fun i j ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · have h11 : (1 : Matrix ι ι ℝ) i i = 1 := Matrix.one_apply_eq i
      rw [h11, abs_one]
    · have h10 : (1 : Matrix ι ι ℝ) i j = 0 := Matrix.one_apply_ne hij
      rw [h10, abs_zero]
      exact zero_le_one
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 := abs_apply_le_inhomogeneousMaxEntry (1 : Matrix ι ι ℝ) i₀ i₀
    have h11 : (1 : Matrix ι ι ℝ) i₀ i₀ = 1 := Matrix.one_apply_eq i₀
    rwa [h11, abs_one] at h1

end Parameters

/-! ### 3. Euclidean Lipschitz Continuity and Sub-Gaussian Spectral Norm Concentration -/

section Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma l2_opNorm_le_sqrt_sum_sq (M : Matrix ι ι ℝ) :
    ‖M‖ ≤ Real.sqrt (∑ i : ι, ∑ j : ι, (M i j) ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  set F : ℝ := Real.sqrt (∑ i : ι, ∑ j : ι, (M i j) ^ 2)
  refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M).opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  have hnorm_lhs : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M x‖ ^ 2 =
      ∑ i : ι, (∑ j : ι, M i j * x j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hnorm_x : ∑ j : ι, (x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp
  have hF_sq : F ^ 2 = ∑ i : ι, ∑ j : ι, (M i j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j))
  rw [hnorm_lhs, mul_pow, hF_sq, ← hnorm_x, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)

omit [DecidableEq ι] in
private lemma sum_sym2_sq_le_two_mul_sum (d : Sym2 ι → ℝ) :
    ∑ i : ι, ∑ j : ι, (d s(i, j)) ^ 2 ≤ 2 * ∑ e : Sym2 ι, (d e) ^ 2 := by
  classical
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun p : ι × ι ↦ s(p.1, p.2)) (fun _ _ ↦ Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hsub : (Finset.univ.filter fun p : ι × ι ↦ s(p.1, p.2) = s(a, b)) ⊆
        ({(a, b), (b, a)} : Finset (ι × ι)) := fun ⟨x, y⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact hp
    have hcard : (Finset.univ.filter fun p : ι × ι ↦ s(p.1, p.2) = s(a, b)).card ≤ 2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    have hcongr : ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ s(p.1, p.2) = s(a, b)),
        (d s(p.1, p.2)) ^ 2 =
        ((Finset.univ.filter fun p : ι × ι ↦ s(p.1, p.2) = s(a, b)).card : ℝ) *
          (d s(a, b)) ^ 2 := by
      calc ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ s(p.1, p.2) = s(a, b)), (d s(p.1, p.2)) ^ 2
          = ∑ _p ∈ Finset.univ.filter (fun p : ι × ι ↦ s(p.1, p.2) = s(a, b)), (d s(a, b)) ^ 2 :=
            Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by simp
    rw [hcongr]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-- **Euclidean norm bound on `symmGaussianMatrix B g`.** For every amplitude matrix
`B : Matrix ι ι ℝ` and realization `g : Sym2 ι → ℝ`,
`‖symmGaussianMatrix B g‖ ≤ √2 * inhomogeneousMaxEntry B * ‖g‖₂`. -/
theorem opNorm_symmGaussianMatrix_le (B : Matrix ι ι ℝ) (g : Sym2 ι → ℝ) :
    ‖symmGaussianMatrix B g‖ ≤
      Real.sqrt 2 * inhomogeneousMaxEntry B * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Sym2 ι))‖ := by
  have hnorm_g : ∑ e : Sym2 ι, (g e) ^ 2 =
      ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Sym2 ι))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp
  have hsq : ∑ i : ι, ∑ j : ι, (symmGaussianMatrix B g i j) ^ 2 ≤
      (Real.sqrt 2 * inhomogeneousMaxEntry B *
        ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Sym2 ι))‖) ^ 2 := by
    calc ∑ i : ι, ∑ j : ι, (symmGaussianMatrix B g i j) ^ 2
        = ∑ i : ι, ∑ j : ι, (B i j) ^ 2 * (g s(i, j)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [mul_pow]
      _ ≤ ∑ i : ι, ∑ j : ι, inhomogeneousMaxEntry B ^ 2 * (g s(i, j)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_inhomogeneousMaxEntry B i j) 2
      _ = inhomogeneousMaxEntry B ^ 2 * ∑ i : ι, ∑ j : ι, (g s(i, j)) ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ inhomogeneousMaxEntry B ^ 2 * (2 * ∑ e : Sym2 ι, (g e) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_sym2_sq_le_two_mul_sum g) (sq_nonneg _)
      _ = (Real.sqrt 2 * inhomogeneousMaxEntry B *
            ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Sym2 ι))‖) ^ 2 := by
          rw [hnorm_g, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
          ring
  refine (l2_opNorm_le_sqrt_sum_sq (symmGaussianMatrix B g)).trans ?_
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (inhomogeneousMaxEntry_nonneg B))
      (norm_nonneg _)))

/-- **Euclidean Lipschitz property of the spectral norm.** For every `B : Matrix ι ι ℝ`, the map
`g ↦ ‖symmGaussianMatrix B g‖` is `(√2 * inhomogeneousMaxEntry B)`-Lipschitz with respect to the
Euclidean `ℓ₂` metric on `Sym2 ι → ℝ`. -/
theorem lipschitzWith_opNorm_symmGaussianMatrix (B : Matrix ι ι ℝ) :
    LipschitzWith
      ⟨Real.sqrt 2 * inhomogeneousMaxEntry B,
        mul_nonneg (Real.sqrt_nonneg 2) (inhomogeneousMaxEntry_nonneg B)⟩
      (fun g : EuclideanSpace ℝ (Sym2 ι) ↦ ‖symmGaussianMatrix B g.ofLp‖) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  calc |‖symmGaussianMatrix B g₁.ofLp‖ - ‖symmGaussianMatrix B g₂.ofLp‖|
      ≤ ‖symmGaussianMatrix B g₁.ofLp - symmGaussianMatrix B g₂.ofLp‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖symmGaussianMatrix B (g₁.ofLp - g₂.ofLp)‖ := by rw [← symmGaussianMatrix_sub]
    _ ≤ Real.sqrt 2 * inhomogeneousMaxEntry B *
          ‖(WithLp.toLp 2 (g₁.ofLp - g₂.ofLp) : EuclideanSpace ℝ (Sym2 ι))‖ :=
        opNorm_symmGaussianMatrix_le B (g₁.ofLp - g₂.ofLp)
    _ = ↑(⟨Real.sqrt 2 * inhomogeneousMaxEntry B,
          mul_nonneg (Real.sqrt_nonneg 2) (inhomogeneousMaxEntry_nonneg B)⟩ : ℝ≥0) *
          ‖g₁ - g₂‖ := rfl

/-- The spectral norm `g ↦ ‖symmGaussianMatrix B g‖` is integrable under `symmGaussianMeasure ι`. -/
theorem integrable_opNorm_symmGaussianMatrix (B : Matrix ι ι ℝ) :
    Integrable (fun g ↦ ‖symmGaussianMatrix B g‖) (symmGaussianMeasure ι) := by
  have hfin_int : ∀ s : Finset (Sym2 ι),
      Integrable (fun g : Sym2 ι → ℝ ↦ ∑ e ∈ s, |g e|) (symmGaussianMeasure ι) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact ((hasLaw_eval_symmGaussianMeasure a).integrable_fun_comp
        (integrable_abs_gaussianReal 0 1)).add ih
  have hsum_int : Integrable
      (fun g : Sym2 ι → ℝ ↦ (Real.sqrt 2 * inhomogeneousMaxEntry B) * ∑ e : Sym2 ι, |g e|)
      (symmGaussianMeasure ι) :=
    (hfin_int Finset.univ).const_mul _
  refine hsum_int.mono' (continuous_symmGaussianMatrix B).norm.aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (opNorm_symmGaussianMatrix_le B g).trans
    (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Real.sqrt_nonneg 2) (inhomogeneousMaxEntry_nonneg B)))
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun e _ ↦ abs_nonneg (g e))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun e _ ↦ abs_nonneg (g e)

/-- **Centered sub-Gaussian MGF of the inhomogeneous Gaussian spectral norm.** Under
`symmGaussianMeasure ι`, `g ↦ ‖symmGaussianMatrix B g‖ - 𝔼[‖symmGaussianMatrix B‖]` has
sub-Gaussian MGF with variance proxy `2 * inhomogeneousMaxEntry B ^ 2`. -/
theorem hasSubgaussianMGF_opNorm_symmGaussianMatrix_sub_integral (B : Matrix ι ι ℝ) :
    HasSubgaussianMGF
      (fun g ↦ ‖symmGaussianMatrix B g‖ -
        ∫ g', ‖symmGaussianMatrix B g'‖ ∂symmGaussianMeasure ι)
      (2 * ⟨inhomogeneousMaxEntry B, inhomogeneousMaxEntry_nonneg B⟩ ^ 2)
      (symmGaussianMeasure ι) := by
  set K : ℝ≥0 := ⟨Real.sqrt 2 * inhomogeneousMaxEntry B,
    mul_nonneg (Real.sqrt_nonneg 2) (inhomogeneousMaxEntry_nonneg B)⟩
  set K₀ : ℝ≥0 := ⟨inhomogeneousMaxEntry B, inhomogeneousMaxEntry_nonneg B⟩
  have hsub : HasSubgaussianMGF
      (fun g ↦ ‖symmGaussianMatrix B g‖ -
        ∫ g', ‖symmGaussianMatrix B g'‖ ∂Measure.pi fun _ : Sym2 ι ↦ gaussianReal 0 1)
      (K ^ 2) (Measure.pi fun _ : Sym2 ι ↦ gaussianReal 0 1) :=
    hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith
      (f := fun g : Sym2 ι → ℝ ↦ ‖symmGaussianMatrix B g‖)
      (lipschitzWith_opNorm_symmGaussianMatrix B)
  have hK : (K : ℝ) = Real.sqrt 2 * inhomogeneousMaxEntry B := rfl
  have hK0 : (K₀ : ℝ) = inhomogeneousMaxEntry B := rfl
  have hv : K ^ 2 = 2 * K₀ ^ 2 := NNReal.eq (by
    rw [NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, hK, hK0, mul_pow,
      Real.sq_sqrt zero_le_two])
  rwa [hv, ← symmGaussianMeasure_def] at hsub

/-- **Gaussian spectral norm concentration** (A. S. Bandeira and R. van Handel, *Ann. Probab.*
**44**(4) (2016), 2479--2506, Corollary 3.9). For every `B : Matrix ι ι ℝ` and `0 ≤ s`,
`ℙ(‖X‖ ≥ 𝔼[‖X‖] + s) ≤ exp (-s² / (4 * inhomogeneousMaxEntry B ^ 2))`. -/
theorem measureReal_opNorm_symmGaussianMatrix_ge_integral_add_le (B : Matrix ι ι ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    (symmGaussianMeasure ι).real
        {g | ∫ g', ‖symmGaussianMatrix B g'‖ ∂symmGaussianMeasure ι + s ≤
          ‖symmGaussianMatrix B g‖} ≤
      Real.exp (-s ^ 2 / (4 * inhomogeneousMaxEntry B ^ 2)) := by
  set K : ℝ≥0 := ⟨Real.sqrt 2 * inhomogeneousMaxEntry B,
    mul_nonneg (Real.sqrt_nonneg 2) (inhomogeneousMaxEntry_nonneg B)⟩
  have htail : (Measure.pi fun _ : Sym2 ι ↦ gaussianReal 0 1).real
      {g | s ≤ ‖symmGaussianMatrix B g‖ -
        ∫ g', ‖symmGaussianMatrix B g'‖ ∂Measure.pi fun _ : Sym2 ι ↦ gaussianReal 0 1} ≤
      Real.exp (-s ^ 2 / (2 * (K : ℝ) ^ 2)) :=
    measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
      (f := fun g : Sym2 ι → ℝ ↦ ‖symmGaussianMatrix B g‖)
      (lipschitzWith_opNorm_symmGaussianMatrix B) hs
  rw [← symmGaussianMeasure_def] at htail
  have hset : {g | ∫ g', ‖symmGaussianMatrix B g'‖ ∂symmGaussianMeasure ι + s ≤
      ‖symmGaussianMatrix B g‖} =
      {g | s ≤ ‖symmGaussianMatrix B g‖ -
        ∫ g', ‖symmGaussianMatrix B g'‖ ∂symmGaussianMeasure ι} := by
    ext g; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  refine htail.trans_eq (congrArg Real.exp ?_)
  have hK : (K : ℝ) = Real.sqrt 2 * inhomogeneousMaxEntry B := rfl
  rw [hK, mul_pow, Real.sq_sqrt zero_le_two]
  ring

/-- **Two-sided Gaussian spectral norm concentration.** For every `B : Matrix ι ι ℝ` and `0 ≤ s`,
`ℙ(|‖X‖ - 𝔼[‖X‖]| ≥ s) ≤ 2 * exp (-s² / (4 * inhomogeneousMaxEntry B ^ 2))`. -/
theorem measureReal_abs_opNorm_symmGaussianMatrix_sub_integral_le (B : Matrix ι ι ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    (symmGaussianMeasure ι).real
        {g | s ≤ |‖symmGaussianMatrix B g‖ -
          ∫ g', ‖symmGaussianMatrix B g'‖ ∂symmGaussianMeasure ι|} ≤
      2 * Real.exp (-s ^ 2 / (4 * inhomogeneousMaxEntry B ^ 2)) := by
  set K : ℝ≥0 := ⟨Real.sqrt 2 * inhomogeneousMaxEntry B,
    mul_nonneg (Real.sqrt_nonneg 2) (inhomogeneousMaxEntry_nonneg B)⟩
  have htail : (Measure.pi fun _ : Sym2 ι ↦ gaussianReal 0 1).real
      {g | s ≤ |‖symmGaussianMatrix B g‖ -
        ∫ g', ‖symmGaussianMatrix B g'‖ ∂Measure.pi fun _ : Sym2 ι ↦ gaussianReal 0 1|} ≤
      2 * Real.exp (-s ^ 2 / (2 * (K : ℝ) ^ 2)) :=
    measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith
      (f := fun g : Sym2 ι → ℝ ↦ ‖symmGaussianMatrix B g‖)
      (lipschitzWith_opNorm_symmGaussianMatrix B) hs
  rw [← symmGaussianMeasure_def] at htail
  refine htail.trans_eq (congrArg (2 * Real.exp ·) ?_)
  have hK : (K : ℝ) = Real.sqrt 2 * inhomogeneousMaxEntry B := rfl
  rw [hK, mul_pow, Real.sq_sqrt zero_le_two]
  ring

/-- Degenerate zero-scale case: when `inhomogeneousMaxEntry B = 0` and `0 < s`, the upper tail
`{g | s ≤ ‖symmGaussianMatrix B g‖}` is empty and hence has probability `0`. -/
theorem measureReal_opNorm_symmGaussianMatrix_of_maxEntry_eq_zero {B : Matrix ι ι ℝ}
    (hB : inhomogeneousMaxEntry B = 0) {s : ℝ} (hs : 0 < s) :
    (symmGaussianMeasure ι).real {g | s ≤ ‖symmGaussianMatrix B g‖} = 0 := by
  rw [inhomogeneousMaxEntry_eq_zero_iff.mp hB]
  have hempty : ({g : Sym2 ι → ℝ | s ≤ ‖symmGaussianMatrix (0 : Matrix ι ι ℝ) g‖}) = ∅ := by
    ext g
    simp [not_le.mpr hs]
  rw [hempty, measureReal_empty]

/-- If `W : Ω → Matrix ι ι ℝ` has law `(symmGaussianMeasure ι).map (symmGaussianMatrix B)` under
`P`, then `ω ↦ ‖W ω‖` is `P`-integrable. -/
theorem integrable_opNorm_of_hasLaw_symmGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Matrix ι ι ℝ} {W : Ω → Matrix ι ι ℝ}
    (hW : HasLaw W ((symmGaussianMeasure ι).map (symmGaussianMatrix B)) P) :
    Integrable (fun ω ↦ ‖W ω‖) P := by
  refine hW.integrable_fun_comp ?_
  rw [integrable_map_measure continuous_norm.aestronglyMeasurable
    (measurable_symmGaussianMatrix B).aemeasurable]
  exact integrable_opNorm_symmGaussianMatrix B

/-- If `W : Ω → Matrix ι ι ℝ` has law `(symmGaussianMeasure ι).map (symmGaussianMatrix B)` under
`P`, then `𝔼_P[‖W‖] = ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure ι`. -/
theorem integral_opNorm_eq_of_hasLaw_symmGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Matrix ι ι ℝ} {W : Ω → Matrix ι ι ℝ}
    (hW : HasLaw W ((symmGaussianMeasure ι).map (symmGaussianMatrix B)) P) :
    ∫ ω, ‖W ω‖ ∂P = ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure ι := by
  calc ∫ ω, ‖W ω‖ ∂P
      = ∫ M, ‖M‖ ∂((symmGaussianMeasure ι).map (symmGaussianMatrix B)) :=
        hW.integral_comp (f := fun M : Matrix ι ι ℝ ↦ ‖M‖) continuous_norm.aestronglyMeasurable
    _ = ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure ι :=
        integral_map (measurable_symmGaussianMatrix B).aemeasurable
          continuous_norm.aestronglyMeasurable

/-- Law-invariant upper tail concentration for any random matrix `W : Ω → Matrix ι ι ℝ` with law
`(symmGaussianMeasure ι).map (symmGaussianMatrix B)`. -/
theorem measureReal_opNorm_ge_le_of_hasLaw_symmGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Matrix ι ι ℝ} {W : Ω → Matrix ι ι ℝ}
    (hW : HasLaw W ((symmGaussianMeasure ι).map (symmGaussianMatrix B)) P)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | ∫ ω', ‖W ω'‖ ∂P + s ≤ ‖W ω‖} ≤
      Real.exp (-s ^ 2 / (4 * inhomogeneousMaxEntry B ^ 2)) := by
  have hm : MeasurableSet
      {M : Matrix ι ι ℝ | ∫ g', ‖symmGaussianMatrix B g'‖ ∂symmGaussianMeasure ι + s ≤ ‖M‖} :=
    measurableSet_Ici.preimage continuous_norm.measurable
  have hG : HasLaw (symmGaussianMatrix B) ((symmGaussianMeasure ι).map (symmGaussianMatrix B))
      (symmGaussianMeasure ι) :=
    hasLaw_map (measurable_symmGaussianMatrix B).aemeasurable
  rw [integral_opNorm_eq_of_hasLaw_symmGaussianMatrix hW,
    hW.measureReal_eq (p := fun M : Matrix ι ι ℝ ↦
      ∫ g', ‖symmGaussianMatrix B g'‖ ∂symmGaussianMeasure ι + s ≤ ‖M‖) hm,
    ← hG.measureReal_eq (p := fun M : Matrix ι ι ℝ ↦
      ∫ g', ‖symmGaussianMatrix B g'‖ ∂symmGaussianMeasure ι + s ≤ ‖M‖) hm]
  exact measureReal_opNorm_symmGaussianMatrix_ge_integral_add_le B hs

end Concentration

/-! ### 4. Low-Dimensional Base Case and Logarithmic-Factor Sharpness -/

section BaseCaseAndSharpness

/-- **Unconditional low-dimensional base case (`card ι ≤ 1`).** Whenever `Fintype.card ι ≤ 1`
(so every `B : Matrix ι ι ℝ` is automatically symmetric) and `0 < ε`, the Bandeira--van Handel
expected spectral norm inequality holds unconditionally. -/
theorem integral_opNorm_symmGaussianMatrix_le_of_card_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hcard : Fintype.card ι ≤ 1) (B : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure ι ≤
      (1 + ε) * (2 * inhomogeneousRowStd B +
        (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
          Real.sqrt (Real.log (Fintype.card ι : ℝ))) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero : ∀ g : Sym2 ι → ℝ, ‖symmGaussianMatrix B g‖ = 0 := fun g ↦ by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact ContinuousLinearMap.opNorm_subsingleton _
    simp [hzero]
  · have : Nonempty ι := hNonempty
    obtain ⟨i₀⟩ := hNonempty
    have hcard1 : Fintype.card ι = 1 := le_antisymm hcard Fintype.card_pos
    have huniq : ∀ j : ι, j = i₀ := fun j ↦
      Fintype.card_le_one_iff.mp hcard j i₀
    have hdiag (g : Sym2 ι → ℝ) :
        symmGaussianMatrix B g = Matrix.diagonal fun _i ↦ B i₀ i₀ * g s(i₀, i₀) := by
      ext i j
      rw [huniq i, huniq j]
      simp
    have hnorm (g : Sym2 ι → ℝ) :
        ‖symmGaussianMatrix B g‖ = |B i₀ i₀| * |g s(i₀, i₀)| := by
      rw [hdiag g, Matrix.l2_opNorm_diagonal]
      have hpi : ‖(fun _i : ι ↦ B i₀ i₀ * g s(i₀, i₀))‖ = |B i₀ i₀ * g s(i₀, i₀)| := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun _ ↦ by simp) ?_
        have hle := norm_le_pi_norm (fun _i : ι ↦ B i₀ i₀ * g s(i₀, i₀)) i₀
        simpa only [Real.norm_eq_abs] using hle
      rw [hpi, abs_mul]
    have hint_abs : ∫ g, |g s(i₀, i₀)| ∂symmGaussianMeasure ι ≤ 1 := by
      have hlaw := hasLaw_eval_symmGaussianMeasure (ι := ι) s(i₀, i₀)
      have heq : ∫ g, |g s(i₀, i₀)| ∂symmGaussianMeasure ι =
          ∫ x : ℝ, |x| ∂gaussianReal 0 1 :=
        hlaw.integral_comp (f := fun x : ℝ ↦ |x|) continuous_abs.aestronglyMeasurable
      rw [heq, integral_abs_gaussianReal 1, NNReal.coe_one, mul_one, Real.sqrt_le_one]
      exact div_le_one_of_le₀ Real.two_le_pi Real.pi_pos.le
    have hstd : |B i₀ i₀| ≤ inhomogeneousRowStd B :=
      (abs_apply_le_inhomogeneousMaxEntry B i₀ i₀).trans
        (inhomogeneousMaxEntry_le_inhomogeneousRowStd B)
    have hrhs_nonneg : 0 ≤ (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
        Real.sqrt (Real.log (Fintype.card ι : ℝ)) := by
      rw [hcard1]; simp
    calc ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure ι
        = |B i₀ i₀| * ∫ g, |g s(i₀, i₀)| ∂symmGaussianMeasure ι := by
          simp_rw [hnorm, integral_const_mul]
      _ ≤ |B i₀ i₀| * 1 := mul_le_mul_of_nonneg_left hint_abs (abs_nonneg _)
      _ ≤ inhomogeneousRowStd B := by linarith
      _ ≤ (1 + ε) * (2 * inhomogeneousRowStd B +
            (6 / Real.sqrt (Real.log (1 + ε))) * inhomogeneousMaxEntry B *
              Real.sqrt (Real.log (Fintype.card ι : ℝ))) := by
          nlinarith [inhomogeneousRowStd_nonneg B]

private lemma gaussianReal_zero_one_Icc_lt_one (M : ℝ) (hM : 0 ≤ M) :
    (gaussianReal 0 1).real (Icc (-M) M) < 1 := by
  have hpdf_pos : ∀ x ∈ Icc (M + 1) (M + 2), 0 < gaussianPDFReal 0 1 x := fun x _ ↦ by
    rw [gaussianPDFReal_def]
    positivity
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hpos_int : 0 < ∫ x in Icc (M + 1) (M + 2), gaussianPDFReal 0 1 x := by
    have hmin : ∀ x ∈ Icc (M + 1) (M + 2),
        gaussianPDFReal 0 1 (M + 2) ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : x ^ 2 ≤ (M + 2) ^ 2 := by nlinarith [hx.1, hx.2]
      linarith
    have hconst : ∫ _x in Icc (M + 1) (M + 2), gaussianPDFReal 0 1 (M + 2) =
        gaussianPDFReal 0 1 (M + 2) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : M + 1 ≤ M + 2),
        show M + 2 - (M + 1) = 1 by ring, one_smul]
    calc (0 : ℝ) < gaussianPDFReal 0 1 (M + 2) := hpdf_pos (M + 2) ⟨by linarith, le_rfl⟩
      _ = ∫ _x in Icc (M + 1) (M + 2), gaussianPDFReal 0 1 (M + 2) := hconst.symm
      _ ≤ ∫ x in Icc (M + 1) (M + 2), gaussianPDFReal 0 1 x :=
            setIntegral_mono_on (integrableOn_const (by simp))
              hcont.integrableOn_Icc measurableSet_Icc hmin
  have htail_pos : 0 < (gaussianReal 0 1).real (Icc (M + 1) (M + 2)) := by
    rw [measureReal_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Icc]
    simp_rw [gaussianPDF_def]
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x), ENNReal.toReal_ofReal hpos_int.le]
    exact hpos_int
  have hdisj : Disjoint (Icc (-M) M) (Icc (M + 1) (M + 2)) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
  have hunion : (gaussianReal 0 1).real (Icc (-M) M) +
      (gaussianReal 0 1).real (Icc (M + 1) (M + 2)) ≤ 1 := by
    rw [← measureReal_union hdisj measurableSet_Icc]
    exact measureReal_le_one
  linarith

/-- **Sharpness of the dimensional logarithmic factor.** No dimension-free multiple of
`inhomogeneousRowStd B` (nor of `inhomogeneousMaxEntry B`) can bound the expected spectral norm of
an inhomogeneous symmetric Gaussian matrix: for every `C : ℝ`, there exist `n ≥ 2` and a symmetric
matrix `B : Matrix (Fin n) (Fin n) ℝ` (namely `B = 1`) with `inhomogeneousRowStd B = 1` and
`inhomogeneousMaxEntry B = 1` such that `C * inhomogeneousRowStd B < 𝔼[‖symmGaussianMatrix B‖]`. -/
theorem counterexample_symmGaussianMatrix_without_log_factor (C : ℝ) :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      2 ≤ n ∧ B.IsSymm ∧ inhomogeneousRowStd B = 1 ∧ inhomogeneousMaxEntry B = 1 ∧
        C * inhomogeneousRowStd B <
          ∫ g, ‖symmGaussianMatrix B g‖ ∂symmGaussianMeasure (Fin n) := by
  let M : ℝ := 2 * max C 0 + 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set p : ℝ := (gaussianReal 0 1).real (Icc (-M) M)
  have hp_nonneg : 0 ≤ p := measureReal_nonneg
  have hp_lt : p < 1 := gaussianReal_zero_one_Icc_lt_one M hM_pos.le
  have htend : Tendsto (fun n : ℕ ↦ p ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp_nonneg hp_lt
  obtain ⟨N, hN⟩ :=
    (htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists_forall_of_atTop
  let n : ℕ := max N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have hpn : p ^ n < 1 / 2 := hN n (le_max_left N 2)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨n, 1, hn2, Matrix.isSymm_one, inhomogeneousRowStd_one, inhomogeneousMaxEntry_one, ?_⟩
  rw [inhomogeneousRowStd_one, mul_one]
  let μ := symmGaussianMeasure (Fin n)
  let S : Set (Sym2 (Fin n) → ℝ) := {g | ∀ i : Fin n, |g s(i, i)| ≤ M}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ⋂ i : Fin n, (fun g : Sym2 (Fin n) → ℝ ↦ |g s(i, i)|) ⁻¹' Iic M := by
      ext g; simp [S]
    rw [hS_eq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage
      (continuous_abs.comp (continuous_apply s(i, i))).measurable
  have hS_prob : μ.real S = p ^ n := by
    let emb : Fin n ↪ Sym2 (Fin n) := ⟨Sym2.diag, Sym2.diag_injective⟩
    have hmp := measurePreserving_pi_comp_embedding
      (fun _ : Sym2 (Fin n) ↦ gaussianReal 0 1) emb
    have hpre : S = (fun (g : Sym2 (Fin n) → ℝ) (i : Fin n) ↦ g (emb i)) ⁻¹'
        Set.univ.pi (fun _ : Fin n ↦ Icc (-M) M) := by
      ext g
      simp only [S, emb, Sym2.diag, Function.Embedding.coeFn_mk, mem_preimage, mem_univ_pi,
        mem_Icc, mem_ofPred_eq, abs_le]
    have hbox_meas : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Icc (-M) M) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hmeas_eq : μ S =
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          (Set.univ.pi fun _ : Fin n ↦ Icc (-M) M) := by
      rw [hpre]
      dsimp only [μ]
      rw [symmGaussianMeasure_def]
      exact hmp.measure_preimage hbox_meas.nullMeasurableSet
    rw [measureReal_def, hmeas_eq, Measure.pi_pi]
    simp [p, measureReal_def]
  have hcompl_prob : μ.real Sᶜ = 1 - p ^ n := by
    have hsum : μ.real S + μ.real Sᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hS_meas.compl, union_compl_self, probReal_univ]
    linarith [hS_prob]
  have hcompl_le : ∀ g ∈ Sᶜ, M ≤ ‖symmGaussianMatrix (1 : Matrix (Fin n) (Fin n) ℝ) g‖ := by
    intro g hg
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hg
    obtain ⟨i, hi⟩ := hg
    rw [symmGaussianMatrix_one, Matrix.l2_opNorm_diagonal]
    exact hi.le.trans (by simpa using norm_le_pi_norm (fun j : Fin n ↦ g s(j, j)) i)
  have hint_lower : M * (1 - p ^ n) ≤
      ∫ g, ‖symmGaussianMatrix (1 : Matrix (Fin n) (Fin n) ℝ) g‖ ∂μ := by
    have h1 : ∫ _g in Sᶜ, M ∂μ ≤
        ∫ g in Sᶜ, ‖symmGaussianMatrix (1 : Matrix (Fin n) (Fin n) ℝ) g‖ ∂μ :=
      setIntegral_mono_on (integrable_const M).integrableOn
        (integrable_opNorm_symmGaussianMatrix 1).integrableOn hS_meas.compl hcompl_le
    have h2 : ∫ g in Sᶜ, ‖symmGaussianMatrix (1 : Matrix (Fin n) (Fin n) ℝ) g‖ ∂μ ≤
        ∫ g, ‖symmGaussianMatrix (1 : Matrix (Fin n) (Fin n) ℝ) g‖ ∂μ :=
      setIntegral_le_integral (integrable_opNorm_symmGaussianMatrix 1)
        (ae_of_all _ fun _ ↦ norm_nonneg _)
    have hconst : ∫ _g in Sᶜ, M ∂μ = M * (1 - p ^ n) := by
      rw [setIntegral_const, smul_eq_mul, hcompl_prob, mul_comm]
    linarith
  have hgt : C < M * (1 - p ^ n) := by
    have hleC : C ≤ max C 0 := le_max_left C 0
    dsimp [M]
    nlinarith
  exact hgt.trans_le hint_lower

end BaseCaseAndSharpness

end ProbabilityTheory

end
