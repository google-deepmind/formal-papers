/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.PhaseType.Absorption
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Data.Matrix.Block
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Continuous Phase-Type Distributions and Risk-Reserve Fluid Embeddings

Develops continuous phase-type distributions $\mathrm{PH}(\boldsymbol{\alpha}, M)$ on $(0, \infty)$
for initial probability vectors `α : ι → ℝ` and transient Metzler subintensity matrices
`M : Matrix ι ι ℝ`, closure under finite convex mixtures, explicit exponential and
$\mathrm{Erlang}(2, \theta)$ laws, and the Cramér–Lundberg risk-reserve fluid generator.

## Main declarations

* `ProbabilityTheory.IsPhaseTypeInitVec`, `ProbabilityTheory.phaseTypeExitVec`,
  `ProbabilityTheory.IsPhaseTypeSubintensity`, `ProbabilityTheory.inv_neg_mulVec_phaseTypeExitVec`,
  `ProbabilityTheory.isPhaseTypeSubintensity_iff_exists_pos_mulVec_neg`: subintensity API.
* `ProbabilityTheory.isEntrywiseNonneg_exp_smul`, `ProbabilityTheory.exp_smul_mulVec_one_nonneg`,
  `ProbabilityTheory.antitoneOn_exp_smul_mulVec_one`,
  `ProbabilityTheory.exp_smul_mulVec_one_le_one`, `ProbabilityTheory.exists_pos_decay_exp_smul`,
  `ProbabilityTheory.tendsto_exp_smul_atTop`: semigroup positivity and exponential decay.
* `ProbabilityTheory.phaseTypeDistSurvival`, `ProbabilityTheory.phaseTypeDistCDF`,
  `ProbabilityTheory.phaseTypeDistPDFReal`, `ProbabilityTheory.phaseTypeDistPDF`,
  `ProbabilityTheory.phaseTypeDistMeasure`, `ProbabilityTheory.integral_phaseTypeDistPDFReal_Ioc`,
  `ProbabilityTheory.integral_phaseTypeDistPDFReal_Ioi_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_phaseTypeDistMeasure`,
  `ProbabilityTheory.cdf_phaseTypeDistMeasure`,
  `ProbabilityTheory.measureReal_Iic_phaseTypeDistMeasure`:
  survival function, CDF, Lebesgue density, and probability measure API.
* `ProbabilityTheory.integrable_id_phaseTypeDistMeasure`,
  `ProbabilityTheory.integral_id_phaseTypeDistMeasure`,
  `ProbabilityTheory.isPhaseTypeSubintensity_sub_smul_one`,
  `ProbabilityTheory.integral_exp_neg_mul_phaseTypeDistPDFReal_Ioi`,
  `ProbabilityTheory.integral_exp_neg_mul_phaseTypeDistMeasure`: first moment and Laplace transform.
* `ProbabilityTheory.phaseTypeMixInit`, `ProbabilityTheory.phaseTypeMixMatrix`,
  `ProbabilityTheory.phaseTypeDistMeasure_phaseTypeMix`,
  `ProbabilityTheory.phaseTypeDistMeasure_unit_eq_expMeasure`, `ProbabilityTheory.erlangTwoInit`,
  `ProbabilityTheory.erlangTwoSubintensity`, `ProbabilityTheory.exp_smul_erlangTwoSubintensity`,
  `ProbabilityTheory.phaseTypeDistPDFReal_erlangTwo`, `ProbabilityTheory.mean_erlangTwo`,
  `ProbabilityTheory.laplace_erlangTwo`, `ProbabilityTheory.isProbabilityMeasure_twoErlangMixture`:
  mixtures and concrete specializations.
* `ProbabilityTheory.phaseTypeRuinGen`, `ProbabilityTheory.isMarkovGenerator_phaseTypeRuinGen`,
  `ProbabilityTheory.phaseTypeRuinStationary`, `ProbabilityTheory.sum_phaseTypeRuinStationary`,
  `ProbabilityTheory.vecMul_phaseTypeRuinGen_stationary`,
  `ProbabilityTheory.vecMul_exp_smul_phaseTypeRuinGen_stationary`,
  `ProbabilityTheory.isStationaryMeasure_uniformizedChain_phaseTypeRuinGen`,
  `ProbabilityTheory.dotProduct_phaseTypeRuinStationary_drift`,
  `ProbabilityTheory.phaseTypeRuinDrift_pos_iff`: risk-reserve fluid embedding and drift.

## References

* Anna Aksamit, Małgorzata M. O'Reilly, Zbigniew Palmowski, *Sensitivity analysis of Stochastic
  Fluid Models: Stationary and transient quantities with applications*, arXiv:2605.21209 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Initial Distributions, Subintensity Matrices, and Semigroup Decay -/

section Subintensity
variable {ι : Type*}

/-- Phase-type initial distribution: entrywise nonnegative vector summing to `1`. -/
@[expose] def IsPhaseTypeInitVec [Fintype ι] (α : ι → ℝ) : Prop :=
  PaperLib.ProbabilityTheory.IsPhaseTypeInit α
@[simp, grind =] theorem isPhaseTypeInitVec_iff [Fintype ι] {α : ι → ℝ} :
    IsPhaseTypeInitVec α ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 :=
  PaperLib.ProbabilityTheory.isPhaseTypeInit_iff
theorem IsPhaseTypeInitVec.nonneg [Fintype ι] {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) (i : ι) :
    0 ≤ α i := PaperLib.ProbabilityTheory.IsPhaseTypeInit.nonneg hα i
theorem IsPhaseTypeInitVec.sum_eq_one [Fintype ι] {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) :
    ∑ i, α i = 1 := PaperLib.ProbabilityTheory.IsPhaseTypeInit.sum_eq_one hα
/-- Any index set supporting a phase-type initial distribution is nonempty. -/
theorem IsPhaseTypeInitVec.nonempty [Fintype ι] {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) :
    Nonempty ι := PaperLib.ProbabilityTheory.IsPhaseTypeInit.nonempty hα

/-- Absorption exit vector `m = -M *ᵥ 1` of a square matrix `M`. -/
@[expose] def phaseTypeExitVec [Fintype ι] (M : Matrix ι ι ℝ) : ι → ℝ :=
  PaperLib.ProbabilityTheory.phaseTypeExitRate M
@[simp, grind =] theorem phaseTypeExitVec_apply [Fintype ι] (M : Matrix ι ι ℝ) (i : ι) :
    phaseTypeExitVec M i = - ∑ j, M i j := by
  rw [phaseTypeExitVec, PaperLib.ProbabilityTheory.phaseTypeExitRate_def]
/-- Nonpositive row sums make `phaseTypeExitVec M` entrywise nonnegative. -/
theorem phaseTypeExitVec_nonneg_of_row_sum_nonpos [Fintype ι] {M : Matrix ι ι ℝ}
    (hrow : ∀ i, ∑ j, M i j ≤ 0) (i : ι) : 0 ≤ phaseTypeExitVec M i := by
  rw [phaseTypeExitVec_apply]; exact neg_nonneg.mpr (hrow i)
/-- `M *ᵥ 1 = -phaseTypeExitVec M`. -/
theorem mulVec_one_eq_neg_phaseTypeExitVec [Fintype ι] (M : Matrix ι ι ℝ) :
    M *ᵥ (fun _ ↦ (1 : ℝ)) = - phaseTypeExitVec M :=
  eq_neg_of_add_eq_zero_left (PaperLib.ProbabilityTheory.mulVec_one_add_phaseTypeExitRate M)

/-- Phase-type subintensity matrix: Metzler, nonpositive row sums, invertible, `(-M)⁻¹ ≥ 0`. -/
@[expose] def IsPhaseTypeSubintensity [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator M
@[simp, grind =] theorem isPhaseTypeSubintensity_iff [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} : IsPhaseTypeSubintensity M ↔
      M.IsMetzler ∧ (∀ i, ∑ j, M i j ≤ 0) ∧ IsUnit M ∧ ((-M)⁻¹).IsEntrywiseNonneg :=
  ⟨fun h ↦ let ⟨hm, hr, hu⟩ := PaperLib.ProbabilityTheory.isPhaseTypeSubgenerator_iff.mp h
      ⟨hm, hr, hu, PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator.inv_neg_isEntrywiseNonneg h⟩,
    fun h ↦ PaperLib.ProbabilityTheory.isPhaseTypeSubgenerator_iff.mpr ⟨h.1, h.2.1, h.2.2.1⟩⟩
theorem IsPhaseTypeSubintensity.isMetzler [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) : M.IsMetzler :=
  PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator.isMetzler hM
theorem IsPhaseTypeSubintensity.row_sum_nonpos [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) (i : ι) : ∑ j, M i j ≤ 0 :=
  PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator.row_sum_nonpos hM i
theorem IsPhaseTypeSubintensity.isUnit [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) : IsUnit M :=
  PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator.isUnit hM
theorem IsPhaseTypeSubintensity.isUnit_neg [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) : IsUnit (-M) := hM.isUnit.neg
theorem IsPhaseTypeSubintensity.inv_neg_nonneg [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) : ((-M)⁻¹).IsEntrywiseNonneg :=
  PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator.inv_neg_isEntrywiseNonneg hM
theorem IsPhaseTypeSubintensity.exitVec_nonneg [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) (i : ι) : 0 ≤ phaseTypeExitVec M i :=
  phaseTypeExitVec_nonneg_of_row_sum_nonpos hM.row_sum_nonpos i
/-- Every diagonal entry of a phase-type subintensity matrix is strictly negative. -/
theorem IsPhaseTypeSubintensity.diag_neg [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) (i : ι) : M i i < 0 :=
  PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator.diag_neg hM i
/-- Fundamental absorption identity: `(-M)⁻¹ *ᵥ phaseTypeExitVec M = 1`. -/
theorem inv_neg_mulVec_phaseTypeExitVec [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) : (-M)⁻¹ *ᵥ phaseTypeExitVec M = fun _ ↦ (1 : ℝ) := by
  simpa [PaperLib.ProbabilityTheory.phaseTypeResolvent_def, phaseTypeExitVec] using
    PaperLib.ProbabilityTheory.phaseTypeResolvent_mulVec_exitRate hM le_rfl

private lemma inv_neg_mul_self [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hunit : IsUnit M) : (-M)⁻¹ * M = -1 := by
  have hdet : IsUnit (-M).det := (Matrix.isUnit_iff_isUnit_det (-M)).mp hunit.neg
  calc (-M)⁻¹ * M = -((-M)⁻¹ * (-M)) := by rw [mul_neg, neg_neg]
    _ = -1 := by rw [Matrix.nonsing_inv_mul (-M) hdet]

private lemma inv_neg_one_pos_and_mulVec_neg [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hunit : IsUnit M) (hinv : ((-M)⁻¹).IsEntrywiseNonneg) :
    (∀ i, 0 < ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) i) ∧
      ∀ i, (M *ᵥ ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) i < 0 := by
  have hdet : IsUnit (-M).det := (Matrix.isUnit_iff_isUnit_det (-M)).mp hunit.neg
  refine ⟨fun i ↦ lt_of_le_of_ne (hinv.mulVec_nonneg (fun _ ↦ zero_le_one) i) fun hz ↦ ?_,
    fun i ↦ ?_⟩
  · have hsum : ∑ j, (-M)⁻¹ i j = 0 := by simpa [Matrix.mulVec, dotProduct] using hz.symm
    have hrow0 : ∀ j, (-M)⁻¹ i j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hinv i k).mp hsum j (Finset.mem_univ j)
    have hmul := congr_fun (congr_fun (Matrix.nonsing_inv_mul (-M) hdet) i) i
    simp [Matrix.mul_apply, hrow0] at hmul
  · have hmul : M *ᵥ ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (-1 : ℝ) := by
      calc M *ᵥ ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ))
          = -((-M) *ᵥ ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) := by rw [Matrix.neg_mulVec, neg_neg]
        _ = -(((-M) * (-M)⁻¹) *ᵥ fun _ ↦ (1 : ℝ)) := by rw [Matrix.mulVec_mulVec]
        _ = -((1 : Matrix ι ι ℝ) *ᵥ fun _ ↦ (1 : ℝ)) := by rw [Matrix.mul_nonsing_inv (-M) hdet]
        _ = fun _ ↦ (-1 : ℝ) := by ext j; simp
    rw [hmul]; norm_num

private lemma uniformized_geom_data [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) {u : ι → ℝ} (hu_pos : ∀ i, 0 < u i) (hu_neg : ∀ i, (M *ᵥ u) i < 0) :
    ∃ q r : ℝ, 0 < q ∧ r ∈ Set.Ico (0 : ℝ) 1 ∧ (Matrix.uniformizedChain M q).IsEntrywiseNonneg ∧
      ∀ n : ℕ, ∀ i j : ι, 0 ≤ (Matrix.uniformizedChain M q ^ n) i j ∧
        (Matrix.uniformizedChain M q ^ n) i j ≤ (u i / u j) * r ^ n := by
  set q : ℝ := (∑ i : ι, |M i i|) + 1
  set B : Matrix ι ι ℝ := Matrix.uniformizedChain M q
  have hq : 0 < q := by positivity
  have hB_nn : B.IsEntrywiseNonneg := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; dsimp only [B]; rw [Matrix.uniformizedChain_diag]
      have hle : -M i i ≤ q := by
        have := neg_le_abs (M i i)
        have := Finset.single_le_sum (fun k _ ↦ abs_nonneg (M k k)) (Finset.mem_univ i)
        dsimp only [q]; linarith
      linarith [(mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hq.le)).trans_eq
        (inv_mul_cancel₀ hq.ne')]
    · dsimp only [B]; rw [Matrix.uniformizedChain_of_ne M q hij]
      exact mul_nonneg (inv_nonneg.mpr hq.le) (hMet.offDiag hij)
  have hBu_lt : ∀ i, (B *ᵥ u) i < u i := fun i ↦ by
    have : (B *ᵥ u) i = u i + q⁻¹ * (M *ᵥ u) i := by
      simp [B, Matrix.uniformizedChain_def, Matrix.add_mulVec, Matrix.smul_mulVec]
    linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hq) (hu_neg i)]
  let r : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (B *ᵥ u) i / u i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr0 : 0 ≤ r := (div_nonneg (hB_nn.mulVec_nonneg (fun j ↦ (hu_pos j).le) i₀)
    (hu_pos i₀).le).trans (Finset.le_sup' (fun i ↦ (B *ᵥ u) i / u i) (Finset.mem_univ i₀))
  have hr1 : r < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦
    (div_lt_one (hu_pos i)).mpr (hBu_lt i)
  have hBu_le : ∀ i, (B *ᵥ u) i ≤ r * u i := fun i ↦
    (div_le_iff₀ (hu_pos i)).mp (Finset.le_sup' (fun j ↦ (B *ᵥ u) j / u j) (Finset.mem_univ i))
  have hpow_vec : ∀ n : ℕ, ∀ i : ι, ((B ^ n) *ᵥ u) i ≤ r ^ n * u i := Nat.rec (fun i ↦ by simp)
    fun n ih i ↦ by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      calc (B *ᵥ ((B ^ n) *ᵥ u)) i ≤ (B *ᵥ (r ^ n • u)) i := by
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ih k) (hB_nn i k)
        _ = r ^ n * (B *ᵥ u) i := by rw [Matrix.mulVec_smul]; rfl
        _ ≤ r ^ n * (r * u i) := mul_le_mul_of_nonneg_left (hBu_le i) (pow_nonneg hr0 n)
        _ = r ^ (n + 1) * u i := by rw [pow_succ']; ring
  refine ⟨q, r, hq, ⟨hr0, hr1⟩, hB_nn, fun n i j ↦ ⟨(hB_nn.pow n) i j, ?_⟩⟩
  have hterm : (B ^ n) i j * u j ≤ ((B ^ n) *ᵥ u) i := Finset.single_le_sum
    (fun k _ ↦ mul_nonneg ((hB_nn.pow n) i k) (hu_pos k).le) (Finset.mem_univ j)
  exact ((le_div_iff₀ (hu_pos j)).mpr (hterm.trans (hpow_vec n i))).trans_eq (by ring)

/-- **Lyapunov characterization of phase-type subintensity matrices**: for Metzler `M` with
nonpositive row sums, `IsPhaseTypeSubintensity M` holds iff `∃ u > 0, ∀ i, (M *ᵥ u) i < 0`. -/
theorem isPhaseTypeSubintensity_iff_exists_pos_mulVec_neg [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) :
    IsPhaseTypeSubintensity M ↔ ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∀ i, (M *ᵥ u) i < 0 := by
  refine ⟨fun hM ↦ ⟨(-M)⁻¹ *ᵥ fun _ ↦ 1,
    inv_neg_one_pos_and_mulVec_neg hM.isUnit hM.inv_neg_nonneg⟩, ?_⟩
  rintro ⟨u, hu_pos, hu_neg⟩
  by_cases hne : Nonempty ι
  · obtain ⟨q, r, hq, ⟨hr0, hr1⟩, hB_nn, hpow⟩ := uniformized_geom_data hMet hu_pos hu_neg
    set B : Matrix ι ι ℝ := Matrix.uniformizedChain M q
    have hsum_mat : Summable fun n : ℕ ↦ B ^ n := Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦
      Summable.of_nonneg_of_le (fun n ↦ (hpow n i j).1) (fun n ↦ (hpow n i j).2)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
    let S : Matrix ι ι ℝ := ∑' n : ℕ, B ^ n
    have hshift : HasSum (fun n : ℕ ↦ B ^ (n + 1)) (S - 1) := by
      simpa [Finset.sum_range_one, pow_zero] using
        (hasSum_nat_add_iff' (f := fun n : ℕ ↦ B ^ n) 1).mpr hsum_mat.hasSum
    have hmulR : S * B = S - 1 := let f : Matrix ι ι ℝ →+ Matrix ι ι ℝ :=
        ⟨⟨fun X ↦ X * B, Matrix.zero_mul B⟩, fun X Y ↦ Matrix.add_mul X Y B⟩
      ((hsum_mat.hasSum.map f (continuous_id.matrix_mul continuous_const)).congr_fun fun n ↦ by
        simp [f, pow_succ]).unique hshift
    have hmulL : B * S = S - 1 := let f : Matrix ι ι ℝ →+ Matrix ι ι ℝ :=
        ⟨⟨fun X ↦ B * X, Matrix.mul_zero B⟩, fun X Y ↦ Matrix.mul_add B X Y⟩
      ((hsum_mat.hasSum.map f (continuous_const.matrix_mul continuous_id)).congr_fun fun n ↦ by
        simp [f, pow_succ']).unique hshift
    have hnegM : -M = q • (1 - B) := by
      rw [← Matrix.smul_uniformizedChain_sub_one M hq.ne']; ext i j; simp [B]; ring
    have hprodR : (-M) * (q⁻¹ • S) = 1 := by
      rw [hnegM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hq.ne', one_smul,
        Matrix.sub_mul, Matrix.one_mul, hmulL]; abel
    have hprodL : (q⁻¹ • S) * (-M) = 1 := by
      rw [hnegM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hq.ne', one_smul,
        Matrix.mul_sub, Matrix.mul_one, hmulR]; abel
    have hunit_neg : IsUnit (-M) := ⟨⟨-M, q⁻¹ • S, hprodR, hprodL⟩, rfl⟩
    exact PaperLib.ProbabilityTheory.isPhaseTypeSubgenerator_iff.mpr
      ⟨hMet, hrow, by simpa using hunit_neg.neg⟩
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    have hM1 : M = 1 := by ext i; exact IsEmpty.elim' hemp i
    exact PaperLib.ProbabilityTheory.isPhaseTypeSubgenerator_iff.mpr ⟨hMet, hrow, hM1 ▸ isUnit_one⟩

/-- Entrywise nonnegativity of `NormedSpace.exp (y • M)` for Metzler `M` and `y ≥ 0`. -/
theorem isEntrywiseNonneg_exp_smul [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) {y : ℝ} (hy : 0 ≤ y) : (NormedSpace.exp (y • M)).IsEntrywiseNonneg :=
  (Matrix.isMetzler_iff_forall_exp_nonneg M).mp hMet y hy
/-- Survival row sums `(exp (y • M) *ᵥ 1) i` are nonnegative for Metzler `M` and `y ≥ 0`. -/
theorem exp_smul_mulVec_one_nonneg [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) {y : ℝ} (hy : 0 ≤ y) (i : ι) :
    0 ≤ (NormedSpace.exp (y • M) *ᵥ fun _ ↦ (1 : ℝ)) i :=
  (isEntrywiseNonneg_exp_smul hMet hy).mulVec_nonneg (fun _ ↦ zero_le_one) i

private lemma hasDerivAt_dotProduct_exp_smul_mulVec [Fintype ι] [DecidableEq ι]
    (α v : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ dotProduct α (NormedSpace.exp (t • M) *ᵥ v))
      (dotProduct α ((NormedSpace.exp (y • M) * M) *ᵥ v)) y := by
  have h (t : ℝ) : dotProduct α (NormedSpace.exp (t • M) *ᵥ v) =
      ∑ i, ∑ j, α i * (NormedSpace.exp (t • M) i j * v j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp_rw [h]
  refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    ((Matrix.hasDerivAt_exp_smul_apply M i j y).mul_const (v j)).const_mul
      (α i)).congr_deriv ?_
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Survival row sums `y ↦ (exp (y • M) *ᵥ 1) i` are antitone on `[0, ∞)`. -/
theorem antitoneOn_exp_smul_mulVec_one [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) (i : ι) :
    AntitoneOn (fun y : ℝ ↦ (NormedSpace.exp (y • M) *ᵥ fun _ ↦ (1 : ℝ)) i) (Set.Ici 0) := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • M) *ᵥ fun _ ↦ (1 : ℝ)) i)
      (-(NormedSpace.exp (y • M) *ᵥ phaseTypeExitVec M) i) y := by
    have hdot (w : ι → ℝ) : dotProduct (Pi.single i (1 : ℝ)) w = w i := by
      rw [dotProduct, Finset.sum_eq_single i (fun _ _ hk ↦ by simp [hk]) (by simp)]; simp
    have h1 := hasDerivAt_dotProduct_exp_smul_mulVec (Pi.single i (1 : ℝ)) (fun _ ↦ 1) M y
    simp_rw [hdot] at h1
    refine h1.congr_deriv ?_
    rw [← Matrix.mulVec_mulVec, mulVec_one_eq_neg_phaseTypeExitVec M, Matrix.mulVec_neg,
      Pi.neg_apply]
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
    (fun y _ ↦ (hd y).hasDerivWithinAt) (fun y hy ↦ ?_)
  rw [neg_nonpos]
  exact (isEntrywiseNonneg_exp_smul hMet (interior_subset hy)).mulVec_nonneg
    (phaseTypeExitVec_nonneg_of_row_sum_nonpos hrow) i
/-- Every survival row sum `(exp (y • M) *ᵥ 1) i` is at most `1` for `y ≥ 0`. -/
theorem exp_smul_mulVec_one_le_one [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) {y : ℝ} (hy : 0 ≤ y) (i : ι) :
    (NormedSpace.exp (y • M) *ᵥ fun _ ↦ (1 : ℝ)) i ≤ 1 := by
  have hle := antitoneOn_exp_smul_mulVec_one hMet hrow i (mem_Ici.mpr le_rfl) hy hy
  simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using hle

/-- **Uniform exponential decay** of `NormedSpace.exp (y • M)` for subintensity `M`. -/
theorem exists_pos_decay_exp_smul [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) : ∃ C μ : ℝ, 0 ≤ C ∧ 0 < μ ∧
      ∀ y : ℝ, 0 ≤ y → ∀ i j : ι, NormedSpace.exp (y • M) i j ≤ C * Real.exp (-μ * y) := by
  by_cases hne : Nonempty ι
  · obtain ⟨u, hu_pos, hu_neg⟩ :=
      (isPhaseTypeSubintensity_iff_exists_pos_mulVec_neg hM.isMetzler hM.row_sum_nonpos).mp hM
    obtain ⟨q, r, hq, ⟨_, hr1⟩, _, hpow⟩ := uniformized_geom_data hM.isMetzler hu_pos hu_neg
    refine ⟨∑ a : ι, ∑ b : ι, u a / u b, q * (1 - r), Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ div_nonneg (hu_pos a).le (hu_pos b).le,
      mul_pos hq (sub_pos.mpr hr1), fun y hy i j ↦ ?_⟩
    have hexp :
        HasSum (fun n : ℕ ↦ (q * r * y) ^ n / (n.factorial : ℝ)) (Real.exp (q * r * y)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (q * r * y)).congr_fun fun n ↦ by
        simp [smul_eq_mul, div_eq_inv_mul, mul_comm]
    have hupper := (hexp.mul_left (Real.exp (-(q * y)))).mul_left (u i / u j)
    rw [← Real.exp_add, show -(q * y) + q * r * y = -(q * (1 - r)) * y by ring] at hupper
    have hle_entry : NormedSpace.exp (y • M) i j ≤
        (u i / u j) * Real.exp (-(q * (1 - r)) * y) := by
      refine hasSum_le (fun n ↦ ?_)
        (Matrix.hasSum_exp_smul_uniformizedChain_apply M hq.ne' y i j) hupper
      have hc : 0 ≤ Real.exp (-(q * y)) * ((q * y) ^ n / (n.factorial : ℝ)) :=
        mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hq.le hy) n)
          (Nat.cast_nonneg _))
      exact (mul_le_mul_of_nonneg_left (hpow n i j).2 hc).trans_eq (by
        simp only [mul_pow, div_eq_inv_mul]; ring)
    have hCu : u i / u j ≤ ∑ a : ι, ∑ b : ι, u a / u b :=
      (Finset.single_le_sum (fun b _ ↦ div_nonneg (hu_pos i).le (hu_pos b).le)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          div_nonneg (hu_pos a).le (hu_pos b).le) (Finset.mem_univ i))
    exact hle_entry.trans (by simpa [mul_assoc, neg_mul] using
      mul_le_mul_of_nonneg_right hCu (Real.exp_pos _).le)
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨0, 1, le_rfl, zero_lt_one, fun _ _ i ↦ IsEmpty.elim' hemp i⟩

/-- As `y → ∞`, the subintensity matrix semigroup `NormedSpace.exp (y • M)` tends to `0`. -/
theorem tendsto_exp_smul_atTop [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) : Tendsto (fun y : ℝ ↦ NormedSpace.exp (y • M)) atTop (𝓝 0) :=
  by
    obtain ⟨C, μ, _, hμ, hbound⟩ := exists_pos_decay_exp_smul hM
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hdec : Tendsto (fun y : ℝ ↦ C * Real.exp (-μ * y)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ) tendsto_id))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdec ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    · exact isEntrywiseNonneg_exp_smul hM.isMetzler hy i j
    · exact hbound y hy i j
end Subintensity

/-! ### 2. Phase-Type Distributions, Normalization, and CDF -/

section PhaseTypeLaw
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Survival function `P(X > y)` of `PH(α, M)`. -/
@[expose] def phaseTypeDistSurvival (α : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) : ℝ :=
  if y < 0 then 1 else PaperLib.ProbabilityTheory.phaseTypeSurvival α M y
/-- Cumulative distribution function `P(X ≤ y)` of `PH(α, M)`. -/
@[expose] def phaseTypeDistCDF (α : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) : ℝ :=
  if y < 0 then 0 else PaperLib.ProbabilityTheory.phaseTypeCDF α M y
/-- Real-valued Lebesgue density of `PH(α, M)` (zero on `(-∞, 0]`). -/
@[expose] def phaseTypeDistPDFReal (α : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else PaperLib.ProbabilityTheory.phaseTypePDF α M y
/-- `ℝ≥0∞`-valued Lebesgue density of `PH(α, M)`. -/
@[expose] def phaseTypeDistPDF (α : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (phaseTypeDistPDFReal α M y)
/-- Continuous phase-type Borel measure `PH(α, M)` on `ℝ`. -/
@[expose] def phaseTypeDistMeasure (α : ι → ℝ) (M : Matrix ι ι ℝ) : Measure ℝ :=
  PaperLib.ProbabilityTheory.phaseTypeMeasure α M
theorem phaseTypeDistSurvival_def (α : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) :
    phaseTypeDistSurvival α M y =
      if y < 0 then 1 else dotProduct α (NormedSpace.exp (y • M) *ᵥ fun _ ↦ (1 : ℝ)) := by
  simp only [phaseTypeDistSurvival, PaperLib.ProbabilityTheory.phaseTypeSurvival_eq_dotProduct]
theorem phaseTypeDistCDF_def (α : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) : phaseTypeDistCDF α M y =
    if y < 0 then 0 else 1 - dotProduct α (NormedSpace.exp (y • M) *ᵥ fun _ ↦ (1 : ℝ)) := by
  simp only [phaseTypeDistCDF, PaperLib.ProbabilityTheory.phaseTypeCDF_def,
    PaperLib.ProbabilityTheory.phaseTypeSurvival_eq_dotProduct]
theorem phaseTypeDistPDFReal_def (α : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) :
    phaseTypeDistPDFReal α M y =
      if y ≤ 0 then 0 else dotProduct α (NormedSpace.exp (y • M) *ᵥ phaseTypeExitVec M) := by
  simp only [phaseTypeDistPDFReal, PaperLib.ProbabilityTheory.phaseTypePDF_eq_dotProduct,
    phaseTypeExitVec]
theorem phaseTypeDistPDF_def (α : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) :
    phaseTypeDistPDF α M y = ENNReal.ofReal (phaseTypeDistPDFReal α M y) := rfl
theorem phaseTypeDistMeasure_def (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    phaseTypeDistMeasure α M = volume.withDensity (phaseTypeDistPDF α M) := by
  rw [phaseTypeDistMeasure, PaperLib.ProbabilityTheory.phaseTypeMeasure_def]
  refine MeasureTheory.withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with y (hy : y ≠ 0)
  by_cases h0 : y < 0
  · simp [phaseTypeDistPDF, phaseTypeDistPDFReal, h0.le,
      show y ∉ Ici (0 : ℝ) from not_le.mpr h0]
  · have hy_pos : 0 < y := lt_of_le_of_ne (le_of_not_gt h0) hy.symm
    simp [phaseTypeDistPDF, phaseTypeDistPDFReal, not_le.mpr hy_pos,
      show y ∈ Ici (0 : ℝ) from hy_pos.le,
      PaperLib.ProbabilityTheory.phaseTypePDF_eq_dotProduct]
@[simp, grind =] theorem phaseTypeDistSurvival_of_neg (α : ι → ℝ) (M : Matrix ι ι ℝ) {y : ℝ}
    (hy : y < 0) : phaseTypeDistSurvival α M y = 1 := ite_eq_left hy
@[simp, grind =] theorem phaseTypeDistSurvival_of_nonneg (α : ι → ℝ) (M : Matrix ι ι ℝ) {y : ℝ}
    (hy : 0 ≤ y) :
    phaseTypeDistSurvival α M y = dotProduct α (NormedSpace.exp (y • M) *ᵥ fun _ ↦ (1 : ℝ)) := by
  rw [phaseTypeDistSurvival_def, ite_eq_right (not_lt.mpr hy)]
@[simp, grind =] theorem phaseTypeDistCDF_of_neg (α : ι → ℝ) (M : Matrix ι ι ℝ) {y : ℝ}
    (hy : y < 0) : phaseTypeDistCDF α M y = 0 := ite_eq_left hy
@[simp, grind =] theorem phaseTypeDistCDF_of_nonneg (α : ι → ℝ) (M : Matrix ι ι ℝ) {y : ℝ}
    (hy : 0 ≤ y) :
    phaseTypeDistCDF α M y = 1 - dotProduct α (NormedSpace.exp (y • M) *ᵥ fun _ ↦ (1 : ℝ)) := by
  rw [phaseTypeDistCDF_def, ite_eq_right (not_lt.mpr hy)]
/-- `phaseTypeDistCDF` and `phaseTypeDistSurvival` sum to `1` everywhere. -/
theorem phaseTypeDistCDF_eq_one_sub_phaseTypeDistSurvival (α : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) :
    phaseTypeDistCDF α M y = 1 - phaseTypeDistSurvival α M y := by
  by_cases hy : y < 0 <;> simp [phaseTypeDistCDF_def, phaseTypeDistSurvival_def, hy]
@[simp, grind =] theorem phaseTypeDistPDFReal_of_nonpos (α : ι → ℝ) (M : Matrix ι ι ℝ) {y : ℝ}
    (hy : y ≤ 0) : phaseTypeDistPDFReal α M y = 0 := ite_eq_left hy
@[simp, grind =] theorem phaseTypeDistPDFReal_of_pos (α : ι → ℝ) (M : Matrix ι ι ℝ) {y : ℝ}
    (hy : 0 < y) :
    phaseTypeDistPDFReal α M y = dotProduct α (NormedSpace.exp (y • M) *ᵥ phaseTypeExitVec M) := by
  rw [phaseTypeDistPDFReal_def, ite_eq_right (not_le.mpr hy)]
@[simp, grind =] theorem phaseTypeDistPDF_of_nonpos (α : ι → ℝ) (M : Matrix ι ι ℝ) {y : ℝ}
    (hy : y ≤ 0) : phaseTypeDistPDF α M y = 0 := by
  rw [phaseTypeDistPDF_def, phaseTypeDistPDFReal_of_nonpos α M hy, ENNReal.ofReal_zero]
@[simp, grind =] theorem phaseTypeDistPDF_of_pos (α : ι → ℝ) (M : Matrix ι ι ℝ) {y : ℝ}
    (hy : 0 < y) :
    phaseTypeDistPDF α M y =
      ENNReal.ofReal (dotProduct α (NormedSpace.exp (y • M) *ᵥ phaseTypeExitVec M)) := by
  rw [phaseTypeDistPDF_def, phaseTypeDistPDFReal_of_pos α M hy]

/-- Kolmogorov derivative identity for `1 - α ⬝ᵥ (exp (t • M) *ᵥ 1)`. -/
theorem hasDerivAt_one_sub_dotProduct_exp_smul (α : ι → ℝ) (M : Matrix ι ι ℝ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - dotProduct α (NormedSpace.exp (t • M) *ᵥ fun _ ↦ (1 : ℝ)))
      (dotProduct α (NormedSpace.exp (y • M) *ᵥ phaseTypeExitVec M)) y := by
  refine ((hasDerivAt_const y (1 : ℝ)).sub
    (hasDerivAt_dotProduct_exp_smul_mulVec α (fun _ ↦ 1) M y)).congr_deriv ?_
  rw [zero_sub, ← Matrix.mulVec_mulVec, mulVec_one_eq_neg_phaseTypeExitVec M, Matrix.mulVec_neg,
    dotProduct_neg, neg_neg]

omit [DecidableEq ι] in
private lemma continuous_dotProduct_mulVec (α v : ι → ℝ) :
    Continuous (fun A : Matrix ι ι ℝ ↦ dotProduct α (A *ᵥ v)) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul <|
    continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const

private lemma continuous_dotProduct_exp_mulVec (α v : ι → ℝ) (M : Matrix ι ι ℝ) :
    Continuous (fun y : ℝ ↦ dotProduct α (NormedSpace.exp (y • M) *ᵥ v)) :=
  (continuous_dotProduct_mulVec α v).comp (Matrix.continuous_exp_smul M)

/-- Continuity of `phaseTypeDistPDFReal α M` on `(0, ∞)`. -/
theorem continuousOn_phaseTypeDistPDFReal (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    ContinuousOn (phaseTypeDistPDFReal α M) (Ioi 0) :=
  (continuous_dotProduct_exp_mulVec α (phaseTypeExitVec M) M).continuousOn.congr fun _ hy ↦
    phaseTypeDistPDFReal_of_pos α M hy
/-- `phaseTypeDistPDFReal α M` is Borel measurable. -/
@[fun_prop] theorem measurable_phaseTypeDistPDFReal (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    Measurable (phaseTypeDistPDFReal α M) := by
  rw [funext (phaseTypeDistPDFReal_def α M)]
  exact Measurable.ite measurableSet_Iic measurable_const
    (continuous_dotProduct_exp_mulVec α (phaseTypeExitVec M) M).measurable
/-- `phaseTypeDistPDF α M` is Borel measurable. -/
@[fun_prop] theorem measurable_phaseTypeDistPDF (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    Measurable (phaseTypeDistPDF α M) := (measurable_phaseTypeDistPDFReal α M).ennreal_ofReal
/-- Nonnegativity of `phaseTypeDistPDFReal α M`. -/
theorem phaseTypeDistPDFReal_nonneg {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) (y : ℝ) : 0 ≤ phaseTypeDistPDFReal α M y := by
  by_cases hy : y ≤ 0
  · rw [phaseTypeDistPDFReal_of_nonpos α M hy]
  · have hy_pos : 0 < y := lt_of_not_ge hy
    rw [phaseTypeDistPDFReal_of_pos α M hy_pos, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα.nonneg i)
      ((isEntrywiseNonneg_exp_smul hMet hy_pos.le).mulVec_nonneg
        (phaseTypeExitVec_nonneg_of_row_sum_nonpos hrow) i)
/-- Nonnegativity of `phaseTypeDistSurvival α M y`. -/
theorem phaseTypeDistSurvival_nonneg {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) (y : ℝ) : 0 ≤ phaseTypeDistSurvival α M y := by
  by_cases hy : y < 0
  · simp [hy]
  · have hy0 : 0 ≤ y := le_of_not_gt hy
    rw [phaseTypeDistSurvival_of_nonneg α M hy0, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hα.nonneg i) (exp_smul_mulVec_one_nonneg hMet hy0 i)
/-- `phaseTypeDistSurvival α M y ≤ 1` for all `y : ℝ`. -/
theorem phaseTypeDistSurvival_le_one {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) (y : ℝ) :
    phaseTypeDistSurvival α M y ≤ 1 := by
  by_cases hy : y < 0
  · simp [hy]
  · have hy0 : 0 ≤ y := le_of_not_gt hy
    rw [phaseTypeDistSurvival_of_nonneg α M hy0, dotProduct]
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (exp_smul_mulVec_one_le_one hMet hrow hy0 i) (hα.nonneg i)).trans_eq (by simp [hα.sum_eq_one])
/-- Nonnegativity of `phaseTypeDistCDF α M y`. -/
theorem phaseTypeDistCDF_nonneg {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) (y : ℝ) : 0 ≤ phaseTypeDistCDF α M y := by
  rw [phaseTypeDistCDF_eq_one_sub_phaseTypeDistSurvival]
  exact sub_nonneg.mpr (phaseTypeDistSurvival_le_one hα hMet hrow y)
/-- `phaseTypeDistCDF α M y ≤ 1` for all `y : ℝ`. -/
theorem phaseTypeDistCDF_le_one {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) (y : ℝ) : phaseTypeDistCDF α M y ≤ 1 := by
  rw [phaseTypeDistCDF_eq_one_sub_phaseTypeDistSurvival]
  exact sub_le_self 1 (phaseTypeDistSurvival_nonneg hα hMet y)
/-- `phaseTypeDistSurvival α M` is antitone on `ℝ`. -/
theorem antitone_phaseTypeDistSurvival {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) : Antitone (phaseTypeDistSurvival α M) := by
  intro y₁ y₂ hy
  by_cases h₂ : y₂ < 0
  · simp [lt_of_le_of_lt hy h₂, h₂]
  · have hy₂ : 0 ≤ y₂ := le_of_not_gt h₂
    by_cases h₁ : y₁ < 0
    · rw [phaseTypeDistSurvival_of_neg α M h₁]; exact phaseTypeDistSurvival_le_one hα hMet hrow y₂
    · have hy₁ : 0 ≤ y₁ := le_of_not_gt h₁
      rw [phaseTypeDistSurvival_of_nonneg α M hy₁, phaseTypeDistSurvival_of_nonneg α M hy₂]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (antitoneOn_exp_smul_mulVec_one hMet hrow i hy₁ hy₂ hy) (hα.nonneg i)
/-- `phaseTypeDistCDF α M` is monotone on `ℝ`. -/
theorem monotone_phaseTypeDistCDF {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) : Monotone (phaseTypeDistCDF α M) := by
  intro _ _ h
  simp only [phaseTypeDistCDF_eq_one_sub_phaseTypeDistSurvival]
  exact sub_le_sub_left (antitone_phaseTypeDistSurvival hα hMet hrow h) 1
/-- Continuity of `phaseTypeDistSurvival α M` on `ℝ` when `α` sums to `1`. -/
theorem continuous_phaseTypeDistSurvival {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    (M : Matrix ι ι ℝ) : Continuous (phaseTypeDistSurvival α M) := by
  refine ((continuous_dotProduct_exp_mulVec α (fun _ ↦ 1) M).comp
    (continuous_id.max (continuous_const (y := (0 : ℝ))))).congr fun y ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  by_cases hy : y < 0
  · rw [max_eq_right hy.le, phaseTypeDistSurvival_of_neg α M hy]
    simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, dotProduct] using hα.sum_eq_one
  · have hy0 : 0 ≤ y := le_of_not_gt hy
    rw [max_eq_left hy0, phaseTypeDistSurvival_of_nonneg α M hy0]
/-- Continuity of `phaseTypeDistCDF α M` on `ℝ` when `α` sums to `1`. -/
theorem continuous_phaseTypeDistCDF {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) (M : Matrix ι ι ℝ) :
    Continuous (phaseTypeDistCDF α M) := by
  rw [show phaseTypeDistCDF α M = fun y ↦ 1 - phaseTypeDistSurvival α M y from
    funext (phaseTypeDistCDF_eq_one_sub_phaseTypeDistSurvival α M)]
  exact continuous_const.sub (continuous_phaseTypeDistSurvival hα M)

section Transfer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Integrability transfer under `phaseTypeDistMeasure α M`. -/
theorem integrable_phaseTypeDistMeasure_iff {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) {g : ℝ → E} :
    Integrable g (phaseTypeDistMeasure α M) ↔
      Integrable (fun y ↦ phaseTypeDistPDFReal α M y • g y) := by
  rw [phaseTypeDistMeasure_def, funext (fun y ↦ phaseTypeDistPDF_def α M y)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_phaseTypeDistPDFReal α M).aemeasurable
    (ae_of_all _ (phaseTypeDistPDFReal_nonneg hα hMet hrow))
/-- Bochner integral transfer under `phaseTypeDistMeasure α M`. -/
theorem integral_phaseTypeDistMeasure_eq {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) (g : ℝ → E) :
    ∫ y, g y ∂phaseTypeDistMeasure α M = ∫ y, phaseTypeDistPDFReal α M y • g y := by
  rw [phaseTypeDistMeasure_def, funext (fun y ↦ phaseTypeDistPDF_def α M y)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_phaseTypeDistPDFReal α M).aemeasurable
    (ae_of_all _ (phaseTypeDistPDFReal_nonneg hα hMet hrow)) g
end Transfer

private lemma integrable_phaseTypeDistMeasure_of_integrableOn_Ioi {α : ι → ℝ}
    (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ} (hMet : M.IsMetzler)
    (hrow : ∀ i, ∑ j, M i j ≤ 0) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun y : ℝ ↦ g y * phaseTypeDistPDFReal α M y) (Ioi 0)) :
    Integrable g (phaseTypeDistMeasure α M) := by
  rw [integrable_phaseTypeDistMeasure_iff hα hMet hrow, ← integrableOn_univ,
    ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨integrableOn_zero.congr_fun (fun y hy ↦ by
      simp [phaseTypeDistPDFReal_of_nonpos α M hy]) measurableSet_Iic,
    hg.congr_fun (fun y _ ↦ by simp [smul_eq_mul, mul_comm]) measurableSet_Ioi⟩

private lemma integral_phaseTypeDistMeasure_of_integrableOn_Ioi {α : ι → ℝ}
    (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ} (hMet : M.IsMetzler)
    (hrow : ∀ i, ∑ j, M i j ≤ 0) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun y : ℝ ↦ g y * phaseTypeDistPDFReal α M y) (Ioi 0)) :
    ∫ y : ℝ, g y ∂phaseTypeDistMeasure α M =
      ∫ y in Ioi (0 : ℝ), g y * phaseTypeDistPDFReal α M y := by
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr h1) h2
  rw [integral_phaseTypeDistMeasure_eq hα hMet hrow, ← setIntegral_univ,
    ← Iic_union_Ioi (a := (0 : ℝ)), setIntegral_union hdisj measurableSet_Ioi
      (integrableOn_zero.congr_fun (fun y hy ↦ by simp [phaseTypeDistPDFReal_of_nonpos α M hy])
        measurableSet_Iic)
      (hg.congr_fun (fun y _ ↦ by simp [smul_eq_mul, mul_comm]) measurableSet_Ioi),
    setIntegral_eq_zero_of_forall_eq_zero
      (fun y hy ↦ by simp [phaseTypeDistPDFReal_of_nonpos α M hy]), zero_add]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by simp [smul_eq_mul, mul_comm]

private lemma integral_Ioi_mul_pdf_of_antideriv {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hMet : M.IsMetzler) (hrow : ∀ i, ∑ j, M i j ≤ 0) {F g f' : ℝ → ℝ}
    {c : ℝ} (hderiv : ∀ y, HasDerivAt F (f' y) y)
    (hagree : ∀ y > 0, f' y = g y * phaseTypeDistPDFReal α M y)
    (hg : ∀ y > 0, 0 ≤ g y) (htend : Tendsto F atTop (𝓝 c)) :
    IntegrableOn (fun y ↦ g y * phaseTypeDistPDFReal α M y) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), g y * phaseTypeDistPDFReal α M y = c - F 0 := by
  have hf_nn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ f' y := fun y hy ↦ by
    rw [hagree y hy]; exact mul_nonneg (hg y hy) (phaseTypeDistPDFReal_nonneg hα hMet hrow y)
  have hi := integrableOn_Ioi_deriv_of_nonneg' (fun y _ ↦ hderiv y) hf_nn htend
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ ↦ hderiv y) hf_nn htend
  refine ⟨hi.congr_fun (fun y hy ↦ hagree y hy) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ (hagree y hy).symm, hint]

/-- Finite-interval integral of `phaseTypeDistPDFReal α M` on `(0, y]` for `y ≥ 0`. -/
theorem integral_phaseTypeDistPDFReal_Ioc {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    (M : Matrix ι ι ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ∫ t in Ioc (0 : ℝ) y, phaseTypeDistPDFReal α M t = phaseTypeDistCDF α M y := by
  have hcongr : ∫ t in Ioc (0 : ℝ) y, phaseTypeDistPDFReal α M t =
      ∫ t in (0 : ℝ)..y, dotProduct α (NormedSpace.exp (t • M) *ᵥ phaseTypeExitVec M) := by
    rw [intervalIntegral.integral_of_le hy]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ phaseTypeDistPDFReal_of_pos α M ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_one_sub_dotProduct_exp_smul α M t)
    ((continuous_dotProduct_exp_mulVec α (phaseTypeExitVec M) M).intervalIntegrable 0 y)
  rw [hcongr, hftc, phaseTypeDistCDF_of_nonneg α M hy]
  simp [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, dotProduct, hα.sum_eq_one]

private lemma norm_antideriv_pair {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) : IntegrableOn (phaseTypeDistPDFReal α M) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), phaseTypeDistPDFReal α M y = 1 := by
  have htend : Tendsto (fun t : ℝ ↦ 1 - dotProduct α (NormedSpace.exp (t • M) *ᵥ fun _ ↦ 1))
      atTop (𝓝 1) := by
    have hd := ((continuous_dotProduct_mulVec α (fun _ ↦ 1)).tendsto 0).comp
      (tendsto_exp_smul_atTop hM)
    rw [show dotProduct α ((0 : Matrix ι ι ℝ) *ᵥ fun _ ↦ (1 : ℝ)) = 0 by simp] at hd
    simpa using tendsto_const_nhds.sub hd
  have hpair := integral_Ioi_mul_pdf_of_antideriv hα hM.isMetzler hM.row_sum_nonpos
    (g := fun _ ↦ (1 : ℝ)) (hasDerivAt_one_sub_dotProduct_exp_smul α M)
    (fun y hy ↦ by rw [one_mul, phaseTypeDistPDFReal_of_pos α M hy]) (fun _ _ ↦ zero_le_one) htend
  refine ⟨by simpa only [one_mul] using hpair.1, ?_⟩
  simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, dotProduct, hα.sum_eq_one] using
    hpair.2

/-- Integrability of `phaseTypeDistPDFReal α M` on `(0, ∞)`. -/
theorem integrableOn_phaseTypeDistPDFReal_Ioi {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    IntegrableOn (phaseTypeDistPDFReal α M) (Ioi 0) :=
  (norm_antideriv_pair hα hM).1
/-- Global Lebesgue integrability of `phaseTypeDistPDFReal α M` on `ℝ`. -/
theorem integrable_phaseTypeDistPDFReal {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) : Integrable (phaseTypeDistPDFReal α M) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨integrableOn_zero.congr_fun (fun y hy ↦ (phaseTypeDistPDFReal_of_nonpos α M hy).symm)
    measurableSet_Iic, integrableOn_phaseTypeDistPDFReal_Ioi hα hM⟩
/-- Exact normalization on `(0, ∞)`: `∫ y in Ioi 0, phaseTypeDistPDFReal α M y = 1`. -/
theorem integral_phaseTypeDistPDFReal_Ioi_eq_one {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    ∫ y in Ioi (0 : ℝ), phaseTypeDistPDFReal α M y = 1 := (norm_antideriv_pair hα hM).2
/-- Total Lebesgue integral of `phaseTypeDistPDFReal α M` on `ℝ` equals `1`. -/
theorem integral_phaseTypeDistPDFReal_eq_one {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    ∫ y : ℝ, phaseTypeDistPDFReal α M y = 1 := by
  have h1 := integral_phaseTypeDistMeasure_of_integrableOn_Ioi hα hM.isMetzler hM.row_sum_nonpos
    (g := fun _ ↦ (1 : ℝ)) (by simpa using integrableOn_phaseTypeDistPDFReal_Ioi hα hM)
  rw [integral_phaseTypeDistMeasure_eq hα hM.isMetzler hM.row_sum_nonpos] at h1
  simpa [integral_phaseTypeDistPDFReal_Ioi_eq_one hα hM] using h1
/-- Total `ℝ≥0∞`-integral of `phaseTypeDistPDF α M` equals `1`. -/
theorem lintegral_phaseTypeDistPDF_eq_one {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) : ∫⁻ y : ℝ, phaseTypeDistPDF α M y = 1 := by
  rw [show phaseTypeDistPDF α M = fun y ↦ ENNReal.ofReal (phaseTypeDistPDFReal α M y) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_phaseTypeDistPDFReal hα hM)
      (ae_of_all _ (phaseTypeDistPDFReal_nonneg hα hM.isMetzler hM.row_sum_nonpos)),
    integral_phaseTypeDistPDFReal_eq_one hα hM, ENNReal.ofReal_one]
/-- `phaseTypeDistMeasure α M` is a probability measure. -/
theorem isProbabilityMeasure_phaseTypeDistMeasure {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    IsProbabilityMeasure (phaseTypeDistMeasure α M) :=
  PaperLib.ProbabilityTheory.isProbabilityMeasure_phaseTypeMeasure hα hM
/-- `phaseTypeDistMeasure α M` assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =] theorem phaseTypeDistMeasure_Iic_zero (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    phaseTypeDistMeasure α M (Iic 0) = 0 := by
  rw [phaseTypeDistMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  simpa only [Pi.zero_apply] using phaseTypeDistPDF_of_nonpos α M hy
/-- Every phase-type measure is concentrated on `(0, ∞)`. -/
theorem ae_pos_phaseTypeDistMeasure (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    ∀ᵐ y ∂phaseTypeDistMeasure α M, 0 < y := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using phaseTypeDistMeasure_Iic_zero α M
/-- Every phase-type measure has null singletons. -/
instance nullSingletonClass_phaseTypeDistMeasure (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    NullSingletonClass (phaseTypeDistMeasure α M) := by
  rw [phaseTypeDistMeasure_def]; infer_instance
/-- Real mass `(phaseTypeDistMeasure α M).real (Iic y)` equals `phaseTypeDistCDF α M y`. -/
theorem measureReal_Iic_phaseTypeDistMeasure {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) (y : ℝ) :
    (phaseTypeDistMeasure α M).real (Iic y) = phaseTypeDistCDF α M y := by
  by_cases hy : y < 0
  · rw [phaseTypeDistCDF_of_neg α M hy, Measure.real,
      measure_mono_null (Iic_subset_Iic.mpr hy.le) (phaseTypeDistMeasure_Iic_zero α M),
      ENNReal.toReal_zero]
  · have hy0 : 0 ≤ y := le_of_not_gt hy
    rw [phaseTypeDistCDF_of_nonneg α M hy0, phaseTypeDistMeasure,
      PaperLib.ProbabilityTheory.phaseTypeMeasure_Iic hα hM hy0,
      PaperLib.ProbabilityTheory.phaseTypeCDF_def,
      PaperLib.ProbabilityTheory.phaseTypeSurvival_eq_dotProduct]
/-- Exact CDF: `ProbabilityTheory.cdf (phaseTypeDistMeasure α M) y = phaseTypeDistCDF α M y`. -/
theorem cdf_phaseTypeDistMeasure {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) (y : ℝ) :
    ProbabilityTheory.cdf (phaseTypeDistMeasure α M) y = phaseTypeDistCDF α M y := by
  have := isProbabilityMeasure_phaseTypeDistMeasure hα hM
  rw [ProbabilityTheory.cdf_eq_real, measureReal_Iic_phaseTypeDistMeasure hα hM y]
/-- Survival mass `phaseTypeDistMeasure α M (Ioi y)` equals
`ENNReal.ofReal (phaseTypeDistSurvival α M y)`. -/
theorem phaseTypeDistMeasure_Ioi {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) (y : ℝ) :
    phaseTypeDistMeasure α M (Ioi y) = ENNReal.ofReal (phaseTypeDistSurvival α M y) := by
  have := isProbabilityMeasure_phaseTypeDistMeasure hα hM
  rw [show Ioi y = (Iic y)ᶜ from compl_Iic.symm, prob_compl_eq_one_sub measurableSet_Iic]
  have hcdf := measureReal_Iic_phaseTypeDistMeasure hα hM y
  rw [Measure.real, phaseTypeDistCDF_eq_one_sub_phaseTypeDistSurvival] at hcdf
  rw [show phaseTypeDistSurvival α M y = 1 - (phaseTypeDistMeasure α M (Iic y)).toReal by linarith,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)]

/-! ### 3. Mean Absorption Time and Unilateral Laplace Transform -/

private lemma mean_antideriv_pair {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) :
    IntegrableOn (fun y : ℝ ↦ y * phaseTypeDistPDFReal α M y) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), y * phaseTypeDistPDFReal α M y =
        dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) := by
  have hderiv (y : ℝ) : HasDerivAt (fun t : ℝ ↦
      -(t * dotProduct α (NormedSpace.exp (t • M) *ᵥ fun _ ↦ 1) +
        dotProduct (α ᵥ* (-M)⁻¹) (NormedSpace.exp (t • M) *ᵥ fun _ ↦ 1)))
      (y * dotProduct α (NormedSpace.exp (y • M) *ᵥ phaseTypeExitVec M)) y := by
    have hd1 := (hasDerivAt_id y).mul (hasDerivAt_dotProduct_exp_smul_mulVec α (fun _ ↦ 1) M y)
    have hd2 := hasDerivAt_dotProduct_exp_smul_mulVec (α ᵥ* (-M)⁻¹) (fun _ ↦ 1) M y
    refine (hd1.add hd2).neg.congr_deriv ?_
    have hcancel : dotProduct (α ᵥ* (-M)⁻¹) ((NormedSpace.exp (y • M) * M) *ᵥ fun _ ↦ 1) =
        -dotProduct α (NormedSpace.exp (y • M) *ᵥ fun _ ↦ 1) := by
      rw [Matrix.exp_smul_mul_self, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, inv_neg_mul_self hM.isUnit, Matrix.vecMul_neg, Matrix.vecMul_one,
        neg_dotProduct]
    have hderiv2 : dotProduct α ((NormedSpace.exp (y • M) * M) *ᵥ fun _ ↦ 1) =
        -dotProduct α (NormedSpace.exp (y • M) *ᵥ phaseTypeExitVec M) := by
      rw [← Matrix.mulVec_mulVec, mulVec_one_eq_neg_phaseTypeExitVec M, Matrix.mulVec_neg,
        dotProduct_neg]
    rw [hcancel, hderiv2]; simp
  obtain ⟨C, μ, _, hμ, hbound⟩ := exists_pos_decay_exp_smul hM
  have hte : Tendsto (fun t : ℝ ↦ t • NormedSpace.exp (t • M)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hmul : Tendsto (fun t : ℝ ↦ C * μ⁻¹ * ((μ * t) ^ 1 * Real.exp (-(μ * t))))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Tendsto.const_mul_atTop hμ tendsto_id))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    · exact mul_nonneg ht (isEntrywiseNonneg_exp_smul hM.isMetzler ht i j)
    · refine (mul_le_mul_of_nonneg_left (hbound t ht i j) ht).trans_eq ?_
      simp only [pow_one, neg_mul]; field_simp [hμ.ne']
  have ht₁ := ((continuous_dotProduct_mulVec α (fun _ ↦ 1)).tendsto 0).comp hte
  have ht₂ := ((continuous_dotProduct_mulVec (α ᵥ* (-M)⁻¹) (fun _ ↦ 1)).tendsto 0).comp
    (tendsto_exp_smul_atTop hM)
  rw [show dotProduct α ((0 : Matrix ι ι ℝ) *ᵥ fun _ ↦ (1 : ℝ)) = 0 by simp] at ht₁
  rw [show dotProduct (α ᵥ* (-M)⁻¹) ((0 : Matrix ι ι ℝ) *ᵥ fun _ ↦ (1 : ℝ)) = 0 by simp] at ht₂
  have htend : Tendsto (fun t : ℝ ↦ -(t * dotProduct α (NormedSpace.exp (t • M) *ᵥ fun _ ↦ 1) +
      dotProduct (α ᵥ* (-M)⁻¹) (NormedSpace.exp (t • M) *ᵥ fun _ ↦ 1))) atTop (𝓝 0) := by
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using (ht₁.add ht₂).neg
  have hpair := integral_Ioi_mul_pdf_of_antideriv hα hM.isMetzler hM.row_sum_nonpos
    (g := fun y ↦ y) hderiv (fun y hy ↦ by rw [phaseTypeDistPDFReal_of_pos α M hy])
    (fun _ hy ↦ hy.le) htend
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  simp [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, ← Matrix.dotProduct_mulVec]

/-- Integrability of `y * phaseTypeDistPDFReal α M y` on `(0, ∞)`. -/
theorem integrableOn_mul_phaseTypeDistPDFReal_Ioi {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    IntegrableOn (fun y : ℝ ↦ y * phaseTypeDistPDFReal α M y) (Ioi 0) :=
  (mean_antideriv_pair hα hM).1
/-- The identity function `y ↦ y` is integrable against `phaseTypeDistMeasure α M`. -/
theorem integrable_id_phaseTypeDistMeasure {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    Integrable (fun y : ℝ ↦ y) (phaseTypeDistMeasure α M) :=
  integrable_phaseTypeDistMeasure_of_integrableOn_Ioi hα hM.isMetzler hM.row_sum_nonpos
    (integrableOn_mul_phaseTypeDistPDFReal_Ioi hα hM)
/-- Mean formula on `(0, ∞)`. -/
theorem integral_mul_phaseTypeDistPDFReal_Ioi {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    ∫ y in Ioi (0 : ℝ), y * phaseTypeDistPDFReal α M y = dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) :=
  (mean_antideriv_pair hα hM).2
/-- Mean formula against `phaseTypeDistMeasure α M`. -/
theorem integral_id_phaseTypeDistMeasure {α : ι → ℝ} (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) :
    ∫ y : ℝ, y ∂phaseTypeDistMeasure α M = dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) :=
  (integral_phaseTypeDistMeasure_of_integrableOn_Ioi hα hM.isMetzler hM.row_sum_nonpos
    (integrableOn_mul_phaseTypeDistPDFReal_Ioi hα hM)).trans
    (integral_mul_phaseTypeDistPDFReal_Ioi hα hM)

/-- Shifting a phase-type subintensity matrix `M` by `-s • 1` (`s ≥ 0`) preserves
`IsPhaseTypeSubintensity`. -/
theorem isPhaseTypeSubintensity_sub_smul_one {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M)
    {s : ℝ} (hs : 0 ≤ s) : IsPhaseTypeSubintensity (M - s • (1 : Matrix ι ι ℝ)) := by
  refine PaperLib.ProbabilityTheory.isPhaseTypeSubgenerator_iff.mpr ⟨?_, fun i ↦ ?_, ?_⟩
  · rw [sub_eq_add_neg, ← neg_smul, Matrix.isMetzler_add_smul_one_iff]; exact hM.isMetzler
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
    have h1 : ∑ j, s * (1 : Matrix ι ι ℝ) i j = s := by
      rw [← Finset.mul_sum]; simp [Matrix.one_apply]
    linarith [hM.row_sum_nonpos i]
  · simpa [neg_sub] using (PaperLib.ProbabilityTheory.isUnit_smul_one_sub hM hs).neg
/-- For `IsPhaseTypeSubintensity M` and `s ≥ 0`, `s • 1 - M` is a unit. -/
theorem IsPhaseTypeSubintensity.isUnit_smul_one_sub {M : Matrix ι ι ℝ}
    (hM : IsPhaseTypeSubintensity M) {s : ℝ} (hs : 0 ≤ s) :
    IsUnit (s • (1 : Matrix ι ι ℝ) - M) :=
  PaperLib.ProbabilityTheory.isUnit_smul_one_sub hM hs
/-- For `IsPhaseTypeSubintensity M` and `s ≥ 0`, `(s • 1 - M)⁻¹` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_inv_smul_one_sub {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M)
    {s : ℝ} (hs : 0 ≤ s) : ((s • (1 : Matrix ι ι ℝ) - M)⁻¹).IsEntrywiseNonneg := fun i j ↦ by
  rw [← PaperLib.ProbabilityTheory.phaseTypeResolvent_def]
  exact PaperLib.ProbabilityTheory.phaseTypeResolvent_apply_nonneg hM hs i j

/-- Integrability of `y ↦ Real.exp (-s * y)` against `phaseTypeDistMeasure α M` for `s ≥ 0`. -/
theorem integrable_exp_neg_mul_phaseTypeDistMeasure {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y : ℝ ↦ Real.exp (-s * y)) (phaseTypeDistMeasure α M) := by
  let _ := isProbabilityMeasure_phaseTypeDistMeasure hα hM
  have hint := PaperLib.ProbabilityTheory.integrableOn_exp_neg_Ici (phaseTypeDistMeasure α M) hs
  have hzero : IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y)) (Iio 0)
      (phaseTypeDistMeasure α M) := by
    rw [IntegrableOn, phaseTypeDistMeasure, Measure.restrict_eq_zero.mpr
      (PaperLib.ProbabilityTheory.phaseTypeMeasure_Iio_zero α M)]
    exact integrable_zero_measure
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hzero, by simpa [neg_mul] using hint⟩
/-- Integrability on `(0, ∞)` of `y ↦ Real.exp (-s * y) * phaseTypeDistPDFReal α M y` (`s ≥ 0`). -/
theorem integrableOn_exp_neg_mul_phaseTypeDistPDFReal_Ioi {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y) * phaseTypeDistPDFReal α M y) (Ioi 0) := by
  have hint := (integrable_phaseTypeDistMeasure_iff hα hM.isMetzler hM.row_sum_nonpos).mp
    (integrable_exp_neg_mul_phaseTypeDistMeasure hα hM hs)
  refine hint.integrableOn.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp [smul_eq_mul, mul_comm]
/-- Unilateral Laplace transform against `phaseTypeDistMeasure α M` for `s ≥ 0`. -/
theorem integral_exp_neg_mul_phaseTypeDistMeasure {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) {s : ℝ} (hs : 0 ≤ s) :
    ∫ y : ℝ, Real.exp (-s * y) ∂phaseTypeDistMeasure α M =
      dotProduct α ((s • (1 : Matrix ι ι ℝ) - M)⁻¹ *ᵥ phaseTypeExitVec M) := by
  have h := PaperLib.ProbabilityTheory.laplaceStieltjes_phaseTypeMeasure hα hM hs
  rw [← PaperLib.ProbabilityTheory.laplaceStieltjesDeriv_zero,
    PaperLib.ProbabilityTheory.laplaceStieltjesDeriv_eq_integral
      (PaperLib.ProbabilityTheory.phaseTypeMeasure_Iio_zero α M)] at h
  simpa [phaseTypeDistMeasure, PaperLib.ProbabilityTheory.phaseTypeResolvent_def, phaseTypeExitVec,
    dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, neg_mul] using h
/-- Unilateral Laplace transform on `(0, ∞)` for `s ≥ 0`. -/
theorem integral_exp_neg_mul_phaseTypeDistPDFReal_Ioi {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) {s : ℝ} (hs : 0 ≤ s) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-s * y) * phaseTypeDistPDFReal α M y =
      dotProduct α ((s • (1 : Matrix ι ι ℝ) - M)⁻¹ *ᵥ phaseTypeExitVec M) :=
  ((integral_phaseTypeDistMeasure_of_integrableOn_Ioi hα hM.isMetzler hM.row_sum_nonpos
    (integrableOn_exp_neg_mul_phaseTypeDistPDFReal_Ioi hα hM hs)).symm).trans
      (integral_exp_neg_mul_phaseTypeDistMeasure hα hM hs)
end PhaseTypeLaw

/-! ### 4. Mixtures, Exponential Specialization, Erlang(2), and Sharpness Witnesses -/

section MixturesAndExamples
section BlockMixtures
variable {ι₁ ι₂ : Type*}

/-- Mixture initial vector `β α₁ ⊕ (1 - β) α₂` on `ι₁ ⊕ ι₂`. -/
@[expose] def phaseTypeMixInit (β : ℝ) (α₁ : ι₁ → ℝ) (α₂ : ι₂ → ℝ) : ι₁ ⊕ ι₂ → ℝ :=
  Sum.elim (fun i ↦ β * α₁ i) (fun j ↦ (1 - β) * α₂ j)
/-- Block-diagonal direct-sum subintensity matrix `fromBlocks M₁ 0 0 M₂` on `ι₁ ⊕ ι₂`. -/
@[expose] def phaseTypeMixMatrix (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks M₁ 0 0 M₂
theorem phaseTypeMixInit_def (β : ℝ) (α₁ : ι₁ → ℝ) (α₂ : ι₂ → ℝ) :
    phaseTypeMixInit β α₁ α₂ = Sum.elim (fun i ↦ β * α₁ i) (fun j ↦ (1 - β) * α₂ j) := rfl
@[simp, grind =] theorem phaseTypeMixInit_inl (β : ℝ) (α₁ : ι₁ → ℝ) (α₂ : ι₂ → ℝ) (i : ι₁) :
    phaseTypeMixInit β α₁ α₂ (Sum.inl i) = β * α₁ i := rfl
@[simp, grind =] theorem phaseTypeMixInit_inr (β : ℝ) (α₁ : ι₁ → ℝ) (α₂ : ι₂ → ℝ) (j : ι₂) :
    phaseTypeMixInit β α₁ α₂ (Sum.inr j) = (1 - β) * α₂ j := rfl
theorem phaseTypeMixMatrix_def (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) :
    phaseTypeMixMatrix M₁ M₂ = Matrix.fromBlocks M₁ 0 0 M₂ := rfl
@[simp, grind =] theorem phaseTypeMixMatrix_inl_inl (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ)
    (i j : ι₁) : phaseTypeMixMatrix M₁ M₂ (Sum.inl i) (Sum.inl j) = M₁ i j := rfl
@[simp, grind =] theorem phaseTypeMixMatrix_inr_inr (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ)
    (i j : ι₂) : phaseTypeMixMatrix M₁ M₂ (Sum.inr i) (Sum.inr j) = M₂ i j := rfl
@[simp, grind =] theorem phaseTypeMixMatrix_inl_inr (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ)
    (i : ι₁) (j : ι₂) : phaseTypeMixMatrix M₁ M₂ (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] theorem phaseTypeMixMatrix_inr_inl (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ)
    (i : ι₂) (j : ι₁) : phaseTypeMixMatrix M₁ M₂ (Sum.inr i) (Sum.inl j) = 0 := rfl

variable [Fintype ι₁] [Fintype ι₂]
/-- Convex mixture of two phase-type initial distributions is a phase-type initial distribution. -/
theorem isPhaseTypeInitVec_phaseTypeMixInit {β : ℝ} (hβ : β ∈ Set.Icc 0 1) {α₁ : ι₁ → ℝ}
    {α₂ : ι₂ → ℝ} (h₁ : IsPhaseTypeInitVec α₁) (h₂ : IsPhaseTypeInitVec α₂) :
    IsPhaseTypeInitVec (phaseTypeMixInit β α₁ α₂) :=
  isPhaseTypeInitVec_iff.mpr
    ⟨fun x ↦ x.casesOn (fun i ↦ mul_nonneg hβ.1 (h₁.nonneg i))
      (fun j ↦ mul_nonneg (sub_nonneg.mpr hβ.2) (h₂.nonneg j)),
      by simp [Fintype.sum_sum_type, ← Finset.mul_sum, h₁.sum_eq_one, h₂.sum_eq_one]⟩
/-- Absorption exit vector of `phaseTypeMixMatrix M₁ M₂` is the direct sum of exit vectors. -/
theorem phaseTypeExitVec_phaseTypeMixMatrix (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) :
    phaseTypeExitVec (phaseTypeMixMatrix M₁ M₂) =
      Sum.elim (phaseTypeExitVec M₁) (phaseTypeExitVec M₂) := by
  ext x; rcases x with i | j <;> simp [phaseTypeExitVec_apply, Fintype.sum_sum_type]

variable [DecidableEq ι₁] [DecidableEq ι₂]
/-- Explicit inverse of `-phaseTypeMixMatrix M₁ M₂` for subintensity matrices `M₁, M₂`. -/
theorem inv_neg_phaseTypeMixMatrix {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (h₁ : IsPhaseTypeSubintensity M₁) (h₂ : IsPhaseTypeSubintensity M₂) :
    (-phaseTypeMixMatrix M₁ M₂)⁻¹ = Matrix.fromBlocks (-M₁)⁻¹ 0 0 (-M₂)⁻¹ := by
  have hdet₁ : IsUnit (-M₁).det := (Matrix.isUnit_iff_isUnit_det (-M₁)).mp h₁.isUnit_neg
  have hdet₂ : IsUnit (-M₂).det := (Matrix.isUnit_iff_isUnit_det (-M₂)).mp h₂.isUnit_neg
  refine Matrix.inv_eq_right_inv ?_
  rw [phaseTypeMixMatrix_def, Matrix.fromBlocks_neg, neg_zero, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv (-M₁) hdet₁, Matrix.mul_nonsing_inv (-M₂) hdet₂]
/-- Direct sum `phaseTypeMixMatrix M₁ M₂` of subintensity matrices is subintensity. -/
theorem isPhaseTypeSubintensity_phaseTypeMixMatrix {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (h₁ : IsPhaseTypeSubintensity M₁) (h₂ : IsPhaseTypeSubintensity M₂) :
    IsPhaseTypeSubintensity (phaseTypeMixMatrix M₁ M₂) := by
  have hMet : (phaseTypeMixMatrix M₁ M₂).IsMetzler := fun x y hxy ↦ by
    rcases x with i | i <;> rcases y with j | j
    · exact h₁.isMetzler.offDiag fun h ↦ hxy (congrArg Sum.inl h)
    · simp
    · simp
    · exact h₂.isMetzler.offDiag fun h ↦ hxy (congrArg Sum.inr h)
  have hrow : ∀ x, ∑ y, phaseTypeMixMatrix M₁ M₂ x y ≤ 0 := fun x ↦ by
    rcases x with i | j <;> simp [Fintype.sum_sum_type, h₁.row_sum_nonpos, h₂.row_sum_nonpos]
  obtain ⟨u₁, hu₁p, hu₁n⟩ :=
    (isPhaseTypeSubintensity_iff_exists_pos_mulVec_neg h₁.isMetzler h₁.row_sum_nonpos).mp h₁
  obtain ⟨u₂, hu₂p, hu₂n⟩ :=
    (isPhaseTypeSubintensity_iff_exists_pos_mulVec_neg h₂.isMetzler h₂.row_sum_nonpos).mp h₂
  refine (isPhaseTypeSubintensity_iff_exists_pos_mulVec_neg hMet hrow).mpr
    ⟨Sum.elim u₁ u₂, fun x ↦ Sum.casesOn x hu₁p hu₂p, fun x ↦ ?_⟩
  rw [phaseTypeMixMatrix_def, Matrix.fromBlocks_mulVec]
  rcases x with i | j <;>
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      Sum.elim_inl, Sum.elim_inr]
  · exact hu₁n i
  · exact hu₂n j
/-- Semigroup factorization of the block-diagonal mixture matrix. -/
theorem exp_smul_phaseTypeMixMatrix (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) (y : ℝ) :
    NormedSpace.exp (y • phaseTypeMixMatrix M₁ M₂) =
      Matrix.fromBlocks (NormedSpace.exp (y • M₁)) 0 0 (NormedSpace.exp (y • M₂)) := by
  simp only [phaseTypeMixMatrix_def, Matrix.fromBlocks_smul, smul_zero,
    Matrix.exp_fromBlocks_diagonal]
/-- Convex mixture identity for `phaseTypeDistSurvival`. -/
theorem phaseTypeDistSurvival_phaseTypeMix (β : ℝ) (α₁ : ι₁ → ℝ) (α₂ : ι₂ → ℝ)
    (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) (y : ℝ) :
    phaseTypeDistSurvival (phaseTypeMixInit β α₁ α₂) (phaseTypeMixMatrix M₁ M₂) y =
      β * phaseTypeDistSurvival α₁ M₁ y + (1 - β) * phaseTypeDistSurvival α₂ M₂ y := by
  by_cases hy : y < 0
  · simp [hy]
  · have hy0 : 0 ≤ y := le_of_not_gt hy
    rw [phaseTypeDistSurvival_of_nonneg _ _ hy0, phaseTypeDistSurvival_of_nonneg _ _ hy0,
      phaseTypeDistSurvival_of_nonneg _ _ hy0, exp_smul_phaseTypeMixMatrix,
      Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      phaseTypeMixInit_inl, phaseTypeMixInit_inr, Sum.elim_inl, Sum.elim_inr]
    simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
/-- Convex mixture identity for `phaseTypeDistCDF`. -/
theorem phaseTypeDistCDF_phaseTypeMix (β : ℝ) (α₁ : ι₁ → ℝ) (α₂ : ι₂ → ℝ) (M₁ : Matrix ι₁ ι₁ ℝ)
    (M₂ : Matrix ι₂ ι₂ ℝ) (y : ℝ) :
    phaseTypeDistCDF (phaseTypeMixInit β α₁ α₂) (phaseTypeMixMatrix M₁ M₂) y =
      β * phaseTypeDistCDF α₁ M₁ y + (1 - β) * phaseTypeDistCDF α₂ M₂ y := by
  simp only [phaseTypeDistCDF_eq_one_sub_phaseTypeDistSurvival, phaseTypeDistSurvival_phaseTypeMix]
  ring
/-- Convex mixture identity for `phaseTypeDistPDFReal`. -/
theorem phaseTypeDistPDFReal_phaseTypeMix (β : ℝ) (α₁ : ι₁ → ℝ) (α₂ : ι₂ → ℝ) (M₁ : Matrix ι₁ ι₁ ℝ)
    (M₂ : Matrix ι₂ ι₂ ℝ) (y : ℝ) :
    phaseTypeDistPDFReal (phaseTypeMixInit β α₁ α₂) (phaseTypeMixMatrix M₁ M₂) y =
      β * phaseTypeDistPDFReal α₁ M₁ y + (1 - β) * phaseTypeDistPDFReal α₂ M₂ y := by
  by_cases hy : y ≤ 0
  · simp [hy]
  · have hy_pos : 0 < y := lt_of_not_ge hy
    rw [phaseTypeDistPDFReal_of_pos _ _ hy_pos, phaseTypeDistPDFReal_of_pos _ _ hy_pos,
      phaseTypeDistPDFReal_of_pos _ _ hy_pos, exp_smul_phaseTypeMixMatrix,
      phaseTypeExitVec_phaseTypeMixMatrix, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      phaseTypeMixInit_inl, phaseTypeMixInit_inr, Sum.elim_inl, Sum.elim_inr]
    simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
/-- Convex mixture identity at the level of Borel measures on `ℝ`. -/
theorem phaseTypeDistMeasure_phaseTypeMix {β : ℝ} (hβ : β ∈ Set.Icc 0 1) {α₁ : ι₁ → ℝ} {α₂ : ι₂ → ℝ}
    (hα₁ : IsPhaseTypeInitVec α₁) (hα₂ : IsPhaseTypeInitVec α₂) {M₁ : Matrix ι₁ ι₁ ℝ}
    {M₂ : Matrix ι₂ ι₂ ℝ} (hM₁ : IsPhaseTypeSubintensity M₁) (hM₂ : IsPhaseTypeSubintensity M₂) :
    phaseTypeDistMeasure (phaseTypeMixInit β α₁ α₂) (phaseTypeMixMatrix M₁ M₂) =
      ENNReal.ofReal β • phaseTypeDistMeasure α₁ M₁ +
        ENNReal.ofReal (1 - β) • phaseTypeDistMeasure α₂ M₂ := by
  have hsum : phaseTypeDistPDF (phaseTypeMixInit β α₁ α₂) (phaseTypeMixMatrix M₁ M₂) =
      ENNReal.ofReal β • phaseTypeDistPDF α₁ M₁ +
        ENNReal.ofReal (1 - β) • phaseTypeDistPDF α₂ M₂ := by
    ext y
    have hp₁ := phaseTypeDistPDFReal_nonneg hα₁ hM₁.isMetzler hM₁.row_sum_nonpos y
    have hp₂ := phaseTypeDistPDFReal_nonneg hα₂ hM₂.isMetzler hM₂.row_sum_nonpos y
    simp only [phaseTypeDistPDF_def, phaseTypeDistPDFReal_phaseTypeMix, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ENNReal.ofReal_add (mul_nonneg hβ.1 hp₁) (mul_nonneg (sub_nonneg.mpr hβ.2) hp₂),
      ENNReal.ofReal_mul hβ.1, ENNReal.ofReal_mul (sub_nonneg.mpr hβ.2)]
  simp_rw [phaseTypeDistMeasure_def]
  rw [hsum,
    withDensity_add_left ((measurable_phaseTypeDistPDF α₁ M₁).const_smul _) _,
    withDensity_smul _ (measurable_phaseTypeDistPDF α₁ M₁),
    withDensity_smul _ (measurable_phaseTypeDistPDF α₂ M₂)]
end BlockMixtures

section ExponentialSpecialization
/-- Constant vector `1` on `Unit` is a phase-type initial distribution. -/
theorem isPhaseTypeInitVec_const_unit : IsPhaseTypeInitVec (fun _ : Unit ↦ (1 : ℝ)) :=
  isPhaseTypeInitVec_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩
/-- For `r > 0`, `-(r • 1)` on `Unit` is a phase-type subintensity matrix. -/
theorem isPhaseTypeSubintensity_neg_smul_one_unit {r : ℝ} (hr : 0 < r) :
    IsPhaseTypeSubintensity (-(r • (1 : Matrix Unit Unit ℝ))) := by
  have hMet : (-(r • (1 : Matrix Unit Unit ℝ))).IsMetzler := fun i j hij ↦ by
    cases i; cases j; exact absurd rfl hij
  have hrow : ∀ i : Unit, ∑ j : Unit, (-(r • (1 : Matrix Unit Unit ℝ))) i j ≤ 0 := fun ⟨⟩ ↦ by
    simp [hr.le]
  refine (isPhaseTypeSubintensity_iff_exists_pos_mulVec_neg hMet hrow).mpr
    ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun ⟨⟩ ↦ ?_⟩
  simp [Matrix.mulVec, dotProduct, hr]
/-- On `y ≠ 0`, the 1-phase density equals `exponentialPDFReal`. -/
theorem phaseTypeDistPDFReal_unit_eq_exponentialPDFReal (r : ℝ) {y : ℝ} (hy : y ≠ 0) :
    phaseTypeDistPDFReal (fun _ : Unit ↦ 1) (-(r • (1 : Matrix Unit Unit ℝ))) y =
      exponentialPDFReal r y := by
  by_cases hpos : 0 < y
  · rw [phaseTypeDistPDFReal_of_pos _ _ hpos,
      show y • (-(r • (1 : Matrix Unit Unit ℝ))) = (-r * y) • 1 by ext; simp [mul_comm],
      Matrix.exp_smul_one, exponentialPDFReal, gammaPDFReal, ite_eq_left hpos.le]
    simp [dotProduct, Matrix.mulVec]; ring
  · have hlt : y < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hy
    rw [phaseTypeDistPDFReal_of_nonpos _ _ hlt.le, exponentialPDFReal, gammaPDFReal,
      ite_eq_right (not_le.mpr hlt)]
/-- Exact measure identity `PH([1], [-r]) = expMeasure r`. -/
theorem phaseTypeDistMeasure_unit_eq_expMeasure (r : ℝ) :
    phaseTypeDistMeasure (fun _ : Unit ↦ 1) (-(r • (1 : Matrix Unit Unit ℝ))) =
      ProbabilityTheory.expMeasure r := by
  have hae : phaseTypeDistPDF (fun _ : Unit ↦ 1) (-(r • (1 : Matrix Unit Unit ℝ))) =ᵐ[volume]
      exponentialPDF r := by
    refine ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_) (measure_singleton (0 : ℝ)))
    by_contra hne
    exact hy (by simp [phaseTypeDistPDF_def, exponentialPDF,
      phaseTypeDistPDFReal_unit_eq_exponentialPDFReal r hne])
  have heq : ProbabilityTheory.expMeasure r = volume.withDensity (exponentialPDF r) := by
    rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]; rfl
  rw [phaseTypeDistMeasure_def, heq]
  exact withDensity_congr_ae hae
/-- Survival function of `PH([1], [-r])`. -/
theorem phaseTypeDistSurvival_unit (r y : ℝ) :
    phaseTypeDistSurvival (fun _ : Unit ↦ 1) (-(r • (1 : Matrix Unit Unit ℝ))) y =
      if y < 0 then 1 else Real.exp (-r * y) := by
  by_cases hy : y < 0
  · simp [hy]
  · have hy0 : 0 ≤ y := le_of_not_gt hy
    rw [phaseTypeDistSurvival_of_nonneg _ _ hy0, ite_eq_right hy,
      show y • (-(r • (1 : Matrix Unit Unit ℝ))) = (-r * y) • 1 by ext; simp [mul_comm],
      Matrix.exp_smul_one]
    simp [Matrix.mulVec, dotProduct]
/-- CDF of `PH([1], [-r])`. -/
theorem phaseTypeDistCDF_unit (r y : ℝ) :
    phaseTypeDistCDF (fun _ : Unit ↦ 1) (-(r • (1 : Matrix Unit Unit ℝ))) y =
      if y < 0 then 0 else 1 - Real.exp (-r * y) := by
  rw [phaseTypeDistCDF_eq_one_sub_phaseTypeDistSurvival, phaseTypeDistSurvival_unit]
  split_ifs <;> simp
end ExponentialSpecialization

section ErlangTwo
/-- Initial probability vector `![1, 0]` for the 2-phase Erlang distribution. -/
@[expose] def erlangTwoInit : Fin 2 → ℝ := ![1, 0]
/-- 2-phase Erlang subintensity matrix `!![-θ, θ; 0, -θ]` of rate `θ`. -/
@[expose] def erlangTwoSubintensity (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-θ, θ; 0, -θ]
theorem erlangTwoInit_def : erlangTwoInit = ![1, 0] := rfl
@[simp, grind =] theorem erlangTwoInit_zero : erlangTwoInit 0 = 1 := rfl
@[simp, grind =] theorem erlangTwoInit_one : erlangTwoInit 1 = 0 := rfl
theorem erlangTwoSubintensity_def (θ : ℝ) : erlangTwoSubintensity θ = !![-θ, θ; 0, -θ] := rfl
@[simp, grind =] theorem erlangTwoSubintensity_apply (θ : ℝ) (i j : Fin 2) :
    erlangTwoSubintensity θ i j = (!![-θ, θ; 0, -θ] : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl
/-- `erlangTwoInit` is a phase-type initial distribution. -/
theorem isPhaseTypeInitVec_erlangTwoInit : IsPhaseTypeInitVec erlangTwoInit :=
  isPhaseTypeInitVec_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [erlangTwoInit_def],
      by simp [erlangTwoInit_def, Fin.sum_univ_two]⟩
/-- Exit vector of `erlangTwoSubintensity θ` is `![0, θ]`. -/
theorem phaseTypeExitVec_erlangTwoSubintensity (θ : ℝ) :
    phaseTypeExitVec (erlangTwoSubintensity θ) = ![0, θ] := by
  ext i; fin_cases i <;> simp [phaseTypeExitVec_apply, erlangTwoSubintensity_def, Fin.sum_univ_two]
/-- Explicit Green inverse `(-erlangTwoSubintensity θ)⁻¹ = !![θ⁻¹, θ⁻¹; 0, θ⁻¹]` for `θ ≠ 0`. -/
theorem inv_neg_erlangTwoSubintensity {θ : ℝ} (hθ : θ ≠ 0) :
    (-erlangTwoSubintensity θ)⁻¹ = !![θ⁻¹, θ⁻¹; 0, θ⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [erlangTwoSubintensity_def, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hθ]
/-- For `θ > 0`, `erlangTwoSubintensity θ` is a phase-type subintensity matrix. -/
theorem isPhaseTypeSubintensity_erlangTwoSubintensity {θ : ℝ} (hθ : 0 < θ) :
    IsPhaseTypeSubintensity (erlangTwoSubintensity θ) := by
  have hMet : (erlangTwoSubintensity θ).IsMetzler := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [hθ.le] at *
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, erlangTwoSubintensity θ i j ≤ 0 := fun i ↦ by
    fin_cases i <;> simp [Fin.sum_univ_two, hθ.le]
  refine (isPhaseTypeSubintensity_iff_exists_pos_mulVec_neg hMet hrow).mpr
    ⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
/-- Exact matrix exponential of `y • erlangTwoSubintensity θ`. -/
theorem exp_smul_erlangTwoSubintensity (θ y : ℝ) :
    NormedSpace.exp (y • erlangTwoSubintensity θ) = Real.exp (-θ * y) • !![1, θ * y; 0, 1] := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hN2 : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hsplit : y • erlangTwoSubintensity θ =
      (-θ * y) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (θ * y) • N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [erlangTwoSubintensity_def, N] <;> ring
  have hexpN : NormedSpace.exp ((θ * y) • N) = !![1, θ * y; 0, 1] := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    have hvan : ∀ k ∉ Finset.range 2, ((k.factorial : ℝ)⁻¹) • ((θ * y) • N) ^ k = 0 := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (by simpa using hk))
      simp only [smul_pow, pow_add, hN2, mul_zero, smul_zero]
    dsimp only; rw [tsum_eq_sum hvan, Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_left ((θ * y) • N)).smul_left (-θ * y)),
    Matrix.exp_smul_one, Matrix.smul_mul, Matrix.one_mul, hexpN]
/-- Exact Lebesgue density of `Erlang(2, θ)`. -/
theorem phaseTypeDistPDFReal_erlangTwo (θ y : ℝ) :
    phaseTypeDistPDFReal erlangTwoInit (erlangTwoSubintensity θ) y =
      if y ≤ 0 then 0 else θ ^ 2 * y * Real.exp (-θ * y) := by
  by_cases hy : y ≤ 0
  · simp [hy]
  · rw [phaseTypeDistPDFReal_of_pos _ _ (lt_of_not_ge hy), ite_eq_right hy,
      exp_smul_erlangTwoSubintensity, phaseTypeExitVec_erlangTwoSubintensity, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    simp [erlangTwoInit_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
/-- Exact survival function of `Erlang(2, θ)`. -/
theorem phaseTypeDistSurvival_erlangTwo (θ y : ℝ) :
    phaseTypeDistSurvival erlangTwoInit (erlangTwoSubintensity θ) y =
      if y < 0 then 1 else (1 + θ * y) * Real.exp (-θ * y) := by
  by_cases hy : y < 0
  · simp [hy]
  · rw [phaseTypeDistSurvival_of_nonneg _ _ (le_of_not_gt hy), ite_eq_right hy,
      exp_smul_erlangTwoSubintensity, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp [erlangTwoInit_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
/-- Exact CDF of `Erlang(2, θ)`. -/
theorem phaseTypeDistCDF_erlangTwo (θ y : ℝ) :
    phaseTypeDistCDF erlangTwoInit (erlangTwoSubintensity θ) y =
      if y < 0 then 0 else 1 - (1 + θ * y) * Real.exp (-θ * y) := by
  rw [phaseTypeDistCDF_eq_one_sub_phaseTypeDistSurvival, phaseTypeDistSurvival_erlangTwo]
  split_ifs <;> simp
/-- Exact mean of `Erlang(2, θ)` equals `2 / θ` for `θ ≠ 0`. -/
theorem mean_erlangTwo {θ : ℝ} (hθ : θ ≠ 0) :
    dotProduct erlangTwoInit ((-erlangTwoSubintensity θ)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) = 2 / θ := by
  rw [inv_neg_erlangTwoSubintensity hθ]
  simp [erlangTwoInit_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
/-- Exact Laplace transform of `Erlang(2, θ)` equals `(θ / (s + θ)) ^ 2`. -/
theorem laplace_erlangTwo {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-s * y) *
        phaseTypeDistPDFReal erlangTwoInit (erlangTwoSubintensity θ) y = (θ / (s + θ)) ^ 2 := by
  rw [integral_exp_neg_mul_phaseTypeDistPDFReal_Ioi isPhaseTypeInitVec_erlangTwoInit
    (isPhaseTypeSubintensity_erlangTwoSubintensity hθ) hs]
  have hst : s + θ ≠ 0 := by linarith
  have hinv : (s • (1 : Matrix (Fin 2) (Fin 2) ℝ) - erlangTwoSubintensity θ)⁻¹ =
      !![(s + θ)⁻¹, θ * ((s + θ) ^ 2)⁻¹; 0, (s + θ)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [erlangTwoSubintensity_def, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hst]
    · field_simp [hst]; ring
    · field_simp [hst]
  rw [hinv, phaseTypeExitVec_erlangTwoSubintensity]
  simp [erlangTwoInit_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; field_simp [hst]
/-- Any convex mixture of two `Erlang(2)` distributions is a probability measure. -/
theorem isProbabilityMeasure_twoErlangMixture {β θ₁ θ₂ : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    IsProbabilityMeasure (phaseTypeDistMeasure (phaseTypeMixInit β erlangTwoInit erlangTwoInit)
      (phaseTypeMixMatrix (erlangTwoSubintensity θ₁) (erlangTwoSubintensity θ₂))) :=
  isProbabilityMeasure_phaseTypeDistMeasure
    (isPhaseTypeInitVec_phaseTypeMixInit hβ isPhaseTypeInitVec_erlangTwoInit
      isPhaseTypeInitVec_erlangTwoInit)
    (isPhaseTypeSubintensity_phaseTypeMixMatrix
      (isPhaseTypeSubintensity_erlangTwoSubintensity hθ₁)
      (isPhaseTypeSubintensity_erlangTwoSubintensity hθ₂))
/-- Explicit density of a two-`Erlang(2)` convex mixture. -/
theorem phaseTypeDistPDFReal_twoErlangMixture (β θ₁ θ₂ y : ℝ) :
    phaseTypeDistPDFReal (phaseTypeMixInit β erlangTwoInit erlangTwoInit)
      (phaseTypeMixMatrix (erlangTwoSubintensity θ₁) (erlangTwoSubintensity θ₂)) y =
      if y ≤ 0 then 0 else
        β * (θ₁ ^ 2 * y * Real.exp (-θ₁ * y)) + (1 - β) * (θ₂ ^ 2 * y * Real.exp (-θ₂ * y)) := by
  rw [phaseTypeDistPDFReal_phaseTypeMix, phaseTypeDistPDFReal_erlangTwo,
    phaseTypeDistPDFReal_erlangTwo]
  split_ifs <;> simp
/-- Exact mean of a two-`Erlang(2)` convex mixture equals `2 * (β / θ₁ + (1 - β) / θ₂)`. -/
theorem integral_id_twoErlangMixture {β θ₁ θ₂ : ℝ} (hβ : β ∈ Set.Icc 0 1) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) :
    ∫ y : ℝ, y ∂phaseTypeDistMeasure (phaseTypeMixInit β erlangTwoInit erlangTwoInit)
        (phaseTypeMixMatrix (erlangTwoSubintensity θ₁) (erlangTwoSubintensity θ₂)) =
      2 * (β / θ₁ + (1 - β) / θ₂) := by
  have hα := isPhaseTypeInitVec_phaseTypeMixInit hβ isPhaseTypeInitVec_erlangTwoInit
    isPhaseTypeInitVec_erlangTwoInit
  have hM₁ := isPhaseTypeSubintensity_erlangTwoSubintensity hθ₁
  have hM₂ := isPhaseTypeSubintensity_erlangTwoSubintensity hθ₂
  rw [integral_id_phaseTypeDistMeasure hα (isPhaseTypeSubintensity_phaseTypeMixMatrix hM₁ hM₂),
    inv_neg_phaseTypeMixMatrix hM₁ hM₂, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
    phaseTypeMixInit_inl, phaseTypeMixInit_inr, Sum.elim_inl, Sum.elim_inr]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change β * dotProduct erlangTwoInit ((-erlangTwoSubintensity θ₁)⁻¹ *ᵥ fun _ ↦ 1) +
    (1 - β) * dotProduct erlangTwoInit ((-erlangTwoSubintensity θ₂)⁻¹ *ᵥ fun _ ↦ 1) = _
  rw [mean_erlangTwo hθ₁.ne', mean_erlangTwo hθ₂.ne']; ring
end ErlangTwo

section Witnesses
/-- Non-vacuity witness: equal-weight mixture of `Erlang(2, 1)` and `Erlang(2, 2)`. -/
theorem exists_isProbabilityMeasure_fourPhase_nonExp :
    ∃ (α : Fin 2 ⊕ Fin 2 → ℝ) (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      IsPhaseTypeInitVec α ∧ IsPhaseTypeSubintensity M ∧
        IsProbabilityMeasure (phaseTypeDistMeasure α M) ∧
          ∫ y : ℝ, y ∂phaseTypeDistMeasure α M = 3 / 2 := by
  have hβ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨phaseTypeMixInit (1 / 2) erlangTwoInit erlangTwoInit,
    phaseTypeMixMatrix (erlangTwoSubintensity 1) (erlangTwoSubintensity 2),
    isPhaseTypeInitVec_phaseTypeMixInit hβ isPhaseTypeInitVec_erlangTwoInit
      isPhaseTypeInitVec_erlangTwoInit,
    isPhaseTypeSubintensity_phaseTypeMixMatrix
      (isPhaseTypeSubintensity_erlangTwoSubintensity zero_lt_one)
      (isPhaseTypeSubintensity_erlangTwoSubintensity zero_lt_two),
    isProbabilityMeasure_twoErlangMixture hβ zero_lt_one zero_lt_two, ?_⟩
  rw [integral_id_twoErlangMixture hβ zero_lt_one zero_lt_two]; norm_num
/-- Sharpness witness: vector summing to `1` with negative entry fails `IsPhaseTypeInitVec`. -/
theorem not_isPhaseTypeInitVec_neg :
    (∑ i : Fin 2, (![-1, 2] : Fin 2 → ℝ) i = 1) ∧ ¬ IsPhaseTypeInitVec (![-1, 2] : Fin 2 → ℝ) :=
  ⟨by norm_num [Fin.sum_univ_two], fun h ↦ by have h0 := h.nonneg 0; norm_num at h0⟩
/-- Sharpness witness: `0 : Matrix (Fin 2) (Fin 2) ℝ` fails `IsPhaseTypeSubintensity`. -/
theorem not_isPhaseTypeSubintensity_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsMetzler ∧
    (∀ i : Fin 2, ∑ j : Fin 2, (0 : Matrix (Fin 2) (Fin 2) ℝ) i j ≤ 0) ∧
    ¬ IsPhaseTypeSubintensity (0 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨Matrix.isMetzler_zero, fun _ ↦ by simp, fun h ↦ by have hd := h.diag_neg 0; norm_num at hd⟩
/-- Sharpness witness: `!![-2, -1; 0, -2]` fails `IsPhaseTypeSubintensity` (not Metzler). -/
theorem not_isPhaseTypeSubintensity_nonMetzler :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-2, -1; 0, -2]
    IsUnit M ∧ (∀ i : Fin 2, ∑ j : Fin 2, M i j ≤ 0) ∧ ¬ IsPhaseTypeSubintensity M := by
  intro M
  refine ⟨(Matrix.isUnit_iff_isUnit_det M).mpr (by simp [M, Matrix.det_fin_two]),
    fun i ↦ by fin_cases i <;> norm_num [M, Fin.sum_univ_two], fun h ↦ by
      have hoff := h.isMetzler.offDiag (show (0 : Fin 2) ≠ 1 by decide); norm_num [M] at hoff⟩
/-- Sharpness witness: `!![1, 0; 0, -1]` fails `IsPhaseTypeSubintensity` (row sum `> 0`). -/
theorem not_isPhaseTypeSubintensity_pos_row_sum :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    M.IsMetzler ∧ IsUnit M ∧ ¬ IsPhaseTypeSubintensity M := by
  intro M
  have hMet : M.IsMetzler := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
  refine ⟨hMet, (Matrix.isUnit_iff_isUnit_det M).mpr (by simp [M, Matrix.det_fin_two]),
    fun h ↦ by have hrow := h.row_sum_nonpos 0; norm_num [M, Fin.sum_univ_two] at hrow⟩
end Witnesses
end MixturesAndExamples

/-! ### 5. Compound Poisson Risk-Reserve Fluid Embedding -/

section RiskReserveFluidEmbedding
variable {ι : Type*}

/-- Phase-type risk-reserve fluid embedding generator `T_ruin(λ, α, M)` on `Unit ⊕ ι`. -/
@[expose] def phaseTypeRuinGen [Fintype ι] (lam : ℝ) (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ -lam) (Matrix.of fun _ j ↦ lam * α j)
    (Matrix.of fun i _ ↦ phaseTypeExitVec M i) M
theorem phaseTypeRuinGen_def [Fintype ι] (lam : ℝ) (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    phaseTypeRuinGen lam α M =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ -lam) (Matrix.of fun _ j ↦ lam * α j)
        (Matrix.of fun i _ ↦ phaseTypeExitVec M i) M := rfl
@[simp, grind =] theorem phaseTypeRuinGen_inl_inl [Fintype ι] (lam : ℝ) (α : ι → ℝ)
    (M : Matrix ι ι ℝ) (u v : Unit) : phaseTypeRuinGen lam α M (Sum.inl u) (Sum.inl v) = -lam :=
  rfl
@[simp, grind =] theorem phaseTypeRuinGen_inl_inr [Fintype ι] (lam : ℝ) (α : ι → ℝ)
    (M : Matrix ι ι ℝ) (u : Unit) (j : ι) :
    phaseTypeRuinGen lam α M (Sum.inl u) (Sum.inr j) = lam * α j := rfl
@[simp, grind =] theorem phaseTypeRuinGen_inr_inl [Fintype ι] (lam : ℝ) (α : ι → ℝ)
    (M : Matrix ι ι ℝ) (i : ι) (v : Unit) :
    phaseTypeRuinGen lam α M (Sum.inr i) (Sum.inl v) = phaseTypeExitVec M i := rfl
@[simp, grind =] theorem phaseTypeRuinGen_inr_inr [Fintype ι] (lam : ℝ) (α : ι → ℝ)
    (M : Matrix ι ι ℝ) (i j : ι) : phaseTypeRuinGen lam α M (Sum.inr i) (Sum.inr j) = M i j := rfl
/-- `phaseTypeRuinGen lam α M` is a conservative Markov generator on `Unit ⊕ ι`. -/
theorem isMarkovGenerator_phaseTypeRuinGen [Fintype ι] {lam : ℝ} (hlam : 0 ≤ lam) {α : ι → ℝ}
    (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ} (hMet : M.IsMetzler)
    (hrow : ∀ i, ∑ j, M i j ≤ 0) : (phaseTypeRuinGen lam α M).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
    · exact absurd rfl hxy
    · exact mul_nonneg hlam (hα.nonneg j)
    · exact phaseTypeExitVec_nonneg_of_row_sum_nonpos hrow i
    · exact hMet.offDiag fun h ↦ hxy (congrArg Sum.inr h)
  · rcases x with ⟨⟩ | i
    · simp [Fintype.sum_sum_type, ← Finset.mul_sum, hα.sum_eq_one]
    · simp [Fintype.sum_sum_type, phaseTypeExitVec_apply]

variable [Fintype ι] [DecidableEq ι]
/-- Normalized stationary vector on `Unit ⊕ ι` for `phaseTypeRuinGen lam α M`. -/
@[expose] def phaseTypeRuinStationary (lam : ℝ) (α : ι → ℝ) (M : Matrix ι ι ℝ) : Unit ⊕ ι → ℝ :=
  (1 + lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)))⁻¹ •
    Sum.elim (fun _ ↦ (1 : ℝ)) (fun j ↦ lam * (α ᵥ* (-M)⁻¹) j)
theorem phaseTypeRuinStationary_def (lam : ℝ) (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    phaseTypeRuinStationary lam α M = (1 + lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)))⁻¹ •
      Sum.elim (fun _ ↦ (1 : ℝ)) (fun j ↦ lam * (α ᵥ* (-M)⁻¹) j) := rfl
@[simp, grind =] theorem phaseTypeRuinStationary_inl (lam : ℝ) (α : ι → ℝ) (M : Matrix ι ι ℝ)
    (u : Unit) : phaseTypeRuinStationary lam α M (Sum.inl u) =
      (1 + lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)))⁻¹ := by
  simp [phaseTypeRuinStationary_def]
@[simp, grind =] theorem phaseTypeRuinStationary_inr (lam : ℝ) (α : ι → ℝ) (M : Matrix ι ι ℝ)
    (j : ι) : phaseTypeRuinStationary lam α M (Sum.inr j) =
      (1 + lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)))⁻¹ * (lam * (α ᵥ* (-M)⁻¹) j) := by
  simp [phaseTypeRuinStationary_def]

private lemma ruin_norm_pos {lam : ℝ} (hlam : 0 ≤ lam) {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    0 < 1 + lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) := by
  have hm : 0 ≤ dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hα.nonneg i) (hM.inv_neg_nonneg.mulVec_nonneg (fun _ ↦ zero_le_one) i)
  linarith [mul_nonneg hlam hm]

/-- Every entry of `phaseTypeRuinStationary` is nonnegative. -/
theorem phaseTypeRuinStationary_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {α : ι → ℝ}
    (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M)
    (x : Unit ⊕ ι) : 0 ≤ phaseTypeRuinStationary lam α M x := by
  have hZ := ruin_norm_pos hlam hα hM
  rcases x with ⟨⟩ | j
  · simp [inv_nonneg.mpr hZ.le]
  · rw [phaseTypeRuinStationary_inr]
    exact mul_nonneg (inv_nonneg.mpr hZ.le) (mul_nonneg hlam
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα.nonneg i) (hM.inv_neg_nonneg i j)))
/-- Coordinates of `phaseTypeRuinStationary` sum to `1`. -/
theorem sum_phaseTypeRuinStationary {lam : ℝ} (hlam : 0 ≤ lam) {α : ι → ℝ}
    (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    ∑ x : Unit ⊕ ι, phaseTypeRuinStationary lam α M x = 1 := by
  have hZ := ruin_norm_pos hlam hα hM
  have hdot : ∑ j : ι, (α ᵥ* (-M)⁻¹) j = dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) := by
    rw [Matrix.dotProduct_mulVec]; simp [dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [phaseTypeRuinStationary_inl, phaseTypeRuinStationary_inr, ← Finset.mul_sum, hdot]
  let Z : ℝ := 1 + lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ))
  change Z⁻¹ + Z⁻¹ * (lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) = 1
  calc Z⁻¹ + Z⁻¹ * (lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) = Z⁻¹ * Z := by dsimp [Z]; ring
    _ = 1 := inv_mul_cancel₀ hZ.ne'
/-- Left balance equation: `phaseTypeRuinStationary lam α M ᵥ* phaseTypeRuinGen lam α M = 0`. -/
theorem vecMul_phaseTypeRuinGen_stationary (lam : ℝ) {α : ι → ℝ} (hα : IsPhaseTypeInitVec α)
    {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    phaseTypeRuinStationary lam α M ᵥ* phaseTypeRuinGen lam α M = 0 := by
  have hrow : Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (fun j ↦ lam * (α ᵥ* (-M)⁻¹) j) ᵥ*
      phaseTypeRuinGen lam α M = 0 := by
    rw [phaseTypeRuinGen_def, Matrix.vecMul_fromBlocks]
    ext x; rcases x with ⟨⟩ | j
    · have hdot : dotProduct (α ᵥ* (-M)⁻¹) (phaseTypeExitVec M) = 1 := by
        rw [← Matrix.dotProduct_mulVec, inv_neg_mulVec_phaseTypeExitVec hM]
        simp [dotProduct, hα.sum_eq_one]
      simp only [Sum.elim_inl, Pi.add_apply, Pi.zero_apply]
      have hlhs : ((fun _ : Unit ↦ (1 : ℝ)) ᵥ* Matrix.of (fun _ _ ↦ -lam)) () +
          ((fun j ↦ lam * (α ᵥ* (-M)⁻¹) j) ᵥ* Matrix.of (fun i _ ↦ phaseTypeExitVec M i)) () =
          -lam + lam * dotProduct (α ᵥ* (-M)⁻¹) (phaseTypeExitVec M) := by
        change (∑ _ : Unit, 1 * -lam) +
          ∑ i : ι, lam * (α ᵥ* (-M)⁻¹) i * phaseTypeExitVec M i =
          -lam + lam * ∑ i : ι, (α ᵥ* (-M)⁻¹) i * phaseTypeExitVec M i
        simp only [Fintype.sum_unique, one_mul, Finset.mul_sum, mul_assoc]
      change ((fun _ : Unit ↦ (1 : ℝ)) ᵥ* Matrix.of (fun _ _ ↦ -lam)) () +
        ((fun j ↦ lam * (α ᵥ* (-M)⁻¹) j) ᵥ* Matrix.of (fun i _ ↦ phaseTypeExitVec M i)) () = 0
      rw [hlhs, hdot]; ring
    · have hinvM : (α ᵥ* (-M)⁻¹) ᵥ* M = -α := by
        rw [Matrix.vecMul_vecMul, inv_neg_mul_self hM.isUnit, Matrix.vecMul_neg, Matrix.vecMul_one]
      simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply]
      have hlhs : ((fun _ : Unit ↦ (1 : ℝ)) ᵥ* Matrix.of (fun (_ : Unit) k ↦ lam * α k)) j +
          ((fun i ↦ lam * (α ᵥ* (-M)⁻¹) i) ᵥ* M) j =
          lam * α j + lam * ((α ᵥ* (-M)⁻¹) ᵥ* M) j := by
        change (∑ _ : Unit, 1 * (lam * α j)) + ∑ i : ι, lam * (α ᵥ* (-M)⁻¹) i * M i j =
          lam * α j + lam * ∑ i : ι, (α ᵥ* (-M)⁻¹) i * M i j
        simp only [Fintype.sum_unique, one_mul, Finset.mul_sum, mul_assoc]
      change ((fun _ : Unit ↦ (1 : ℝ)) ᵥ* Matrix.of (fun (_ : Unit) k ↦ lam * α k)) j +
        ((fun i ↦ lam * (α ᵥ* (-M)⁻¹) i) ᵥ* M) j = 0
      rw [hlhs, congr_fun hinvM j, Pi.neg_apply]; ring
  rw [phaseTypeRuinStationary_def, Matrix.smul_vecMul, hrow, smul_zero]
/-- Continuous-time semigroup invariance under `phaseTypeRuinGen`. -/
theorem vecMul_exp_smul_phaseTypeRuinGen_stationary (lam : ℝ) {α : ι → ℝ}
    (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) (t : ℝ) :
    phaseTypeRuinStationary lam α M ᵥ* NormedSpace.exp (t • phaseTypeRuinGen lam α M) =
      phaseTypeRuinStationary lam α M :=
  Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero (vecMul_phaseTypeRuinGen_stationary lam hα hM) t
/-- Uniformized discrete-time stationarity for `phaseTypeRuinGen lam α M`. -/
theorem isStationaryMeasure_uniformizedChain_phaseTypeRuinGen (lam : ℝ) {α : ι → ℝ}
    (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) {Λ : ℝ}
    (hΛ : Λ ≠ 0) :
    IsStationaryMeasure (Matrix.uniformizedChain (phaseTypeRuinGen lam α M) Λ)
      (phaseTypeRuinStationary lam α M) :=
  (Matrix.isStationaryMeasure_uniformizedChain_iff (phaseTypeRuinGen lam α M) hΛ
    (phaseTypeRuinStationary lam α M)).mpr (vecMul_phaseTypeRuinGen_stationary lam hα hM)
/-- Stationary net fluid drift formula under premium rate `c` and claim drain rate `-1`. -/
theorem dotProduct_phaseTypeRuinStationary_drift (lam c : ℝ) (α : ι → ℝ) (M : Matrix ι ι ℝ) :
    dotProduct (phaseTypeRuinStationary lam α M) (Sum.elim (fun _ ↦ c) (fun _ ↦ (-1 : ℝ))) =
      (c - lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) /
        (1 + lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) := by
  have hdot : ∑ j : ι, (α ᵥ* (-M)⁻¹) j = dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) := by
    rw [Matrix.dotProduct_mulVec]; simp [dotProduct]
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [phaseTypeRuinStationary_inl, phaseTypeRuinStationary_inr, Sum.elim_inl, Sum.elim_inr]
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib, ← Finset.mul_sum, hdot]; ring
/-- Net fluid drift is strictly positive iff `lam * μ_PH < c`. -/
theorem phaseTypeRuinDrift_pos_iff {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ) {α : ι → ℝ}
    (hα : IsPhaseTypeInitVec α) {M : Matrix ι ι ℝ} (hM : IsPhaseTypeSubintensity M) :
    0 < dotProduct (phaseTypeRuinStationary lam α M) (Sum.elim (fun _ ↦ c) (fun _ ↦ (-1 : ℝ))) ↔
      lam * dotProduct α ((-M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) < c := by
  rw [dotProduct_phaseTypeRuinStationary_drift, div_pos_iff_of_pos_right (ruin_norm_pos hlam hα hM),
    sub_pos]
end RiskReserveFluidEmbedding

end ProbabilityTheory
