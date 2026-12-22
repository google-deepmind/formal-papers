module

public import PaperLib.Probability.Moments.Rosenthal
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Cdf.LatticeOscillation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Strong Laws of Large Numbers and Glivenko–Cantelli Theory for Triangular Arrays

Row-wise strong laws of large numbers, uniform Glivenko–Cantelli theorems, quenched-to-annealed
product convergence upgrades, and logarithmic sample-size sharpness counterexamples for row-wise
independent triangular arrays `(X n i)_{n ∈ ℕ, i < k n}` with no cross-row independence assumed.

## Main declarations

* Averages/CDFs: `PaperLib.ProbabilityTheory.rowAvg`,
  `PaperLib.ProbabilityTheory.rowEmpiricalCdf`, `PaperLib.ProbabilityTheory.rowEmpiricalCdfMV`,
  `PaperLib.ProbabilityTheory.rowAvgLaw`, `PaperLib.ProbabilityTheory.rowAvgCdfMV`.
* `(2 + δ)`-moment SLLN: `PaperLib.ProbabilityTheory.integral_rpow_abs_sum_le_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.measureReal_abs_rowAvg_ge_le_of_moment_rpow`,
  `PaperLib.ProbabilityTheory.ae_tendsto_rowAvg_zero_of_moment_rpow_summable`,
  `PaperLib.ProbabilityTheory.ae_tendsto_rowAvg_zero_of_moment_rpow_eventually_le`,
  `PaperLib.ProbabilityTheory.ae_tendsto_rowAvg_zero_of_moment_rpow_strictMono`.
* Bounded Hoeffding SLLN: `PaperLib.ProbabilityTheory.summable_exp_neg_mul_of_tendsto_div_log`,
  `PaperLib.ProbabilityTheory.summable_exp_neg_mul_of_strictMono`,
  `PaperLib.ProbabilityTheory.tendsto_atTop_of_summable_exp_neg_mul`,
  `PaperLib.ProbabilityTheory.measureReal_abs_rowAvg_sub_ge_le_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.ae_tendsto_rowAvg_zero_of_bdd_summable_exp`,
  `PaperLib.ProbabilityTheory.ae_tendsto_rowAvg_zero_of_bdd_tendsto_div_log`,
  `PaperLib.ProbabilityTheory.ae_tendsto_rowAvg_zero_of_bdd_strictMono`.
* Uniform 1D and multivariate Glivenko–Cantelli:
  `PaperLib.ProbabilityTheory.iSup_abs_cdf_sub_le_inv_add_sup_quantile`,
  `PaperLib.ProbabilityTheory.measureReal_iSup_abs_rowEmpiricalCdf_sub_ge_le`,
  `PaperLib.ProbabilityTheory.ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_avgCdf`,
  `PaperLib.ProbabilityTheory.ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_cdf`,
  `PaperLib.ProbabilityTheory.ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_of_tendstoUniformly`,
  `PaperLib.ProbabilityTheory.ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_of_continuous_cdf`,
  `PaperLib.ProbabilityTheory.ae_tendsto_iSup_abs_rowEmpiricalCdfMV_sub_unitCube`,
  `PaperLib.ProbabilityTheory.ae_tendsto_iSup_abs_rowEmpiricalCdfMV_sub_of_continuous_cdf`.
* Quenched-to-annealed and sharpness: `PaperLib.ProbabilityTheory.ae_prod_of_ae_slice`,
  `PaperLib.ProbabilityTheory.ae_prod_tendsto_of_ae_slice`,
  `PaperLib.ProbabilityTheory.ae_prod_tendsto_of_ae_slice_aemeasurable`,
  `PaperLib.ProbabilityTheory.exists_monotone_tendsto_atTop_not_ae_rowAvg_zero`,
  `PaperLib.ProbabilityTheory.exists_strictMono_ae_rowAvg_zero`.

## References

* Youri Davydov, Arkady Tempelman, *Randomized limit theorems for stationary ergodic random
  processes and fields*, arXiv:2201.08981 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter Finset MeasureTheory Set TauCeti.Probability
open scoped Topology ENNReal NNReal unitInterval

namespace PaperLib.ProbabilityTheory
open _root_.ProbabilityTheory

/-! ### 1. Row Averages and Row Empirical Distribution Functions -/

section RowAverages

variable {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The `n`-th row arithmetic average `(k n : ℝ)⁻¹ • ∑ i ∈ Finset.range (k n), X n i ω`
(returning `0` when `k n = 0`). -/
@[expose] noncomputable def rowAvg (k : ℕ → ℕ) (X : ℕ → ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  ((k n : ℝ)⁻¹) • ∑ i ∈ Finset.range (k n), X n i ω

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rowAvg`. -/
theorem rowAvg_def (k : ℕ → ℕ) (X : ℕ → ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    rowAvg k X n ω = ((k n : ℝ)⁻¹) • ∑ i ∈ Finset.range (k n), X n i ω := rfl

/-- Scalar-multiplication form of `rowAvg` for real-valued triangular arrays. -/
theorem rowAvg_real_eq (k : ℕ → ℕ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rowAvg k X n ω = (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), X n i ω := smul_eq_mul _ _

/-- The row average of the zero array is `0`. -/
@[simp, grind =] theorem rowAvg_zero (k : ℕ → ℕ) (n : ℕ) (ω : Ω) :
    rowAvg k (0 : ℕ → ℕ → Ω → E) n ω = 0 := by simp [rowAvg]

/-- An empty row (`k n = 0`) has zero row average. -/
@[simp, grind =] theorem rowAvg_of_zero {k : ℕ → ℕ} {n : ℕ} (hk : k n = 0)
    (X : ℕ → ℕ → Ω → E) (ω : Ω) : rowAvg k X n ω = 0 := by simp [rowAvg, hk]

/-- Congruence in the row entries on `i < k n`. -/
theorem rowAvg_congr {k : ℕ → ℕ} {X Y : ℕ → ℕ → Ω → E} {n : ℕ} {ω : Ω}
    (h : ∀ i < k n, X n i ω = Y n i ω) : rowAvg k X n ω = rowAvg k Y n ω := by
  simp only [rowAvg]; congr 1; exact Finset.sum_congr rfl fun i hi ↦ h i (Finset.mem_range.mp hi)

/-- The row average of a constant entry `c` on a nonempty row equals `c`. -/
theorem rowAvg_const {k : ℕ → ℕ} {n : ℕ} (hk : 0 < k n) (c : E) (ω : Ω) :
    rowAvg k (fun _ _ _ ↦ c) n ω = c := by
  rw [rowAvg_def, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), one_smul]

/-- Additivity of `rowAvg` in the array. -/
theorem rowAvg_add (k : ℕ → ℕ) (X Y : ℕ → ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    rowAvg k (X + Y) n ω = rowAvg k X n ω + rowAvg k Y n ω := by
  simp [rowAvg_def, Finset.sum_add_distrib, smul_add]

/-- Real scalar homogeneity of `rowAvg` in the array. -/
theorem rowAvg_smul (k : ℕ → ℕ) (c : ℝ) (X : ℕ → ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    rowAvg k (fun n i ω ↦ c • X n i ω) n ω = c • rowAvg k X n ω := by
  rw [rowAvg_def, rowAvg_def, ← Finset.smul_sum, smul_comm]

end RowAverages

section RowAveragesNormed
variable {Ω E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Triangle inequality for the norm of `rowAvg`. -/
theorem norm_rowAvg_le (k : ℕ → ℕ) (X : ℕ → ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ‖rowAvg k X n ω‖ ≤ (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), ‖X n i ω‖ := by
  rw [rowAvg_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Uniform entrywise norm bound on `rowAvg`. -/
theorem norm_rowAvg_le_of_le {k : ℕ → ℕ} {X : ℕ → ℕ → Ω → E} {n : ℕ} {ω : Ω}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i < k n, ‖X n i ω‖ ≤ B) : ‖rowAvg k X n ω‖ ≤ B := by
  by_cases hk : k n = 0
  · simp [rowAvg_of_zero hk, hB]
  · refine (norm_rowAvg_le k X n ω).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun i hi ↦ h i (Finset.mem_range.mp hi)) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk), one_mul]

end RowAveragesNormed

section RowEmpiricalCdf
variable {Ω : Type*}

private lemma inv_mul_sum_ite_le_one (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (if p i then (1 : ℝ) else 0) ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm]
  · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
      split_ifs <;> norm_num) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm)]

/-- The `n`-th row 1D empirical CDF of `Y : ℕ → ℕ → Ω → ℝ`. -/
@[expose] noncomputable def rowEmpiricalCdf (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), if Y n i ω ≤ x then (1 : ℝ) else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rowEmpiricalCdf`. -/
theorem rowEmpiricalCdf_def (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (x : ℝ) : rowEmpiricalCdf k Y n ω x =
      (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n),
        if Y n i ω ≤ x then (1 : ℝ) else 0 := rfl

/-- Expressing `rowEmpiricalCdf` as a `rowAvg` of threshold indicators. -/
theorem rowEmpiricalCdf_eq_rowAvg (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (x : ℝ) : rowEmpiricalCdf k Y n ω x =
      rowAvg k (fun m i ω' ↦ if Y m i ω' ≤ x then (1 : ℝ) else 0) n ω := by
  rw [rowEmpiricalCdf_def, rowAvg_real_eq]

/-- An empty row (`k n = 0`) has identically zero row empirical CDF. -/
@[simp, grind =] theorem rowEmpiricalCdf_of_zero {k : ℕ → ℕ} {n : ℕ} (hk : k n = 0)
    (Y : ℕ → ℕ → Ω → ℝ) (ω : Ω) (x : ℝ) : rowEmpiricalCdf k Y n ω x = 0 := by
  simp [rowEmpiricalCdf, hk]

/-- Nonnegativity of `rowEmpiricalCdf`. -/
theorem rowEmpiricalCdf_nonneg (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (x : ℝ) : 0 ≤ rowEmpiricalCdf k Y n ω x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Upper bound `1` for `rowEmpiricalCdf`. -/
theorem rowEmpiricalCdf_le_one (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (x : ℝ) : rowEmpiricalCdf k Y n ω x ≤ 1 :=
  inv_mul_sum_ite_le_one (k n) (fun i ↦ Y n i ω ≤ x)

/-- Monotonicity of `rowEmpiricalCdf` in the threshold `x : ℝ`. -/
theorem monotone_rowEmpiricalCdf (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : Monotone (rowEmpiricalCdf k Y n ω) := fun _ _ hxy ↦ by
  rw [rowEmpiricalCdf_def, rowEmpiricalCdf_def]; gcongr with i _
  split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd (h1.trans hxy) h2 | norm_num

/-- The `n`-th row multivariate empirical CDF of `Y : ℕ → ℕ → Ω → (Fin l → ℝ)`. -/
@[expose] noncomputable def rowEmpiricalCdfMV {l : ℕ} (k : ℕ → ℕ)
    (Y : ℕ → ℕ → Ω → (Fin l → ℝ)) (n : ℕ) (ω : Ω) (x : Fin l → ℝ) : ℝ :=
  (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n),
    if ∀ j, Y n i ω j ≤ x j then (1 : ℝ) else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rowEmpiricalCdfMV`. -/
theorem rowEmpiricalCdfMV_def {l : ℕ} (k : ℕ → ℕ)
    (Y : ℕ → ℕ → Ω → (Fin l → ℝ)) (n : ℕ) (ω : Ω) (x : Fin l → ℝ) :
    rowEmpiricalCdfMV k Y n ω x = (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n),
      if ∀ j, Y n i ω j ≤ x j then (1 : ℝ) else 0 := rfl

/-- An empty row (`k n = 0`) has identically zero multivariate row empirical CDF. -/
@[simp, grind =] theorem rowEmpiricalCdfMV_of_zero {l : ℕ} {k : ℕ → ℕ} {n : ℕ}
    (hk : k n = 0) (Y : ℕ → ℕ → Ω → (Fin l → ℝ)) (ω : Ω) (x : Fin l → ℝ) :
    rowEmpiricalCdfMV k Y n ω x = 0 := by simp [rowEmpiricalCdfMV, hk]

/-- Nonnegativity of `rowEmpiricalCdfMV`. -/
theorem rowEmpiricalCdfMV_nonneg {l : ℕ} (k : ℕ → ℕ)
    (Y : ℕ → ℕ → Ω → (Fin l → ℝ)) (n : ℕ) (ω : Ω) (x : Fin l → ℝ) :
    0 ≤ rowEmpiricalCdfMV k Y n ω x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Upper bound `1` for `rowEmpiricalCdfMV`. -/
theorem rowEmpiricalCdfMV_le_one {l : ℕ} (k : ℕ → ℕ)
    (Y : ℕ → ℕ → Ω → (Fin l → ℝ)) (n : ℕ) (ω : Ω) (x : Fin l → ℝ) :
    rowEmpiricalCdfMV k Y n ω x ≤ 1 :=
  inv_mul_sum_ite_le_one (k n) (fun i ↦ ∀ j, Y n i ω j ≤ x j)

/-- Coordinatewise monotonicity of `rowEmpiricalCdfMV`. -/
theorem monotone_rowEmpiricalCdfMV {l : ℕ} (k : ℕ → ℕ)
    (Y : ℕ → ℕ → Ω → (Fin l → ℝ)) (n : ℕ) (ω : Ω) :
    Monotone (rowEmpiricalCdfMV k Y n ω) := fun _ _ hxy ↦ by
  rw [rowEmpiricalCdfMV_def, rowEmpiricalCdfMV_def]; gcongr with i _
  split_ifs with h1 h2 <;>
    first | exact le_rfl | exact absurd (fun j ↦ (h1 j).trans (hxy j)) h2 | norm_num

/-- Nontriviality witness for `rowAvg` and `rowEmpiricalCdf` on `ℝ` with `k n = n + 1`. -/
theorem exists_nontrivial_rowAvg_and_rowEmpiricalCdf :
    (∀ n : ℕ, rowAvg (fun m ↦ m + 1) (fun (_ _ : ℕ) (_ : ℝ) ↦ (1 : ℝ)) n 0 = 1) ∧
    (∀ n : ℕ,
      rowEmpiricalCdf (fun m ↦ m + 1) (fun (_ _ : ℕ) (ω : ℝ) ↦ ω) n 0 (-1) = 0 ∧
      rowEmpiricalCdf (fun m ↦ m + 1) (fun (_ _ : ℕ) (ω : ℝ) ↦ ω) n 0 1 = 1) :=
  ⟨fun n ↦ rowAvg_const (Nat.succ_pos n) (1 : ℝ) 0, fun n ↦
    ⟨by simp [rowEmpiricalCdf_def],
      by simp [rowEmpiricalCdf_def, inv_mul_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0)]⟩⟩

end RowEmpiricalCdf

/-! ### 2. Row-Wise Independent `(2 + δ)`-Moment Strong Law (Hu–Móricz–Taylor) -/

section MomentSLLN

/-- If `1 < q` and `∀ᶠ n in atTop, n ≤ k n`, then `(k n : ℝ) ^ (-q)` is summable. -/
theorem summable_rpow_neg_of_eventually_le {k : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hk : ∀ᶠ n in atTop, n ≤ k n) : Summable (fun n : ℕ ↦ (k n : ℝ) ^ (-q)) := by
  refine (Real.summable_nat_rpow_inv.mpr hq).of_norm_bounded_eventually
    (Nat.cofinite_eq_atTop ▸ ?_)
  filter_upwards [hk, Filter.eventually_ge_atTop 1] with n hnk hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Real.rpow_neg hn_pos.le]
  exact Real.rpow_le_rpow_of_nonpos hn_pos (Nat.cast_le.mpr hnk) (by linarith)

/-- If `1 < q` and `StrictMono k`, then `(k n : ℝ) ^ (-q)` is summable. -/
theorem summable_rpow_neg_of_strictMono {k : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hk : StrictMono k) : Summable (fun n : ℕ ↦ (k n : ℝ) ^ (-q)) :=
  summable_rpow_neg_of_eventually_le hq (Eventually.of_forall hk.id_le)

private lemma eLpNorm_rpow_eq_ofReal_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    eLpNorm f (ENNReal.ofReal p) P ^ p = ENNReal.ofReal (∫ ω, |f ω| ^ p ∂P) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hcongr : (fun ω ↦ ‖f ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal (|f ω| ^ p) :=
    funext fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hf_int : Integrable (fun ω ↦ |f ω| ^ p) P := by
    refine ⟨(hf.aemeasurable.norm.pow_const p).aestronglyMeasurable,
      (lintegral_mono (g := fun ω ↦ ‖f ω‖ₑ ^ p) fun ω ↦ ?_).trans_lt ?_⟩
    · rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p), ← congr_fun hcongr ω]
    · simpa [ENNReal.toReal_ofReal hp.le] using
        lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    hcongr, ← ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]

private lemma ae_tendsto_zero_of_tail_summable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} (hf_nn : ∀ n ω, 0 ≤ f n ω)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, P.real {ω | ε ≤ f n ω} ≤ u n) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 0) := by
  have hae : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, f n ω < 1 / ((m : ℝ) + 1) := fun m ↦ by
    set ε : ℝ := 1 / ((m : ℝ) + 1); obtain ⟨u, hu_sum, hu_le⟩ := hbound ε (by positivity)
    have hsum : Summable (fun n ↦ P.real {ω | ε ≤ f n ω}) :=
      hu_sum.of_norm_bounded_eventually (Nat.cofinite_eq_atTop ▸ hu_le.mono fun _ hn ↦ by
        rwa [Real.norm_of_nonneg measureReal_nonneg])
    have htop : ∑' n : ℕ, P {ω | ε ≤ f n ω} ≠ ∞ := by
      rw [show (fun n ↦ P {ω | ε ≤ f n ω}) = fun n ↦ ENNReal.ofReal (P.real {ω | ε ≤ f n ω}) from
          funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
      exact ENNReal.ofReal_ne_top
    exact (ae_eventually_notMem htop).mono fun _ hω ↦ hω.mono fun _ hn ↦ lt_of_not_ge hn
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact ((eventually_atTop.mp (hω m)).imp fun N hN n hn ↦
    by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn n ω)]; exact (hN n hn).trans hm)

section MomentProb
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Explicit `(2 + δ)`-moment Rosenthal bound for finite sums of independent centered random
variables**: for `0 < δ`, `0 ≤ M`, `s : Finset ι`, and independent centered `Z` on `s` with
`∫ |Z i| ^ (2 + δ) ∂P ≤ M`, `∫ |∑ i ∈ s, Z i| ^ (2 + δ) ∂P` is at most
`(rosenthalExplicitConst * rosenthalOrderScale (2 + δ)) ^ (2 + δ) * M * (s.card : ℝ) ^ (1 + δ / 2)`.
-/
theorem integral_rpow_abs_sum_le_of_iIndepFun {ι : Type*} {Z : ι → Ω → ℝ} {s : Finset ι}
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hindep : iIndepFun (s.restrict Z) P)
    (hmean : ∀ i ∈ s, ∫ ω, Z i ω ∂P = 0)
    (hLp : ∀ i ∈ s, MemLp (Z i) (ENNReal.ofReal (2 + δ)) P)
    (hmoment : ∀ i ∈ s, ∫ ω, |Z i ω| ^ (2 + δ) ∂P ≤ M) :
    ∫ ω, |∑ i ∈ s, Z i ω| ^ (2 + δ) ∂P ≤
      (rosenthalExplicitConst * rosenthalOrderScale (2 + δ)) ^ (2 + δ) * M *
        (s.card : ℝ) ^ (1 + δ / 2) := by
  set p : ℝ := 2 + δ; set C : ℝ := rosenthalExplicitConst * rosenthalOrderScale p
  have hp2 : 2 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hC_nn : 0 ≤ C := mul_nonneg rosenthalExplicitConst_pos.le (rosenthalOrderScale_pos hp2).le
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    simp only [Finset.sum_empty, abs_zero, Real.zero_rpow hp_pos.ne', integral_zero]; positivity
  · have hs_ge1 : (1 : ℝ) ≤ s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
    let Y : ↥s → Ω → ℝ := s.restrict Z
    have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp2
    have hsum_eq : (fun ω ↦ ∑ i : ↥s, Y i ω) = fun ω ↦ ∑ i ∈ s, Z i ω :=
      funext fun ω ↦ Finset.sum_coe_sort s fun i ↦ Z i ω
    have hY_pow : ∀ i : ↥s, eLpNorm (Y i) (ENNReal.ofReal p) P ^ p ≤ ENNReal.ofReal M :=
      fun i ↦ eLpNorm_rpow_eq_ofReal_integral hp_pos (hLp i.val i.property) ▸
        ENNReal.ofReal_le_ofReal (hmoment i.val i.property)
    have hY_eLp : ∀ i : ↥s,
        eLpNorm (Y i) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (M ^ (1 / p)) := fun i ↦ by
      have h1 := ENNReal.rpow_le_rpow (hY_pow i) (by positivity : 0 ≤ 1 / p)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hM (by positivity)] at h1
    have hL2 : eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) 2 P ≤
        ENNReal.ofReal ((s.card : ℝ) ^ (1 / 2 : ℝ) * M ^ (1 / p)) := by
      rw [← hsum_eq, hindep.eLpNorm_sum_two_eq (fun i _ ↦ hmean i.val i.property)
        fun i _ ↦ (hLp i.val i.property).mono_exponent h2le]
      refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ (ENNReal.rpow_le_rpow
        ((eLpNorm_le_eLpNorm_of_exponent_le (μ := P) h2le (f := Y i)).trans (hY_eLp i))
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by rw [ENNReal.ofReal_rpow_of_nonneg
          (Real.rpow_nonneg hM _) (by norm_num), ← Real.rpow_mul hM, one_div_mul_eq_div]))
        (by norm_num)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
        show (2 / p) * (1 / 2 : ℝ) = 1 / p by ring]
    have hLp_sum : (∑ i : ↥s, eLpNorm (s.restrict Z i) (ENNReal.ofReal p) P ^ p) ^ (1 / p) ≤
        ENNReal.ofReal ((s.card : ℝ) ^ (1 / 2 : ℝ) * M ^ (1 / p)) := by
      refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal M)
        fun i _ ↦ hY_pow i) (by positivity)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow (Nat.cast_nonneg _) hM]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
        hs_ge1 (one_div_le_one_div_of_le (by norm_num) hp2)) (Real.rpow_nonneg hM _))
    have hpow := ENNReal.rpow_le_rpow ((hsum_eq ▸ eLpNorm_sum_le_explicit_rosenthal hp2 hindep
      (fun i _ ↦ hmean i.val i.property) (fun i _ ↦ hLp i.val i.property)).trans
          ((mul_le_mul_of_nonneg_left
      (max_le hL2 hLp_sum) bot_le).trans_eq (ENNReal.ofReal_mul hC_nn).symm)) hp_pos.le
    rw [eLpNorm_rpow_eq_ofReal_integral hp_pos (memLp_finsetSum s hLp),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at hpow
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow).trans_eq ?_
    rw [Real.mul_rpow hC_nn (by positivity), Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _),
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul hM, one_div_mul_cancel hp_pos.ne',
      Real.rpow_one, show (1 / 2 : ℝ) * p = 1 + δ / 2 by dsimp only [p]; ring]; ring

variable {k : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ} {δ M : ℝ}

/-- Markov tail inequality for `|rowAvg k X n|` under a uniform `(2 + δ)`-moment bound. -/
theorem measureReal_abs_rowAvg_ge_le_of_moment_rpow {ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (n : ℕ) (hindep : iIndepFun ((Finset.range (k n)).restrict (X n)) P)
    (hmean : ∀ i < k n, ∫ ω, X n i ω ∂P = 0)
    (hLp : ∀ i < k n, MemLp (X n i) (ENNReal.ofReal (2 + δ)) P)
    (hmoment : ∀ i < k n, ∫ ω, |X n i ω| ^ (2 + δ) ∂P ≤ M) :
    P.real {ω | ε ≤ |rowAvg k X n ω|} ≤
      ((rosenthalExplicitConst * rosenthalOrderScale (2 + δ)) ^ (2 + δ) * max M 0 /
        ε ^ (2 + δ)) * (k n : ℝ) ^ (-(1 + δ / 2)) := by
  set p : ℝ := 2 + δ
  have hp2 : 2 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hC : 0 ≤ (rosenthalExplicitConst * rosenthalOrderScale p) ^ p :=
    Real.rpow_nonneg (mul_nonneg rosenthalExplicitConst_pos.le (rosenthalOrderScale_pos hp2).le) p
  by_cases hk : k n = 0
  · simp only [rowAvg_of_zero hk, abs_zero, hk, Nat.cast_zero]
    rw [show {_ω : Ω | ε ≤ 0} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hε.not_ge h, measureReal_empty]
    positivity
  · have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hεk_pos : 0 < ε * k n := mul_pos hε hk_pos
    have hs_mom : ∫ ω, |∑ i ∈ Finset.range (k n), X n i ω| ^ p ∂P ≤
        (rosenthalExplicitConst * rosenthalOrderScale p) ^ p * max M 0 *
          (k n : ℝ) ^ (1 + δ / 2) := by
      simpa only [Finset.card_range] using integral_rpow_abs_sum_le_of_iIndepFun hδ
        (le_max_right M 0) hindep (fun i hi ↦ hmean i (Finset.mem_range.mp hi))
        (fun i hi ↦ hLp i (Finset.mem_range.mp hi))
        (fun i hi ↦ (hmoment i (Finset.mem_range.mp hi)).trans (le_max_left M 0))
    have hmarkov := mul_meas_ge_le_pow_eLpNorm' P (by simp [hp_pos] : ENNReal.ofReal p ≠ 0)
      ENNReal.ofReal_ne_top (f := fun ω ↦ ∑ i ∈ Finset.range (k n), X n i ω)
      (ENNReal.ofReal (ε * k n))
    rw [ENNReal.toReal_ofReal hp_pos.le, eLpNorm_rpow_eq_ofReal_integral hp_pos
      (memLp_finsetSum (Finset.range (k n)) fun i hi ↦ hLp i (Finset.mem_range.mp hi)),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at hmarkov
    have hmeas_le : P {ω | ENNReal.ofReal (ε * k n) ≤
          ‖∑ i ∈ Finset.range (k n), X n i ω‖ₑ} ≤
        ENNReal.ofReal
          ((∫ ω, |∑ i ∈ Finset.range (k n), X n i ω| ^ p ∂P) / (ε * k n) ^ p) :=
      (ENNReal.mul_le_mul_iff_right (by simp [Real.rpow_pos_of_pos hεk_pos p])
        ENNReal.ofReal_ne_top).mp (hmarkov.trans_eq (by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hεk_pos.le p),
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hεk_pos p).ne']))
    rw [show {ω | ε ≤ |rowAvg k X n ω|} =
        {ω | ENNReal.ofReal (ε * k n) ≤ ‖∑ i ∈ Finset.range (k n), X n i ω‖ₑ} from
      Set.ext fun ω ↦ by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, rowAvg_real_eq, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hk_pos.le), Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), ← div_eq_inv_mul, le_div_iff₀ hk_pos],
      Measure.real_def]
    refine ((ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas_le).trans
      (div_le_div_of_nonneg_right hs_mom (Real.rpow_nonneg hεk_pos.le p))).trans_eq ?_
    rw [Real.mul_rpow hε.le hk_pos.le,
      show -(1 + δ / 2) = (1 + δ / 2) - p by dsimp only [p]; ring, Real.rpow_sub hk_pos]; ring

/-- **Hu–Móricz–Taylor `(2 + δ)`-moment strong law of large numbers for triangular arrays**:
for row-wise mutually independent centered real random variables with uniformly bounded
`(2 + δ)`-th moments (`0 < δ`) and no cross-row independence assumed, if
`∑ n, (k n : ℝ) ^ (-(1 + δ / 2)) < ∞`, row averages converge to `0` almost surely. -/
theorem ae_tendsto_rowAvg_zero_of_moment_rpow_summable
    (hδ : 0 < δ) (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P)
    (hmean : ∀ n, ∀ i < k n, ∫ ω, X n i ω ∂P = 0)
    (hLp : ∀ n, ∀ i < k n, MemLp (X n i) (ENNReal.ofReal (2 + δ)) P)
    (hmoment : ∀ n, ∀ i < k n, ∫ ω, |X n i ω| ^ (2 + δ) ∂P ≤ M)
    (hsummable : Summable (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 + δ / 2)))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ rowAvg k X n ω) atTop (𝓝 0) :=
  (ae_tendsto_zero_of_tail_summable (fun _ _ ↦ abs_nonneg _) fun ε hε ↦ by
    set C : ℝ := (rosenthalExplicitConst * rosenthalOrderScale (2 + δ)) ^ (2 + δ) *
      max M 0 / ε ^ (2 + δ)
    exact ⟨fun n ↦ C * (k n : ℝ) ^ (-(1 + δ / 2)), hsummable.mul_left C, Eventually.of_forall
      fun n ↦ measureReal_abs_rowAvg_ge_le_of_moment_rpow hδ hε n (hindep n) (hmean n) (hLp n)
        (hmoment n)⟩).mono fun _ hω ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hω)

/-- Hu–Móricz–Taylor `(2 + δ)`-moment strong law when `∀ᶠ n in atTop, n ≤ k n`. -/
theorem ae_tendsto_rowAvg_zero_of_moment_rpow_eventually_le
    (hδ : 0 < δ) (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P)
    (hmean : ∀ n, ∀ i < k n, ∫ ω, X n i ω ∂P = 0)
    (hLp : ∀ n, ∀ i < k n, MemLp (X n i) (ENNReal.ofReal (2 + δ)) P)
    (hmoment : ∀ n, ∀ i < k n, ∫ ω, |X n i ω| ^ (2 + δ) ∂P ≤ M)
    (hk : ∀ᶠ n in atTop, n ≤ k n) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ rowAvg k X n ω) atTop (𝓝 0) :=
  ae_tendsto_rowAvg_zero_of_moment_rpow_summable hδ hindep hmean hLp hmoment
    (summable_rpow_neg_of_eventually_le (by linarith) hk)

/-- Hu–Móricz–Taylor `(2 + δ)`-moment strong law for strictly increasing `k`. -/
theorem ae_tendsto_rowAvg_zero_of_moment_rpow_strictMono
    (hδ : 0 < δ) (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P)
    (hmean : ∀ n, ∀ i < k n, ∫ ω, X n i ω ∂P = 0)
    (hLp : ∀ n, ∀ i < k n, MemLp (X n i) (ENNReal.ofReal (2 + δ)) P)
    (hmoment : ∀ n, ∀ i < k n, ∫ ω, |X n i ω| ^ (2 + δ) ∂P ≤ M) (hk : StrictMono k) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ rowAvg k X n ω) atTop (𝓝 0) :=
  ae_tendsto_rowAvg_zero_of_moment_rpow_summable hδ hindep hmean hLp hmoment
    (summable_rpow_neg_of_strictMono (by linarith) hk)

end MomentProb
end MomentSLLN

/-! ### 3. Row-Wise Bounded Hoeffding SLLN and Uniform Glivenko–Cantelli -/

section HoeffdingSLLN

/-- Super-logarithmic row growth `(k n : ℝ) / Real.log n → +∞` implies exponential summability
`∑ n, Real.exp (-c * k n) < ∞` for every `c > 0`. -/
theorem summable_exp_neg_mul_of_tendsto_div_log {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log n) atTop atTop)
    {c : ℝ} (hc : 0 < c) : Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ))) := by
  refine (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).of_norm_bounded_eventually
    (Nat.cofinite_eq_atTop ▸ ?_)
  filter_upwards [(tendsto_atTop.mp hk) (2 / c), Filter.eventually_ge_atTop 2] with n hn hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := (le_div_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))).mp hn
  rw [show (2 / c) * Real.log (n : ℝ) = (2 * Real.log (n : ℝ)) / c by ring,
    div_le_iff₀ hc] at h1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (Real.exp_le_exp.mpr
    (show -c * (k n : ℝ) ≤ -2 * Real.log (n : ℝ) by linarith)).trans_eq ?_
  rw [show (-2 : ℝ) * Real.log (n : ℝ) = -(2 * Real.log (n : ℝ)) by ring, Real.exp_neg,
    mul_comm, ← Real.rpow_def_of_pos hn_pos]

/-- Strict monotonicity of `k` implies `∑ n, Real.exp (-c * k n) < ∞` for every `c > 0`. -/
theorem summable_exp_neg_mul_of_strictMono {k : ℕ → ℕ} (hk : StrictMono k) {c : ℝ}
    (hc : 0 < c) : Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ))) := by
  refine (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (by linarith))).of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  rw [← Real.exp_natCast_mul]
  have hkn : (n : ℝ) ≤ (k n : ℝ) := Nat.cast_le.mpr (hk.id_le n)
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Exponential summability for some `c > 0` forces `k n → +∞`. -/
theorem tendsto_atTop_of_summable_exp_neg_mul {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hs : Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ)))) : Tendsto k atTop atTop := by
  rw [tendsto_atTop_atTop]; intro N
  refine eventually_atTop.mp ((hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds (Real.exp_pos (-c * (N : ℝ))))).mono fun n hn ↦ ?_)
  exact (Nat.cast_lt.mp (by nlinarith [Real.exp_lt_exp.mp hn] : (N : ℝ) < (k n : ℝ))).le

section HoeffdingProb
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ}

/-- Hoeffding tail bound for row averages of mutually independent random variables supported in
`Set.Icc a b` (`a < b`). -/
theorem measureReal_abs_rowAvg_sub_ge_le_of_mem_Icc {a b ε : ℝ} (hab : a < b) (hε : 0 ≤ ε)
    {n : ℕ} (hk : 0 < k n) (hmeas : ∀ i < k n, AEMeasurable (X n i) P)
    (hbdd : ∀ i < k n, ∀ᵐ ω ∂P, X n i ω ∈ Set.Icc a b)
    (hindep : iIndepFun ((Finset.range (k n)).restrict (X n)) P) :
    P.real {ω | ε ≤ |rowAvg k X n ω -
        (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), ∫ ω', X n i ω' ∂P|} ≤
      2 * Real.exp (-2 * ε ^ 2 * (k n : ℝ) / (b - a) ^ 2) := by
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk
  let Z : ↥(Finset.range (k n)) → Ω → ℝ :=
    fun i ω ↦ X n i.val ω - ∫ ω', X n i.val ω' ∂P
  let c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hZ_indep : iIndepFun Z P := hindep.comp
    (fun i x ↦ x - ∫ ω', X n i.val ω' ∂P) fun _ ↦ measurable_id.sub measurable_const
  have hZ_subG : ∀ i ∈ (Finset.univ : Finset ↥(Finset.range (k n))),
      HasSubgaussianMGF (Z i) c₀ P := fun i _ ↦ hasSubgaussianMGF_of_mem_Icc
    (hmeas i.val (Finset.mem_range.mp i.property)) (hbdd i.val (Finset.mem_range.mp i.property))
  have hcard : (∑ _ ∈ (Finset.univ : Finset ↥(Finset.range (k n))), (c₀ : ℝ)) =
      (k n : ℝ) * ((b - a) ^ 2 / 4) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_range, nsmul_eq_mul]
    congr 1; dsimp only [c₀]; push_cast; rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]; ring
  have hexp : -(ε * (k n : ℝ)) ^ 2 / (2 * ((k n : ℝ) * ((b - a) ^ 2 / 4))) =
      -2 * ε ^ 2 * (k n : ℝ) / (b - a) ^ 2 := by
    field_simp [hk_pos.ne', (sub_pos.mpr hab).ne']; ring
  have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hZ_indep hZ_subG (mul_nonneg hε hk_pos.le)
  have hlo := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hZ_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg) (fun i hi ↦ (hZ_subG i hi).neg)
    (mul_nonneg hε hk_pos.le)
  push_cast at hup hlo; rw [hcard, hexp] at hup
  have hlo' : P.real {ω | ε * (k n : ℝ) ≤ -∑ i : ↥(Finset.range (k n)), Z i ω} ≤
      Real.exp (-2 * ε ^ 2 * (k n : ℝ) / (b - a) ^ 2) := by
    simpa only [Function.comp_apply, ← Finset.sum_neg_distrib, hcard, hexp] using hlo
  rw [show {ω | ε ≤ |rowAvg k X n ω -
        (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), ∫ ω', X n i ω' ∂P|} =
      {ω | ε * k n ≤ |∑ i : ↥(Finset.range (k n)), Z i ω|} from Set.ext fun ω ↦ by
    have hsum : (∑ i : ↥(Finset.range (k n)), Z i ω) = (k n : ℝ) * (rowAvg k X n ω -
        (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), ∫ ω', X n i ω' ∂P) := by
      rw [Finset.sum_coe_sort (Finset.range (k n)) fun i ↦ X n i ω - ∫ ω', X n i ω' ∂P,
        Finset.sum_sub_distrib, rowAvg_real_eq, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ hk_pos.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsum, abs_mul, abs_of_pos hk_pos,
      mul_comm (k n : ℝ), mul_le_mul_iff_left₀ hk_pos]]
  exact TauCeti.measureReal_le_abs_le_add.trans (by linarith)

variable {B : ℝ}

/-- **Row-wise bounded Hoeffding strong law of large numbers**: for row-wise mutually independent
centered random variables uniformly bounded almost surely by `B` (with no cross-row independence
assumed), if `∀ c > 0, Summable (fun n ↦ Real.exp (-c * k n))`, then `rowAvg k X n → 0`
almost surely. -/
theorem ae_tendsto_rowAvg_zero_of_bdd_summable_exp
    (hmeas : ∀ n, ∀ i < k n, AEMeasurable (X n i) P)
    (hbdd : ∀ n, ∀ i < k n, ∀ᵐ ω ∂P, |X n i ω| ≤ B)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P)
    (hmean : ∀ n, ∀ i < k n, ∫ ω, X n i ω ∂P = 0)
    (hexp : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ)))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ rowAvg k X n ω) atTop (𝓝 0) := by
  by_cases hB : B ≤ 0
  · have hae0 : ∀ n i : ℕ, ∀ᵐ ω ∂P, i < k n → X n i ω = 0 := fun n i ↦ by
      by_cases hi : i < k n
      · exact (hbdd n i hi).mono fun _ hω _ ↦ abs_nonpos_iff.mp (hω.trans hB)
      · exact Eventually.of_forall fun _ h ↦ absurd h hi
    refine (ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hae0 n)).mono fun ω hω ↦
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
        dsimp only; rw [rowAvg_real_eq, Finset.sum_eq_zero fun i hi ↦ hω n i
          (Finset.mem_range.mp hi), mul_zero])
  · have hB_pos : 0 < B := lt_of_not_ge hB
    have hk_ev : ∀ᶠ n in atTop, 0 < k n :=
      (tendsto_atTop_of_summable_exp_neg_mul zero_lt_one
        (hexp 1 zero_lt_one)).eventually_gt_atTop 0
    exact (ae_tendsto_zero_of_tail_summable (fun _ _ ↦ abs_nonneg _) fun ε hε ↦
      ⟨fun n ↦ 2 * Real.exp (-(ε ^ 2 / (2 * B ^ 2)) * (k n : ℝ)),
        (hexp _ (div_pos (sq_pos_of_pos hε) (by positivity))).mul_left 2,
        hk_ev.mono fun n hn ↦ by
          have ht := measureReal_abs_rowAvg_sub_ge_le_of_mem_Icc (a := -B) (b := B)
            (by linarith) hε.le hn (hmeas n)
            (fun i hi ↦ (hbdd n i hi).mono fun _ hω ↦ abs_le.mp hω) (hindep n)
          rw [Finset.sum_eq_zero fun i hi ↦ hmean n i (Finset.mem_range.mp hi), mul_zero] at ht
          exact (by simpa only [sub_zero] using ht : P.real {ω | ε ≤ |rowAvg k X n ω|} ≤
            2 * Real.exp (-2 * ε ^ 2 * (k n : ℝ) / (B - -B) ^ 2)).trans_eq
            (by congr 2; ring)⟩).mono
      fun _ hω ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hω)

/-- Bounded Hoeffding strong law under super-logarithmic growth `(k n : ℝ) / Real.log n → +∞`. -/
theorem ae_tendsto_rowAvg_zero_of_bdd_tendsto_div_log
    (hmeas : ∀ n, ∀ i < k n, AEMeasurable (X n i) P)
    (hbdd : ∀ n, ∀ i < k n, ∀ᵐ ω ∂P, |X n i ω| ≤ B)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P)
    (hmean : ∀ n, ∀ i < k n, ∫ ω, X n i ω ∂P = 0)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log n) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ rowAvg k X n ω) atTop (𝓝 0) :=
  ae_tendsto_rowAvg_zero_of_bdd_summable_exp hmeas hbdd hindep hmean
    (fun _ hc ↦ summable_exp_neg_mul_of_tendsto_div_log hk hc)

/-- Bounded Hoeffding strong law for strictly increasing row lengths `StrictMono k`. -/
theorem ae_tendsto_rowAvg_zero_of_bdd_strictMono
    (hmeas : ∀ n, ∀ i < k n, AEMeasurable (X n i) P)
    (hbdd : ∀ n, ∀ i < k n, ∀ᵐ ω ∂P, |X n i ω| ≤ B)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P)
    (hmean : ∀ n, ∀ i < k n, ∫ ω, X n i ω ∂P = 0) (hk : StrictMono k) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ rowAvg k X n ω) atTop (𝓝 0) :=
  ae_tendsto_rowAvg_zero_of_bdd_summable_exp hmeas hbdd hindep hmean
    (fun _ hc ↦ summable_exp_neg_mul_of_strictMono hk hc)

end HoeffdingProb
end HoeffdingSLLN

section GlivenkoCantelli

/-- The average marginal distribution of row `n` for `Y : ℕ → ℕ → Ω → ℝ`, returning
`Measure.dirac 0` when `k n = 0` so that `rowAvgLaw P k Y n` is always a probability measure. -/
@[expose] noncomputable def rowAvgLaw {Ω : Type*} {_mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ) (n : ℕ) : Measure ℝ :=
  if k n = 0 then Measure.dirac 0
  else (k n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (k n), P.map (Y n i)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rowAvgLaw`. -/
theorem rowAvgLaw_def {Ω : Type*} {_mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ) (n : ℕ) : rowAvgLaw P k Y n =
      if k n = 0 then Measure.dirac 0
      else (k n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (k n), P.map (Y n i) := rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (S : Set α) : (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S :=
  map_sum
    (⟨⟨fun ν : Measure α ↦ ν S, rfl⟩, fun μ₁ μ₂ ↦ add_apply μ₁ μ₂ S⟩ :
      Measure α →+ ℝ≥0∞) μ s

section Glivenko1D
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ}

/-- `rowAvgLaw P k Y n` is a probability measure whenever each `Y n i` (`i < k n`) is
`AEMeasurable`. -/
theorem isProbabilityMeasure_rowAvgLaw {n : ℕ} (hmeas : ∀ i < k n, AEMeasurable (Y n i) P) :
    IsProbabilityMeasure (rowAvgLaw P k Y n) := by
  refine ⟨?_⟩; rw [rowAvgLaw_def]; split_ifs with hk
  · simp
  · have hprob : ∀ i ∈ Finset.range (k n), (P.map (Y n i)) Set.univ = 1 := fun i hi ↦ by
      rw [Measure.map_apply_of_aemeasurable (hmeas i (Finset.mem_range.mp hi)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    rw [smul_apply, smul_eq_mul, finset_sum_measure_apply, Finset.sum_congr rfl hprob,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top _)]

/-- Evaluation of `rowAvgLaw` on any measurable set `S` when `0 < k n`. -/
theorem rowAvgLaw_real_apply {n : ℕ} (hk : 0 < k n) (hmeas : ∀ i < k n, AEMeasurable (Y n i) P)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (rowAvgLaw P k Y n).real S =
      (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), P.real {ω | Y n i ω ∈ S} := by
  rw [rowAvgLaw_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne', Measure.real_def, smul_apply,
    finset_sum_measure_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hmeas i (Finset.mem_range.mp hi)) hS]; rfl

/-- Evaluation of `cdf (rowAvgLaw P k Y n)` when `0 < k n`. -/
theorem cdf_rowAvgLaw {n : ℕ} (hk : 0 < k n) (hmeas : ∀ i < k n, AEMeasurable (Y n i) P)
    (x : ℝ) :
    cdf (rowAvgLaw P k Y n) x =
      (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), P.real {ω | Y n i ω ≤ x} :=
  have := isProbabilityMeasure_rowAvgLaw hmeas
  (cdf_eq_real _ _).trans (rowAvgLaw_real_apply hk hmeas measurableSet_Iic)

end Glivenko1D

/-- When all variables in row `n` share marginal law `ν`, `rowAvgLaw P k Y n = ν`
for `0 < k n`. -/
theorem rowAvgLaw_eq_of_map_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {k : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {n : ℕ} (hk : 0 < k n) {ν : Measure ℝ}
    (hmap : ∀ i < k n, P.map (Y n i) = ν) : rowAvgLaw P k Y n = ν := by
  rw [rowAvgLaw_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne']; ext S _
  rw [smul_apply, smul_eq_mul, finset_sum_measure_apply,
    Finset.sum_congr rfl fun i hi ↦ by rw [hmap i (Finset.mem_range.mp hi)],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top _), one_mul]

private lemma empiricalFiniteMeasure_fin_real_apply {Ω α : Type*} [MeasurableSpace α]
    {k : ℕ → ℕ} (Y : ℕ → ℕ → Ω → α) {n : ℕ} (ω : Ω) {S : Set α} (hS : MeasurableSet S) :
    (empiricalFiniteMeasure (fun i : Fin (k n) ↦ Y n i.val ω) : Measure α).real S =
      (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), S.indicator (fun _ ↦ (1 : ℝ)) (Y n i ω) := by
  rw [Measure.real_def, empiricalFiniteMeasure_apply hS, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ by by_cases h : Y n i.val ω ∈ S <;> simp [h],
    Fin.sum_univ_eq_sum_range fun i ↦ (S.indicator (1 : α → ℝ≥0∞) (Y n i ω)).toReal]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : Y n i ω ∈ S <;> simp [hi]

private lemma cdf_empiricalFiniteMeasure_fin_eq {Ω : Type*} {k : ℕ → ℕ}
    (Y : ℕ → ℕ → Ω → ℝ) {n : ℕ} (hk : 0 < k n) (ω : Ω) (x : ℝ) :
    (cdf (empiricalFiniteMeasure (fun i : Fin (k n) ↦ Y n i.val ω) : Measure ℝ) x : ℝ) =
      rowEmpiricalCdf k Y n ω x := by
  have : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp hk
  have : IsProbabilityMeasure
      (empiricalFiniteMeasure (fun i : Fin (k n) ↦ Y n i.val ω) : Measure ℝ) := by
    rw [← empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure]; infer_instance
  rw [cdf_eq_real, empiricalFiniteMeasure_fin_real_apply Y ω measurableSet_Iic, rowEmpiricalCdf_def]
  congr 1

/-- **Deterministic quantile-grid bracketing inequality**: for Borel probability measures
`μ₁, μ₂` on `ℝ` and `m ≥ 2`, `⨆ x, |cdf μ₁ x - cdf μ₂ x|` is bounded by `1 / m` plus the
maximum discrepancy on `Iic (μ₂.quantile (j / m))` and `Iio (μ₂.quantile (j / m))`
(`1 ≤ j < m`). -/
theorem iSup_abs_cdf_sub_le_inv_add_sup_quantile (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {m : ℕ} (hm : 2 ≤ m) :
    ⨆ x : ℝ, |cdf μ₁ x - cdf μ₂ x| ≤ 1 / (m : ℝ) +
      (Finset.Ico 1 m).sup' (Finset.nonempty_Ico.mpr (by omega)) fun j ↦
        max |μ₁.real (Set.Iic (μ₂.quantile ((j : ℝ) / (m : ℝ)))) -
              μ₂.real (Set.Iic (μ₂.quantile ((j : ℝ) / (m : ℝ))))|
            |μ₁.real (Set.Iio (μ₂.quantile ((j : ℝ) / (m : ℝ)))) -
              μ₂.real (Set.Iio (μ₂.quantile ((j : ℝ) / (m : ℝ))))| := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let q : ℕ → ℝ := fun j ↦ μ₂.quantile ((j : ℝ) / m)
  let f : ℕ → ℝ := fun j ↦ max |μ₁.real (Set.Iic (q j)) - μ₂.real (Set.Iic (q j))|
    |μ₁.real (Set.Iio (q j)) - μ₂.real (Set.Iio (q j))|
  set Δ : ℝ := (Finset.Ico 1 m).sup' (Finset.nonempty_Ico.mpr (by omega)) f
  have hq_Iio : ∀ j ∈ Finset.Ico 1 m, μ₂.real (Set.Iio (q j)) ≤ (j : ℝ) / m :=
    fun j hj ↦ μ₂.measureReal_Iio_quantile_le
      (div_pos (by exact_mod_cast (Finset.mem_Ico.mp hj).1) hm_pos)
  have hq_Iic : ∀ j ∈ Finset.Ico 1 m, (j : ℝ) / m ≤ μ₂.real (Set.Iic (q j)) :=
    fun j hj ↦ (cdf_eq_real μ₂ (q j)) ▸ μ₂.le_cdf_quantile ((div_lt_one hm_pos).mpr
      (by exact_mod_cast (Finset.mem_Ico.mp hj).2))
  have hΔ : ∀ j ∈ Finset.Ico 1 m,
      |μ₁.real (Set.Iic (q j)) - μ₂.real (Set.Iic (q j))| ≤ Δ ∧
      |μ₁.real (Set.Iio (q j)) - μ₂.real (Set.Iio (q j))| ≤ Δ := fun j hj ↦
    ⟨(le_max_left _ _).trans (Finset.le_sup' f hj),
      (le_max_right _ _).trans (Finset.le_sup' f hj)⟩
  refine ciSup_le fun t ↦ ?_; rw [cdf_eq_real μ₁, cdf_eq_real μ₂]
  have h1m : (1 : ℕ) ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  rcases lt_or_ge t (q 1) with ht1 | ht1
  · have hq1 : μ₂.real (Set.Iio (q 1)) ≤ 1 / m := by simpa using hq_Iio 1 h1m
    have hd := abs_le.mp (hΔ 1 h1m).2
    exact abs_le.mpr
      ⟨by linarith [measureReal_nonneg (μ := μ₁) (s := Set.Iic t),
         measureReal_mono (μ := μ₂) (Set.Iic_subset_Iio.mpr ht1)],
       by linarith [measureReal_nonneg (μ := μ₂) (s := Set.Iic t),
         measureReal_mono (μ := μ₁) (Set.Iic_subset_Iio.mpr ht1)]⟩
  · rcases le_or_gt (q (m - 1)) t with htm | htm
    · have hm1 : m - 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hsub : 1 - ((m - 1 : ℕ) : ℝ) / m = 1 / m := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp [hm_pos.ne']; ring
      have hd := abs_le.mp (hΔ (m - 1) hm1).1
      exact abs_le.mpr
        ⟨by linarith [hq_Iic (m - 1) hm1, measureReal_le_one (μ := μ₂) (s := Set.Iic t),
           measureReal_mono (μ := μ₁) (Set.Iic_subset_Iic.mpr htm)],
         by linarith [hq_Iic (m - 1) hm1, measureReal_le_one (μ := μ₁) (s := Set.Iic t),
           measureReal_mono (μ := μ₂) (Set.Iic_subset_Iic.mpr htm)]⟩
    · have hS_ne : ((Finset.Ico 1 m).filter fun j ↦ q j ≤ t).Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨h1m, ht1⟩⟩
      let j := ((Finset.Ico 1 m).filter fun j ↦ q j ≤ t).max' hS_ne
      have hj_mem := Finset.max'_mem _ hS_ne; rw [Finset.mem_filter, Finset.mem_Ico] at hj_mem
      have hjm1 : j < m - 1 := by
        by_contra hge; exact not_le_of_gt htm ((by omega : j = m - 1) ▸ hj_mem.2)
      have hj1m : j + 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have htj1 : t < q (j + 1) := by
        by_contra hle; push Not at hle
        exact absurd (Finset.le_max' ((Finset.Ico 1 m).filter fun j ↦ q j ≤ t) (j + 1)
          (Finset.mem_filter.mpr ⟨hj1m, hle⟩)) (by omega)
      have hstep : ((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m = 1 / m := by
        push_cast; field_simp [hm_pos.ne']; ring
      have hd1 := abs_le.mp (hΔ j (Finset.mem_Ico.mpr hj_mem.1)).1
      have hd2 := abs_le.mp (hΔ (j + 1) hj1m).2
      exact abs_le.mpr
        ⟨by linarith [hq_Iic j (Finset.mem_Ico.mpr hj_mem.1), hq_Iio (j + 1) hj1m,
           measureReal_mono (μ := μ₁) (Set.Iic_subset_Iic.mpr hj_mem.2),
           measureReal_mono (μ := μ₂) (Set.Iic_subset_Iio.mpr htj1)],
         by linarith [hq_Iic j (Finset.mem_Ico.mpr hj_mem.1), hq_Iio (j + 1) hj1m,
           measureReal_mono (μ := μ₂) (Set.Iic_subset_Iic.mpr hj_mem.2),
           measureReal_mono (μ := μ₁) (Set.Iic_subset_Iio.mpr htj1)]⟩

section Glivenko1DProb
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℕ → ℕ}

private lemma measureReal_rowAvg_indicator_sub_ge_le {β : Type*} [MeasurableSpace β]
    {Y : ℕ → ℕ → Ω → β} {n : ℕ} (hk : 0 < k n)
    (hmeas : ∀ i < k n, AEMeasurable (Y n i) P)
    (hindep : iIndepFun ((Finset.range (k n)).restrict (Y n)) P) {S : Set β}
    (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |rowAvg k (fun m i ω' ↦ S.indicator (fun _ ↦ (1 : ℝ)) (Y m i ω'))
          n ω - (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), P.real {ω' | Y n i ω' ∈ S}|} ≤
      2 * Real.exp (-2 * t ^ 2 * (k n : ℝ)) := by
  let Z : ℕ → ℕ → Ω → ℝ := fun m i ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (Y m i ω)
  have hZ_int : ∀ i < k n, ∫ ω, Z n i ω ∂P = P.real {ω | Y n i ω ∈ S} := fun i hi ↦ by
    let g := (hmeas i hi).mk (Y n i)
    have hZ_ae : Z n i =ᵐ[P] (g ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) :=
      (hmeas i hi).ae_eq_mk.mono fun ω hω ↦ by by_cases h : g ω ∈ S <;> simp [Z, g, hω, h]
    rw [integral_congr_ae hZ_ae, integral_indicator_const 1 ((hmeas i hi).measurable_mk hS),
      smul_eq_mul, mul_one]
    exact measureReal_congr ((hmeas i hi).ae_eq_mk.mono fun _ hω ↦ by simp [hω])
  have htail := measureReal_abs_rowAvg_sub_ge_le_of_mem_Icc (k := k) (X := Z)
    (a := 0) (b := 1) zero_lt_one ht hk
    (fun i hi ↦ (measurable_const.indicator hS).comp_aemeasurable (hmeas i hi))
    (fun _ _ ↦ Eventually.of_forall fun ω ↦ by
      dsimp only [Z, Set.indicator]; split_ifs <;> simp)
    ((hindep.comp (fun _ ↦ S.indicator (fun _ ↦ (1 : ℝ)))
      fun _ ↦ measurable_const.indicator hS).congr fun _ ↦ EventuallyEq.rfl)
  rw [show {ω | t ≤ |rowAvg k Z n ω -
        (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), P.real {ω' | Y n i ω' ∈ S}|} =
      {ω | t ≤ |rowAvg k Z n ω -
        (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), ∫ ω', Z n i ω' ∂P|}
    from Set.ext fun _ ↦ by simp only [Set.mem_ofPred_eq,
      Finset.sum_congr rfl fun i hi ↦ (hZ_int i (Finset.mem_range.mp hi)).symm]]
  exact htail.trans_eq (by norm_num)

variable {Y : ℕ → ℕ → Ω → ℝ}

private lemma measureReal_set_empiricalFiniteMeasure_sub_ge_le {n : ℕ} (hk : 0 < k n)
    (hmeas : ∀ i < k n, AEMeasurable (Y n i) P)
    (hindep : iIndepFun ((Finset.range (k n)).restrict (Y n)) P) {S : Set ℝ}
    (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(empiricalFiniteMeasure (fun i : Fin (k n) ↦ Y n i.val ω) : Measure ℝ).real S
        - (rowAvgLaw P k Y n).real S|} ≤
      2 * Real.exp (-2 * t ^ 2 * (k n : ℝ)) := by
  simpa only [empiricalFiniteMeasure_fin_real_apply Y _ hS, rowAvgLaw_real_apply hk hmeas hS,
    rowAvg_real_eq] using measureReal_rowAvg_indicator_sub_ge_le hk hmeas hindep hS ht

/-- **1D uniform row-wise Glivenko–Cantelli concentration inequality**: under row-wise mutual
independence, for `ε > 0` and `m ≥ 2` with `1 / m ≤ ε / 2`, a quantile grid of `m - 1` points
bounds the tail of `⨆ x : ℝ, |rowEmpiricalCdf k Y n ω x - cdf (rowAvgLaw P k Y n) x|`. -/
theorem measureReal_iSup_abs_rowEmpiricalCdf_sub_ge_le {n m : ℕ} {ε : ℝ}
    (hk : 0 < k n) (hm : 2 ≤ m) (hε : 0 < ε) (hmε : 1 / (m : ℝ) ≤ ε / 2)
    (hmeas : ∀ i < k n, AEMeasurable (Y n i) P)
    (hindep : iIndepFun ((Finset.range (k n)).restrict (Y n)) P) :
    P.real {ω | ε ≤ ⨆ x : ℝ, |rowEmpiricalCdf k Y n ω x - cdf (rowAvgLaw P k Y n) x|} ≤
      (4 * (m : ℝ) + 2) * Real.exp (-2 * (ε / 2) ^ 2 * (k n : ℝ)) := by
  have := isProbabilityMeasure_rowAvgLaw hmeas
  have : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp hk
  set ν := rowAvgLaw P k Y n; set q : ℕ → ℝ := fun j ↦ ν.quantile ((j : ℝ) / (m : ℝ))
  let emp : Ω → Measure ℝ := fun ω ↦
    (empiricalFiniteMeasure (fun i : Fin (k n) ↦ Y n i.val ω) : Measure ℝ)
  have hsub : {ω | ε ≤ ⨆ x : ℝ, |rowEmpiricalCdf k Y n ω x - cdf ν x|} ⊆
      ⋃ j ∈ Finset.Ico 1 m,
        ({ω | ε / 2 ≤ |(emp ω).real (Set.Iic (q j)) - ν.real (Set.Iic (q j))|}
         ∪ {ω | ε / 2 ≤ |(emp ω).real (Set.Iio (q j)) - ν.real (Set.Iio (q j))|}) := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω
    have : IsProbabilityMeasure (emp ω) := by
      dsimp only [emp]
      rw [← empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure]; infer_instance
    have hks := iSup_abs_cdf_sub_le_inv_add_sup_quantile (emp ω) ν hm
    simp_rw [emp, cdf_empiricalFiniteMeasure_fin_eq Y hk ω] at hks
    obtain ⟨j, hj, hj_ge⟩ := (Finset.le_sup'_iff (Finset.nonempty_Ico.mpr (by omega))).mp
      (by linarith : ε / 2 ≤ (Finset.Ico 1 m).sup' (Finset.nonempty_Ico.mpr (by omega)) fun j ↦
        max |(emp ω).real (Set.Iic (q j)) - ν.real (Set.Iic (q j))|
            |(emp ω).real (Set.Iio (q j)) - ν.real (Set.Iio (q j))|)
    exact Set.mem_iUnion₂.mpr ⟨j, hj, le_max_iff.mp hj_ge⟩
  refine ((measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ measureReal_union_le _ _))).trans
    ((Finset.sum_le_sum (g := fun _ ↦ 4 * Real.exp (-2 * (ε / 2) ^ 2 * (k n : ℝ)))
      fun j _ ↦ by
        have h1 := measureReal_set_empiricalFiniteMeasure_sub_ge_le hk hmeas hindep
          (S := Set.Iic (q j)) measurableSet_Iic (half_pos hε).le (t := ε / 2)
        have h2 := measureReal_set_empiricalFiniteMeasure_sub_ge_le hk hmeas hindep
          (S := Set.Iio (q j)) measurableSet_Iio (half_pos hε).le (t := ε / 2)
        dsimp only [ν, emp]; linarith).trans ?_)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith [(by exact_mod_cast Nat.sub_le m 1 : ((m - 1 : ℕ) : ℝ) ≤ m)])
    (Real.exp_pos _).le

/-- **1D uniform row-wise Glivenko–Cantelli theorem for arbitrary row distributions**: under
row-wise mutual independence (no identical distribution within rows and no cross-row independence
assumed) and exponential summability `∀ c > 0, Summable (fun n ↦ Real.exp (-c * k n))`,
`⨆ x : ℝ, |rowEmpiricalCdf k Y n ω x - cdf (rowAvgLaw P k Y n) x| → 0` almost surely. -/
theorem ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_avgCdf
    (hmeas : ∀ n, ∀ i < k n, AEMeasurable (Y n i) P)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) P)
    (hexp : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ)))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ⨆ x : ℝ, |rowEmpiricalCdf k Y n ω x - cdf (rowAvgLaw P k Y n) x|)
      atTop (𝓝 0) := by
  have hk_ev : ∀ᶠ n in atTop, 0 < k n :=
    (tendsto_atTop_of_summable_exp_neg_mul zero_lt_one (hexp 1 zero_lt_one)).eventually_gt_atTop 0
  refine ae_tendsto_zero_of_tail_summable
    (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 / ε) 2)
  have hm2 : 2 ≤ m := by exact_mod_cast ((le_max_right _ _).trans_lt hm).le
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmε : 1 / (m : ℝ) ≤ ε / 2 := by
    have hlt := (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hm)
    rw [div_le_div_iff₀ hm_pos zero_lt_two]; linarith
  refine ⟨fun n ↦ (4 * (m : ℝ) + 2) * Real.exp (-(2 * (ε / 2) ^ 2) * (k n : ℝ)),
    (hexp (2 * (ε / 2) ^ 2) (by positivity)).mul_left _, hk_ev.mono fun n hn ↦ by
      simpa using
        measureReal_iSup_abs_rowEmpiricalCdf_sub_ge_le hn hm2 hε hmε (hmeas n) (hindep n)⟩

/-- **1D uniform row-wise Glivenko–Cantelli theorem** for rows with arbitrary (possibly atomic)
common row distributions `ν n`. -/
theorem ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_cdf {ν : ℕ → Measure ℝ}
    (hmeas : ∀ n, ∀ i < k n, AEMeasurable (Y n i) P)
    (hmap : ∀ n, ∀ i < k n, P.map (Y n i) = ν n)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) P)
    (hexp : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ)))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ x : ℝ, |rowEmpiricalCdf k Y n ω x - cdf (ν n) x|)
      atTop (𝓝 0) := by
  have hk_ev : ∀ᶠ n in atTop, 0 < k n :=
    (tendsto_atTop_of_summable_exp_neg_mul zero_lt_one (hexp 1 zero_lt_one)).eventually_gt_atTop 0
  filter_upwards [ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_avgCdf hmeas hindep hexp] with ω hω
  exact hω.congr' (hk_ev.mono fun n hn ↦ by rw [rowAvgLaw_eq_of_map_eq hn (hmap n)])

/-- **1D uniform row-wise Glivenko–Cantelli theorem with a limiting target function `J`** when
`cdf (rowAvgLaw P k Y n) → J` uniformly on `ℝ`. -/
theorem ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_of_tendstoUniformly {J : ℝ → ℝ}
    (hmeas : ∀ n, ∀ i < k n, AEMeasurable (Y n i) P)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) P)
    (hexp : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ))))
    (hJ : TendstoUniformly (fun n x ↦ (cdf (rowAvgLaw P k Y n) x : ℝ)) J atTop) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ⨆ x : ℝ, |rowEmpiricalCdf k Y n ω x - J x|) atTop (𝓝 0) := by
  have hJ_sup :
      Tendsto (fun n ↦ ⨆ x : ℝ, |cdf (rowAvgLaw P k Y n) x - J x|) atTop (𝓝 0) := by
    rw [Metric.tendstoUniformly_iff] at hJ; rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hJ (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
    exact (ciSup_le fun x ↦ by simpa [Real.dist_eq, abs_sub_comm] using (hn x).le).trans_lt
      (half_lt_self hε)
  have hJ_bdd : ∀ᶠ n in atTop, ∀ x : ℝ, |cdf (rowAvgLaw P k Y n) x - J x| ≤ 1 :=
    (Metric.tendstoUniformly_iff.mp hJ 1 zero_lt_one).mono fun n hn x ↦ by
      simpa [Real.dist_eq, abs_sub_comm] using (hn x).le
  filter_upwards [ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_avgCdf hmeas hindep hexp] with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hω.add hJ_sup) (Eventually.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦
      abs_nonneg _) (hJ_bdd.mono fun n hn ↦ ciSup_le fun x ↦ ?_)
  have hb1 : BddAbove (Set.range fun y : ℝ ↦
      |rowEmpiricalCdf k Y n ω y - cdf (rowAvgLaw P k Y n) y|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact abs_le.mpr
      ⟨by linarith [rowEmpiricalCdf_nonneg k Y n ω y, cdf_le_one (rowAvgLaw P k Y n) y],
       by linarith [rowEmpiricalCdf_le_one k Y n ω y, cdf_nonneg (rowAvgLaw P k Y n) y]⟩
  have hb2 : BddAbove (Set.range fun y : ℝ ↦ |cdf (rowAvgLaw P k Y n) y - J y|) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact hn y⟩
  exact (abs_sub_le _ (cdf (rowAvgLaw P k Y n) x) _).trans
    (add_le_add (le_ciSup hb1 x) (le_ciSup hb2 x))

/-- **Pólya uniform row-wise Glivenko–Cantelli theorem**: if `ν` is a Borel probability
measure on `ℝ` with continuous `cdf ν` and `cdf (rowAvgLaw P k Y n) x → cdf ν x` pointwise
for all `x : ℝ`, then `⨆ x : ℝ, |rowEmpiricalCdf k Y n ω x - cdf ν x| → 0` almost surely. -/
theorem ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_of_continuous_cdf {ν : Measure ℝ}
    (hcont : Continuous (cdf ν))
    (hmeas : ∀ n, ∀ i < k n, AEMeasurable (Y n i) P)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) P)
    (hexp : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ))))
    (hpoint : ∀ x : ℝ,
      Tendsto (fun n ↦ (cdf (rowAvgLaw P k Y n) x : ℝ)) atTop (𝓝 (cdf ν x))) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ⨆ x : ℝ, |rowEmpiricalCdf k Y n ω x - cdf ν x|) atTop (𝓝 0) :=
  ae_tendsto_iSup_abs_rowEmpiricalCdf_sub_of_tendstoUniformly hmeas hindep hexp
    (tendstoUniformly_of_monotone_tendsto
      (Eventually.of_forall fun n _ _ hxy ↦ (cdf (rowAvgLaw P k Y n)).mono hxy)
      (Eventually.of_forall fun n x ↦
        ⟨cdf_nonneg (rowAvgLaw P k Y n) x, cdf_le_one (rowAvgLaw P k Y n) x⟩)
      (cdf ν).mono hcont (tendsto_cdf_atBot ν) (tendsto_cdf_atTop ν) hpoint)

end Glivenko1DProb

/-- The `n`-th row average multivariate CDF of `Y : ℕ → ℕ → Ω → (Fin l → ℝ)`. -/
@[expose] noncomputable def rowAvgCdfMV {Ω : Type*} {_mΩ : MeasurableSpace Ω} {l : ℕ}
    (P : Measure Ω) (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → (Fin l → ℝ)) (n : ℕ) (x : Fin l → ℝ) : ℝ :=
  (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), P.real {ω | ∀ j, Y n i ω j ≤ x j}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rowAvgCdfMV`. -/
theorem rowAvgCdfMV_def {Ω : Type*} {_mΩ : MeasurableSpace Ω} {l : ℕ} (P : Measure Ω)
    (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → (Fin l → ℝ)) (n : ℕ) (x : Fin l → ℝ) :
    rowAvgCdfMV P k Y n x =
      (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), P.real {ω | ∀ j, Y n i ω j ≤ x j} := rfl

/-- Coordinatewise monotonicity of `rowAvgCdfMV`. -/
theorem monotone_rowAvgCdfMV {Ω : Type*} {_mΩ : MeasurableSpace Ω} {l : ℕ} (P : Measure Ω)
    [IsFiniteMeasure P] (k : ℕ → ℕ) (Y : ℕ → ℕ → Ω → (Fin l → ℝ)) (n : ℕ) :
    Monotone (rowAvgCdfMV P k Y n) := fun _ _ hxy ↦
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ measureReal_mono
    (fun _ hω j ↦ (hω j).trans (hxy j)) (measure_ne_top P _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma measurableSet_box {l : ℕ} (z : Fin l → ℝ) :
    MeasurableSet {y : Fin l → ℝ | ∀ i, y i ≤ z i} := by
  rw [show {y : Fin l → ℝ | ∀ i, y i ≤ z i} = ⋂ i, {y : Fin l → ℝ | y i ≤ z i} by ext; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const

section GlivenkoMVProb

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {l : ℕ} {k : ℕ → ℕ} {Y : ℕ → ℕ → Ω → (Fin l → ℝ)}

private lemma measureReal_rowEmpiricalCdfMV_sub_pts_ge_le {n : ℕ} (hk : 0 < k n)
    (hmeas : ∀ i < k n, AEMeasurable (Y n i) P)
    (hindep : iIndepFun ((Finset.range (k n)).restrict (Y n)) P)
    (pts : Finset (Fin l → ℝ)) {E : Set Ω} {t : ℝ} (ht : 0 ≤ t)
    (hsub : E ⊆ ⋃ z ∈ pts,
      {ω | t ≤ |rowEmpiricalCdfMV k Y n ω z - rowAvgCdfMV P k Y n z|}) :
    P.real E ≤ (2 * (pts.card : ℝ)) * Real.exp (-2 * t ^ 2 * (k n : ℝ)) := by
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le pts _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ 2 * Real.exp (-2 * t ^ 2 * (k n : ℝ))) fun x _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring)))
  let S : Set (Fin l → ℝ) := {y | ∀ j, y j ≤ x j}
  have hcongr : {ω | t ≤ |rowEmpiricalCdfMV k Y n ω x - rowAvgCdfMV P k Y n x|} =
      {ω | t ≤ |rowAvg k (fun m i ω' ↦ S.indicator (fun _ ↦ (1 : ℝ)) (Y m i ω')) n ω -
        (k n : ℝ)⁻¹ * ∑ i ∈ Finset.range (k n), P.real {ω' | Y n i ω' ∈ S}|} := by
    ext ω; simp only [Set.mem_ofPred_eq, rowEmpiricalCdfMV_def, rowAvgCdfMV_def, rowAvg_real_eq,
      Set.indicator_apply, S]
  rw [hcongr]
  exact measureReal_rowAvg_indicator_sub_ge_le hk hmeas hindep (measurableSet_box x) ht

private lemma ae_tendsto_iSup_abs_rowEmpiricalCdfMV_sub_of_pts {α : Type*}
    (J : (Fin l → ℝ) → ℝ) {eval : α → Fin l → ℝ} {f : α → ℝ}
    (hmeas : ∀ n, ∀ i < k n, AEMeasurable (Y n i) P)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) P)
    (hexp : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ))))
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ (pts : Finset (Fin l → ℝ)) (t : ℝ), 0 < t ∧
      (∀ᶠ n in atTop, ∀ z ∈ pts, |rowAvgCdfMV P k Y n z - J z| ≤ t) ∧
      (∀ n ω, 0 < k n → (∀ z ∈ pts, |rowEmpiricalCdfMV k Y n ω z - J z| ≤ 2 * t) →
        ⨆ a : α, |rowEmpiricalCdfMV k Y n ω (eval a) - f a| ≤ ε / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ a : α, |rowEmpiricalCdfMV k Y n ω (eval a) - f a|)
      atTop (𝓝 0) := by
  have hk_pos_ev : ∀ᶠ n in atTop, 0 < k n :=
    (tendsto_atTop_of_summable_exp_neg_mul zero_lt_one
      (hexp 1 zero_lt_one)).eventually_gt_atTop 0
  refine ae_tendsto_zero_of_tail_summable
    (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) fun ε hε ↦ ?_
  obtain ⟨pts, t, ht, hev_avg, hbound⟩ := hstep ε hε
  refine ⟨fun n ↦ (2 * (pts.card : ℝ)) * Real.exp (-(2 * t ^ 2) * (k n : ℝ)),
    (hexp (2 * t ^ 2) (by positivity)).mul_left _,
    (hk_pos_ev.and hev_avg).mono fun n ⟨hn, havg⟩ ↦
      (measureReal_rowEmpiricalCdfMV_sub_pts_ge_le hn (hmeas n) (hindep n) pts ht.le
        fun ω hω ↦ ?_).trans_eq (by congr 2; ring)⟩
  rw [Set.mem_ofPred_eq] at hω; by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
  exact absurd (hbound n ω hn fun z hz ↦
    (abs_sub_le _ (rowAvgCdfMV P k Y n z) _).trans (by linarith [(hnot z hz).le, havg z hz]))
    (not_le_of_gt (by linarith))

private lemma box_grid_bracket {l : ℕ} {a b η : ℝ} (hab : a < b) (hη : 0 < η)
    {J : (Fin l → ℝ) → ℝ} (hJ_mono : Monotone J) (hJ_cont : Continuous J) :
    ∃ (m : ℕ) (grid : (Fin l → Fin (m + 1)) → (Fin l → ℝ)),
      (∀ g j, grid g j ∈ Set.Icc a b) ∧
      (∀ F : (Fin l → ℝ) → ℝ, Monotone F → (∀ g, |F (grid g) - J (grid g)| ≤ η) →
        ∀ x, (∀ j, x j ∈ Set.Icc a b) → |F x - J x| ≤ 2 * η) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_univ_pi fun _ : Fin l ↦
    isCompact_Icc).uniformContinuousOn_of_continuous hJ_cont.continuousOn) η hη
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hm_pos : (0 : ℝ) < m := (div_pos hba hδ_pos).trans hm
  let grid : (Fin l → Fin (m + 1)) → (Fin l → ℝ) := fun g j ↦ a + ((g j : ℝ) / m) * (b - a)
  have hmem : ∀ g j, grid g j ∈ Set.Icc a b := fun g j ↦
    ⟨by nlinarith [div_nonneg (Nat.cast_nonneg (g j : ℕ)) hm_pos.le],
      by nlinarith [(div_le_one hm_pos).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (g j).isLt))]⟩
  refine ⟨m, grid, hmem, fun F hF_mono hgrid x hx ↦ ?_⟩
  let u : Fin l → ℝ := fun j ↦ (x j - a) / (b - a)
  let g₀ : Fin l → Fin (m + 1) := fun j ↦ ⟨min ⌊u j * m⌋₊ m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let g₁ : Fin l → Fin (m + 1) := fun j ↦
    ⟨min (⌊u j * m⌋₊ + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hu_eq : ∀ j, a + u j * (b - a) = x j := fun j ↦ by
    dsimp only [u]; rw [div_mul_cancel₀ _ hba.ne', add_sub_cancel]
  have hlo : grid g₀ ≤ x := fun j ↦ (add_le_add_right (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hm_pos).mpr ((Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le
      (mul_nonneg (div_nonneg (sub_nonneg.mpr (hx j).1) hba.le) hm_pos.le)))) hba.le) a).trans_eq
    (hu_eq j)
  have hhi : x ≤ grid g₁ := fun j ↦ (hu_eq j).symm.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hm_pos).mpr (by
      rcases le_total m (⌊u j * m⌋₊ + 1) with hle | hle
      · rw [show (g₁ j : ℕ) = m from min_eq_right hle]
        exact (mul_le_mul_of_nonneg_right ((div_le_one hba).mpr (by linarith [(hx j).2]))
          hm_pos.le).trans_eq (one_mul _)
      · rw [show (g₁ j : ℕ) = ⌊u j * m⌋₊ + 1 from min_eq_left hle]; push_cast
        exact (Nat.lt_floor_add_one (u j * m)).le)) hba.le) a)
  have hdist : dist (grid g₁) (grid g₀) < δ := (dist_pi_lt_iff hδ_pos).mpr fun j ↦ by
    have hdiff : grid g₁ j - grid g₀ j = (((g₁ j : ℕ) - (g₀ j : ℕ) : ℕ) : ℝ) / m * (b - a) := by
      dsimp only [grid]; rw [Nat.cast_sub (by dsimp only [g₀, g₁]; omega)]; ring
    rw [Real.dist_eq, abs_of_nonneg (hdiff ▸ by positivity), hdiff]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show (((g₁ j : ℕ) - (g₀ j : ℕ) : ℕ) : ℝ) ≤ 1 from by
        exact_mod_cast (by dsimp only [g₀, g₁]; omega : (g₁ j : ℕ) - (g₀ j : ℕ) ≤ 1))
      hm_pos.le) hba.le).trans_lt (by
        rw [one_div_mul_eq_div, div_lt_iff₀ hm_pos, mul_comm]; exact (div_lt_iff₀ hδ_pos).mp hm)
  have hJ_step := abs_le.mp ((by
    simpa [Real.dist_eq] using hδ (grid g₁) (fun j _ ↦ hmem g₁ j)
      (grid g₀) (fun j _ ↦ hmem g₀ j) hdist : |J (grid g₁) - J (grid g₀)| < η).le)
  exact abs_le.mpr ⟨by linarith [hF_mono hlo, hJ_mono hhi, abs_le.mp (hgrid g₀)],
    by linarith [hF_mono hhi, hJ_mono hlo, abs_le.mp (hgrid g₁)]⟩

/-- **Multivariate uniform row-wise Glivenko–Cantelli on the unit cube `Fin l → unitInterval`**:
if `J : (Fin l → unitInterval) → ℝ` is continuous and `rowAvgCdfMV P k Y n → J` pointwise on
`Fin l → unitInterval`, then `⨆ u : Fin l → unitInterval, |rowEmpiricalCdfMV k Y n ω u - J u| → 0`
almost surely. -/
theorem ae_tendsto_iSup_abs_rowEmpiricalCdfMV_sub_unitCube {J : (Fin l → unitInterval) → ℝ}
    (hJ_cont : Continuous J) (hmeas : ∀ n, ∀ i < k n, AEMeasurable (Y n i) P)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) P)
    (hexp : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ))))
    (hpoint : ∀ u : Fin l → unitInterval,
      Tendsto (fun n ↦ rowAvgCdfMV P k Y n (fun j ↦ (u j : ℝ))) atTop (𝓝 (J u))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ u : Fin l → unitInterval,
      |rowEmpiricalCdfMV k Y n ω (fun j ↦ (u j : ℝ)) - J u|) atTop (𝓝 0) := by
  let clamp : (Fin l → ℝ) → (Fin l → unitInterval) :=
    fun x j ↦ Set.projIcc 0 1 zero_le_one (x j)
  let Jext : (Fin l → ℝ) → ℝ := fun x ↦ J (clamp x)
  have hJ_mono : Monotone J := fun u v huv ↦ le_of_tendsto_of_tendsto (hpoint u) (hpoint v)
    (Eventually.of_forall fun n ↦ monotone_rowAvgCdfMV P k Y n fun j ↦ huv j)
  have hJext_mono : Monotone Jext := fun _ _ hxy ↦
    hJ_mono fun j ↦ Set.monotone_projIcc (a := (0 : ℝ)) (b := 1) zero_le_one (hxy j)
  have hJext_eq : ∀ u : Fin l → unitInterval, Jext (fun j ↦ (u j : ℝ)) = J u := fun u ↦ by
    dsimp only [Jext]; congr 1; ext j
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (u j).property)
  refine ae_tendsto_iSup_abs_rowEmpiricalCdfMV_sub_of_pts Jext hmeas hindep hexp fun ε hε ↦ ?_
  obtain ⟨_, grid, hmem, hbracket⟩ := box_grid_bracket (l := l) zero_lt_one (by positivity :
    0 < ε / 4) hJext_mono (hJ_cont.comp <| continuous_pi fun j ↦ (continuous_projIcc
    (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp (continuous_apply j))
  refine ⟨Finset.univ.image grid, ε / 8, by positivity, ?_, fun n ω _ hpts ↦ ciSup_le fun u ↦ ?_⟩
  · simp_rw [Finset.forall_mem_image]
    refine eventually_all.mpr fun g ↦ (Metric.tendsto_nhds.mp (hpoint fun j ↦
      ⟨grid g j, hmem g j⟩) (ε / 8) (by positivity)).mono fun n hn ↦ ?_
    rw [hJext_eq (fun j ↦ ⟨grid g j, hmem g j⟩)]; simpa [Real.dist_eq] using hn.le
  · rw [← hJext_eq u]
    exact (hbracket (rowEmpiricalCdfMV k Y n ω) (monotone_rowEmpiricalCdfMV k Y n ω) (fun g ↦
      (hpts (grid g) (Finset.mem_image_of_mem _ (Finset.mem_univ g))).trans_eq (by ring))
      (fun j ↦ (u j : ℝ)) fun j ↦ (u j).property).trans_eq (by ring)

private lemma mv_cdf_tail_bounds {l : ℕ} (μ : Measure (Fin l → ℝ)) [IsProbabilityMeasure μ]
    (R : ℝ) (x : Fin l → ℝ) :
    let F := fun z : Fin l → ℝ ↦ μ.real {y | ∀ i, y i ≤ z i}
    let xR : Fin l → ℝ := fun _ ↦ R
    let xneg : Fin l → Fin l → ℝ := fun j i ↦ if i = j then -R else R
    (∀ j, x j < -R → F x ≤ F (xneg j) + (1 - F xR)) ∧
    ((∀ j, -R ≤ x j) → F x - F (fun i ↦ min (x i) R) ≤ 1 - F xR) := by
  intro F xR xneg
  let boxSet : (Fin l → ℝ) → Set (Fin l → ℝ) := fun z ↦ {y | ∀ i, y i ≤ z i}
  have hcompl : μ.real (boxSet xR)ᶜ = 1 - F xR := by
    rw [measureReal_compl (measurableSet_box xR), probReal_univ]
  refine ⟨fun j hxj ↦ ?_, fun _ ↦ ?_⟩
  · have hsub : boxSet x ⊆ boxSet (xneg j) ∪ (boxSet xR)ᶜ := fun y hy ↦ by
      by_cases hyR : y ∈ boxSet xR
      · refine Or.inl fun i ↦ ?_; dsimp only [xneg]; split_ifs with hij
        · subst hij; exact (hy i).trans hxj.le
        · exact hyR i
      · exact Or.inr hyR
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      ((measureReal_union_le _ _).trans (by rw [hcompl]))
  · let x' : Fin l → ℝ := fun i ↦ min (x i) R
    have hx'x : boxSet x' ⊆ boxSet x := fun y hy i ↦ (hy i).trans (min_le_left _ _)
    have hdiff_sub : boxSet x \ boxSet x' ⊆ (boxSet xR)ᶜ :=
      fun y ⟨hyx, hyx'⟩ hyR ↦ hyx' fun i ↦ le_min (hyx i) (hyR i)
    rw [← measureReal_sdiff hx'x (measurableSet_box x')]
    exact (measureReal_mono hdiff_sub (measure_ne_top μ _)).trans_eq hcompl

private lemma mv_choose_box_bound {l : ℕ} (ν : Measure (Fin l → ℝ)) [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, 0 < R ∧ 1 - ν.real {y | ∀ j, y j ≤ R} < η ∧
      ∀ j, ν.real {y | ∀ i, y i ≤ (if i = j then -R else R)} < η := by
  set η' : ℝ := η / ((l : ℝ) + 1); have hη' : 0 < η' := by positivity
  have hcdf : ∀ (j : Fin l) (t : ℝ), ν.real {y : Fin l → ℝ | y j ≤ t} = cdf (ν.map (· j)) t :=
    fun j t ↦ by
      rw [cdf_eq_real, Measure.real_def, Measure.real_def,
        Measure.map_apply (measurable_pi_apply j) measurableSet_Iic]; rfl
  have hR1 : ∀ j : Fin l, ∃ R₁ : ℝ, 0 < R₁ ∧ ν.real {y | y j ≤ -R₁} < η' := fun j ↦ by
    obtain ⟨a, ha, _⟩ := (((tendsto_cdf_atBot (ν.map (· j))).eventually_lt_const hη').and
      (eventually_le_atBot (-1))).exists
    exact ⟨-a, by linarith, by rwa [neg_neg, hcdf j a]⟩
  have hR2 : ∀ j : Fin l, ∃ R₂ : ℝ, 0 < R₂ ∧ ν.real {y | R₂ < y j} < η' := fun j ↦ by
    obtain ⟨b, hb, _⟩ := (((tendsto_cdf_atTop (ν.map (· j))).eventually_const_lt
      (show 1 - η' < 1 by linarith)).and (eventually_ge_atTop 1)).exists
    refine ⟨b, by linarith, ?_⟩
    have hcomp := measureReal_add_measureReal_compl (μ := ν)
      (s := {y : Fin l → ℝ | y j ≤ b}) (measurableSet_le (measurable_pi_apply j) measurable_const)
    rw [probReal_univ, show {y : Fin l → ℝ | y j ≤ b}ᶜ = {y | b < y j} by ext; simp [not_le],
      hcdf j b] at hcomp; linarith
  choose R₁ hR₁_pos hR₁_lt using hR1; choose R₂ hR₂_pos hR₂_lt using hR2
  set R : ℝ := 1 + ∑ j : Fin l, (R₁ j + R₂ j)
  have hR_ge : ∀ j, R₁ j ≤ R ∧ R₂ j ≤ R := fun j ↦ by
    have := Finset.single_le_sum (fun i _ ↦ add_nonneg (hR₁_pos i).le (hR₂_pos i).le)
      (Finset.mem_univ j)
    exact ⟨by linarith [(hR₂_pos j).le], by linarith [(hR₁_pos j).le]⟩
  refine ⟨R, by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
      add_nonneg (hR₁_pos j).le (hR₂_pos j).le], ?_, fun j ↦ ?_⟩
  · rw [← probReal_univ (μ := ν), ← measureReal_compl (measurableSet_box _) (μ := ν),
      show {y : Fin l → ℝ | ∀ j, y j ≤ R}ᶜ = ⋃ j : Fin l, {y | R < y j} by ext; simp [not_le]]
    have hlt : ∑ _ : Fin l, η' < η := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show η' = η / ((l : ℝ) + 1) from rfl, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) l]
    exact (measureReal_iUnion_fintype_le (μ := ν) fun j ↦ {y : Fin l → ℝ | R < y j}).trans_lt
      ((Finset.sum_le_sum fun j _ ↦ ((measureReal_mono (s₁ := {y : Fin l → ℝ | R < y j})
        (s₂ := {y : Fin l → ℝ | R₂ j < y j}) (fun _ hy ↦ (hR_ge j).2.trans_lt hy)
        (measure_ne_top ν _)).trans_lt (hR₂_lt j)).le).trans_lt hlt)
  · have hsub : {y : Fin l → ℝ | ∀ i, y i ≤ if i = j then -R else R} ⊆ {y | y j ≤ -R₁ j} :=
      fun _ hy ↦ by
        have hyj := hy j; simp only [↓reduceIte] at hyj; exact hyj.trans (neg_le_neg (hR_ge j).1)
    exact (measureReal_mono hsub (measure_ne_top ν _)).trans_lt
      ((hR₁_lt j).trans_le (div_le_self hη.le (by linarith [Nat.cast_nonneg (α := ℝ) l])))

/-- **Multivariate uniform row-wise Glivenko–Cantelli on `Fin l → ℝ`**: if `ν` is a Borel
probability measure on `Fin l → ℝ` whose joint CDF `J x := ν.real {y | ∀ j, y j ≤ x j}` is
continuous, and `rowAvgCdfMV P k Y n x → J x` pointwise for all `x : Fin l → ℝ`, then
`⨆ x : Fin l → ℝ, |rowEmpiricalCdfMV k Y n ω x - J x| → 0` almost surely. -/
theorem ae_tendsto_iSup_abs_rowEmpiricalCdfMV_sub_of_continuous_cdf
    {ν : Measure (Fin l → ℝ)} [IsProbabilityMeasure ν]
    (hcont : Continuous (fun x : Fin l → ℝ ↦ ν.real {y | ∀ j, y j ≤ x j}))
    (hmeas : ∀ n, ∀ i < k n, AEMeasurable (Y n i) P)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) P)
    (hexp : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (k n : ℝ))))
    (hpoint : ∀ x : Fin l → ℝ,
      Tendsto (fun n ↦ rowAvgCdfMV P k Y n x) atTop (𝓝 (ν.real {y | ∀ j, y j ≤ x j}))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ x : Fin l → ℝ,
      |rowEmpiricalCdfMV k Y n ω x - ν.real {y | ∀ j, y j ≤ x j}|) atTop (𝓝 0) := by
  let J : (Fin l → ℝ) → ℝ := fun x ↦ ν.real {y | ∀ j, y j ≤ x j}
  have hJ_mono : Monotone J := fun _ _ hxy ↦ measureReal_mono
    (fun _ hz j ↦ (hz j).trans (hxy j)) (measure_ne_top ν _)
  refine ae_tendsto_iSup_abs_rowEmpiricalCdfMV_sub_of_pts J hmeas hindep hexp fun ε hε ↦ ?_
  set η : ℝ := ε / 8; have hη : 0 < η := by positivity
  have hηε : 4 * η = ε / 2 := by dsimp only [η]; ring
  obtain ⟨R, _, hR1, hJ_xneg⟩ := mv_choose_box_bound ν hη
  obtain ⟨_, grid, _, hbracket⟩ := box_grid_bracket (l := l) (a := -R) (b := R)
    (by linarith) hη hJ_mono hcont
  let xR : Fin l → ℝ := fun _ ↦ R
  let xneg : Fin l → Fin l → ℝ := fun j i ↦ if i = j then -R else R
  let pts : Finset (Fin l → ℝ) := insert xR (Finset.univ.image xneg ∪ Finset.univ.image grid)
  refine ⟨pts, η / 2, by positivity, (eventually_all_finset pts).mpr fun z _ ↦
    (Metric.tendsto_nhds.mp (hpoint z) (η / 2) (by positivity)).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn.le, fun n ω hn hpts ↦ ciSup_le fun x ↦ ?_⟩
  have hpts' : ∀ z ∈ pts, |rowEmpiricalCdfMV k Y n ω z - J z| ≤ η := fun z hz ↦
    (hpts z hz).trans_eq (by ring)
  let F := rowEmpiricalCdfMV k Y n ω; change |F x - J x| ≤ ε / 2
  have : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp hn
  let emp : Measure (Fin l → ℝ) :=
    (empiricalFiniteMeasure (fun i : Fin (k n) ↦ Y n i.val ω) : Measure (Fin l → ℝ))
  have : IsProbabilityMeasure emp := by
    dsimp only [emp]
    rw [← empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure]; infer_instance
  have hFxR := abs_le.mp (hpts' xR (Finset.mem_insert_self _ _))
  have _h1 : 1 - F xR ≤ 2 * η := by linarith [hFxR.1]
  rcases Classical.em (∃ j, x j < -R) with ⟨j, hxj⟩ | hx_ge
  · have hFt : F x ≤ F (xneg j) + (1 - F xR) := by
      simpa only [emp, empiricalFiniteMeasure_fin_real_apply _ _ (measurableSet_box _),
        Set.indicator_apply, Set.mem_ofPred_eq, ← rowEmpiricalCdfMV_def] using
        (mv_cdf_tail_bounds emp R x).1 j hxj
    have hFxneg := (abs_le.mp (hpts' (xneg j) (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))).2
    have h2 : F (xneg j) ≤ 2 * η := by linarith [hJ_xneg j]
    exact abs_le.mpr
      ⟨by linarith [(mv_cdf_tail_bounds ν R x).1 j hxj, hJ_xneg j,
         rowEmpiricalCdfMV_nonneg k Y n ω x],
       by linarith [measureReal_nonneg (μ := ν) (s := {y | ∀ j, y j ≤ x j})]⟩
  · push Not at hx_ge; let x' : Fin l → ℝ := fun i ↦ min (x i) R
    have hbox := abs_le.mp (hbracket F (monotone_rowEmpiricalCdfMV k Y n ω) (fun g ↦ hpts' (grid g)
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))) x'
      fun i ↦ ⟨le_min (hx_ge i) (by linarith), min_le_right _ _⟩)
    have hFt : F x - F x' ≤ 1 - F xR := by
      simpa only [emp, empiricalFiniteMeasure_fin_real_apply _ _ (measurableSet_box _),
        Set.indicator_apply, Set.mem_ofPred_eq, ← rowEmpiricalCdfMV_def] using
        (mv_cdf_tail_bounds emp R x).2 hx_ge
    exact abs_le.mpr
      ⟨by linarith [(mv_cdf_tail_bounds ν R x).2 hx_ge,
         sub_nonneg.mpr (monotone_rowEmpiricalCdfMV k Y n ω fun i ↦ min_le_left (x i) R)],
       by linarith [sub_nonneg.mpr (hJ_mono fun i ↦ min_le_left (x i) R)]⟩

end GlivenkoMVProb
end GlivenkoCantelli

/-! ### 4. Quenched-to-Annealed Product Upgrade -/

section QuenchedAnnealed

/-- **Quenched-to-annealed product upgrade**: if a `P₁.prod P₂`-null-measurable event `E` holds
`P₂`-almost surely on `P₁`-almost every slice `ω₁`, then `E` holds `(P₁.prod P₂)`-almost
surely. -/
theorem ae_prod_of_ae_slice {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [SFinite P₂]
    {E : Set (Ω₁ × Ω₂)} (hE : NullMeasurableSet E (P₁.prod P₂))
    (hslice : ∀ᵐ ω₁ ∂P₁, ∀ᵐ ω₂ ∂P₂, (ω₁, ω₂) ∈ E) : ∀ᵐ p ∂(P₁.prod P₂), p ∈ E := by
  have hzero : (fun ω₁ ↦ P₂ (Prod.mk ω₁ ⁻¹' Eᶜ)) =ᵐ[P₁] 0 :=
    hslice.mono fun _ hω₁ ↦ ae_iff.mp hω₁
  rw [ae_iff]; change (P₁.prod P₂) Eᶜ = 0
  rw [Measure.prod_apply₀ hE.compl, lintegral_congr_ae hzero]; simp

/-- **Quenched-to-annealed convergence upgrade**: for jointly measurable functions
`F : ℕ → Ω₁ × Ω₂ → γ` and `L : Ω₁ × Ω₂ → γ` into a second-countable pseudometrizable space `γ`,
quenched slicewise convergence `P₂`-a.s. for `P₁`-a.e. `ω₁` upgrades to joint `(P₁.prod P₂)`-a.s.
convergence. -/
theorem ae_prod_tendsto_of_ae_slice {Ω₁ Ω₂ γ : Type*} {_m₁ : MeasurableSpace Ω₁}
    {_m₂ : MeasurableSpace Ω₂} [MeasurableSpace γ] [TopologicalSpace γ]
    [SecondCountableTopology γ] [TopologicalSpace.PseudoMetrizableSpace γ] [OpensMeasurableSpace γ]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [SFinite P₂]
    {F : ℕ → Ω₁ × Ω₂ → γ} {L : Ω₁ × Ω₂ → γ} (hF : ∀ n, Measurable (F n)) (hL : Measurable L)
    (hslice : ∀ᵐ ω₁ ∂P₁, ∀ᵐ ω₂ ∂P₂, Tendsto (fun n ↦ F n (ω₁, ω₂)) atTop (𝓝 (L (ω₁, ω₂)))) :
    ∀ᵐ p ∂(P₁.prod P₂), Tendsto (fun n ↦ F n p) atTop (𝓝 (L p)) :=
  ae_prod_of_ae_slice (measurableSet_tendsto_fun hF hL).nullMeasurableSet hslice

/-- **Quenched-to-annealed convergence upgrade (`AEMeasurable` version)**: same conclusion assuming
only `AEMeasurable (F n) (P₁.prod P₂)` and `AEMeasurable L (P₁.prod P₂)`. -/
theorem ae_prod_tendsto_of_ae_slice_aemeasurable {Ω₁ Ω₂ γ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} [MeasurableSpace γ] [TopologicalSpace γ]
    [SecondCountableTopology γ] [TopologicalSpace.PseudoMetrizableSpace γ] [OpensMeasurableSpace γ]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [SFinite P₂]
    {F : ℕ → Ω₁ × Ω₂ → γ} {L : Ω₁ × Ω₂ → γ}
    (hF : ∀ n, AEMeasurable (F n) (P₁.prod P₂)) (hL : AEMeasurable L (P₁.prod P₂))
    (hslice : ∀ᵐ ω₁ ∂P₁, ∀ᵐ ω₂ ∂P₂, Tendsto (fun n ↦ F n (ω₁, ω₂)) atTop (𝓝 (L (ω₁, ω₂)))) :
    ∀ᵐ p ∂(P₁.prod P₂), Tendsto (fun n ↦ F n p) atTop (𝓝 (L p)) := by
  have hF_ae : ∀ᵐ p ∂(P₁.prod P₂), ∀ n, F n p = (hF n).mk (F n) p :=
    ae_all_iff.mpr fun n ↦ (hF n).ae_eq_mk
  have hL_ae : L =ᵐ[P₁.prod P₂] hL.mk L := hL.ae_eq_mk
  have hslice' : ∀ᵐ ω₁ ∂P₁, ∀ᵐ ω₂ ∂P₂,
      Tendsto (fun n ↦ (hF n).mk (F n) (ω₁, ω₂)) atTop (𝓝 (hL.mk L (ω₁, ω₂))) := by
    filter_upwards [hslice, Measure.ae_ae_of_ae_prod hF_ae,
      Measure.ae_ae_of_ae_prod hL_ae] with ω₁ h1 hF1 hL1
    filter_upwards [h1, hF1, hL1] with ω₂ hlim hF2 hL2
    rw [← hL2]; exact hlim.congr fun n ↦ hF2 n
  filter_upwards [ae_prod_tendsto_of_ae_slice (fun n ↦ (hF n).measurable_mk) hL.measurable_mk
    hslice', hF_ae, hL_ae] with p hp hFp hLp
  rw [hLp]; exact hp.congr fun n ↦ (hFp n).symm

end QuenchedAnnealed

/-! ### 5. Sharpness Counterexample at Logarithmic Growth and Positive Witness -/

section Sharpness

private noncomputable def rademacherArrayMeasure : Measure (ℕ → ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure

private lemma rademacherArray_props :
    let P := rademacherArrayMeasure
    let X : ℕ → ℕ → (ℕ → ℕ → ℝ) → ℝ := fun n i ω ↦ ω n i
    IsProbabilityMeasure P ∧ (∀ n i, Measurable (X n i)) ∧ (∀ n i, ∀ᵐ ω ∂P, |X n i ω| ≤ 1) ∧
    (∀ n i, ∫ ω, X n i ω ∂P = 0) ∧
    (∀ (k : ℕ → ℕ) n, iIndepFun ((Finset.range (k n)).restrict (X n)) P) ∧
    iIndepFun (fun n (ω : ℕ → ℕ → ℝ) ↦ ω n) P := by
  intro P X
  have hprob : IsProbabilityMeasure P := by dsimp only [P, rademacherArrayMeasure]; infer_instance
  have hmap : ∀ n i, P.map (X n i) = rademacherMeasure := fun n i ↦ by
    change P.map ((fun v : ℕ → ℝ ↦ v i) ∘ (fun ω : ℕ → ℕ → ℝ ↦ ω n)) = _
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply n)]
    dsimp only [P, rademacherArrayMeasure]
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have h_all : iIndepFun (fun (p : ℕ × ℕ) (ω : ℕ → ℕ → ℝ) ↦ ω p.1 p.2) P :=
    iIndepFun_uncurry_infinitePi' (fun _ _ ↦ rademacherMeasure) (fun _ _ ↦ measurable_id)
  refine ⟨hprob, fun _ _ ↦ by fun_prop, fun n i ↦
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap n i)).mono fun _ h ↦ by
      rcases h with h | h <;> simp [h],
    fun n i ↦ by
      change ∫ ω, id (X n i ω) ∂P = 0
      rw [← integral_map (φ := X n i) (f := id) (by fun_prop) aestronglyMeasurable_id, hmap n i]
      simp [integral_id_rademacherMeasure],
    fun k n ↦ h_all.precomp (g := fun i : ↥(Finset.range (k n)) ↦ (n, i.val))
      fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).2,
    iIndepFun_infinitePi (X := fun _ (v : ℕ → ℝ) ↦ v) fun _ ↦ measurable_id⟩

/-- **Logarithmic sample-size sharpness counterexample**: taking `k n := Nat.log 2 (n + 2) + 1`
(which satisfies `Monotone k` and `Tendsto k atTop atTop`) and mutually independent centered
Rademacher variables `X n i ∈ {-1, 1}`, the row averages fail to converge to `0` almost surely.
Thus `Monotone k ∧ Tendsto k atTop atTop` alone is insufficient for the bounded SLLN without a
super-logarithmic sample-size condition. -/
theorem exists_monotone_tendsto_atTop_not_ae_rowAvg_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (k : ℕ → ℕ) (X : ℕ → ℕ → Ω → ℝ),
      Monotone k ∧ Tendsto k atTop atTop ∧ (∀ n i, Measurable (X n i)) ∧
      (∀ n i, ∀ᵐ ω ∂P, |X n i ω| ≤ 1) ∧ (∀ n i, ∫ ω, X n i ω ∂P = 0) ∧
      (∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P) ∧
      (∀ᵐ ω ∂P, ¬ Tendsto (fun n ↦ rowAvg k X n ω) atTop (𝓝 0)) := by
  let P := rademacherArrayMeasure; let k : ℕ → ℕ := fun n ↦ Nat.log 2 (n + 2) + 1
  let X : ℕ → ℕ → (ℕ → ℕ → ℝ) → ℝ := fun n i ω ↦ ω n i
  obtain ⟨_, hmeas, hbdd, hmean, hrow_indep, hrows_indep⟩ := rademacherArray_props
  refine ⟨ℕ → ℕ → ℝ, inferInstance, P, inferInstance, k, X,
    fun _ _ hab ↦ Nat.succ_le_succ (Nat.log_mono_right (Nat.add_le_add_right hab 2)),
    tendsto_atTop_atTop.mpr fun N ↦ ⟨2 ^ N, fun n hn ↦ Nat.le_add_right_of_le
      ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (hn.trans (Nat.le_add_right n 2)))⟩,
    hmeas, hbdd, hmean, hrow_indep k, ?_⟩
  let S : ℕ → Set (ℕ → ℝ) :=
    fun n ↦ Set.pi (Finset.range (k n) : Set ℕ) fun _ ↦ {(1 : ℝ)}
  have hS : ∀ n, MeasurableSet (S n) := fun n ↦
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _
  let E : ℕ → Set (ℕ → ℕ → ℝ) := fun n ↦ (fun ω ↦ ω n) ⁻¹' S n
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ (hS n).preimage (measurable_pi_apply n)
  have hE_indep : iIndepSet E P := hrows_indep.iIndepSets'.iIndepSet_of_mem
    (fun n ↦ (⟨S n, hS n, rfl⟩ : MeasurableSet[MeasurableSpace.comap _ _] (E n))) hE_meas
  have hsum_top : ∑' n : ℕ, P (E n) = ∞ := by
    by_contra hne
    refine (fun hs : Summable (fun n : ℕ ↦ (2 * ((n : ℝ) + 2))⁻¹) ↦
      Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp
        (by simpa using (hs.mul_left 2).congr fun n ↦ by field_simp)))
      ((ENNReal.summable_toReal hne).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_)
    have hprob : P (E n) = (1 / 2 : ℝ≥0∞) ^ (k n) := by
      rw [← Measure.map_apply (measurable_pi_apply n) (hS n)]
      dsimp only [P, rademacherArrayMeasure]
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_pi (fun _ ↦ rademacherMeasure)
        (fun _ _ ↦ measurableSet_singleton _), Finset.prod_congr rfl fun _ _ ↦
        rademacherMeasure_singleton 1]; simp
    have hpow_le : (2 ^ k n : ℕ) ≤ 2 * (n + 2) := by
      dsimp only [k]; rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    rw [hprob, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      one_div_pow, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpow_le)
  have hlim_meas : MeasurableSet (Filter.limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact .iInter fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ hE_meas _
  have hae : ∀ᵐ ω ∂P, ω ∈ Filter.limsup E atTop := by
    rw [ae_iff]; change P (Filter.limsup E atTop)ᶜ = 0
    rw [measure_compl hlim_meas (measure_ne_top P _), measure_univ,
      measure_limsup_eq_one hE_meas hE_indep hsum_top, tsub_self]
  filter_upwards [hae] with ω hω hlim
  have hfreq : ∃ᶠ n in atTop, rowAvg k X n ω = 1 :=
    (Filter.mem_limsup_iff_frequently_mem.mp hω).mono fun n hn ↦ by
      rw [rowAvg_congr (Y := fun _ _ _ ↦ (1 : ℝ)) fun i hi ↦ by
        simpa using hn i (Finset.mem_coe.mpr (Finset.mem_range.mpr hi)),
        rowAvg_const (by dsimp only [k]; positivity)]
  exact absurd (tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hlim
    (hfreq.mono fun _ h ↦ h.symm)) (by norm_num)

/-- **Matching linear-growth positive witness**: on the exact same mutually independent Rademacher
array with `k n := n + 1`, the row averages converge to `0` almost surely. -/
theorem exists_strictMono_ae_rowAvg_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (k : ℕ → ℕ) (X : ℕ → ℕ → Ω → ℝ),
      StrictMono k ∧ (∀ n i, Measurable (X n i)) ∧
      (∀ n i, ∀ᵐ ω ∂P, |X n i ω| ≤ 1) ∧ (∀ n i, ∫ ω, X n i ω ∂P = 0) ∧
      (∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ rowAvg k X n ω) atTop (𝓝 0)) := by
  let P := rademacherArrayMeasure; let k : ℕ → ℕ := fun n ↦ n + 1
  let X : ℕ → ℕ → (ℕ → ℕ → ℝ) → ℝ := fun n i ω ↦ ω n i
  obtain ⟨_, hmeas, hbdd, hmean, hrow_indep, _⟩ := rademacherArray_props
  exact ⟨ℕ → ℕ → ℝ, inferInstance, P, inferInstance, k, X, fun _ _ h ↦ Nat.succ_lt_succ h,
    hmeas, hbdd, hmean, hrow_indep k, ae_tendsto_rowAvg_zero_of_bdd_strictMono
      (fun n i _ ↦ (hmeas n i).aemeasurable) (fun n i _ ↦ hbdd n i) (hrow_indep k)
      (fun n i _ ↦ hmean n i) fun _ _ h ↦ Nat.succ_lt_succ h⟩

end Sharpness
end PaperLib.ProbabilityTheory
