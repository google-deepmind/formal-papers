module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Dyadic Chaining Tail Bounds and Orthogonalization for Gaussian Processes

Explicit-constant 1D and 2D dyadic chaining tail inequalities for almost-surely continuous
centered Gaussian processes with Hölder incremental variance, exponential moment integrability,
uniform exponential tail-integral bounds, one-step Gaussian orthogonalization supremum bounds
on small 2D rectangles, and concrete witnesses/sharpness under standard Lean axioms.

## References

* Nikita Karagodin, Mikhail Lifshits, *On the distribution of the last exit time over a slowly
  growing linear boundary for a Gaussian process*, arXiv:2012.03222 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory

/-! ### Dyadic grids and chaining rate -/

/-- The `j`-th point `a + (b - a) * j / 2 ^ m` of the level-`m` dyadic grid on `[a, b]`. -/
def dyadicGridPoint (a b : ℝ) (m : ℕ) (j : Fin (2 ^ m + 1)) : ℝ :=
  a + (b - a) * (j : ℝ) / (2 : ℝ) ^ m

/-- Unapplied definitional formula for `ProbabilityTheory.dyadicGridPoint`. -/
theorem dyadicGridPoint_def :
    dyadicGridPoint = fun a b m (j : Fin (2 ^ m + 1)) ↦
      a + (b - a) * (j : ℝ) / (2 : ℝ) ^ m := by rfl

/-- Evaluation formula for `ProbabilityTheory.dyadicGridPoint`. -/
@[simp, grind =]
theorem dyadicGridPoint_apply (a b : ℝ) (m : ℕ) (j : Fin (2 ^ m + 1)) :
    dyadicGridPoint a b m j = a + (b - a) * (j : ℝ) / (2 : ℝ) ^ m := by rfl

/-- The initial dyadic grid point at index `0` equals the left endpoint `a`. -/
theorem dyadicGridPoint_zero (a b : ℝ) (m : ℕ) :
    dyadicGridPoint a b m ⟨0, Nat.succ_pos _⟩ = a := by simp [dyadicGridPoint_apply]

/-- The terminal dyadic grid point at index `2 ^ m` equals the right endpoint `b`. -/
theorem dyadicGridPoint_last (a b : ℝ) (m : ℕ) :
    dyadicGridPoint a b m ⟨2 ^ m, Nat.lt_succ_self _⟩ = b := by
  simp [dyadicGridPoint_apply, mul_div_cancel_right₀ _ (by positivity : ((2 : ℝ) ^ m) ≠ 0)]

/-- Every level-`m` dyadic grid point on `[a, b]` (with `a ≤ b`) lies in `Set.Icc a b`. -/
theorem dyadicGridPoint_mem_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (j : Fin (2 ^ m + 1)) :
    dyadicGridPoint a b m j ∈ Icc a b := by
  have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hle : (b - a) * (j : ℝ) / (2 : ℝ) ^ m ≤ b - a :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr
      (mul_le_mul_of_nonneg_left hj_le hba)
  rw [dyadicGridPoint_apply]
  exact ⟨by linarith [show 0 ≤ (b - a) * (j : ℝ) / (2 : ℝ) ^ m by positivity], by linarith⟩

/-- The level-`m` dyadic grid on `[a, b]` as a finite subset of `ℝ`. -/
def dyadicGridFinset (a b : ℝ) (m : ℕ) : Finset ℝ :=
  Finset.univ.image (dyadicGridPoint a b m)

/-- Unapplied definitional formula for `ProbabilityTheory.dyadicGridFinset`. -/
theorem dyadicGridFinset_def :
    dyadicGridFinset = fun a b m ↦ Finset.univ.image (dyadicGridPoint a b m) := by rfl

/-- Membership characterization for `ProbabilityTheory.dyadicGridFinset`. -/
@[simp, grind =]
theorem mem_dyadicGridFinset {a b x : ℝ} {m : ℕ} :
    x ∈ dyadicGridFinset a b m ↔ ∃ j : Fin (2 ^ m + 1), dyadicGridPoint a b m j = x := by
  simp [dyadicGridFinset_def]

/-- Every level-`m` dyadic grid is nonempty. -/
theorem dyadicGridFinset_nonempty (a b : ℝ) (m : ℕ) : (dyadicGridFinset a b m).Nonempty :=
  ⟨a, mem_dyadicGridFinset.mpr ⟨⟨0, Nat.succ_pos _⟩, dyadicGridPoint_zero a b m⟩⟩

/-- When `a ≤ b`, every point of `dyadicGridFinset a b m` lies in `Set.Icc a b`. -/
theorem dyadicGridFinset_subset_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    (dyadicGridFinset a b m : Set ℝ) ⊆ Icc a b := fun _ hx ↦ by
  rcases mem_dyadicGridFinset.mp (Finset.mem_coe.mp hx) with ⟨j, rfl⟩
  exact dyadicGridPoint_mem_Icc hab m j

/-- The dyadic chaining decay rate `(1 - 2 ^ (-α / 4)) ^ 2 / 2` for Hölder exponent `α`. -/
def dyadicChainingRate (α : ℝ) : ℝ := (1 - (2 : ℝ) ^ (-α / 4)) ^ 2 / 2

/-- Unapplied definitional formula for `ProbabilityTheory.dyadicChainingRate`. -/
theorem dyadicChainingRate_def :
    dyadicChainingRate = fun α ↦ (1 - (2 : ℝ) ^ (-α / 4)) ^ 2 / 2 := by rfl

/-- Evaluation formula for `ProbabilityTheory.dyadicChainingRate`. -/
@[simp, grind =]
theorem dyadicChainingRate_apply (α : ℝ) :
    dyadicChainingRate α = (1 - (2 : ℝ) ^ (-α / 4)) ^ 2 / 2 := by rfl

/-- At `α = 0`, `dyadicChainingRate 0 = 0`, confirming sharpness of the `0 < α` assumption. -/
theorem dyadicChainingRate_zero : dyadicChainingRate 0 = 0 := by simp [dyadicChainingRate_apply]

/-- For every `α > 0`, the dyadic chaining rate is strictly positive. -/
theorem dyadicChainingRate_pos {α : ℝ} (hα : 0 < α) : 0 < dyadicChainingRate α := by
  have hsub : 0 < 1 - (2 : ℝ) ^ (-α / 4) := sub_pos.mpr <| by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (show -α / 4 < 0 by linarith)
  rw [dyadicChainingRate_apply]; positivity

/-- The dyadic chaining rate is nonnegative for every real `α`. -/
theorem dyadicChainingRate_nonneg (α : ℝ) : 0 ≤ dyadicChainingRate α := by
  rw [dyadicChainingRate_apply]; positivity

/-! ### Private analytic, dyadic-density, and Gaussian chaining helpers -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma div_two_lt_succ_two_pow {n j : ℕ} (hj : j < 2 ^ (n + 1) + 1) :
    j / 2 < 2 ^ n + 1 := by rw [pow_succ] at hj; omega

private lemma two_rpow_neg_div_four_lt_one {α : ℝ} (hα : 0 < α) : (2 : ℝ) ^ (-α / 4) < 1 := by
  simpa only [Real.rpow_zero] using
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (show -α / 4 < 0 by linarith)

private lemma measureReal_le_one_of_isProb {P : Measure Ω} [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := s))

private lemma var_eq_integral_sq_of_mean_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) (hmean : ∫ ω, f ω ∂P = 0) : Var[f; P] = ∫ ω, f ω ^ 2 ∂P := by
  rw [variance_eq_sub hf, hmean, zero_pow two_ne_zero, sub_zero]; rfl

private lemma cov_eq_integral_mul_of_mean_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hmean : ∫ ω, f ω ∂P = 0) :
    cov[f, g; P] = ∫ ω, f ω * g ω ∂P := by
  rw [covariance_eq_sub hf hg, hmean, zero_mul, sub_zero]; rfl

private lemma integral_sq_add_const_mul {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (a : ℝ) :
    ∫ ω, (f ω + a * g ω) ^ 2 ∂P =
      (∫ ω, f ω ^ 2 ∂P) + 2 * a * (∫ ω, f ω * g ω ∂P) + a ^ 2 * (∫ ω, g ω ^ 2 ∂P) := by
  have hi1 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hi2 : Integrable (fun ω ↦ 2 * a * (f ω * g ω)) P := (hf.integrable_mul hg).const_mul _
  have hi12 : Integrable (fun ω ↦ f ω ^ 2 + 2 * a * (f ω * g ω)) P := hi1.add hi2
  have hi3 : Integrable (fun ω ↦ a ^ 2 * g ω ^ 2) P := hg.integrable_sq.const_mul _
  rw [show (fun ω ↦ (f ω + a * g ω) ^ 2) =
      fun ω ↦ (f ω ^ 2 + 2 * a * (f ω * g ω)) + a ^ 2 * g ω ^ 2 by ext _; ring,
    integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul]

private lemma rpow_div_two_pow_le {L α x : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α) (k : ℕ)
    (hx : 0 ≤ x) (hle : x ≤ L / (2 : ℝ) ^ k) : x ^ α ≤ L ^ α / (2 : ℝ) ^ ((k : ℝ) * α) := by
  have h1 := Real.rpow_le_rpow hx hle hα
  rwa [Real.div_rpow hL (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k),
    ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le] at h1

private lemma gaussianReal_Ici_eq_Ioi {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    gaussianReal μ v (Ici r) = gaussianReal μ v (Ioi r) := by
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
  rw [show Ici r = Ioi r ∪ {r} by ext x; simp [le_iff_eq_or_lt]]
  exact (measure_union_le _ _).trans (by simp [measure_singleton r])

private lemma gaussian_centered_upper_tail {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P)
    (hmean : ∫ ω, Z ω ∂P = 0) {v r : ℝ} (hr : 0 < r) (hvar : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
    P.real {ω | r ≤ Z ω} ≤ (1 / 2) * Real.exp (-r ^ 2 / (2 * v)) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hVar_nn : 0 ≤ Var[Z; P] := variance_nonneg Z P
  have hVar_le : Var[Z; P] ≤ v :=
    (var_eq_integral_sq_of_mean_zero hZ.memLp_two hmean).le.trans hvar
  have hmeas : P {ω | r ≤ Z ω} = (gaussianReal 0 Var[Z; P].toNNReal) (Ici r) := by
    rw [← hmean, ← hZ.map_eq_gaussianReal,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ici]; rfl
  rw [Measure.real, hmeas]
  rcases eq_or_lt_of_le hVar_nn with hzero | hpos
  · rw [show Var[Z; P].toNNReal = 0 by rw [← hzero]; simp, gaussianReal_zero_var,
      Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem (by simp [hr.not_ge] : (0 : ℝ) ∉ Ici r), ENNReal.toReal_zero]
    positivity
  · set v₀ : ℝ≥0 := Var[Z; P].toNNReal
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by linarith [Real.toNNReal_eq_zero.mp h]
    rw [gaussianReal_Ici_eq_Ioi hv₀_ne r,
      show (gaussianReal 0 v₀ (Ioi r)).toReal = gaussianQ (r / Real.sqrt (v₀ : ℝ)) by
        change (gaussianReal 0 v₀).real (Ioi r) = _
        rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv₀_ne r,
          gaussianQ_eq_erfc_div_two]
        congr 2; rw [sub_zero, div_div, ← Real.sqrt_mul (NNReal.coe_nonneg v₀), mul_comm]]
    refine (gaussianQ_le_half_mul_exp_neg_sq_div_two
      (div_nonneg hr.le (Real.sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [div_pow, Real.sq_sqrt (NNReal.coe_nonneg v₀), Real.coe_toNNReal _ hVar_nn,
      show -(r ^ 2 / Var[Z; P]) / 2 = -(r ^ 2 / (2 * Var[Z; P])) by ring, neg_div]
    linarith [div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
      (by linarith : 2 * Var[Z; P] ≤ 2 * v)]

private lemma gaussian_centered_abs_tail {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P)
    (hmean : ∫ ω, Z ω ∂P = 0) {v r : ℝ} (hr : 0 < r) (hvar : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
    P.real {ω | r ≤ |Z ω|} ≤ Real.exp (-r ^ 2 / (2 * v)) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hsub : {ω | r ≤ |Z ω|} ⊆ {ω | r ≤ Z ω} ∪ {ω | r ≤ -Z ω} := fun _ hω ↦
    le_abs.mp (show r ≤ |Z _| from hω)
  have h1 := gaussian_centered_upper_tail hZ hmean hr hvar
  have h2 := gaussian_centered_upper_tail hZ.fun_neg
    (by rw [integral_neg, hmean, neg_zero]) hr (by simpa only [neg_sq] using hvar)
  linarith [measureReal_mono (μ := P) hsub,
    measureReal_union_le (μ := P) {ω | r ≤ Z ω} {ω | r ≤ -Z ω}]

private lemma tsum_pow_mul_exp_le {α B : ℝ} {d : ℕ} (hα : 0 < α) (hd : 1 ≤ d)
    (hB : 4 * (d : ℝ) / α ≤ B) :
    Summable (fun k : ℕ ↦ ((2 : ℝ) ^ d) ^ k * Real.exp (-B * (2 : ℝ) ^ ((k : ℝ) * α / 2))) ∧
    ∑' k : ℕ, ((2 : ℝ) ^ d) ^ k * Real.exp (-B * (2 : ℝ) ^ ((k : ℝ) * α / 2)) ≤
      2 * Real.exp (-B) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hq_le_half : ((2 : ℝ) ^ d)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast Nat.le_self_pow (by omega : d ≠ 0) 2)
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ d) ^ k * Real.exp (-B * (2 : ℝ) ^ ((k : ℝ) * α / 2)) ≤
        Real.exp (-B) * (((2 : ℝ) ^ d)⁻¹) ^ k := fun k ↦ by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have h2pow : 1 + (k : ℝ) * α / 2 * Real.log 2 ≤ (2 : ℝ) ^ ((k : ℝ) * α / 2) := by
      rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]
      linarith [Real.add_one_le_exp ((k : ℝ) * α / 2 * Real.log 2)]
    have hexp_bound : B + 2 * (d : ℝ) * (k : ℝ) * Real.log 2 ≤
        B * (2 : ℝ) ^ ((k : ℝ) * α / 2) := by
      have h1 := mul_le_mul_of_nonneg_left h2pow hB_pos.le
      have h2 := mul_le_mul_of_nonneg_right hB
        (show 0 ≤ (k : ℝ) * α / 2 * Real.log 2 by positivity)
      have hstep : 4 * (d : ℝ) / α * ((k : ℝ) * α / 2 * Real.log 2) =
          2 * (d : ℝ) * (k : ℝ) * Real.log 2 := by field_simp [hα.ne']; ring
      linarith
    have hexp_le : Real.exp (-B * (2 : ℝ) ^ ((k : ℝ) * α / 2)) ≤
        Real.exp (-B) * ((((2 : ℝ) ^ d) ^ k)⁻¹) ^ 2 := by
      rw [show ((((2 : ℝ) ^ d) ^ k)⁻¹) ^ 2 = Real.exp (-(2 * (d : ℝ) * (k : ℝ) * Real.log 2)) by
        rw [Real.exp_neg, show (2 : ℝ) * (d : ℝ) * (k : ℝ) * Real.log 2 =
          ((d * k * 2 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
          Real.exp_natCast_mul, Real.exp_log two_pos, pow_mul, pow_mul, inv_pow], ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq ?_
    rw [show ((2 : ℝ) ^ d) ^ k * (Real.exp (-B) * ((((2 : ℝ) ^ d) ^ k)⁻¹) ^ 2) =
      Real.exp (-B) * (((2 : ℝ) ^ d) ^ k * (((2 : ℝ) ^ d) ^ k)⁻¹) * (((2 : ℝ) ^ d) ^ k)⁻¹ by
      ring, mul_inv_cancel₀ (by positivity), mul_one, inv_pow]
  have hsum_geom :=
    (summable_geometric_of_lt_one (by positivity) (hq_le_half.trans_lt (by norm_num))).mul_left
      (Real.exp (-B))
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hsum_geom
  refine ⟨hsum, (hsum.tsum_le_tsum hterm hsum_geom).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (hq_le_half.trans_lt (by norm_num)),
    mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) (by linarith))
    (Real.exp_pos _).le

private lemma chaining_exponent_eq {α V r' : ℝ} (hV : 0 < V) (q : ℕ) :
    -(r' * (1 - (2 : ℝ) ^ (-α / 4)) * ((2 : ℝ) ^ (-α / 4)) ^ q) ^ 2 /
      (2 * (V / (2 : ℝ) ^ ((q : ℝ) * α))) =
      -(dyadicChainingRate α / V * r' ^ 2) * (2 : ℝ) ^ ((q : ℝ) * α / 2) := by
  have hcomb : (((2 : ℝ) ^ (-α / 4)) ^ q) ^ 2 * (2 : ℝ) ^ ((q : ℝ) * α) =
      (2 : ℝ) ^ ((q : ℝ) * α / 2) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α / 4)) q, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  rw [dyadicChainingRate_apply, mul_pow, mul_pow, ← hcomb]
  field_simp [hV.ne', (Real.rpow_pos_of_pos two_pos ((q : ℝ) * α)).ne']

private lemma geom_thresh_sum_lt {r' η : ℝ} (hr' : 0 < r') (hη0 : 0 < η) (hη1 : η < 1) (n : ℕ) :
    ∑ l ∈ Finset.range n, r' * (1 - η) * η ^ l < r' := by
  rw [show ∑ l ∈ Finset.range n, r' * (1 - η) * η ^ l =
      r' * (1 - η) * ∑ l ∈ Finset.range n, η ^ l by simp [Finset.mul_sum],
    geom_sum_eq hη1.ne, show r' * (1 - η) * ((η ^ n - 1) / (η - 1)) = r' * (1 - η ^ n) by
      field_simp [show η - 1 ≠ 0 by linarith]; ring]
  nlinarith [pow_pos hη0 n]

private lemma dyadic_chaining_tail_of_cover {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {S : Ω → ℝ} {α c₀ p₀ r : ℝ} (K : ℝ) {d : ℕ}
    (hα : 0 < α) (hd : 1 ≤ d) (hc₀ : 0 ≤ c₀) (hr : 0 ≤ r)
    (hcard : ∀ k : ℕ, (Fintype.card (ι k) : ℝ) * p₀ ≤ c₀ * ((2 : ℝ) ^ d) ^ k)
    (hcover : ∀ r' : ℝ, 0 < r' → 4 * (d : ℝ) / α ≤ K * r' ^ 2 →
      ∃ E : (k : ℕ) → ι k → Set Ω,
        ({ω | r' < S ω} : Set Ω) ≤ᵐ[P] (⋃ k : ℕ, ⋃ i : ι k, E k i) ∧
        ∀ (k : ℕ) (i : ι k), P (E k i) ≤
          ENNReal.ofReal (p₀ * Real.exp (-(K * r' ^ 2) * (2 : ℝ) ^ ((k : ℝ) * α / 2)))) :
    P.real {ω | r ≤ S ω} ≤
      max (2 * c₀) (Real.exp (4 * (d : ℝ) / α)) * Real.exp (-(K * r ^ 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  by_cases hB : K * r ^ 2 ≤ 4 * (d : ℝ) / α
  · exact (measureReal_le_one_of_isProb _).trans
      ((by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith) :
        1 ≤ Real.exp (4 * (d : ℝ) / α) * Real.exp (-(K * r ^ 2))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  · push Not at hB
    have hr_pos : 0 < r := by
      by_contra hle; rw [le_antisymm (not_lt.mp hle) hr, zero_pow two_ne_zero, mul_zero] at hB
      linarith [show (0 : ℝ) < 4 * (d : ℝ) / α by positivity]
    have hopen : IsOpen {t : ℝ | 0 < t ∧ 4 * (d : ℝ) / α < K * t ^ 2} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (continuous_const.mul (continuous_id.pow 2)))
    have hle_ev : ∀ᶠ t in 𝓝[<] r, P.real {ω | r ≤ S ω} ≤ 2 * c₀ * Real.exp (-(K * t ^ 2)) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hr_pos, hB⟩),
        self_mem_nhdsWithin] with t ht htr
      rcases hcover t ht.1 ht.2.le with ⟨E, hsub_ae, hpair⟩
      have htsum := tsum_pow_mul_exp_le (d := d) hα hd ht.2.le
      have hU : P (⋃ k : ℕ, ⋃ i : ι k, E k i) ≤
          ENNReal.ofReal (2 * c₀ * Real.exp (-(K * t ^ 2))) :=
        ((measure_iUnion_le _).trans (tsum_le_tsum (g := fun k : ℕ ↦
            ENNReal.ofReal (c₀ * (((2 : ℝ) ^ d) ^ k *
              Real.exp (-(K * t ^ 2) * (2 : ℝ) ^ ((k : ℝ) * α / 2))))) fun k ↦
          (measure_iUnion_fintype_le P (E k)).trans ((Finset.sum_le_sum fun i _ ↦ hpair k i).trans
            (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                exact ENNReal.ofReal_le_ofReal (by
                  rw [← mul_assoc, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_right (hcard k) (Real.exp_pos _).le))))).trans
          (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (htsum.1.mul_left c₀)]
              exact ENNReal.ofReal_le_ofReal (by
                rw [tsum_mul_left]; linarith [mul_le_mul_of_nonneg_left htsum.2 hc₀]))
      exact (measureReal_mono (fun _ hω ↦ lt_of_lt_of_le htr hω)).trans
        (ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono_ae hsub_ae).trans hU))
    exact (ge_of_tendsto (((by fun_prop : Continuous fun t : ℝ ↦
        2 * c₀ * Real.exp (-(K * t ^ 2))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      hle_ev).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

private lemma gaussian_dyadic_tree_abs_tail {T : Type*} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [Nonempty (ι 0)]
    (pt : (k : ℕ) → ι k → T) (parent : (k : ℕ) → ι (k + 1) → ι k)
    {t₀ : T} {S : Ω → ℝ} {V α c₀ : ℝ} {d : ℕ} (hV : 0 < V) (hα : 0 < α) (hd : 1 ≤ d)
    (hc₀ : 0 ≤ c₀) (hmean₀ : ∫ ω, X t₀ ω ∂P = 0) (hmean_pt : ∀ k i, ∫ ω, X (pt k i) ω ∂P = 0)
    (hsup : ∀ᵐ ω ∂P, S ω = ⨆ q : (k : ℕ) × ι k, |X (pt q.1 q.2) ω - X t₀ ω|)
    (hvar₀ : ∀ i : ι 0, ∫ ω, (X (pt 0 i) ω - X t₀ ω) ^ 2 ∂P ≤ V)
    (hvar_step : ∀ (k : ℕ) (i : ι (k + 1)),
      ∫ ω, (X (pt (k + 1) i) ω - X (pt k (parent k i)) ω) ^ 2 ∂P ≤
        V / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α))
    (hcard : ∀ k : ℕ, (Fintype.card (ι k) : ℝ) ≤ c₀ * ((2 : ℝ) ^ d) ^ k) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ S ω} ≤
      max (2 * c₀) (Real.exp (4 * (d : ℝ) / α)) *
        Real.exp (-(dyadicChainingRate α / V) * r ^ 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : Nonempty ((k : ℕ) × ι k) := ⟨⟨0, Classical.arbitrary (ι 0)⟩⟩
  set η : ℝ := (2 : ℝ) ^ (-α / 4)
  have hη1 : η < 1 := two_rpow_neg_div_four_lt_one hα
  rw [show -(dyadicChainingRate α / V) * r ^ 2 = -(dyadicChainingRate α / V * r ^ 2) by ring]
  refine dyadic_chaining_tail_of_cover (P := P) (ι := ι) (d := d) (c₀ := c₀) (p₀ := 1)
    (dyadicChainingRate α / V) hα hd hc₀ hr (fun k ↦ by simpa using hcard k) fun r' hr' _ ↦ ?_
  set thresh : ℕ → ℝ := fun k ↦ r' * (1 - η) * η ^ k
  set parPt : (k : ℕ) → ι k → T := fun k i ↦
    match k with | 0 => t₀ | k' + 1 => pt k' (parent k' i)
  refine ⟨fun k i ↦ {ω | thresh k ≤ |X (pt k i) ω - X (parPt k i) ω|}, ?_, fun k i ↦ ?_⟩
  · filter_upwards [hsup] with ω hω hlt
    have hex : ∃ q : (k : ℕ) × ι k, r' < |X (pt q.1 q.2) ω - X t₀ ω| := by
      by_contra hnot; push Not at hnot
      linarith [ciSup_le hnot, show r' < ⨆ q : (k : ℕ) × ι k, |X (pt q.1 q.2) ω - X t₀ ω| by
        rwa [← hω]]
    rcases hex with ⟨⟨n, i₀⟩, hi₀⟩
    by_contra hnot; simp only [mem_iUnion, not_exists] at hnot
    have hind : ∀ k i, |X (pt k i) ω - X t₀ ω| ≤ ∑ l ∈ Finset.range (k + 1), thresh l := by
      intro k; induction k with
      | zero => intro i; simpa using (not_le.mp (show ¬ thresh 0 ≤ _ from hnot 0 i)).le
      | succ k ih =>
        intro i; rw [Finset.sum_range_succ]
        linarith [abs_sub_le (X (pt (k + 1) i) ω) (X (pt k (parent k i)) ω) (X t₀ ω),
          ih (parent k i), not_le.mp (show ¬ thresh (k + 1) ≤ _ from hnot (k + 1) i)]
    linarith [hind n i₀, geom_thresh_sum_lt hr' (by positivity) hη1 (n + 1)]
  · have hvar_k : ∫ ω, (X (pt k i) ω - X (parPt k i) ω) ^ 2 ∂P ≤ V / (2 : ℝ) ^ ((k : ℝ) * α) := by
      cases k with | zero => simpa [parPt] using hvar₀ i | succ k' => exact hvar_step k' i
    have hmean_k : ∫ ω, (X (pt k i) ω - X (parPt k i) ω) ∂P = 0 := by
      rw [integral_sub (hX.hasGaussianLaw_eval _).integrable
        (hX.hasGaussianLaw_eval _).integrable, hmean_pt k i]
      cases k <;> simp [parPt, hmean₀, hmean_pt]
    have ht := gaussian_centered_abs_tail
      (hX.hasGaussianLaw_fun_sub (s := pt k i) (t := parPt k i))
      hmean_k (by have : 0 < 1 - η := sub_pos.mpr hη1; positivity : 0 < thresh k) hvar_k
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), one_mul]
    exact ENNReal.ofReal_le_ofReal
      (by simpa only [Measure.real, thresh, η, chaining_exponent_eq hV k] using ht)

private lemma dyadicGridPoint_floor_close {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (n : ℕ) :
    ∃ j : Fin (2 ^ n + 1), |t - dyadicGridPoint a b n j| < (b - a) / (2 : ℝ) ^ n := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set x : ℝ := (t - a) / (b - a) * (2 : ℝ) ^ n
  have hx_nn : 0 ≤ x := mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hba.le) h2pos.le
  have hk_le : Nat.floor x ≤ 2 ^ n := by
    have hx_le : x ≤ (2 : ℝ) ^ n := by
      have : (t - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [ht.2]); nlinarith
    have : (Nat.floor x : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
      (Nat.floor_le hx_nn).trans (hx_le.trans_eq (by push_cast; rfl))
    exact_mod_cast this
  refine ⟨⟨Nat.floor x, Nat.lt_succ_of_le hk_le⟩, ?_⟩
  rw [show t - dyadicGridPoint a b n ⟨Nat.floor x, Nat.lt_succ_of_le hk_le⟩ =
      (b - a) / (2 : ℝ) ^ n * (x - (Nat.floor x : ℝ)) by
        rw [dyadicGridPoint_apply]; dsimp only [x]; field_simp [hba.ne', h2pos.ne']; ring,
    abs_mul, abs_of_pos (div_pos hba h2pos),
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx_nn))]
  simpa using mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x))
    (div_pos hba h2pos)

private lemma exists_div_two_pow_lt {L ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, L / (2 : ℝ) ^ n < ε := by
  have htend : Tendsto (fun n : ℕ ↦ L * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rcases eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε) with ⟨n, hn⟩
  exact ⟨n, by simpa [one_div, inv_pow, ← div_eq_mul_inv] using hn n le_rfl⟩

private lemma dyadicGridPoint_sub_parent (a b : ℝ) (k : ℕ) (j : Fin (2 ^ (k + 1) + 1)) :
    |dyadicGridPoint a b (k + 1) j -
      dyadicGridPoint a b k ⟨j.val / 2, div_two_lt_succ_two_pow j.isLt⟩| ≤
      |b - a| / (2 : ℝ) ^ (k + 1) := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hdiv : (j.val : ℝ) = 2 * ((j.val / 2 : ℕ) : ℝ) + ((j.val % 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j.val 2).symm
  have hmod_le : ((j.val % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt j.val two_pos)
  have habs_mod : |((j.val % 2 : ℕ) : ℝ)| = ((j.val % 2 : ℕ) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [show dyadicGridPoint a b (k + 1) j -
      dyadicGridPoint a b k ⟨j.val / 2, div_two_lt_succ_two_pow j.isLt⟩ =
      (b - a) * ((j.val % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) by
        simp only [dyadicGridPoint_apply, pow_succ]; field_simp [h2k.ne']
        linear_combination (b - a) * hdiv,
    abs_div, abs_mul, abs_of_pos h2k1, habs_mod]
  exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg (b - a)]) h2k1.le

private lemma sSup_image_eq_iSup_of_dense_approx {α ι : Type*} [PseudoMetricSpace α]
    [Nonempty ι] {K : Set α} {f : α → ℝ} {pt : ι → α}
    (hK : IsCompact K) (hKne : K.Nonempty) (hf : ContinuousOn f K)
    (hmem : ∀ i, pt i ∈ K) (hdense : ∀ x ∈ K, ∀ δ > 0, ∃ i, dist (pt i) x < δ) :
    sSup (f '' K) = ⨆ i, f (pt i) := by
  have hbdd := hK.bddAbove_image hf
  have hbdd_d : BddAbove (range fun i ↦ f (pt i)) :=
    ⟨sSup (f '' K), by rintro _ ⟨i, rfl⟩; exact le_csSup hbdd ⟨_, hmem i, rfl⟩⟩
  refine le_antisymm (csSup_le (hKne.image f) ?_)
    (ciSup_le fun i ↦ le_csSup hbdd ⟨_, hmem i, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases Metric.continuousOn_iff.mp hf x hx ε hε with ⟨δ, hδ, hdist⟩
  rcases hdense x hx δ hδ with ⟨i, hi⟩
  have hclose : |f (pt i) - f x| < ε := by simpa [Real.dist_eq] using hdist (pt i) (hmem i) hi
  linarith [(abs_sub_lt_iff.mp hclose).2, le_ciSup hbdd_d i]

private lemma sSup_image_Icc_eq_iSup_dyadic {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    sSup (f '' Icc a b) =
      ⨆ d : (n : ℕ) × Fin (2 ^ n + 1), f (dyadicGridPoint a b d.1 d.2) :=
  sSup_image_eq_iSup_of_dense_approx isCompact_Icc ⟨a, left_mem_Icc.mpr hab.le⟩ hf
    (fun d ↦ dyadicGridPoint_mem_Icc hab.le d.1 d.2) fun t ht δ hδ ↦ by
      rcases exists_div_two_pow_lt (L := b - a) hδ with ⟨n, hn⟩
      rcases dyadicGridPoint_floor_close hab ht n with ⟨j, hj⟩
      exact ⟨⟨n, j⟩, by rw [Real.dist_eq, abs_sub_comm]; exact hj.trans hn⟩

private lemma sSup_image_rect_eq_iSup_dyadic {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    sSup (f '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) =
      ⨆ d : (n : ℕ) × Fin (2 ^ n + 1) × Fin (2 ^ n + 1),
        f (dyadicGridPoint a₁ b₁ d.1 d.2.1, dyadicGridPoint a₂ b₂ d.1 d.2.2) :=
  sSup_image_eq_iSup_of_dense_approx (isCompact_Icc.prod isCompact_Icc)
    ⟨(a₁, a₂), left_mem_Icc.mpr hab₁.le, left_mem_Icc.mpr hab₂.le⟩ hf
    (fun d ↦ ⟨dyadicGridPoint_mem_Icc hab₁.le d.1 d.2.1,
      dyadicGridPoint_mem_Icc hab₂.le d.1 d.2.2⟩)
    fun p hp δ hδ ↦ by
      rcases exists_div_two_pow_lt (L := max (b₁ - a₁) (b₂ - a₂)) hδ with ⟨n, hn⟩
      rcases dyadicGridPoint_floor_close hab₁ hp.1 n with ⟨i, hi⟩
      rcases dyadicGridPoint_floor_close hab₂ hp.2 n with ⟨j, hj⟩
      refine ⟨⟨n, i, j⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
        abs_sub_comm _ p.1, abs_sub_comm _ p.2]
      exact ⟨hi.trans ((div_le_div_of_nonneg_right (le_max_left _ _)
          (by positivity)).trans_lt hn),
        hj.trans ((div_le_div_of_nonneg_right (le_max_right _ _)
          (by positivity)).trans_lt hn)⟩

private lemma sSup_le_sSup_abs_sub_of_zero {α : Type*} [TopologicalSpace α] {K : Set α}
    {f : α → ℝ} {x₀ : α} (hK : IsCompact K) (hx₀ : x₀ ∈ K) (hf : ContinuousOn f K)
    (h0 : f x₀ = 0) : sSup (f '' K) ≤ sSup ((fun x ↦ |f x - f x₀|) '' K) := by
  refine csSup_le ⟨f x₀, x₀, hx₀, rfl⟩ ?_; rintro _ ⟨x, hx, rfl⟩
  exact (by rw [h0, sub_zero]; exact le_abs_self _ : f x ≤ |f x - f x₀|).trans
    (le_csSup (hK.bddAbove_image (hf.sub (continuousOn_const (c := f x₀))).abs) ⟨x, hx, rfl⟩)

private lemma setIntegral_exp_linear_sub_quad_le {c B : ℝ} (hB : 0 < B) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (c * r - B * r ^ 2)) (Ioi 0) volume ∧
    ∫ r in Ioi (0 : ℝ), Real.exp (c * r - B * r ^ 2) ≤
      Real.sqrt (Real.pi / B) * Real.exp (c ^ 2 / (4 * B)) := by
  have heq : (fun r : ℝ ↦ Real.exp (c * r - B * r ^ 2)) =
      fun r : ℝ ↦ Real.exp (c ^ 2 / (4 * B)) * Real.exp (-B * (r - c / (2 * B)) ^ 2) := by
    ext r; rw [← Real.exp_add]; congr 1; field_simp [hB.ne']; ring
  have hint_full : Integrable (fun r : ℝ ↦ Real.exp (c * r - B * r ^ 2)) volume := by
    rw [heq]; exact ((integrable_exp_neg_mul_sq hB).comp_sub_right (c / (2 * B))).const_mul _
  refine ⟨hint_full.integrableOn, (setIntegral_le_integral hint_full
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans_eq ?_⟩
  rw [heq, integral_const_mul, integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-B * x ^ 2)),
    integral_gaussian B, mul_comm]

private lemma integrable_exp_and_integral_le_of_subgaussian_tail {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z P) (hZ_nn : 0 ≤ᵐ[P] Z)
    {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hc : 0 < c)
    (htail : ∀ r : ℝ, 0 ≤ r → P.real {ω | r ≤ Z ω} ≤ A * Real.exp (-B * r ^ 2)) :
    Integrable (fun ω ↦ Real.exp (c * Z ω)) P ∧
    ∫ ω, Real.exp (c * Z ω) ∂P ≤
      1 + c * A * Real.sqrt (Real.pi / B) * Real.exp (c ^ 2 / (4 * B)) := by
  have hcont_g : Continuous (fun t : ℝ ↦ c * Real.exp (c * t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul c
  have hcomp : ∀ x : ℝ, 0 ≤ x →
      Real.exp (c * x) = 1 + ∫ t in (0 : ℝ)..x, c * Real.exp (c * t) := fun x _ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp)
      (hcont_g.intervalIntegrable _ _), mul_zero, Real.exp_zero]; ring
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul P hZ_nn hZ_meas
    (g := fun t : ℝ ↦ c * Real.exp (c * t))
    (fun t _ ↦ hcont_g.intervalIntegrable 0 t) (Eventually.of_forall fun _ ↦ by positivity)
  have hgauss := setIntegral_exp_linear_sub_quad_le (c := c) hB
  have hrhs_le : ∫⁻ t in Ioi (0 : ℝ), P {ω | t ≤ Z ω} * ENNReal.ofReal (c * Real.exp (c * t)) ≤
      ENNReal.ofReal (c * A * Real.sqrt (Real.pi / B) * Real.exp (c ^ 2 / (4 * B))) :=
    (setLIntegral_mono' (g := fun t ↦ ENNReal.ofReal (c * A * Real.exp (c * t - B * t ^ 2)))
      measurableSet_Ioi fun t ht ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right (htail t ht.le) (by positivity)).trans_eq (by
          rw [show A * Real.exp (-B * t ^ 2) * (c * Real.exp (c * t)) =
            c * A * (Real.exp (c * t) * Real.exp (-B * t ^ 2)) by ring, ← Real.exp_add]
          congr 2; ring))).trans
      (by rw [← ofReal_integral_eq_lintegral_ofReal (hgauss.1.const_mul (c * A))
            (Eventually.of_forall fun _ ↦ by positivity), integral_const_mul, mul_assoc (c * A)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgauss.2 (by positivity)))
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * Z ω)) ∂P ≤
      ENNReal.ofReal (1 + c * A * Real.sqrt (Real.pi / B) * Real.exp (c ^ 2 / (4 * B))) := by
    have hae : (fun ω ↦ ENNReal.ofReal (Real.exp (c * Z ω))) =ᵐ[P]
        fun ω ↦ 1 + ENNReal.ofReal (∫ t in (0 : ℝ)..Z ω, c * Real.exp (c * t)) :=
      hZ_nn.mono fun ω (hω : 0 ≤ Z ω) ↦ by
        dsimp only; rw [hcomp (Z ω) hω, ENNReal.ofReal_add zero_le_one
          (intervalIntegral.integral_nonneg hω fun _ _ ↦ by positivity), ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, hlayer, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one]
    exact add_le_add_right hrhs_le 1
  have hint : Integrable (fun ω ↦ Real.exp (c * Z ω)) P :=
    ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
      hZ_meas).aestronglyMeasurable,
     (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr
      (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ 1 + c * A * Real.sqrt (Real.pi / B) * Real.exp (c ^ 2 / (4 * B))),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact hlint_le

/-! ### 1D dyadic chaining and exponential moment bounds -/

section OneDim
variable {P : Measure Ω} {X : ℝ → Ω → ℝ} {a b C α : ℝ}

/-- **1D dyadic discretization tail bound for centered Gaussian processes**: if `X` is a.s.
continuous, centered on `[a, b]`, with `E[(X s - X t)^2] ≤ C |s - t|^α`, then the maximum excess
over the level-`m` dyadic grid satisfies an explicit sub-Gaussian tail bound. -/
theorem gaussian_dyadic_discretization_tail (hX : IsGaussianProcess X P)
    (hab : a < b) (hC : 0 < C) (hα : 0 < α) (hmean : ∀ t ∈ Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc a b))
    (hvar : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ C * |s - t| ^ α)
    (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ sSup ((fun t ↦ X t ω) '' Icc a b) -
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
          X (a + (b - a) * (j : ℝ) / (2 : ℝ) ^ m) ω)} ≤
      max ((2 : ℝ) ^ (m + 2)) (Real.exp (4 / α)) *
        Real.exp (-(dyadicChainingRate α / (C * (b - a) ^ α)) *
          (2 : ℝ) ^ ((m + 1 : ℕ) * α) * r ^ 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hba : 0 < b - a := sub_pos.mpr hab
  set η : ℝ := (2 : ℝ) ^ (-α / 4)
  have hη1 : η < 1 := two_rpow_neg_div_four_lt_one hα
  set V : ℝ := C * (b - a) ^ α / (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)
  have hV : 0 < V := div_pos (mul_pos hC (Real.rpow_pos_of_pos hba α))
    (Real.rpow_pos_of_pos two_pos _)
  rw [show -(dyadicChainingRate α / (C * (b - a) ^ α)) *
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * r ^ 2 = -(dyadicChainingRate α / V * r ^ 2) by
    dsimp only [V]; field_simp [hC.ne', (Real.rpow_pos_of_pos hba α).ne']]
  have hmain := dyadic_chaining_tail_of_cover (P := P) (ι := fun q ↦ Fin (2 ^ (m + q + 1) + 1))
    (S := fun ω ↦ sSup ((fun t ↦ X t ω) '' Icc a b) - Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (2 ^ m + 1) ↦ X (dyadicGridPoint a b m j) ω))
    (d := 1) (c₀ := (2 : ℝ) ^ (m + 1)) (p₀ := 1 / 2) (dyadicChainingRate α / V)
    hα le_rfl (by positivity) hr (fun q ↦ by
      rw [Fintype.card_fin, pow_one, ← pow_add, show m + 1 + q = m + q + 1 by omega]
      have h2 : ((2 ^ (m + q + 1) + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (m + q + 1) := by
        exact_mod_cast (show 2 ^ (m + q + 1) + 1 ≤ 2 * 2 ^ (m + q + 1) by
          have := Nat.one_le_two_pow (n := m + q + 1); omega)
      linarith) fun r' hr' _ ↦ ?_
  · rw [show 2 * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 2) by rw [pow_succ]; ring] at hmain
    simpa only [dyadicGridPoint_apply, Nat.cast_one, mul_one] using hmain
  set thresh : ℕ → ℝ := fun q ↦ r' * (1 - η) * η ^ q
  refine ⟨fun q j ↦ {ω | thresh q ≤ X (dyadicGridPoint a b (m + q + 1) j) ω -
      X (dyadicGridPoint a b (m + q) ⟨j.val / 2, div_two_lt_succ_two_pow j.isLt⟩) ω}, ?_,
    fun q j ↦ ?_⟩
  · filter_upwards [hcont] with ω hω hlt
    set S : ℕ → ℝ := fun n ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (2 ^ n + 1) ↦ X (dyadicGridPoint a b n j) ω)
    have hlt' : r' < (⨆ d : (n : ℕ) × Fin (2 ^ n + 1), X (dyadicGridPoint a b d.1 d.2) ω) -
        S m := by rwa [← sSup_image_Icc_eq_iSup_dyadic hab hω]
    have hex_d : ∃ d : (n : ℕ) × Fin (2 ^ n + 1),
        S m + r' < X (dyadicGridPoint a b d.1 d.2) ω := by
      by_contra hnot; push Not at hnot; linarith [ciSup_le hnot]
    rcases hex_d with ⟨⟨n₀, j₀⟩, hj₀⟩
    have hex : ∃ n : ℕ, m ≤ n ∧ r' < S n - S m := by
      by_cases hmn : m ≤ n₀
      · exact ⟨n₀, hmn, by linarith [Finset.le_sup' (fun j : Fin (2 ^ n₀ + 1) ↦
          X (dyadicGridPoint a b n₀ j) ω) (Finset.mem_univ j₀)]⟩
      · push Not at hmn
        set k : ℕ := m - n₀
        set j' : Fin (2 ^ m + 1) := ⟨j₀.val * 2 ^ k, by
          have hpow : 2 ^ n₀ * 2 ^ k = 2 ^ m := by rw [← pow_add]; congr 1; omega
          have := Nat.mul_le_mul_right (2 ^ k) (Nat.le_of_lt_succ j₀.isLt); omega⟩
        have hpt : dyadicGridPoint a b n₀ j₀ = dyadicGridPoint a b m j' := by
          simp only [dyadicGridPoint_apply, j', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ n₀ * (2 : ℝ) ^ k by rw [← pow_add]; congr 1; omega]
          field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity, show (2 : ℝ) ^ n₀ ≠ 0 by positivity]
        have hle := Finset.le_sup' (fun j : Fin (2 ^ m + 1) ↦ X (dyadicGridPoint a b m j) ω)
          (Finset.mem_univ j')
        rw [← hpt] at hle; linarith
    rcases hex with ⟨n, hmn, hSn⟩
    by_contra hnot; simp only [mem_iUnion, not_exists] at hnot
    have hstep : ∀ d : ℕ, S (m + d) - S m ≤ ∑ q ∈ Finset.range d, thresh q := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        have hSstep : S (m + d + 1) ≤ S (m + d) + thresh d := Finset.sup'_le _ _ fun j _ ↦ by
          have hp_le := Finset.le_sup' (fun i : Fin (2 ^ (m + d) + 1) ↦
            X (dyadicGridPoint a b (m + d) i) ω)
            (Finset.mem_univ ⟨j.val / 2, div_two_lt_succ_two_pow j.isLt⟩)
          linarith [not_le.mp (show ¬ thresh d ≤ _ from hnot d j)]
        rw [Finset.sum_range_succ, ← Nat.add_assoc]; linarith
    have hbound := hstep (n - m); rw [Nat.add_sub_cancel' hmn] at hbound
    linarith [geom_thresh_sum_lt hr' (by positivity) hη1 (n - m)]
  · set t₁ : ℝ := dyadicGridPoint a b (m + q + 1) j
    set t₂ : ℝ := dyadicGridPoint a b (m + q) ⟨j.val / 2, div_two_lt_succ_two_pow j.isLt⟩
    have ht₁ := dyadicGridPoint_mem_Icc hab.le (m + q + 1) j
    have ht₂ := dyadicGridPoint_mem_Icc hab.le (m + q) ⟨j.val / 2, div_two_lt_succ_two_pow j.isLt⟩
    have hvar_q : ∫ ω, (X t₁ ω - X t₂ ω) ^ 2 ∂P ≤ V / (2 : ℝ) ^ ((q : ℝ) * α) := by
      have h1 := rpow_div_two_pow_le hba.le hα.le (m + q + 1) (abs_nonneg _)
        (by simpa only [abs_of_pos hba] using dyadicGridPoint_sub_parent a b (m + q) j)
      rw [show (((m + q + 1 : ℕ) : ℝ) * α) = (((m + 1 : ℕ) : ℝ) * α) + ((q : ℝ) * α) by
        push_cast; ring, Real.rpow_add two_pos] at h1
      exact (hvar t₁ ht₁ t₂ ht₂).trans ((mul_le_mul_of_nonneg_left h1 hC.le).trans_eq
        (by dsimp only [V]; ring))
    have hmean_q : ∫ ω, (X t₁ ω - X t₂ ω) ∂P = 0 := by
      rw [integral_sub (hX.hasGaussianLaw_eval t₁).integrable
        (hX.hasGaussianLaw_eval t₂).integrable, hmean t₁ ht₁, hmean t₂ ht₂, sub_self]
    have ht := gaussian_centered_upper_tail (hX.hasGaussianLaw_fun_sub (s := t₁) (t := t₂))
      hmean_q (by have : 0 < 1 - η := sub_pos.mpr hη1; positivity : 0 < thresh q) hvar_q
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal
      (by simpa only [Measure.real, thresh, η, chaining_exponent_eq hV q] using ht)

/-- **1D dyadic chaining tail bound for increments from the left endpoint**:
`P(sup_{[a, b]} |X t - X a| ≥ r)` decays at rate `dyadicChainingRate α / (C * (b - a) ^ α)`. -/
theorem gaussian_sup_sub_left_tail (hX : IsGaussianProcess X P)
    (hab : a < b) (hC : 0 < C) (hα : 0 < α) (hmean : ∀ t ∈ Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc a b))
    (hvar : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ C * |s - t| ^ α)
    {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ sSup ((fun t ↦ |X t ω - X a ω|) '' Icc a b)} ≤
      max 4 (Real.exp (4 / α)) *
        Real.exp (-(dyadicChainingRate α / (C * (b - a) ^ α)) * r ^ 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmain := gaussian_dyadic_tree_abs_tail hX
    (pt := fun k j ↦ dyadicGridPoint a b k j)
    (parent := fun _ j ↦ ⟨j.val / 2, div_two_lt_succ_two_pow j.isLt⟩)
    (t₀ := a) (S := fun ω ↦ sSup ((fun t ↦ |X t ω - X a ω|) '' Icc a b))
    (V := C * (b - a) ^ α) (c₀ := 2) (d := 1)
    (mul_pos hC (Real.rpow_pos_of_pos hba α)) hα le_rfl zero_le_two
    (hmean a (left_mem_Icc.mpr hab.le))
    (fun k j ↦ hmean _ (dyadicGridPoint_mem_Icc hab.le k j))
    (hcont.mono fun ω hω ↦ sSup_image_Icc_eq_iSup_dyadic hab
      (hω.sub (continuousOn_const (c := X a ω))).abs)
    (fun j ↦ (hvar _ (dyadicGridPoint_mem_Icc hab.le 0 j) a (left_mem_Icc.mpr hab.le)).trans <| by
      have hm := dyadicGridPoint_mem_Icc hab.le 0 j
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ hα.le) hC.le
      rw [abs_of_nonneg (sub_nonneg.mpr hm.1)]; linarith [hm.2])
    (fun k j ↦ (hvar _ (dyadicGridPoint_mem_Icc hab.le (k + 1) j) _
        (dyadicGridPoint_mem_Icc hab.le k _)).trans <|
      (mul_le_mul_of_nonneg_left (rpow_div_two_pow_le hba.le hα.le (k + 1) (abs_nonneg _)
        (by simpa only [abs_of_pos hba] using dyadicGridPoint_sub_parent a b k j)) hC.le).trans_eq
        (by ring))
    (fun k ↦ by
      rw [Fintype.card_fin, pow_one]
      exact_mod_cast (show 2 ^ k + 1 ≤ 2 * 2 ^ k by have := Nat.one_le_two_pow (n := k); omega))
    hr
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num, Nat.cast_one, mul_one] using hmain

/-- **Exponential moment integrability of the supremum of a 1D Gaussian process**: for every
real `c : ℝ`, `ω ↦ exp (c * sup_{t ∈ [a, b]} X t ω)` is `P`-integrable. -/
theorem integrable_exp_sSup_gaussian (hX : IsGaussianProcess X P)
    (hab : a < b) (hC : 0 < C) (hα : 0 < α) (hmean : ∀ t ∈ Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc a b))
    (hvar : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ C * |s - t| ^ α)
    (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * sSup ((fun t ↦ X t ω) '' Icc a b))) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ X t ω) '' Icc a b)
  set M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω - X a ω|) '' Icc a b)
  have hS_meas : AEMeasurable S P := (AEMeasurable.iSup fun d : (n : ℕ) × Fin (2 ^ n + 1) ↦
    hX.aemeasurable (dyadicGridPoint a b d.1 d.2)).congr
    (hcont.mono fun _ hω ↦ (sSup_image_Icc_eq_iSup_dyadic hab hω).symm)
  have hM_meas : AEMeasurable M P := (AEMeasurable.iSup fun d : (n : ℕ) × Fin (2 ^ n + 1) ↦
    ((hX.aemeasurable (dyadicGridPoint a b d.1 d.2)).sub (hX.aemeasurable a)).norm).congr
    (hcont.mono fun ω hω ↦ (sSup_image_Icc_eq_iSup_dyadic hab
      (hω.sub (continuousOn_const (c := X a ω))).abs).symm)
  set κ : ℝ := 2 * |c| + 1
  have hM_int : Integrable (fun ω ↦ Real.exp (κ * M ω)) P :=
    (integrable_exp_and_integral_le_of_subgaussian_tail hM_meas
      (hcont.mono fun ω hω ↦ le_csSup (isCompact_Icc.bddAbove_image
        (hω.sub (continuousOn_const (c := X a ω))).abs) ⟨a, left_mem_Icc.mpr hab.le, by simp⟩)
      (by positivity) (div_pos (dyadicChainingRate_pos hα)
        (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hab) α))) (by positivity)
      fun r hr ↦ gaussian_sup_sub_left_tail hX hab hC hα hmean hcont hvar hr).1
  have hXa_int : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X a ω)) P := fun t ↦ by
    have hint := integrable_exp_mul_gaussianReal (μ := P[X a]) (v := Var[X a; P].toNNReal) t
    rw [← (hX.hasGaussianLaw_eval a).map_eq_gaussianReal] at hint
    exact (integrable_map_measure hint.aestronglyMeasurable (hX.aemeasurable a)).mp hint
  refine (((hXa_int κ).add (hXa_int (-κ))).add hM_int).mono'
    ((Real.continuous_exp.comp (continuous_const.mul
      continuous_id)).measurable.comp_aemeasurable hS_meas).aestronglyMeasurable ?_
  filter_upwards [hcont] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbdd_M : BddAbove ((fun t ↦ |X t ω - X a ω|) '' Icc a b) :=
    isCompact_Icc.bddAbove_image (hω.sub (continuousOn_const (c := X a ω))).abs
  have hS_lo : -|X a ω| ≤ S ω := (neg_abs_le (X a ω)).trans
    (le_csSup (isCompact_Icc.bddAbove_image hω) ⟨a, left_mem_Icc.mpr hab.le, rfl⟩)
  have hS_hi : S ω ≤ |X a ω| + M ω := csSup_le ⟨X a ω, a, left_mem_Icc.mpr hab.le, rfl⟩ (by
    rintro _ ⟨t, ht, rfl⟩
    linarith [le_csSup hbdd_M ⟨t, ht, rfl⟩, le_abs_self (X t ω - X a ω), le_abs_self (X a ω)])
  have hM_ge0 : 0 ≤ M ω := le_csSup hbdd_M ⟨a, left_mem_Icc.mpr hab.le, by simp⟩
  have hbound1 : c * S ω ≤ (κ / 2) * |X a ω| + (κ / 2) * M ω := by
    have hc1 : c * S ω ≤ |c| * |S ω| := by simpa only [abs_mul] using le_abs_self (c * S ω)
    have hc2 : |c| * |S ω| ≤ (κ / 2) * (|X a ω| + M ω) := mul_le_mul (by dsimp only [κ]; linarith)
      (abs_le.mpr ⟨by linarith, hS_hi⟩) (abs_nonneg _) (by dsimp only [κ]; positivity)
    linarith
  have hamgm : Real.exp ((κ / 2) * |X a ω|) * Real.exp ((κ / 2) * M ω) ≤
      (Real.exp (κ * |X a ω|) + Real.exp (κ * M ω)) / 2 := by
    have he : ∀ y : ℝ, Real.exp ((κ / 2) * y) ^ 2 = Real.exp (κ * y) := fun y ↦ by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp ((κ / 2) * |X a ω|) - Real.exp ((κ / 2) * M ω)),
      he |X a ω|, he (M ω)]
  have habs_exp : Real.exp (κ * |X a ω|) ≤ Real.exp (κ * X a ω) + Real.exp ((-κ) * X a ω) := by
    rcases le_or_gt 0 (X a ω) with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-κ) * X a ω)]
    · rw [abs_of_neg h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (κ * X a ω)]
  change Real.exp (c * S ω) ≤ Real.exp (κ * X a ω) + Real.exp ((-κ) * X a ω) + Real.exp (κ * M ω)
  exact (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hbound1 :
    Real.exp (c * S ω) ≤ Real.exp ((κ / 2) * |X a ω|) * Real.exp ((κ / 2) * M ω)).trans
    (hamgm.trans (by linarith [Real.exp_pos (κ * |X a ω|), Real.exp_pos (κ * M ω)]))

private lemma exp_mul_measureReal_sSup_le_exp_quad (hX : IsGaussianProcess X P)
    (hab : a < b) (hC : 0 < C) (hα : 0 < α) (hmean : ∀ t ∈ Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc a b))
    (hvar : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ C * |s - t| ^ α)
    (h0 : ∀ᵐ ω ∂P, X a ω = 0) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (c * r) * P.real {ω | r ≤ sSup ((fun t ↦ X t ω) '' Icc a b)} ≤
      max 4 (Real.exp (4 / α)) *
        Real.exp (c * r - dyadicChainingRate α / (C * (b - a) ^ α) * r ^ 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hle_ae : ({ω | r ≤ sSup ((fun t ↦ X t ω) '' Icc a b)} : Set Ω) ≤ᵐ[P]
      {ω | r ≤ sSup ((fun t ↦ |X t ω - X a ω|) '' Icc a b)} := by
    filter_upwards [hcont, h0] with ω hω hω0 hle
    exact (show r ≤ sSup ((fun t ↦ X t ω) '' Icc a b) from hle).trans
      (sSup_le_sSup_abs_sub_of_zero isCompact_Icc (left_mem_Icc.mpr hab.le) hω hω0)
  have htail := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hle_ae)).trans
    (gaussian_sup_sub_left_tail hX hab hC hα hmean hcont hvar hr)
  exact (mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le).trans_eq (by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)

/-- **Integrability of the exponentially weighted tail function**: when `X a = 0` a.s.,
`r ↦ exp (c * r) * P.real {ω | r ≤ sup_{[a, b]} X}` is integrable on `(0, ∞)` for every `c`. -/
theorem integrableOn_exp_mul_measureReal_sSup (hX : IsGaussianProcess X P)
    (hab : a < b) (hC : 0 < C) (hα : 0 < α) (hmean : ∀ t ∈ Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc a b))
    (hvar : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ C * |s - t| ^ α)
    (h0 : ∀ᵐ ω ∂P, X a ω = 0) (c : ℝ) :
    IntegrableOn
      (fun r : ℝ ↦ Real.exp (c * r) * P.real {ω | r ≤ sSup ((fun t ↦ X t ω) '' Icc a b)})
      (Ioi 0) volume := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hB_pos : 0 < dyadicChainingRate α / (C * (b - a) ^ α) :=
    div_pos (dyadicChainingRate_pos hα) (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hab) α))
  have hanti : Antitone (fun r : ℝ ↦ P.real {ω | r ≤ sSup ((fun t ↦ X t ω) '' Icc a b)}) :=
    fun _ _ hr ↦ measureReal_mono fun _ hω ↦ hr.trans hω
  refine ((setIntegral_exp_linear_sub_quad_le (c := c) hB_pos).1.const_mul
      (max 4 (Real.exp (4 / α)))).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      hanti.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
  exact exp_mul_measureReal_sSup_le_exp_quad hX hab hC hα hmean hcont hvar h0 c hr.le

/-- **Uniform exponential tail-integral bound**: when `X a = 0` a.s.,
`∫ r in Ioi 0, exp (c * r) * P.real {ω | r ≤ sup_{[a, b]} X}` is bounded by an explicit
closed-form constant depending only on `c`, `C`, `b - a`, and `α` (independent of `X`, `P`). -/
theorem setIntegral_exp_mul_measureReal_sSup_le (hX : IsGaussianProcess X P)
    (hab : a < b) (hC : 0 < C) (hα : 0 < α) (hmean : ∀ t ∈ Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc a b))
    (hvar : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ C * |s - t| ^ α)
    (h0 : ∀ᵐ ω ∂P, X a ω = 0) (c : ℝ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (c * r) * P.real {ω | r ≤ sSup ((fun t ↦ X t ω) '' Icc a b)} ≤
      max 4 (Real.exp (4 / α)) *
        Real.sqrt (Real.pi / (dyadicChainingRate α / (C * (b - a) ^ α))) *
        Real.exp (c ^ 2 / (4 * (dyadicChainingRate α / (C * (b - a) ^ α)))) := by
  have hgauss := setIntegral_exp_linear_sub_quad_le (c := c)
    (div_pos (dyadicChainingRate_pos hα) (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hab) α)))
  have hle := setIntegral_mono_on
    (integrableOn_exp_mul_measureReal_sSup hX hab hC hα hmean hcont hvar h0 c)
    (hgauss.1.const_mul (max 4 (Real.exp (4 / α)))) measurableSet_Ioi fun r hr ↦
      exp_mul_measureReal_sSup_le_exp_quad hX hab hC hα hmean hcont hvar h0 c hr.le
  rw [integral_const_mul] at hle
  exact (hle.trans (mul_le_mul_of_nonneg_left hgauss.2 (by positivity))).trans_eq
    (mul_assoc _ _ _).symm

end OneDim

/-! ### 2D dyadic chaining and one-step Gaussian orthogonalization -/

section TwoDim
variable {P : Measure Ω} {W : ℝ × ℝ → Ω → ℝ} {a₁ b₁ a₂ b₂ C α : ℝ}

/-- **2D dyadic chaining supremum tail bound on a rectangle**: for a centered a.s.-continuous
Gaussian field `W` on `[a₁, b₁] × [a₂, b₂]` with `E[(W p - W q)^2] ≤ C (|p.1 - q.1|^α +
|p.2 - q.2|^α)`, the tail of `sup_{p ∈ R} |W p - W (a₁, a₂)|` decays exponentially in `r ^ 2`. -/
theorem gaussian_sup_sub_corner_tail_2d (hW : IsGaussianProcess W P)
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hC : 0 < C) (hα : 0 < α)
    (hmean : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∫ ω, W p ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun p ↦ W p ω) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hvar : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      ∫ ω, (W p ω - W q ω) ^ 2 ∂P ≤ C * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α))
    {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ sSup ((fun p ↦ |W p ω - W (a₁, a₂) ω|) '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂))} ≤
      max 8 (Real.exp (8 / α)) *
        Real.exp (-(dyadicChainingRate α / (C * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α))) * r ^ 2) := by
  have hL₁ : 0 < b₁ - a₁ := sub_pos.mpr hab₁
  have hL₂ : 0 < b₂ - a₂ := sub_pos.mpr hab₂
  set V : ℝ := C * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α)
  set pt : (k : ℕ) → Fin (2 ^ k + 1) × Fin (2 ^ k + 1) → ℝ × ℝ := fun k ij ↦
    (dyadicGridPoint a₁ b₁ k ij.1, dyadicGridPoint a₂ b₂ k ij.2)
  have hmem : ∀ k ij, pt k ij ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := fun k ij ↦
    ⟨dyadicGridPoint_mem_Icc hab₁.le k ij.1, dyadicGridPoint_mem_Icc hab₂.le k ij.2⟩
  have hmain := gaussian_dyadic_tree_abs_tail hW (pt := pt)
    (parent := fun _ ij ↦ (⟨ij.1.val / 2, div_two_lt_succ_two_pow ij.1.isLt⟩,
      ⟨ij.2.val / 2, div_two_lt_succ_two_pow ij.2.isLt⟩))
    (t₀ := (a₁, a₂))
    (S := fun ω ↦ sSup ((fun p ↦ |W p ω - W (a₁, a₂) ω|) '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂)))
    (V := V) (c₀ := 4) (d := 2)
    (mul_pos hC (add_pos (Real.rpow_pos_of_pos hL₁ α) (Real.rpow_pos_of_pos hL₂ α)))
    hα (by omega) (by norm_num)
    (hmean (a₁, a₂) ⟨left_mem_Icc.mpr hab₁.le, left_mem_Icc.mpr hab₂.le⟩)
    (fun k ij ↦ hmean _ (hmem k ij))
    (hcont.mono fun ω hω ↦ sSup_image_rect_eq_iSup_dyadic hab₁ hab₂
      (hω.sub (continuousOn_const (c := W (a₁, a₂) ω))).abs)
    (fun ij ↦ (hvar _ (hmem 0 ij) (a₁, a₂)
        ⟨left_mem_Icc.mpr hab₁.le, left_mem_Icc.mpr hab₂.le⟩).trans <| by
      have hm1 := dyadicGridPoint_mem_Icc hab₁.le 0 ij.1
      have hm2 := dyadicGridPoint_mem_Icc hab₂.le 0 ij.2
      exact mul_le_mul_of_nonneg_left (add_le_add
        (Real.rpow_le_rpow (abs_nonneg _)
          (by rw [abs_of_nonneg (sub_nonneg.mpr hm1.1)]; linarith [hm1.2]) hα.le)
        (Real.rpow_le_rpow (abs_nonneg _)
          (by rw [abs_of_nonneg (sub_nonneg.mpr hm2.1)]; linarith [hm2.2]) hα.le)) hC.le)
    (fun k ij ↦ (hvar _ (hmem (k + 1) ij) _ (hmem k _)).trans <|
      (mul_le_mul_of_nonneg_left (add_le_add
        (rpow_div_two_pow_le hL₁.le hα.le (k + 1) (abs_nonneg _)
          (by simpa only [abs_of_pos hL₁] using dyadicGridPoint_sub_parent a₁ b₁ k ij.1))
        (rpow_div_two_pow_le hL₂.le hα.le (k + 1) (abs_nonneg _)
          (by simpa only [abs_of_pos hL₂] using dyadicGridPoint_sub_parent a₂ b₂ k ij.2)))
        hC.le).trans_eq (by dsimp only [V]; ring))
    (fun k ↦ by
      rw [Fintype.card_prod, Fintype.card_fin]
      have h1 : 2 ^ k + 1 ≤ 2 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
      exact (by exact_mod_cast Nat.mul_le_mul h1 h1 :
        (((2 ^ k + 1) * (2 ^ k + 1) : ℕ) : ℝ) ≤ (2 * (2 : ℝ) ^ k) * (2 * (2 : ℝ) ^ k)).trans_eq
        (by rw [pow_two, mul_pow]; ring)) hr
  simpa only [show (2 : ℝ) * 4 = 8 by norm_num,
    show 4 * ((2 : ℕ) : ℝ) = 8 by norm_num] using hmain

/-- The one-step Gaussian orthogonalization residual
`R_p(ω) = W p ω - cov[W p, W p₀; P] * W p₀ ω` of a field `W` against a base point `p₀`. -/
def gaussianOrthogResidual (W : ℝ × ℝ → Ω → ℝ) (P : Measure Ω) (p₀ p : ℝ × ℝ) (ω : Ω) : ℝ :=
  W p ω - cov[W p, W p₀; P] * W p₀ ω

/-- Unapplied definitional formula for `ProbabilityTheory.gaussianOrthogResidual`. -/
theorem gaussianOrthogResidual_def (W : ℝ × ℝ → Ω → ℝ) (P : Measure Ω) (p₀ : ℝ × ℝ) :
    gaussianOrthogResidual W P p₀ = fun p ω ↦ W p ω - cov[W p, W p₀; P] * W p₀ ω := by rfl

/-- Evaluation formula for `ProbabilityTheory.gaussianOrthogResidual`. -/
@[simp, grind =]
theorem gaussianOrthogResidual_apply (W : ℝ × ℝ → Ω → ℝ) (P : Measure Ω) (p₀ p : ℝ × ℝ) (ω : Ω) :
    gaussianOrthogResidual W P p₀ p ω = W p ω - cov[W p, W p₀; P] * W p₀ ω := by rfl

private lemma isGaussianProcess_sumElim_gaussianOrthogResidual
    (hW : IsGaussianProcess W P) (p₀ : ℝ × ℝ) :
    IsGaussianProcess (Sum.elim (fun _ : Unit ↦ W p₀) (gaussianOrthogResidual W P p₀)) P := by
  classical
  refine hW.of_isGaussianProcess fun s ↦ ?_
  cases s with
  | inl _ =>
    exact ⟨{p₀}, ContinuousLinearMap.proj ⟨p₀, Finset.mem_singleton_self p₀⟩, fun _ ↦ by simp⟩
  | inr p =>
    exact ⟨{p, p₀}, ContinuousLinearMap.proj ⟨p, Finset.mem_insert_self p {p₀}⟩ -
      cov[W p, W p₀; P] • ContinuousLinearMap.proj
        ⟨p₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self p₀)⟩,
      fun _ ↦ by simp [gaussianOrthogResidual_apply]⟩

/-- The one-step orthogonalization residual `gaussianOrthogResidual W P p₀` of a Gaussian field
is itself a Gaussian process. -/
theorem isGaussianProcess_gaussianOrthogResidual (hW : IsGaussianProcess W P) (p₀ : ℝ × ℝ) :
    IsGaussianProcess (gaussianOrthogResidual W P p₀) P :=
  (isGaussianProcess_sumElim_gaussianOrthogResidual hW p₀).comp_right Sum.inr

private lemma integral_sq_sub_gaussianOrthogResidual_eq (hW : IsGaussianProcess W P)
    {p₀ p q : ℝ × ℝ} (hmean_p : ∫ ω, W p ω ∂P = 0) (hmean_q : ∫ ω, W q ω ∂P = 0)
    (hunit_p₀ : ∫ ω, W p₀ ω ^ 2 ∂P = 1) :
    ∫ ω, (gaussianOrthogResidual W P p₀ p ω - gaussianOrthogResidual W P p₀ q ω) ^ 2 ∂P =
      (∫ ω, (W p ω - W q ω) ^ 2 ∂P) - (cov[W p, W p₀; P] - cov[W q, W p₀; P]) ^ 2 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmp₀ := (hW.hasGaussianLaw_eval p₀).memLp_two
  have hmp := (hW.hasGaussianLaw_eval p).memLp_two
  have hmq := (hW.hasGaussianLaw_eval q).memLp_two
  have hD : MemLp (fun ω ↦ W p ω - W q ω) 2 P := hmp.sub hmq
  set c : ℝ := cov[W p, W p₀; P] - cov[W q, W p₀; P]
  have hc_eq : c = ∫ ω, (W p ω - W q ω) * W p₀ ω ∂P := by
    have hp1 : Integrable (fun ω ↦ W p ω * W p₀ ω) P := hmp.integrable_mul hmp₀
    have hq1 : Integrable (fun ω ↦ W q ω * W p₀ ω) P := hmq.integrable_mul hmp₀
    rw [show c = cov[W p, W p₀; P] - cov[W q, W p₀; P] from rfl,
      cov_eq_integral_mul_of_mean_zero hmp hmp₀ hmean_p,
      cov_eq_integral_mul_of_mean_zero hmq hmp₀ hmean_q, ← integral_sub hp1 hq1]
    congr 1; ext ω; ring
  rw [show (fun ω ↦ (gaussianOrthogResidual W P p₀ p ω -
      gaussianOrthogResidual W P p₀ q ω) ^ 2) = fun ω ↦ ((W p ω - W q ω) + (-c) * W p₀ ω) ^ 2 by
        ext ω; simp only [gaussianOrthogResidual_apply, c]; ring,
    integral_sq_add_const_mul hD hmp₀ (-c), ← hc_eq, hunit_p₀]; ring

/-- The orthogonalization residual contracts $L^2$ increments: when `W p` and `W q` are centered
and `W p₀` has unit second moment, `E[(R p - R q)^2] ≤ E[(W p - W q)^2]`. -/
theorem integral_sq_sub_gaussianOrthogResidual_le (hW : IsGaussianProcess W P) {p₀ p q : ℝ × ℝ}
    (hmean_p : ∫ ω, W p ω ∂P = 0) (hmean_q : ∫ ω, W q ω ∂P = 0)
    (hunit_p₀ : ∫ ω, W p₀ ω ^ 2 ∂P = 1) :
    ∫ ω, (gaussianOrthogResidual W P p₀ p ω - gaussianOrthogResidual W P p₀ q ω) ^ 2 ∂P ≤
      ∫ ω, (W p ω - W q ω) ^ 2 ∂P := by
  rw [integral_sq_sub_gaussianOrthogResidual_eq hW hmean_p hmean_q hunit_p₀]
  linarith [sq_nonneg (cov[W p, W p₀; P] - cov[W q, W p₀; P])]

private lemma continuousOn_cov_base (hW : IsGaussianProcess W P) {R : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ}
    (hC : 0 < C) (hα : 0 < α) (hmean : ∀ p ∈ R, ∫ ω, W p ω ∂P = 0)
    (hunit_p₀ : ∫ ω, W p₀ ω ^ 2 ∂P = 1)
    (hvar : ∀ p ∈ R, ∀ q ∈ R,
      ∫ ω, (W p ω - W q ω) ^ 2 ∂P ≤ C * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α)) :
    ContinuousOn (fun p ↦ cov[W p, W p₀; P]) R := by
  rw [Metric.continuousOn_iff]; intro p hp ε hε
  set δ : ℝ := (ε ^ 2 / (2 * C)) ^ (1 / α)
  refine ⟨δ, Real.rpow_pos_of_pos (by positivity) _, fun q hq hqp ↦ ?_⟩
  rw [Real.dist_eq]
  have hnn : 0 ≤ ∫ ω, (gaussianOrthogResidual W P p₀ q ω -
      gaussianOrthogResidual W P p₀ p ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sq_sub_gaussianOrthogResidual_eq hW (hmean q hq) (hmean p hp) hunit_p₀] at hnn
  have hδα : δ ^ α = ε ^ 2 / (2 * C) := by
    dsimp only [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq'
    ((show (cov[W q, W p₀; P] - cov[W p, W p₀; P]) ^ 2 ≤
      C * (|q.1 - p.1| ^ α + |q.2 - p.2| ^ α) by linarith [hvar q hq p hp]).trans_lt
      ((mul_lt_mul_of_pos_left (add_lt_add
        (Real.rpow_lt_rpow (abs_nonneg _)
          ((le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hqp)) hα)
        (Real.rpow_lt_rpow (abs_nonneg _)
          ((le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hqp)) hα))
        hC).trans_eq (by rw [hδα]; field_simp [hC.ne']; ring))) hε.le)

/-- **Independence of the anchor variable and the residual supremum**: for a centered
a.s.-continuous Gaussian field `W` on a rectangle `R` with unit variance at `p₀ ∈ R` and Hölder
incremental variance, `W p₀` is independent of `sSup (gaussianOrthogResidual W P p₀ · '' R)`. -/
theorem indepFun_eval_sSup_gaussianOrthogResidual (hW : IsGaussianProcess W P) {p₀ : ℝ × ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hC : 0 < C) (hα : 0 < α)
    (hp₀ : p₀ ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂)
    (hmean : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∫ ω, W p ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun p ↦ W p ω) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hunit_p₀ : ∫ ω, W p₀ ω ^ 2 ∂P = 1)
    (hvar : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      ∫ ω, (W p ω - W q ω) ^ 2 ∂P ≤ C * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α)) :
    IndepFun (W p₀)
      (fun ω ↦ sSup ((fun p ↦ gaussianOrthogResidual W P p₀ p ω) '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂)))
      P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  set D := (n : ℕ) × Fin (2 ^ n + 1) × Fin (2 ^ n + 1)
  set pt : D → ℝ × ℝ := fun d ↦
    (dyadicGridPoint a₁ b₁ d.1 d.2.1, dyadicGridPoint a₂ b₂ d.1 d.2.2)
  set Rf := gaussianOrthogResidual W P p₀
  have hjoint : IsGaussianProcess (Sum.elim (fun _ : Unit ↦ W p₀) (fun d : D ↦ Rf (pt d))) P := by
    convert (isGaussianProcess_sumElim_gaussianOrthogResidual hW p₀).comp_right (Sum.map id pt)
    ext (u | d) ω <;> rfl
  have hcov0 : ∀ (_ : Unit) (d : D), cov[W p₀, Rf (pt d); P] = 0 := fun _ d ↦ by
    have hmp₀ := (hW.hasGaussianLaw_eval p₀).memLp_two
    have hvar_p₀ : cov[W p₀, W p₀; P] = 1 := by
      rw [covariance_self hmp₀.aemeasurable, var_eq_integral_sq_of_mean_zero hmp₀ (hmean p₀ hp₀)]
      exact hunit_p₀
    change cov[W p₀, fun ω ↦ W (pt d) ω - cov[W (pt d), W p₀; P] * W p₀ ω; P] = 0
    rw [covariance_fun_sub_right hmp₀ (hW.hasGaussianLaw_eval (pt d)).memLp_two
      (hmp₀.const_mul _), covariance_const_mul_right, hvar_p₀, mul_one, covariance_comm, sub_self]
  have hind_sup : IndepFun (W p₀) (fun ω ↦ ⨆ d : D, Rf (pt d) ω) P :=
    (hjoint.indepFun_of_covariance_eq_zero (fun _ ↦ hW.aemeasurable p₀)
      (fun d ↦ (isGaussianProcess_gaussianOrthogResidual hW p₀).aemeasurable (pt d)) hcov0).comp
      (measurable_pi_apply ()) (Measurable.iSup fun d ↦ measurable_pi_apply d)
  have hcont_cov := continuousOn_cov_base hW hC hα hmean hunit_p₀ hvar
  exact hind_sup.congr EventuallyEq.rfl (hcont.mono fun ω hω ↦
    (sSup_image_rect_eq_iSup_dyadic hab₁ hab₂
      (hω.sub (hcont_cov.mul (continuousOn_const (c := W p₀ ω))))).symm)

/-- **Pointwise supremum decomposition**: if `0 ≤ cov[W p, W p₀; P] ≤ 1` for all `p ∈ R` and
`W · ω` and `p ↦ cov[W p, W p₀; P]` are continuous on compact nonempty `R`, then
`sSup (W · ω '' R) ≤ max (W p₀ ω) 0 + sSup (gaussianOrthogResidual W P p₀ · ω '' R)`. -/
theorem sSup_le_max_add_sSup_gaussianOrthogResidual {R : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {ω : Ω}
    (hR_comp : IsCompact R) (hR_ne : R.Nonempty) (hcont_W : ContinuousOn (fun p ↦ W p ω) R)
    (hcont_cov : ContinuousOn (fun p ↦ cov[W p, W p₀; P]) R)
    (hcov_nn : ∀ p ∈ R, 0 ≤ cov[W p, W p₀; P]) (hcov_le : ∀ p ∈ R, cov[W p, W p₀; P] ≤ 1) :
    sSup ((fun p ↦ W p ω) '' R) ≤
      max (W p₀ ω) 0 + sSup ((fun p ↦ gaussianOrthogResidual W P p₀ p ω) '' R) := by
  have hbdd_res : BddAbove ((fun p ↦ gaussianOrthogResidual W P p₀ p ω) '' R) :=
    hR_comp.bddAbove_image (hcont_W.sub (hcont_cov.mul (continuousOn_const (c := W p₀ ω))))
  refine csSup_le (hR_ne.image (fun p ↦ W p ω)) ?_; rintro _ ⟨p, hp, rfl⟩
  have h1 : cov[W p, W p₀; P] * W p₀ ω ≤ max (W p₀ ω) 0 := by
    rcases le_or_gt 0 (W p₀ ω) with h | h
    · rw [max_eq_left h]; nlinarith [hcov_le p hp]
    · rw [max_eq_right h.le]; exact mul_nonpos_of_nonneg_of_nonpos (hcov_nn p hp) h.le
  have hdec : W p ω = cov[W p, W p₀; P] * W p₀ ω + gaussianOrthogResidual W P p₀ p ω := by
    simp [gaussianOrthogResidual_apply]
  linarith [le_csSup hbdd_res ⟨p, hp, rfl⟩]

/-- **Shifted Gaussian tail bound**: for every `u > 0` and every `m ≥ 0`,
`Q(u - m) ≤ Q(u) + (φ(u) / u) * exp(u * m)`. -/
theorem gaussianQ_sub_le_add_gaussianPDFReal_div_mul_exp {u m : ℝ} (hu : 0 < u) (hm : 0 ≤ m) :
    gaussianQ (u - m) ≤ gaussianQ u + gaussianPDFReal 0 1 u / u * Real.exp (u * m) := by
  have hcont_φ : Continuous (gaussianPDFReal 0 1) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 1)).continuous
  have hcont_e : Continuous (fun t : ℝ ↦ Real.exp (u * (u - t))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hftc : ∫ t in (u - m)..u, gaussianPDFReal 0 1 t = gaussianQ (u - m) - gaussianQ u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by simpa using (hasDerivAt_gaussianQ t).fun_neg)
      (hcont_φ.intervalIntegrable _ _)]; ring
  have hdom_int : ∫ t in (u - m)..u, Real.exp (u * (u - t)) = (Real.exp (u * m) - 1) / u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      (((by simpa using ((hasDerivAt_const t u).sub (hasDerivAt_id t)).const_mul u :
        HasDerivAt (fun x ↦ u * (u - x)) (-u) t).exp.fun_neg.div_const u).congr_deriv
        (by field_simp [hu.ne']))) (hcont_e.intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_sub_cancel]; ring
  have hint2 : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 u * Real.exp (u * (u - t)))
      volume (u - m) u := (hcont_e.const_mul _).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    (hcont_φ.intervalIntegrable _ _) hint2 fun t _ ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u - t)]))
        (by positivity)
  rw [hftc, intervalIntegral.integral_const_mul, hdom_int] at hle
  have h1 : gaussianPDFReal 0 1 u * ((Real.exp (u * m) - 1) / u) ≤
      gaussianPDFReal 0 1 u / u * Real.exp (u * m) := by
    rw [mul_div_assoc', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [gaussianPDFReal_nonneg 0 1 u]) hu.le
  linarith

/-- Explicit closed-form prefactor `K(α, M)` in the one-step Gaussian orthogonalization supremum
tail bound on a small 2D rectangle, depending only on `α` and `M ≥ u * σ_max`. -/
def gaussianRectSupConst (α M : ℝ) : ℝ :=
  12 + 8 * max 8 (Real.exp (8 / α)) * M * Real.sqrt (Real.pi / dyadicChainingRate α) *
    Real.exp (M ^ 2 / (4 * dyadicChainingRate α))

/-- Unapplied definitional formula for `ProbabilityTheory.gaussianRectSupConst`. -/
theorem gaussianRectSupConst_def :
    gaussianRectSupConst = fun α M ↦
      12 + 8 * max 8 (Real.exp (8 / α)) * M * Real.sqrt (Real.pi / dyadicChainingRate α) *
        Real.exp (M ^ 2 / (4 * dyadicChainingRate α)) := by rfl

/-- Evaluation formula for `ProbabilityTheory.gaussianRectSupConst`. -/
@[simp, grind =]
theorem gaussianRectSupConst_apply (α M : ℝ) :
    gaussianRectSupConst α M =
      12 + 8 * max 8 (Real.exp (8 / α)) * M * Real.sqrt (Real.pi / dyadicChainingRate α) *
        Real.exp (M ^ 2 / (4 * dyadicChainingRate α)) := by rfl

/-- Positivity of `ProbabilityTheory.gaussianRectSupConst` for `0 < α` and `0 ≤ M`. -/
theorem gaussianRectSupConst_pos {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M) :
    0 < gaussianRectSupConst α M := by
  rw [gaussianRectSupConst_apply]; have := dyadicChainingRate_pos hα; positivity

private lemma gaussianPDFReal_div_two_mul_le_gaussianQ {u : ℝ} (hu : 1 ≤ u) :
    gaussianPDFReal 0 1 u / (2 * u) ≤ gaussianQ u := by
  have h1 : 1 / (2 * u) ≤ millsRatio u :=
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)).trans
      (div_add_one_lt_millsRatio u).le
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, div_eq_inv_mul, ← one_div]
  exact mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 1 u)

private lemma gaussianQ_one_ge_one_div_twelve : (1 : ℝ) / 12 ≤ gaussianQ 1 := by
  have hm : (1 : ℝ) / 2 < millsRatio 1 := by
    have h := div_add_one_lt_millsRatio 1; norm_num at h; exact h
  have hsqrt_inv : (1 : ℝ) / 3 < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div]; refine inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hφ : (1 : ℝ) / 6 < gaussianPDFReal 0 1 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(1 ^ 2 / (2 : ℝ)) = -1 / 2 by norm_num]
    nlinarith [Real.exp_pos (-1 / 2 : ℝ), Real.add_one_le_exp (-1 / 2 : ℝ)]
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]; nlinarith [millsRatio_pos 1]

private lemma exp_neg_sq_le_six_mul_gaussianQ {u : ℝ} (hu : 1 ≤ u) :
    Real.exp (-u ^ 2) ≤ 6 * gaussianQ u := by
  have hstep : Real.exp (-u ^ 2) ≤ Real.exp (-(u ^ 2 / 2)) / u := by
    rw [le_div_iff₀ (lt_of_lt_of_le zero_lt_one hu), show Real.exp (-u ^ 2) =
      Real.exp (-(u ^ 2 / 2)) * Real.exp (-(u ^ 2 / 2)) by rw [← Real.exp_add]; congr 1; ring]
    have hprod : Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-(u ^ 2 / 2)), Real.add_one_le_exp (u ^ 2 / 2), sq_nonneg (u - 1)]
  have h3 : 1 ≤ 3 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr (by positivity))]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hstep2 : Real.exp (-(u ^ 2 / 2)) / u ≤ 6 * (gaussianPDFReal 0 1 u / (2 * u)) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      show 6 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) / (2 * u)) =
        (3 * (Real.sqrt (2 * Real.pi))⁻¹) * (Real.exp (-(u ^ 2 / 2)) / u) by ring]
    exact le_mul_of_one_le_left (by positivity) h3
  exact (hstep.trans hstep2).trans
    (mul_le_mul_of_nonneg_left (gaussianPDFReal_div_two_mul_le_gaussianQ hu) (by norm_num))

private lemma stdGaussian_add_indep_tail_le [IsProbabilityMeasure P]
    {W₀ M : Ω → ℝ} {u : ℝ} (hu : 1 ≤ u) (hW₀_meas : AEMeasurable W₀ P)
    (hW₀_law : P.map W₀ = gaussianReal 0 1) (hM_meas : AEMeasurable M P) (hM_nn : 0 ≤ᵐ[P] M)
    (hind : IndepFun W₀ M P) (hM_int : Integrable (fun ω ↦ Real.exp (u * M ω)) P) :
    P.real {ω | u ≤ W₀ ω + M ω} ≤ (1 + 2 * ∫ ω, Real.exp (u * M ω) ∂P) * gaussianQ u := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hSset_meas : MeasurableSet {z : ℝ × ℝ | u ≤ z.1 + z.2} :=
    measurableSet_le measurable_const (measurable_fst.add measurable_snd)
  have hmeas_eq : P {ω | u ≤ W₀ ω + M ω} =
      ∫⁻ m, ENNReal.ofReal (gaussianQ (u - m)) ∂(P.map M) := by
    have h1 : P {ω | u ≤ W₀ ω + M ω} =
        ∫⁻ m, (gaussianReal 0 1) {w : ℝ | u ≤ w + m} ∂(P.map M) := by
      change P ((fun ω ↦ (W₀ ω, M ω)) ⁻¹' {z : ℝ × ℝ | u ≤ z.1 + z.2}) = _
      rw [← Measure.map_apply_of_aemeasurable (hW₀_meas.prodMk hM_meas) hSset_meas,
        (indepFun_iff_map_prod_eq_prod_map_map hW₀_meas hM_meas).mp hind, hW₀_law,
        Measure.prod_apply_symm hSset_meas]; rfl
    rw [h1]; congr 1; ext m
    rw [show {w : ℝ | u ≤ w + m} = Ici (u - m) by ext w; simp,
      gaussianReal_Ici_eq_Ioi one_ne_zero, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    congr 1; exact (gaussianQ_eq_measureReal_Ioi (u - m)).symm
  have hφ_u_le : gaussianPDFReal 0 1 u / u ≤ 2 * gaussianQ u := by
    have h := gaussianPDFReal_div_two_mul_le_gaussianQ hu
    rw [show gaussianPDFReal 0 1 u / (2 * u) = gaussianPDFReal 0 1 u / u / 2 by ring] at h
    linarith
  have : IsProbabilityMeasure (P.map M) :=
    (Measure.isProbabilityMeasure_map_iff hM_meas).mpr inferInstance
  have hexp_cont : AEStronglyMeasurable (fun m : ℝ ↦ Real.exp (u * m)) (P.map M) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hexp_map : Integrable (fun m : ℝ ↦ Real.exp (u * m)) (P.map M) :=
    (integrable_map_measure hexp_cont hM_meas).mpr hM_int
  have hmap_nn : ∀ᵐ m ∂(P.map M), 0 ≤ m := (ae_map_iff hM_meas measurableSet_Ici).mpr hM_nn
  have hlint : P {ω | u ≤ W₀ ω + M ω} ≤
      ENNReal.ofReal ((1 + 2 * ∫ ω, Real.exp (u * M ω) ∂P) * gaussianQ u) := by
    rw [hmeas_eq]
    refine (lintegral_mono_ae (g := fun m ↦ ENNReal.ofReal ((1 + 2 * Real.exp (u * m)) *
        gaussianQ u)) (hmap_nn.mono fun m hm ↦ ENNReal.ofReal_le_ofReal (by
      linarith [gaussianQ_sub_le_add_gaussianPDFReal_div_mul_exp hu_pos hm,
        mul_le_mul_of_nonneg_right hφ_u_le (Real.exp_pos (u * m)).le]))).trans_eq ?_
    have hlin_int : Integrable (fun m : ℝ ↦ (1 + 2 * Real.exp (u * m)) * gaussianQ u)
        (P.map M) :=
      ((integrable_const (1 : ℝ)).fun_add (hexp_map.const_mul 2)).mul_const (gaussianQ u)
    rw [← ofReal_integral_eq_lintegral_ofReal hlin_int
      (Eventually.of_forall fun _ ↦ mul_nonneg (add_nonneg zero_le_one
        (mul_nonneg zero_le_two (Real.exp_pos _).le)) (gaussianQ_nonneg u)),
      integral_mul_const, integral_add (integrable_const 1) (hexp_map.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_map hM_meas hexp_cont]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (add_nonneg zero_le_one
    (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ (Real.exp_pos _).le))) (gaussianQ_nonneg u))
    hlint

/-- **One-step Gaussian orthogonalization supremum bound on a small 2D rectangle**:
for a centered a.s.-continuous unit-variance Gaussian field `W` on `R = [a₁, b₁] × [a₂, b₂]` with
Hölder incremental variance bounded on `R` by `σ_max ^ 2 ≤ 1`, every `u > 0` with
`u * σ_max ≤ M` satisfies `P.real {ω | u ≤ sup_R W} ≤ gaussianRectSupConst α M * gaussianQ u`. -/
theorem gaussian_rect_sup_tail_le_mul_gaussianQ (hW : IsGaussianProcess W P) {σ_max M u : ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hC : 0 < C) (hα : 0 < α)
    (hmean : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∫ ω, W p ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun p ↦ W p ω) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hunit : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∫ ω, W p ω ^ 2 ∂P = 1)
    (hvar : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      ∫ ω, (W p ω - W q ω) ^ 2 ∂P ≤ C * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α))
    (hσ_nn : 0 ≤ σ_max) (hσ_le : σ_max ≤ 1)
    (hsmall : C * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) ≤ σ_max ^ 2)
    (hu : 0 < u) (huM : u * σ_max ≤ M) :
    P.real {ω | u ≤ sSup ((fun p ↦ W p ω) '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂))} ≤
      gaussianRectSupConst α M * gaussianQ u := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hV_pos : 0 < C * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) :=
    mul_pos hC (add_pos (Real.rpow_pos_of_pos (sub_pos.mpr hab₁) α)
      (Real.rpow_pos_of_pos (sub_pos.mpr hab₂) α))
  have hσ_pos : 0 < σ_max := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) hσ_nn, zero_pow two_ne_zero] at hsmall
    linarith
  have hM_nn : 0 ≤ M := le_trans (by positivity) huM
  by_cases hu1 : u ≤ 1
  · have hQ1 := gaussianQ_one_ge_one_div_twelve.trans (antitone_gaussianQ hu1)
    have hK_ge12 : 12 ≤ gaussianRectSupConst α M := by
      rw [gaussianRectSupConst_apply]; have := dyadicChainingRate_pos hα
      linarith [show 0 ≤ 8 * max 8 (Real.exp (8 / α)) * M *
        Real.sqrt (Real.pi / dyadicChainingRate α) *
        Real.exp (M ^ 2 / (4 * dyadicChainingRate α)) by positivity]
    exact (measureReal_le_one_of_isProb _).trans ((by linarith : (1 : ℝ) ≤ 12 * gaussianQ u).trans
      (mul_le_mul_of_nonneg_right hK_ge12 (gaussianQ_nonneg u)))
  · push Not at hu1
    set R : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
    set p₀ : ℝ × ℝ := (a₁, a₂)
    have hp₀ : p₀ ∈ R := ⟨left_mem_Icc.mpr hab₁.le, left_mem_Icc.mpr hab₂.le⟩
    set Rf := gaussianOrthogResidual W P p₀
    set MR : Ω → ℝ := fun ω ↦ sSup ((fun p ↦ Rf p ω) '' R)
    have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
    have hcont_cov := continuousOn_cov_base hW hC hα hmean (hunit p₀ hp₀) hvar
    have hcov_bounds : ∀ p ∈ R, 0 ≤ cov[W p, W p₀; P] ∧ cov[W p, W p₀; P] ≤ 1 := fun p hp ↦ by
      have hmp := (hW.hasGaussianLaw_eval p).memLp_two
      have hmp₀ := (hW.hasGaussianLaw_eval p₀).memLp_two
      have hsq_eq : ∫ ω, (W p ω - W p₀ ω) ^ 2 ∂P = 2 - 2 * cov[W p, W p₀; P] := by
        rw [show (fun ω ↦ (W p ω - W p₀ ω) ^ 2) = fun ω ↦ (W p ω + (-1) * W p₀ ω) ^ 2 by
          ext _; ring, integral_sq_add_const_mul hmp hmp₀ (-1),
          ← cov_eq_integral_mul_of_mean_zero hmp hmp₀ (hmean p hp),
          hunit p hp, hunit p₀ hp₀]; ring
      have hsq_nn : 0 ≤ ∫ ω, (W p ω - W p₀ ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq_le : ∫ ω, (W p ω - W p₀ ω) ^ 2 ∂P ≤ 1 :=
        (hvar p hp p₀ hp₀).trans (((mul_le_mul_of_nonneg_left (add_le_add
          (Real.rpow_le_rpow (abs_nonneg _)
            (by rw [abs_of_nonneg (sub_nonneg.mpr hp.1.1)]; linarith [hp.1.2]) hα.le)
          (Real.rpow_le_rpow (abs_nonneg _)
            (by rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)]; linarith [hp.2.2]) hα.le))
          hC.le).trans hsmall).trans (by nlinarith))
      exact ⟨by linarith, by linarith⟩
    have hRf_proc := isGaussianProcess_gaussianOrthogResidual hW p₀
    have hRf_mean : ∀ p ∈ R, ∫ ω, Rf p ω ∂P = 0 := fun p hp ↦ by
      change ∫ ω, (W p ω - cov[W p, W p₀; P] * W p₀ ω) ∂P = 0
      rw [integral_sub (hW.hasGaussianLaw_eval p).integrable
        ((hW.hasGaussianLaw_eval p₀).integrable.const_mul _),
        integral_const_mul, hmean p hp, hmean p₀ hp₀, mul_zero, sub_zero]
    have hRf_cont : ∀ᵐ ω ∂P, ContinuousOn (fun p ↦ Rf p ω) R :=
      hcont.mono fun ω hω ↦ hω.sub (hcont_cov.mul (continuousOn_const (c := W p₀ ω)))
    have hRf_p₀ : ∀ ω, Rf p₀ ω = 0 := fun ω ↦ by
      have hmp₀ := (hW.hasGaussianLaw_eval p₀).memLp_two
      rw [show Rf p₀ ω = W p₀ ω - cov[W p₀, W p₀; P] * W p₀ ω from rfl,
        covariance_self hmp₀.aemeasurable, var_eq_integral_sq_of_mean_zero hmp₀ (hmean p₀ hp₀),
        hunit p₀ hp₀, one_mul, sub_self]
    have hMR_meas : AEMeasurable MR P :=
      (AEMeasurable.iSup fun d : (n : ℕ) × Fin (2 ^ n + 1) × Fin (2 ^ n + 1) ↦
        hRf_proc.aemeasurable (dyadicGridPoint a₁ b₁ d.1 d.2.1,
          dyadicGridPoint a₂ b₂ d.1 d.2.2)).congr
        (hRf_cont.mono fun _ hω ↦ (sSup_image_rect_eq_iSup_dyadic hab₁ hab₂ hω).symm)
    have hMR_nn : 0 ≤ᵐ[P] MR := hRf_cont.mono fun ω hω ↦
      le_csSup (hR_comp.bddAbove_image hω) ⟨p₀, hp₀, hRf_p₀ ω⟩
    set B₀ : ℝ := dyadicChainingRate α / σ_max ^ 2
    have hMR_exp := integrable_exp_and_integral_le_of_subgaussian_tail hMR_meas hMR_nn
      (by positivity : 0 ≤ max 8 (Real.exp (8 / α)))
      (div_pos (dyadicChainingRate_pos hα) (sq_pos_of_pos hσ_pos)) hu fun r hr ↦ by
      refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae
        (hRf_cont.mono fun ω hω (hle : r ≤ MR ω) ↦
          hle.trans (sSup_le_sSup_abs_sub_of_zero hR_comp hp₀ hω (hRf_p₀ ω))))).trans
        ((gaussian_sup_sub_corner_tail_2d hRf_proc hab₁ hab₂ hC hα hRf_mean hRf_cont
          (fun p hp q hq ↦ (integral_sq_sub_gaussianOrthogResidual_le hW (hmean p hp)
            (hmean q hq) (hunit p₀ hp₀)).trans (hvar p hp q hq)) hr).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            nlinarith [div_le_div_of_nonneg_left (dyadicChainingRate_pos hα).le hV_pos hsmall,
              sq_nonneg r])) (by positivity)))
    have hMR_exp_bound : ∫ ω, Real.exp (u * MR ω) ∂P ≤
        1 + max 8 (Real.exp (8 / α)) * M * Real.sqrt (Real.pi / dyadicChainingRate α) *
          Real.exp (M ^ 2 / (4 * dyadicChainingRate α)) :=
      hMR_exp.2.trans <| by
        rw [show u * max 8 (Real.exp (8 / α)) * Real.sqrt (Real.pi / B₀) =
          max 8 (Real.exp (8 / α)) * (u * σ_max) * Real.sqrt (Real.pi / dyadicChainingRate α) by
            dsimp only [B₀]; rw [div_div_eq_mul_div, Real.sqrt_div (by positivity),
              Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ_nn, Real.sqrt_div Real.pi_pos.le]; ring]
        refine add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left huM (by positivity)) (Real.sqrt_nonneg _))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)) 1
        rw [show u ^ 2 / (4 * B₀) = (u * σ_max) ^ 2 / (4 * dyadicChainingRate α) by
          dsimp only [B₀]; field_simp [hσ_pos.ne', (dyadicChainingRate_pos hα).ne']]
        exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hu.le hσ_nn])
          (by have := dyadicChainingRate_pos hα; positivity)
    have hunion : P.real {ω | u ≤ sSup ((fun p ↦ W p ω) '' R)} ≤
        P.real {ω | u ≤ W p₀ ω + MR ω} + P.real {ω | u ≤ MR ω} :=
      (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae
        (hcont.mono fun ω hω (hle : u ≤ sSup ((fun p ↦ W p ω) '' R)) ↦ by
          have hdec := sSup_le_max_add_sSup_gaussianOrthogResidual hR_comp ⟨p₀, hp₀⟩ hω hcont_cov
            (fun p hp ↦ (hcov_bounds p hp).1) (fun p hp ↦ (hcov_bounds p hp).2)
          rcases le_or_gt 0 (W p₀ ω) with h0 | h0
          · left; rw [max_eq_left h0] at hdec; exact hle.trans hdec
          · right; rw [max_eq_right h0.le, zero_add] at hdec; exact hle.trans hdec))).trans
        (measureReal_union_le _ _)
    have hterm2 : P.real {ω | u ≤ MR ω} ≤ 6 * (∫ ω, Real.exp (u * MR ω) ∂P) * gaussianQ u := by
      have h1 : P.real {ω | Real.exp (u ^ 2) ≤ Real.exp (u * MR ω)} ≤
          Real.exp (-u ^ 2) * ∫ ω, Real.exp (u * MR ω) ∂P := by
        rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦
          (Real.exp_pos _).le) hMR_exp.1 (Real.exp (u ^ 2))
      exact (((measureReal_mono fun ω hω ↦ Real.exp_le_exp.mpr
          (by have hle : u ≤ MR ω := hω; nlinarith)).trans h1).trans
        (mul_le_mul_of_nonneg_right (exp_neg_sq_le_six_mul_gaussianQ hu1.le)
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le))).trans_eq (by ring)
    have hterm1 := stdGaussian_add_indep_tail_le hu1.le (hW.aemeasurable p₀) (by
        rw [(hW.hasGaussianLaw_eval p₀).map_eq_gaussianReal, hmean p₀ hp₀,
          var_eq_integral_sq_of_mean_zero (hW.hasGaussianLaw_eval p₀).memLp_two (hmean p₀ hp₀),
          hunit p₀ hp₀, Real.toNNReal_one])
      hMR_meas hMR_nn (indepFun_eval_sSup_gaussianOrthogResidual hW hab₁ hab₂ hC hα hp₀ hmean
        hcont (hunit p₀ hp₀) hvar) hMR_exp.1
    exact (by linarith [hunion, hterm1, hterm2] :
      P.real {ω | u ≤ sSup ((fun p ↦ W p ω) '' R)} ≤
        (1 + 8 * ∫ ω, Real.exp (u * MR ω) ∂P) * gaussianQ u).trans
      (mul_le_mul_of_nonneg_right
        (by rw [gaussianRectSupConst_apply]; linarith [hMR_exp_bound]) (gaussianQ_nonneg u))

end TwoDim

/-! ### Concrete witnesses and sharpness -/

private lemma integral_sq_gaussianReal_zero_one : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hV : Var[id; gaussianReal 0 1] = 1 := by rw [variance_id_gaussianReal]; simp
  rwa [var_eq_integral_sq_of_mean_zero (memLp_id_gaussianReal 2)
    (by simp [integral_id_gaussianReal])] at hV

/-- **Brownian motion witness for 1D dyadic discretization**: every standard real Brownian motion
`B` (`IsBrownianReal B P`) satisfies the 1D dyadic discretization tail bound on `[0, 1]` with
`C = 1` and `α = 1`. -/
theorem brownian_dyadic_discretization_tail {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ sSup ((fun t : ℝ ↦ B t.toNNReal ω) '' Icc 0 1) -
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
          B ((0 + (1 - 0) * (j : ℝ) / (2 : ℝ) ^ m).toNNReal) ω)} ≤
      max ((2 : ℝ) ^ (m + 2)) (Real.exp (4 / 1)) *
        Real.exp (-(dyadicChainingRate 1 / (1 * (1 - 0) ^ (1 : ℝ))) *
          (2 : ℝ) ^ ((m + 1 : ℕ) * (1 : ℝ)) * r ^ 2) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine gaussian_dyadic_discretization_tail (X := fun t : ℝ ↦ B t.toNNReal)
    (hB.isGaussianProcess.comp_right Real.toNNReal) zero_lt_one one_pos one_pos
    (fun t _ ↦ hB.integral_eval t.toNNReal)
    (hB.cont.mono fun _ hω ↦ (hω.comp continuous_real_toNNReal).continuousOn) (fun s hs t ht ↦ ?_)
    m hr
  have hlaw := hB.hasLaw_sub s.toNNReal t.toNNReal
  have hmem : MemLp (B s.toNNReal - B t.toNNReal) 2 P := hlaw.hasGaussianLaw.memLp_two
  have hmean_sub : ∫ ω, (B s.toNNReal - B t.toNNReal) ω ∂P = 0 := by
    change ∫ ω, (B s.toNNReal ω - B t.toNNReal ω) ∂P = 0
    rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
      hB.integral_eval, hB.integral_eval, sub_self]
  rw [show ∫ ω, (B s.toNNReal ω - B t.toNNReal ω) ^ 2 ∂P = Var[B s.toNNReal - B t.toNNReal; P]
    from (var_eq_integral_sq_of_mean_zero hmem hmean_sub).symm, ← variance_id_map hmem.aemeasurable,
    hlaw.map_eq, variance_id_gaussianReal, coe_nnDist, Real.dist_eq]
  simp [Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1]

/-- **Unconditional 1D non-vacuity witness**: there exists a centered continuous Gaussian process
on `[0, 1]` with `E[X 1 ^ 2] = 1` and `C = 1`, `α = 2`. -/
theorem exists_gaussian_dyadic_witness_1d :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℝ → ℝ → ℝ),
      IsGaussianProcess X P ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∫ ω, X t ω ∂P = 0) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ 1 * |s - t| ^ (2 : ℝ)) ∧
      ∫ ω, X 1 ω ^ 2 ∂P = 1 := by
  set P : Measure ℝ := gaussianReal 0 1
  have hX_id : IsGaussianProcess (fun (_ : Unit) (ω : ℝ) ↦ ω) P :=
    ⟨fun I ↦ (IsGaussian.hasGaussianLaw_id (μ := P)).map
      (ContinuousLinearMap.pi fun _ : I ↦ ContinuousLinearMap.id ℝ ℝ)⟩
  refine ⟨P, inferInstance, fun t ω ↦ t * ω,
    (hX_id.comp_right (fun _ : ℝ ↦ ())).smul (fun t : ℝ ↦ t),
    fun t _ ↦ by dsimp only; rw [integral_const_mul, integral_id_gaussianReal, mul_zero],
    Eventually.of_forall fun _ ↦ (continuous_id.mul continuous_const).continuousOn,
    fun s _ t _ ↦ ?_, by simpa [P] using integral_sq_gaussianReal_zero_one⟩
  change ∫ ω, (s * ω - t * ω) ^ 2 ∂P ≤ 1 * |s - t| ^ (2 : ℝ)
  rw [show (fun ω : ℝ ↦ (s * ω - t * ω) ^ 2) = fun ω ↦ (s - t) ^ 2 * ω ^ 2 by ext _; ring,
    integral_const_mul, integral_sq_gaussianReal_zero_one, mul_one, one_mul, Real.rpow_two, sq_abs]

/-- **Unconditional 2D non-vacuity witness**: there exists a non-degenerate centered continuous
unit-variance Gaussian field on `[0, 1/2] × [0, 1/2]` satisfying all hypotheses of
`gaussian_sup_sub_corner_tail_2d` and `gaussian_rect_sup_tail_le_mul_gaussianQ` with `C = 2`,
`α = 2`, and `σ_max = 1`. -/
theorem exists_gaussian_rect_sup_witness_2d :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (W : ℝ × ℝ → ℝ × ℝ → ℝ),
      IsGaussianProcess W P ∧
      (∀ p ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2), ∫ ω, W p ω ∂P = 0) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun p ↦ W p ω) (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2))) ∧
      (∀ p ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2), ∫ ω, W p ω ^ 2 ∂P = 1) ∧
      (∀ p ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2),
        ∀ q ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2),
          ∫ ω, (W p ω - W q ω) ^ 2 ∂P ≤ 2 * (|p.1 - q.1| ^ (2 : ℝ) + |p.2 - q.2| ^ (2 : ℝ))) ∧
      2 * (((1 / 2 : ℝ) - 0) ^ (2 : ℝ) + ((1 / 2 : ℝ) - 0) ^ (2 : ℝ)) ≤ (1 : ℝ) ^ 2 ∧
      W (0, 0) (1, 0) ≠ W (1 / 2, 0) (1, 0) := by
  set μ : Measure ℝ := gaussianReal 0 1
  set P : Measure (ℝ × ℝ) := μ.prod μ
  set W : ℝ × ℝ → ℝ × ℝ → ℝ := fun p ω ↦ Real.cos (p.1 + p.2) * ω.1 + Real.sin (p.1 + p.2) * ω.2
  have hZ1_law : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) P := by
    have : IsGaussian (P.map Prod.fst) := by
      dsimp only [P]; rw [Measure.map_fst_prod, measure_univ, one_smul]; infer_instance
    exact IsGaussian.hasGaussianLaw measurable_fst.aemeasurable
  have hZ2_law : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) P := by
    have : IsGaussian (P.map Prod.snd) := by
      dsimp only [P]; rw [Measure.map_snd_prod, measure_univ, one_smul]; infer_instance
    exact IsGaussian.hasGaussianLaw measurable_snd.aemeasurable
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P, Measure.map_fst_prod, Measure.map_snd_prod])
  have hcoord : IsGaussianProcess (fun b : Bool ↦ fun ω : ℝ × ℝ ↦ if b then ω.1 else ω.2) P :=
    ⟨fun I ↦ by
      set L : ℝ × ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i ↦
        if i.val then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
      rw [show (fun ω : ℝ × ℝ ↦ I.restrict (fun x : Bool ↦ if x then ω.1 else ω.2)) =
        L ∘ fun ω : ℝ × ℝ ↦ (ω.1, ω.2) by ext ω i; cases h : i.val <;> simp [L, h]]
      exact (hind.hasGaussianLaw hZ1_law hZ2_law).map L⟩
  have hW : IsGaussianProcess W P := hcoord.of_isGaussianProcess fun p ↦
    ⟨{true, false}, Real.cos (p.1 + p.2) • ContinuousLinearMap.proj ⟨true, by simp⟩ +
      Real.sin (p.1 + p.2) • ContinuousLinearMap.proj ⟨false, by simp⟩, fun _ ↦ by simp [W]⟩
  have h1_int : ∫ ω, ω.1 ∂P = 0 := by
    rw [integral_prod _ hZ1_law.integrable]; simp [μ, integral_id_gaussianReal]
  have h2_int : ∫ ω, ω.2 ∂P = 0 := by
    rw [integral_prod _ hZ2_law.integrable]; simp [μ, integral_id_gaussianReal]
  have isq := integral_sq_gaussianReal_zero_one
  have h11 : ∫ ω, ω.1 ^ 2 ∂P = 1 := by
    rw [integral_prod _ hZ1_law.memLp_two.integrable_sq]; simp [μ, isq]
  have h22 : ∫ ω, ω.2 ^ 2 ∂P = 1 := by
    rw [integral_prod _ hZ2_law.memLp_two.integrable_sq]; simp [μ, isq]
  have h12 : ∫ ω, ω.1 * ω.2 ∂P = 0 := by
    rw [integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
      integral_id_gaussianReal, mul_zero]
  have hquad : ∀ a b : ℝ, ∫ ω, (a * ω.1 + b * ω.2) ^ 2 ∂P = a ^ 2 + b ^ 2 := fun a b ↦ by
    have h := integral_sq_add_const_mul (hZ1_law.memLp_two.const_mul a) hZ2_law.memLp_two b
    rw [show (fun ω : ℝ × ℝ ↦ (a * ω.1) * ω.2) = fun ω ↦ a * (ω.1 * ω.2) by ext _; ring,
      show (fun ω : ℝ × ℝ ↦ (a * ω.1) ^ 2) = fun ω ↦ a ^ 2 * ω.1 ^ 2 by ext _; ring,
      integral_const_mul, integral_const_mul, h11, h12, h22] at h; linarith
  refine ⟨P, inferInstance, W, hW, fun p _ ↦ by
      dsimp only [W]
      rw [integral_add (hZ1_law.integrable.const_mul _) (hZ2_law.integrable.const_mul _),
        integral_const_mul, integral_const_mul, h1_int, h2_int]; ring,
    Eventually.of_forall fun ω ↦ (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ W p ω)).continuousOn,
    fun p _ ↦ by dsimp only [W]; rw [hquad, Real.cos_sq_add_sin_sq], fun p _ q _ ↦ ?_, by norm_num,
    ?_⟩
  · rw [show (fun ω : ℝ × ℝ ↦ (W p ω - W q ω) ^ 2) = fun ω ↦
        ((Real.cos (p.1 + p.2) - Real.cos (q.1 + q.2)) * ω.1 +
         (Real.sin (p.1 + p.2) - Real.sin (q.1 + q.2)) * ω.2) ^ 2 by ext _; simp only [W]; ring,
      hquad, show (Real.cos (p.1 + p.2) - Real.cos (q.1 + q.2)) ^ 2 +
        (Real.sin (p.1 + p.2) - Real.sin (q.1 + q.2)) ^ 2 =
        2 - 2 * Real.cos ((p.1 + p.2) - (q.1 + q.2)) by
          linear_combination Real.cos_sq_add_sin_sq (p.1 + p.2) +
            Real.cos_sq_add_sin_sq (q.1 + q.2) + 2 * Real.cos_sub (p.1 + p.2) (q.1 + q.2),
      Real.rpow_two, Real.rpow_two, sq_abs, sq_abs]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := (p.1 + p.2) - (q.1 + q.2)),
      sq_nonneg ((p.1 - q.1) - (p.2 - q.2))]
  · dsimp only [W]; simp only [add_zero, Real.cos_zero, mul_one, Real.sin_zero, mul_zero]; intro h
    have hlt : Real.cos (1 / 2 : ℝ) < 1 :=
      (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by norm_num)).trans_eq Real.cos_zero
    linarith

/-- **Sharpness of the `gaussianQ u` tail rate**: for the constant standard Gaussian field
`W p ω = ω` on `(ℝ, gaussianReal 0 1)` over any nonempty rectangle `R = [a₁, b₁] × [a₂, b₂]`,
`P.real {ω | u ≤ sSup ((fun _ ↦ ω) '' R)} = gaussianQ u`. -/
theorem const_standard_gaussian_rect_sup_tail_eq_gaussianQ {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (u : ℝ) :
    (gaussianReal 0 1).real
      {ω : ℝ | u ≤ sSup ((fun _ : ℝ × ℝ ↦ ω) '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂))} = gaussianQ u := by
  have hne : (Icc a₁ b₁ ×ˢ Icc a₂ b₂).Nonempty :=
    ⟨(a₁, a₂), left_mem_Icc.mpr hab₁, left_mem_Icc.mpr hab₂⟩
  rw [show {ω : ℝ | u ≤ sSup ((fun _ : ℝ × ℝ ↦ ω) '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂))} = Ici u by
      ext ω; change u ≤ sSup ((fun _ : ℝ × ℝ ↦ ω) '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) ↔ u ≤ ω
      rw [hne.image_const, csSup_singleton],
    gaussianQ_eq_measureReal_Ioi, Measure.real, Measure.real,
    gaussianReal_Ici_eq_Ioi one_ne_zero u]

end ProbabilityTheory
end
