module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Calderón–Zygmund Singular Integral Theory on Doubling Quasi-Metric Measure Spaces

Hilbert-space-valued Calderón–Zygmund singular integral theory on doubling quasi-metric measure
spaces $(X, d, \mu)$ with exact geometric-mean $L^p$ constants ($1 < p < \infty$), proved under
standard Lean axioms without dyadic Christ cubes or the Lebesgue differentiation theorem.

## Main definitions

* `PaperLib.CoifmanWeiss.IsQuasiMetric`, `PaperLib.CoifmanWeiss.qball`,
  `PaperLib.CoifmanWeiss.IsDoublingQuasiMetricMeasure`, `PaperLib.CoifmanWeiss.qMaximalFunction`,
  `PaperLib.CoifmanWeiss.HasOffSupportKernel`, `PaperLib.CoifmanWeiss.SatisfiesQuasiHormander`,
  `PaperLib.CoifmanWeiss.weakOneOneConst`, `PaperLib.CoifmanWeiss.marcinkiewiczConst`,
  `PaperLib.CoifmanWeiss.extendToLp`.

## Main results

* `PaperLib.CoifmanWeiss.vitali_quasiMetric`,
  `PaperLib.CoifmanWeiss.mul_measure_lt_qMaximalFunction_le`,
  `PaperLib.CoifmanWeiss.enorm_le_qMaximalFunction_of_continuous`.
* `PaperLib.CoifmanWeiss.weakOneOne_of_quasiHormander`,
  `PaperLib.CoifmanWeiss.eLpNorm_le_geometricMean_of_weakOneOne`,
  `PaperLib.CoifmanWeiss.eLpNorm_le_of_quasiHormander`,
  `PaperLib.CoifmanWeiss.eLpNorm_le_of_adjoint_quasiHormander`,
  `PaperLib.CoifmanWeiss.opNorm_extendToLp_le`, `PaperLib.CoifmanWeiss.extendToLp_apply_of_memLp`,
  `PaperLib.CoifmanWeiss.extendToLp_unique`.

## References

* R. R. Coifman, G. Weiss, *Analyse Harmonique Non-Commutative sur Certains Espaces Homogènes*,
  Lecture Notes in Mathematics 242, Springer, 1971. DOI: `10.1007/bfb0058946`.
* R. R. Coifman, G. Weiss, *Extensions of Hardy spaces and their use in analysis*,
  Bull. Amer. Math. Soc. 83 (1977), no. 4, 569–645. DOI: `10.1090/s0002-9904-1977-14325-5`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.CoifmanWeiss

public section

/-! ### 1. Doubling Quasi-Metric Measure Spaces -/
section QuasiMetric
variable {X : Type*} {d : X → X → ℝ} {K : ℝ}

/-- A *quasi-metric* with quasitriangle constant `K ≥ 1`. -/
@[expose] def IsQuasiMetric (d : X → X → ℝ) (K : ℝ) : Prop :=
  1 ≤ K ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ K * (d x y + d y z))
/-- Definitional unfolding of `PaperLib.CoifmanWeiss.IsQuasiMetric`. -/
theorem isQuasiMetric_def (d : X → X → ℝ) (K : ℝ) :
    IsQuasiMetric d K = (1 ≤ K ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ K * (d x y + d y z))) := rfl
/-- Logical characterization of `PaperLib.CoifmanWeiss.IsQuasiMetric`. -/
theorem isQuasiMetric_iff :
    IsQuasiMetric d K ↔ 1 ≤ K ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ K * (d x y + d y z)) := Iff.rfl
theorem IsQuasiMetric.one_le (h : IsQuasiMetric d K) : 1 ≤ K := h.1
theorem IsQuasiMetric.pos_K (h : IsQuasiMetric d K) : 0 < K := zero_lt_one.trans_le h.1
theorem IsQuasiMetric.nonneg (h : IsQuasiMetric d K) (x y : X) : 0 ≤ d x y := h.2.1 x y
theorem IsQuasiMetric.eq_zero_iff (h : IsQuasiMetric d K) (x y : X) : d x y = 0 ↔ x = y :=
  h.2.2.1 x y
theorem IsQuasiMetric.self (h : IsQuasiMetric d K) (x : X) : d x x = 0 := (h.2.2.1 x x).mpr rfl
theorem IsQuasiMetric.symm (h : IsQuasiMetric d K) (x y : X) : d x y = d y x := h.2.2.2.1 x y
theorem IsQuasiMetric.triangle (h : IsQuasiMetric d K) (x y z : X) :
    d x z ≤ K * (d x y + d y z) := h.2.2.2.2 x y z

/-- Open quasi-metric ball of center `x` and radius `r`: `{y | d x y < r}`. -/
@[expose] def qball (d : X → X → ℝ) (x : X) (r : ℝ) : Set X := {y | d x y < r}
/-- Definitional unfolding of `PaperLib.CoifmanWeiss.qball`. -/
theorem qball_def (d : X → X → ℝ) (x : X) (r : ℝ) : qball d x r = {y | d x y < r} := rfl
@[simp, grind =] theorem mem_qball {x y : X} {r : ℝ} : y ∈ qball d x r ↔ d x y < r := Iff.rfl
theorem qball_mono {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : qball d x r₁ ⊆ qball d x r₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy hr
theorem mem_qball_self (h : IsQuasiMetric d K) {x : X} {r : ℝ} (hr : 0 < r) :
    x ∈ qball d x r := by simpa only [mem_qball, h.self] using hr
end QuasiMetric

section DoublingQuasiMetric
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {d : X → X → ℝ} {K : ℝ} {μ : Measure X} {C_d : ℝ}

/-- A *doubling quasi-metric measure space* `(X, d, μ)` with constants `(K, C_d)`. -/
@[expose] def IsDoublingQuasiMetricMeasure (d : X → X → ℝ) (K : ℝ) (μ : Measure X) (C_d : ℝ) :
    Prop :=
  IsQuasiMetric d K ∧ 1 ≤ C_d ∧ (∀ x r, IsOpen (qball d x r)) ∧
    (∀ x U, U ∈ 𝓝 x → ∃ r > 0, qball d x r ⊆ U) ∧
    (∀ x r, 0 < r → 0 < μ (qball d x r) ∧ μ (qball d x r) < ⊤) ∧
    (∀ x r, 0 < r → μ (qball d x (2 * r)) ≤ ENNReal.ofReal C_d * μ (qball d x r))
/-- Definitional unfolding of `PaperLib.CoifmanWeiss.IsDoublingQuasiMetricMeasure`. -/
theorem isDoublingQuasiMetricMeasure_def (d : X → X → ℝ) (K : ℝ) (μ : Measure X) (C_d : ℝ) :
    IsDoublingQuasiMetricMeasure d K μ C_d =
      (IsQuasiMetric d K ∧ 1 ≤ C_d ∧ (∀ x r, IsOpen (qball d x r)) ∧
        (∀ x U, U ∈ 𝓝 x → ∃ r > 0, qball d x r ⊆ U) ∧
        (∀ x r, 0 < r → 0 < μ (qball d x r) ∧ μ (qball d x r) < ⊤) ∧
        (∀ x r, 0 < r → μ (qball d x (2 * r)) ≤ ENNReal.ofReal C_d * μ (qball d x r))) := rfl
/-- Logical characterization of `PaperLib.CoifmanWeiss.IsDoublingQuasiMetricMeasure`. -/
theorem isDoublingQuasiMetricMeasure_iff :
    IsDoublingQuasiMetricMeasure d K μ C_d ↔
      IsQuasiMetric d K ∧ 1 ≤ C_d ∧ (∀ x r, IsOpen (qball d x r)) ∧
        (∀ x U, U ∈ 𝓝 x → ∃ r > 0, qball d x r ⊆ U) ∧
        (∀ x r, 0 < r → 0 < μ (qball d x r) ∧ μ (qball d x r) < ⊤) ∧
        (∀ x r, 0 < r → μ (qball d x (2 * r)) ≤ ENNReal.ofReal C_d * μ (qball d x r)) := Iff.rfl
theorem IsDoublingQuasiMetricMeasure.isQuasiMetric (h : IsDoublingQuasiMetricMeasure d K μ C_d) :
    IsQuasiMetric d K := h.1
theorem IsDoublingQuasiMetricMeasure.one_le_C (h : IsDoublingQuasiMetricMeasure d K μ C_d) :
    1 ≤ C_d := h.2.1
theorem IsDoublingQuasiMetricMeasure.isOpen_qball (h : IsDoublingQuasiMetricMeasure d K μ C_d)
    (x : X) (r : ℝ) : IsOpen (qball d x r) := h.2.2.1 x r
theorem IsDoublingQuasiMetricMeasure.exists_qball_subset_of_mem_nhds
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ r > 0, qball d x r ⊆ U := h.2.2.2.1 x U hU
theorem IsDoublingQuasiMetricMeasure.measure_qball_pos (h : IsDoublingQuasiMetricMeasure d K μ C_d)
    (x : X) {r : ℝ} (hr : 0 < r) : 0 < μ (qball d x r) := (h.2.2.2.2.1 x r hr).1
theorem IsDoublingQuasiMetricMeasure.measure_qball_lt_top
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (qball d x r) < ⊤ := (h.2.2.2.2.1 x r hr).2
theorem IsDoublingQuasiMetricMeasure.measure_qball_two_mul_le
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (qball d x (2 * r)) ≤ ENNReal.ofReal C_d * μ (qball d x r) := h.2.2.2.2.2 x r hr
/-- Iterated dyadic volume doubling on quasi-metric balls. -/
theorem IsDoublingQuasiMetricMeasure.measure_qball_pow_two_mul_le
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) (n : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (qball d x ((2 : ℝ) ^ n * r)) ≤ ENNReal.ofReal (C_d ^ n) * μ (qball d x r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2 : ℝ) ^ (n + 1) * r = 2 * ((2 : ℝ) ^ n * r) by ring]
    exact ((h.measure_qball_two_mul_le x (by positivity)).trans (mul_le_mul_right ih _)).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (zero_le_one.trans h.one_le_C), pow_succ'])
/-- Quantitative volume doubling for an arbitrary radial scale factor `c : ℝ`. -/
theorem IsDoublingQuasiMetricMeasure.measure_qball_mul_le
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) (x : X) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    μ (qball d x (c * r)) ≤ ENNReal.ofReal (C_d ^ Nat.clog 2 ⌈c⌉₊) * μ (qball d x r) :=
  (measure_mono (qball_mono (mul_le_mul_of_nonneg_right
    ((Nat.le_ceil c).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two ⌈c⌉₊)) hr.le))).trans
    (h.measure_qball_pow_two_mul_le (Nat.clog 2 ⌈c⌉₊) x hr)
/-- Every doubling quasi-metric measure is locally finite. -/
theorem IsDoublingQuasiMetricMeasure.isLocallyFiniteMeasure
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) : IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨qball d x 1, (h.isOpen_qball x 1).mem_nhds (mem_qball_self h.isQuasiMetric one_pos),
    h.measure_qball_lt_top x one_pos⟩⟩
/-- Every doubling quasi-metric measure is $\sigma$-finite. -/
theorem IsDoublingQuasiMetricMeasure.sigmaFinite
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) : SigmaFinite μ := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    exact ⟨⟨⟨fun n : ℕ ↦ qball d x₀ (n + 1 : ℝ), fun _ ↦ mem_univ _,
      fun n ↦ h.measure_qball_lt_top x₀ (by positivity),
      iUnion_eq_univ_iff.mpr fun y ↦ ⟨⌊d x₀ y⌋₊, mem_qball.mpr (Nat.lt_floor_add_one _)⟩⟩⟩⟩
  · have : IsEmpty X := not_nonempty_iff.mp hne; infer_instance
/-- Unboundedness/volume-growth dichotomy on an opens-measurable doubling quasi-metric space:
around any `x₀`, either `d x₀ ·` is bounded or `μ (qball d x₀ R)` diverges to `⊤`. -/
theorem IsDoublingQuasiMetricMeasure.bounded_or_exists_measure_qball_gt [OpensMeasurableSpace X]
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) (x₀ : X) :
    (∃ D : ℝ, ∀ y : X, d x₀ y ≤ D) ∨ (∀ M < (⊤ : ℝ≥0∞), ∃ R > 0, M < μ (qball d x₀ R)) := by
  by_cases hbdd : ∃ D : ℝ, ∀ y : X, d x₀ y ≤ D
  · exact Or.inl hbdd
  · right; push Not at hbdd; have hK := h.isQuasiMetric.one_le
    set C₀ : ℝ := C_d ^ Nat.clog 2 ⌈4 * K ^ 2⌉₊
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (one_le_pow₀ h.one_le_C)
    have hstep : ∀ R > 0, ∃ R' > 0,
        ENNReal.ofReal (1 + 1 / C₀) * μ (qball d x₀ R) ≤ μ (qball d x₀ R') := fun R hR ↦ by
      obtain ⟨y, hy⟩ := hbdd (2 * K * R); set r : ℝ := d x₀ y
      have hr : 0 < r := (by positivity : (0 : ℝ) < 2 * K * R).trans hy
      set s : ℝ := r / (2 * K); have hs : 0 < s := by positivity
      have hsr : s ≤ r := div_le_self hr.le (by linarith)
      have hdisj : Disjoint (qball d x₀ s) (qball d y s) := Set.disjoint_left.mpr fun w h₁ h₂ ↦ by
        have ht := h.isQuasiMetric.triangle x₀ w y; rw [h.isQuasiMetric.symm w y] at ht
        exact ((mul_lt_mul_of_pos_left (add_lt_add h₁ h₂) h.isQuasiMetric.pos_K).trans_eq
          (by dsimp [s]; field_simp; ring)).not_ge ht
      have hsub_y : qball d x₀ s ⊆ qball d y (4 * K ^ 2 * s) := fun w hw ↦ by
        have ht : d y w ≤ K * (r + d x₀ w) := by
          simpa [h.isQuasiMetric.symm y x₀] using h.isQuasiMetric.triangle y x₀ w
        exact (ht.trans_lt (mul_lt_mul_of_pos_left (add_lt_add_right hw r)
          h.isQuasiMetric.pos_K)).trans_le ((by gcongr : K * (r + s) ≤ K * (r + r)).trans_eq
            (by dsimp [s]; field_simp; ring))
      have hμB : ENNReal.ofReal (1 / C₀) * μ (qball d x₀ s) ≤ μ (qball d y s) :=
        (mul_le_mul_right ((measure_mono hsub_y).trans (h.measure_qball_mul_le y hs _)) _).trans_eq
          (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hC₀_pos.ne',
            ENNReal.ofReal_one, one_mul])
      have hsub_big : qball d x₀ s ∪ qball d y s ⊆ qball d x₀ (2 * K * r) :=
        union_subset (qball_mono (by nlinarith)) fun w hw ↦
          ((h.isQuasiMetric.triangle x₀ y w).trans_lt (mul_lt_mul_of_pos_left
            (add_lt_add_right hw r) h.isQuasiMetric.pos_K)).trans_le (by nlinarith)
      have hRs : R < s := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mpr (by linarith)
      exact ⟨2 * K * r, by positivity, (((mul_le_mul_right (measure_mono (qball_mono hRs.le))
        _).trans_eq (by rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          add_mul, one_mul])).trans ((add_le_add le_rfl hμB).trans_eq
        (measure_union hdisj (h.isOpen_qball y s).measurableSet).symm)).trans
        (measure_mono hsub_big)⟩
    have hiter : ∀ n : ℕ, ∃ R > 0,
        ENNReal.ofReal ((1 + 1 / C₀) ^ n) * μ (qball d x₀ 1) ≤ μ (qball d x₀ R) := fun n ↦ by
      induction n with
      | zero => exact ⟨1, one_pos, by simp⟩
      | succ n ih =>
        obtain ⟨R, hR, hle⟩ := ih; obtain ⟨R', hR', hle'⟩ := hstep R hR
        exact ⟨R', hR', (show ENNReal.ofReal ((1 + 1 / C₀) ^ (n + 1)) * μ (qball d x₀ 1) =
            ENNReal.ofReal (1 + 1 / C₀) * (ENNReal.ofReal ((1 + 1 / C₀) ^ n) * μ (qball d x₀ 1)) by
          rw [pow_succ', ENNReal.ofReal_mul (by positivity), mul_assoc]).le.trans
            ((mul_le_mul_right hle _).trans hle')⟩
    intro M hM
    have hμ1 := ENNReal.toReal_pos (h.measure_qball_pos x₀ one_pos).ne'
      (h.measure_qball_lt_top x₀ one_pos).ne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M.toReal / (μ (qball d x₀ 1)).toReal)
      (lt_add_of_pos_right 1 (by positivity : (0 : ℝ) < 1 / C₀))
    obtain ⟨R, hR, hle⟩ := hiter n; refine ⟨R, hR, lt_of_lt_of_le ?_ hle⟩
    rw [← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_toReal
      (h.measure_qball_lt_top x₀ one_pos).ne, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ((div_lt_iff₀ hμ1).mp hn)
end DoublingQuasiMetric

/-! ### 2. Vitali Covering on Quasi-Metric Spaces and Uncentered Maximal Function -/
section Vitali
/-- **Dyadic Vitali covering theorem on quasi-metric spaces.** -/
theorem vitali_quasiMetric {X ι : Type*} {d : X → X → ℝ} {K : ℝ} (hd : IsQuasiMetric d K)
    (c : ι → X) (r : ι → ℝ) (hr_pos : ∀ i, 0 < r i) (hr_bdd : ∃ R, ∀ i, r i ≤ R) :
    ∃ J : Set ι, J.PairwiseDisjoint (fun i ↦ qball d (c i) (r i)) ∧
      (⋃ i, qball d (c i) (r i)) ⊆ ⋃ j ∈ J, qball d (c j) ((3 * K ^ 2 + 2 * K) * r j) := by
  by_cases hne : IsEmpty ι
  · exact ⟨∅, pairwiseDisjoint_empty, by simp⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hne; obtain ⟨R, hR⟩ := hr_bdd
    have hR_pos : 0 < R := (hr_pos i₀).trans_le (hR i₀)
    let shell (k : ℕ) : Set ι := {i | R / (2 : ℝ) ^ (k + 1) < r i ∧ r i ≤ R / (2 : ℝ) ^ k}
    have hmem_shell : ∀ i : ι, ∃ k : ℕ, i ∈ shell k := fun i ↦ by
      set k := Nat.log 2 ⌊R / r i⌋₊
      have hge1 : 1 ≤ ⌊R / r i⌋₊ :=
        Nat.le_floor (by exact_mod_cast (one_le_div (hr_pos i)).mpr (hR i))
      have hlo : (2 : ℝ) ^ k ≤ R / r i :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊R / r i⌋₊ ≠ 0) :
          (2 : ℝ) ^ k ≤ ⌊R / r i⌋₊).trans (Nat.floor_le (div_nonneg hR_pos.le (hr_pos i).le))
      have hhi : R / r i < (2 : ℝ) ^ (k + 1) := (Nat.lt_floor_add_one (R / r i)).trans_le
        (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊R / r i⌋₊)
      exact ⟨k, (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ (hr_pos i)).mp hhi]),
        (le_div_iff₀ (by positivity)).mpr (by linarith [(le_div_iff₀ (hr_pos i)).mp hlo])⟩
    have hex_max : ∀ (A : Set ι), ∃ S ⊆ A, S.PairwiseDisjoint (fun i ↦ qball d (c i) (r i)) ∧
        ∀ i ∈ A, ∃ j ∈ S, ¬ Disjoint (qball d (c i) (r i)) (qball d (c j) (r j)) := fun A ↦ by
      obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset
        {S : Set ι | S ⊆ A ∧ S.PairwiseDisjoint (fun i ↦ qball d (c i) (r i))} fun c_set hc hch ↦
        ⟨⋃₀ c_set, ⟨sUnion_subset fun s hs ↦ (hc hs).1, fun i ⟨s₁, hs₁, hi⟩ j ⟨s₂, hs₂, hj⟩ hij ↦
          (hch.total hs₁ hs₂).elim (fun hs ↦ (hc hs₂).2 (hs hi) hj hij)
            (fun hs ↦ (hc hs₁).2 hi (hs hj) hij)⟩, fun _ hs ↦ subset_sUnion_of_mem hs⟩
      refine ⟨S, hS_mem.1, hS_mem.2, fun i hi ↦ by_contra fun hnone ↦ ?_⟩; push Not at hnone
      exact Set.not_disjoint_iff.mpr ⟨c i, mem_qball_self hd (hr_pos i),
        mem_qball_self hd (hr_pos i)⟩ (hnone i ((hS_max ⟨insert_subset hi hS_mem.1,
          hS_mem.2.insert fun j hj _ ↦ hnone j hj⟩ (subset_insert i S)) (mem_insert i S)))
    let Jseq : ℕ → Set ι := Nat.strongRec fun k prev ↦
      (hex_max {i ∈ shell k | ∀ m (hm : m < k), ∀ j ∈ prev m hm,
        Disjoint (qball d (c i) (r i)) (qball d (c j) (r j))}).choose
    have hJ : ∀ k : ℕ,
        Jseq k ⊆ {i ∈ shell k | ∀ m < k, ∀ j ∈ Jseq m,
          Disjoint (qball d (c i) (r i)) (qball d (c j) (r j))} ∧
        (Jseq k).PairwiseDisjoint (fun i ↦ qball d (c i) (r i)) ∧
        ∀ i ∈ {i ∈ shell k | ∀ m < k, ∀ j ∈ Jseq m,
          Disjoint (qball d (c i) (r i)) (qball d (c j) (r j))},
          ∃ j ∈ Jseq k, ¬ Disjoint (qball d (c i) (r i)) (qball d (c j) (r j)) := fun k ↦ by
      rw [show Jseq k = _ from Nat.strongRec_eq _ k]; exact (hex_max _).choose_spec
    refine ⟨⋃ k : ℕ, Jseq k, fun i ⟨_, ⟨k₁, rfl⟩, hi⟩ j ⟨_, ⟨k₂, rfl⟩, hj⟩ hij ↦ ?_,
      iUnion_subset fun i ↦ ?_⟩
    · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact (((hJ k₂).1 hj).2 k₁ hlt i hi).symm
      · exact (hJ k₁).2.1 hi hj hij
      · exact ((hJ k₁).1 hi).2 k₂ hgt j hj
    · obtain ⟨k, hk⟩ := hmem_shell i
      have hex_hit : ∃ m ≤ k, ∃ j ∈ Jseq m,
          ¬ Disjoint (qball d (c i) (r i)) (qball d (c j) (r j)) := by
        by_cases hp : ∀ m < k, ∀ j ∈ Jseq m, Disjoint (qball d (c i) (r i)) (qball d (c j) (r j))
        · obtain ⟨j, hj, hh⟩ := (hJ k).2.2 i ⟨hk, hp⟩; exact ⟨k, le_rfl, j, hj, hh⟩
        · push Not at hp; obtain ⟨m, hm, j, hj, hh⟩ := hp; exact ⟨m, hm.le, j, hj, hh⟩
      obtain ⟨m, hmk, j, hj, hhit⟩ := hex_hit; obtain ⟨w, hwi, hwj⟩ := Set.not_disjoint_iff.mp hhit
      have hri_lt : r i < 2 * r j := by
        have h1 : r i ≤ R / (2 : ℝ) ^ m := hk.2.trans (div_le_div_of_nonneg_left hR_pos.le
          (by positivity) (pow_le_pow_right₀ (by norm_num) hmk))
        have h2 : R / (2 : ℝ) ^ (m + 1) < r j := ((hJ m).1 hj).1.1
        have h3 : R / (2 : ℝ) ^ m = 2 * (R / (2 : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
        linarith
      intro y hy; refine mem_biUnion (mem_iUnion.mpr ⟨m, hj⟩) ?_; rw [mem_qball] at hwi hwj hy ⊢
      have htri : d (c j) (c i) ≤ K * (d (c j) w + d (c i) w) := by
        simpa [hd.symm w (c i)] using hd.triangle (c j) w (c i)
      have hcc : d (c j) (c i) < 3 * K * r j :=
        (htri.trans_lt (mul_lt_mul_of_pos_left (add_lt_add hwj hwi) hd.pos_K)).trans
          (by nlinarith [hd.pos_K])
      exact ((hd.triangle (c j) (c i) y).trans_lt
        (mul_lt_mul_of_pos_left (add_lt_add hcc hy) hd.pos_K)).trans (by nlinarith [hd.pos_K])
end Vitali

section MaximalFunction
variable {X : Type*} [MeasurableSpace X] {d : X → X → ℝ} {μ : Measure X}
/-- Uncentered quasi-metric Hardy–Littlewood maximal function. -/
@[expose] noncomputable def qMaximalFunction {E : Type*} [ENorm E] (d : X → X → ℝ) (μ : Measure X)
    (f : X → E) (x : X) : ℝ≥0∞ :=
  ⨆ (y : X) (r : ℝ) (_ : 0 < r) (_ : x ∈ qball d y r), ⨍⁻ z in qball d y r, ‖f z‖ₑ ∂μ
/-- Definitional unfolding of `PaperLib.CoifmanWeiss.qMaximalFunction`. -/
theorem qMaximalFunction_def {E : Type*} [ENorm E] (d : X → X → ℝ) (μ : Measure X)
    (f : X → E) (x : X) :
    qMaximalFunction d μ f x =
      ⨆ (y : X) (r : ℝ) (_ : 0 < r) (_ : x ∈ qball d y r), ⨍⁻ z in qball d y r, ‖f z‖ₑ ∂μ := rfl
theorem setLAverage_le_qMaximalFunction {E : Type*} [ENorm E] (f : X → E) {x y : X} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ qball d y r) :
    ⨍⁻ z in qball d y r, ‖f z‖ₑ ∂μ ≤ qMaximalFunction d μ f x :=
  le_iSup₂_of_le y r (le_iSup₂_of_le hr hx le_rfl)
theorem lt_qMaximalFunction_iff {E : Type*} [ENorm E] {f : X → E} {x : X} {t : ℝ≥0∞} :
    t < qMaximalFunction d μ f x ↔
      ∃ y r, 0 < r ∧ x ∈ qball d y r ∧ t < ⨍⁻ z in qball d y r, ‖f z‖ₑ ∂μ := by
  simp only [qMaximalFunction, lt_iSup_iff, exists_prop]
/-- Superlevel sets of `qMaximalFunction` are open whenever quasi-metric balls are open. -/
theorem isOpen_setOf_lt_qMaximalFunction {E : Type*} [ENorm E] [TopologicalSpace X]
    (hopen : ∀ y r, IsOpen (qball d y r)) (f : X → E) (t : ℝ≥0∞) :
    IsOpen {x | t < qMaximalFunction d μ f x} := by
  rw [show {x | t < qMaximalFunction d μ f x} =
      ⋃ (y : X) (r : ℝ) (_ : 0 < r) (_ : t < ⨍⁻ z in qball d y r, ‖f z‖ₑ ∂μ), qball d y r by
    ext x; simp only [mem_ofPred_eq, lt_qMaximalFunction_iff, mem_iUnion, exists_prop]
    exact ⟨fun ⟨y, r, hr, hx, hl⟩ ↦ ⟨y, r, hr, hl, hx⟩,
      fun ⟨y, r, hr, hl, hx⟩ ↦ ⟨y, r, hr, hx, hl⟩⟩]
  exact isOpen_iUnion fun y ↦ isOpen_iUnion fun r ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ hopen y r
/-- Opens/Borel measurability of `PaperLib.CoifmanWeiss.qMaximalFunction`. -/
theorem measurable_qMaximalFunction {E : Type*} [ENorm E] [TopologicalSpace X]
    [OpensMeasurableSpace X] (hopen : ∀ y r, IsOpen (qball d y r)) (f : X → E) :
    Measurable (qMaximalFunction d μ f) :=
  measurable_of_Ioi fun t ↦ (isOpen_setOf_lt_qMaximalFunction hopen f t).measurableSet
/-- **Weak-type `(1, 1)` maximal inequality** for `PaperLib.CoifmanWeiss.qMaximalFunction`. -/
theorem mul_measure_lt_qMaximalFunction_le {E : Type*} [ENorm E] [TopologicalSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] {K C_d : ℝ}
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) (f : X → E) (t : ℝ≥0∞) :
    t * μ {x | t < qMaximalFunction d μ f x} ≤
      ENNReal.ofReal (C_d ^ Nat.clog 2 ⌈3 * K ^ 2 + 2 * K⌉₊) * ∫⁻ z, ‖f z‖ₑ ∂μ := by
  set M_V : ℝ := 3 * K ^ 2 + 2 * K; set C_V : ℝ := C_d ^ Nat.clog 2 ⌈M_V⌉₊
  let S (N : ℕ) : Set X :=
    {x | ∃ y r, 0 < r ∧ r ≤ (N : ℝ) ∧ x ∈ qball d y r ∧ t < ⨍⁻ z in qball d y r, ‖f z‖ₑ ∂μ}
  have hS : {x | t < qMaximalFunction d μ f x} = ⋃ N : ℕ, S N := by
    ext x; simp only [S, mem_ofPred_eq, lt_qMaximalFunction_iff, mem_iUnion]
    exact ⟨fun ⟨y, r, hr, hx, hl⟩ ↦ let ⟨N, hN⟩ := exists_nat_ge r; ⟨N, y, r, hr, hN, hx, hl⟩,
      fun ⟨_, y, r, hr, _, hx, hl⟩ ↦ ⟨y, r, hr, hx, hl⟩⟩
  have hmono : Monotone S := fun _ _ hle _ ⟨y, r, hr, hrN, hx, hl⟩ ↦
    ⟨y, r, hr, hrN.trans (by exact_mod_cast hle), hx, hl⟩
  rw [hS, hmono.measure_iUnion, ENNReal.mul_iSup]; refine iSup_le fun N ↦ ?_
  choose y r hr_pos hr_le hx_mem havg using fun (i : S N) ↦ i.property
  obtain ⟨J, hJ_disj, hJ_cov⟩ := vitali_quasiMetric h.isQuasiMetric y r hr_pos ⟨N, hr_le⟩
  have : Countable J := (hJ_disj.countable_of_isOpen (fun i _ ↦ h.isOpen_qball (y i) (r i))
    (fun i _ ↦ ⟨y i, mem_qball_self h.isQuasiMetric (hr_pos i)⟩)).to_subtype
  have hS_sub : S N ⊆ ⋃ j : J, qball d (y j) (M_V * r j) := fun x hx ↦
    let ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hJ_cov (mem_iUnion.mpr ⟨⟨x, hx⟩, hx_mem ⟨x, hx⟩⟩))
    mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
  calc t * μ (S N)
    _ ≤ ∑' j : J, t * μ (qball d (y j) (M_V * r j)) :=
      (mul_le_mul_right ((measure_mono hS_sub).trans (measure_iUnion_le _)) t).trans_eq
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' j : J, ENNReal.ofReal C_V * ∫⁻ z in qball d (y j) (r j), ‖f z‖ₑ ∂μ :=
      _root_.tsum_le_tsum fun j ↦ by
        have hlt := havg j; rw [setLAverage_eq] at hlt
        exact ((mul_le_mul_right (h.measure_qball_mul_le (y j) (hr_pos j) M_V) t).trans_eq
          (by ring)).trans (mul_le_mul_right (ENNReal.mul_lt_of_lt_div hlt).le _)
    _ ≤ ENNReal.ofReal C_V * ∫⁻ z, ‖f z‖ₑ ∂μ := by
      rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (fun j : J ↦ (h.isOpen_qball _ _).measurableSet)
        (fun j₁ j₂ hne ↦ hJ_disj j₁.property j₂.property (Subtype.coe_injective.ne hne))]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
/-- Everywhere pointwise domination `‖f x‖ₑ ≤ qMaximalFunction d μ f x` for continuous `f`, without
invoking Lebesgue differentiation. -/
theorem enorm_le_qMaximalFunction_of_continuous {E : Type*} [TopologicalSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace E] [ContinuousENorm E] {K C_d : ℝ}
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) {f : X → E} (hf : Continuous f) (x : X) :
    ‖f x‖ₑ ≤ qMaximalFunction d μ f x := by
  by_contra hlt; push Not at hlt; obtain ⟨a, hMa, haf⟩ := exists_between hlt
  obtain ⟨r, hr, hsub⟩ :=
    h.exists_qball_subset_of_mem_nhds ((isOpen_lt continuous_const hf.eNorm).mem_nhds haf)
  refine hMa.not_ge ((?a : a ≤ ⨍⁻ z in qball d x r, ‖f z‖ₑ ∂μ).trans
    (setLAverage_le_qMaximalFunction f hr (mem_qball_self h.isQuasiMetric hr)))
  rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (.inl (h.measure_qball_pos x hr).ne')
    (.inl (h.measure_qball_lt_top x hr).ne), ← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_forall_mem (h.isOpen_qball x r).measurableSet
    fun z hz ↦ (hsub hz).le)
end MaximalFunction

/-! ### 3. standard Lean axioms Calderón–Zygmund Decomposition and Weak-Type `(1, 1)` Theorem
-/
section KernelDefs
variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
/-- Off-support operator-valued kernel representation for `T` at expansion factor `α`. -/
@[expose] def HasOffSupportKernel (d : X → X → ℝ) (μ : Measure X) (α : ℝ)
    (T : Lp E 2 μ →L[ℂ] Lp F 2 μ) (K_op : X → X → E →L[ℂ] F) : Prop :=
  ∀ (f : X → E), Integrable f μ → ∀ (hf2 : MemLp f 2 μ) (x₀ : X) (r : ℝ),
    0 < r → (∀ y, y ∉ qball d x₀ r → f y = 0) →
    ∀ᵐ x ∂μ, α * r ≤ d x x₀ →
      Integrable (fun y ↦ K_op x y (f y)) μ ∧ (T (hf2.toLp f)) x = ∫ y, K_op x y (f y) ∂μ
/-- Definitional unfolding of `PaperLib.CoifmanWeiss.HasOffSupportKernel`. -/
theorem hasOffSupportKernel_def (d : X → X → ℝ) (μ : Measure X) (α : ℝ)
    (T : Lp E 2 μ →L[ℂ] Lp F 2 μ) (K_op : X → X → E →L[ℂ] F) :
    HasOffSupportKernel d μ α T K_op = (∀ (f : X → E), Integrable f μ →
      ∀ (hf2 : MemLp f 2 μ) (x₀ : X) (r : ℝ), 0 < r → (∀ y, y ∉ qball d x₀ r → f y = 0) →
      ∀ᵐ x ∂μ, α * r ≤ d x x₀ → Integrable (fun y ↦ K_op x y (f y)) μ ∧
        (T (hf2.toLp f)) x = ∫ y, K_op x y (f y) ∂μ) := rfl
/-- Logical characterization of `PaperLib.CoifmanWeiss.HasOffSupportKernel`. -/
theorem hasOffSupportKernel_iff {d : X → X → ℝ} {μ : Measure X} {α : ℝ}
    {T : Lp E 2 μ →L[ℂ] Lp F 2 μ} {K_op : X → X → E →L[ℂ] F} :
    HasOffSupportKernel d μ α T K_op ↔ ∀ (f : X → E), Integrable f μ →
      ∀ (hf2 : MemLp f 2 μ) (x₀ : X) (r : ℝ), 0 < r → (∀ y, y ∉ qball d x₀ r → f y = 0) →
      ∀ᵐ x ∂μ, α * r ≤ d x x₀ → Integrable (fun y ↦ K_op x y (f y)) μ ∧
        (T (hf2.toLp f)) x = ∫ y, K_op x y (f y) ∂μ := Iff.rfl
/-- Quasi-metric Hörmander regularity condition for `K_op` with factor `α > 1` and `B ≥ 0`. -/
@[expose] def SatisfiesQuasiHormander (d : X → X → ℝ) (μ : Measure X) (α B : ℝ)
    (K_op : X → X → E →L[ℂ] F) : Prop :=
  1 < α ∧ 0 ≤ B ∧
    (∀ y₀ : X, AEMeasurable (fun p : X × X ↦ ‖K_op p.1 p.2 - K_op p.1 y₀‖ₑ) (μ.prod μ)) ∧
    ∀ (y₀ y : X) (r : ℝ), 0 < r → d y y₀ < r →
      ∫⁻ x in {x | α * r ≤ d x y₀}, ‖K_op x y - K_op x y₀‖ₑ ∂μ ≤ ENNReal.ofReal B
/-- Definitional unfolding of `PaperLib.CoifmanWeiss.SatisfiesQuasiHormander`. -/
theorem satisfiesQuasiHormander_def (d : X → X → ℝ) (μ : Measure X) (α B : ℝ)
    (K_op : X → X → E →L[ℂ] F) :
    SatisfiesQuasiHormander d μ α B K_op = (1 < α ∧ 0 ≤ B ∧
      (∀ y₀ : X, AEMeasurable (fun p : X × X ↦ ‖K_op p.1 p.2 - K_op p.1 y₀‖ₑ) (μ.prod μ)) ∧
      ∀ (y₀ y : X) (r : ℝ), 0 < r → d y y₀ < r →
        ∫⁻ x in {x | α * r ≤ d x y₀}, ‖K_op x y - K_op x y₀‖ₑ ∂μ ≤ ENNReal.ofReal B) := rfl
/-- Logical characterization of `PaperLib.CoifmanWeiss.SatisfiesQuasiHormander`. -/
theorem satisfiesQuasiHormander_iff {d : X → X → ℝ} {μ : Measure X} {α B : ℝ}
    {K_op : X → X → E →L[ℂ] F} :
    SatisfiesQuasiHormander d μ α B K_op ↔ 1 < α ∧ 0 ≤ B ∧
      (∀ y₀ : X, AEMeasurable (fun p : X × X ↦ ‖K_op p.1 p.2 - K_op p.1 y₀‖ₑ) (μ.prod μ)) ∧
      ∀ (y₀ y : X) (r : ℝ), 0 < r → d y y₀ < r →
        ∫⁻ x in {x | α * r ≤ d x y₀}, ‖K_op x y - K_op x y₀‖ₑ ∂μ ≤ ENNReal.ofReal B := Iff.rfl
/-- Geometric weak-type `(1, 1)` prefactor depending only on `K`, `C_d`, and `α`. -/
@[expose] noncomputable def weakOneOneConst (K C_d α : ℝ) : ℝ :=
  let M_V := 3 * K ^ 2 + 2 * K
  4 * C_d ^ Nat.clog 2 ⌈4 * M_V⌉₊ + C_d ^ Nat.clog 2 ⌈α * M_V⌉₊ * C_d ^ Nat.clog 2 ⌈M_V⌉₊ + 4
/-- Definitional unfolding of `PaperLib.CoifmanWeiss.weakOneOneConst`. -/
theorem weakOneOneConst_def (K C_d α : ℝ) :
    weakOneOneConst K C_d α = 4 * C_d ^ Nat.clog 2 ⌈4 * (3 * K ^ 2 + 2 * K)⌉₊ +
      C_d ^ Nat.clog 2 ⌈α * (3 * K ^ 2 + 2 * K)⌉₊ * C_d ^ Nat.clog 2 ⌈3 * K ^ 2 + 2 * K⌉₊ + 4 := rfl
theorem weakOneOneConst_pos {K C_d α : ℝ} (hC : 0 ≤ C_d) : 0 < weakOneOneConst K C_d α := by
  rw [weakOneOneConst_def]
  nlinarith [pow_nonneg hC (Nat.clog 2 ⌈4 * (3 * K ^ 2 + 2 * K)⌉₊),
    pow_nonneg hC (Nat.clog 2 ⌈α * (3 * K ^ 2 + 2 * K)⌉₊),
    pow_nonneg hC (Nat.clog 2 ⌈3 * K ^ 2 + 2 * K⌉₊)]
end KernelDefs

section LpHelpers
variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
private lemma ae_lt_add_subset_union {u v w : Lp F 2 μ} (heq : w = u + v)
    {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = t) :
    {x | ENNReal.ofReal t < ‖w x‖ₑ} ≤ᵐ[μ]
      {x | ENNReal.ofReal a < ‖u x‖ₑ} ∪ {x | ENNReal.ofReal b < ‖v x‖ₑ} := by
  filter_upwards [Lp.coeFn_add u v] with x hadd hlt
  by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
  refine hlt.not_ge ?_; rw [heq, hadd, Pi.add_apply]
  exact ((eNorm_add_le _ _).trans (add_le_add hnot.1 hnot.2)).trans_eq
    (by rw [← ENNReal.ofReal_add ha hb, hab])
private lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (w : ι → Lp F 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, w i : Lp F 2 μ) x = ∑ i ∈ s, (w i) x := by
  induction s using Finset.cons_induction with
  | empty => exact (Lp.coeFn_zero F 2 μ).mono fun x hx ↦ by simpa using hx
  | cons a t ha ih =>
    filter_upwards [Lp.coeFn_add (w a) (∑ i ∈ t, w i), ih] with x hadd hs
    simp only [Finset.sum_cons, Pi.add_apply] at hadd ⊢; rw [hadd, hs]
private lemma lintegral_sq_enorm_eq_eLpNorm_sq {f : X → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm f 2 μ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
private lemma tendsto_Lp_two_of_dominated {u : ℕ → Lp E 2 μ} {v : Lp E 2 μ} {g : ℕ → X → E}
    {h : X → E} (hg_sm : ∀ n, StronglyMeasurable (g n)) (hh_sm : StronglyMeasurable h)
    (hu_ae : ∀ n, (u n : X → E) =ᵐ[μ] g n) (hv_ae : (v : X → E) =ᵐ[μ] h)
    (hdom : ∀ n x, ‖h x - g n x‖ₑ ≤ ‖h x‖ₑ)
    (hpt : ∀ x, Tendsto (fun n ↦ ‖h x - g n x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 v) := by
  have hint : Tendsto (fun n ↦ ∫⁻ x, ‖h x - g n x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
      (F := fun n x ↦ ‖h x - g n x‖ₑ ^ (2 : ℝ)) (f := fun _ ↦ (0 : ℝ≥0∞))
      (fun x ↦ ‖h x‖ₑ ^ (2 : ℝ)) (fun n ↦ (hh_sm.sub (hg_sm n)).eNorm.pow_const (2 : ℝ))
      (fun n ↦ ae_of_all _ fun x ↦ ENNReal.rpow_le_rpow (hdom n x) (by norm_num))
      (by rw [lintegral_sq_enorm_eq_eLpNorm_sq hh_sm.aestronglyMeasurable, ← eLpNorm_congr_ae hv_ae]
          exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top v)).ne)
      (ae_of_all _ hpt)
  have h0 : Tendsto (fun n ↦ ((∫⁻ x, ‖h x - g n x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))).toReal)
      atTop (𝓝 0) := by
    have hr : Tendsto (fun n ↦ (∫⁻ x, ‖h x - g n x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hint
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hr
  rw [tendsto_iff_dist_tendsto_zero]; refine h0.congr fun n ↦ ?_
  rw [dist_eq_norm, Lp.norm_def]; congr 1
  have hae : (u n - v : Lp E 2 μ) =ᵐ[μ] -(h - g n) := by
    filter_upwards [Lp.coeFn_sub (u n) v, hu_ae n, hv_ae] with x hsub hgu hhv
    simp only [hsub, Pi.sub_apply, Pi.neg_apply, hgu, hhv, neg_sub]
  rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (hh_sm.sub (hg_sm n)).neg.aestronglyMeasurable, ENNReal.toReal_ofNat]
  congr 1; exact lintegral_congr fun x ↦ by simp only [Pi.neg_apply, Pi.sub_apply, eNorm_neg]
private lemma ae_enorm_le_tsum_of_tendsto_Lp {ι : Type*} {v : Lp F 2 μ} {w : ι → Lp F 2 μ}
    {F_fin : ℕ → Finset ι} (htend : Tendsto (fun N ↦ ∑ i ∈ F_fin N, w i) atTop (𝓝 v)) :
    ∀ᵐ x ∂μ, ‖v x‖ₑ ≤ ∑' i : ι, ‖(w i) x‖ₑ := by
  have hnorm_t : Tendsto (fun N ↦
      eLpNorm ((fun x ↦ (∑ i ∈ F_fin N, w i : Lp F 2 μ) x) - (v : X → F)) 2 μ) atTop (𝓝 0) :=
    (show Tendsto (fun N ↦ ENNReal.ofReal (dist (∑ i ∈ F_fin N, w i) v)) atTop (𝓝 0) by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_dist_tendsto_zero.mp htend)).congr
      fun N ↦ by
        rw [dist_eq_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨ψ, _, hψ⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hnorm_t).exists_seq_tendsto_ae
  filter_upwards [hψ, ae_all_iff.mpr (fun N ↦ coeFn_finset_sum (F_fin N) w)] with x hx hsum_all
  refine le_of_tendsto ((continuous_eNorm.tendsto (v x)).comp hx) (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]; rw [hsum_all (ψ n)]
  exact (eNorm_sum_le (F_fin (ψ n)) fun i ↦ (w i) x).trans (sum_le_tsum _)
variable [NormedSpace ℂ E] [NormedSpace ℂ F]
private lemma chebyshev_apply_sq_le (T : Lp E 2 μ →L[ℂ] Lp F 2 μ) (f : Lp E 2 μ)
    {a : ℝ} (ha : 0 < a) :
    μ {x | ENNReal.ofReal a < ‖(T f) x‖ₑ} ≤
      ENNReal.ofReal (‖T‖ ^ 2 / a ^ 2) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hcheb : ENNReal.ofReal a ^ (2 : ℝ) * μ {x | ENNReal.ofReal a < ‖(T f) x‖ₑ} ≤
      ∫⁻ x, ‖(T f) x‖ₑ ^ (2 : ℝ) ∂μ :=
    (mul_le_mul_right (measure_mono fun _ hx ↦ ENNReal.rpow_le_rpow (le_of_lt hx) (by norm_num))
      _).trans (mul_meas_ge_le_lintegral₀ ((Lp.aestronglyMeasurable _).eNorm.pow_const (2 : ℝ)) _)
  have hop : ∫⁻ x, ‖(T f) x‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (‖T‖ ^ 2) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [lintegral_sq_enorm_eq_eLpNorm_sq (Lp.aestronglyMeasurable (T f)),
      lintegral_sq_enorm_eq_eLpNorm_sq (Lp.aestronglyMeasurable f)]
    exact (ENNReal.rpow_le_rpow (by simpa only [MeasureTheory.Lp.eNorm_def] using T.le_opENorm f)
      (by norm_num)).trans_eq (by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg T) (by norm_num), Real.rpow_two])
  rw [show μ {x | ENNReal.ofReal a < ‖(T f) x‖ₑ} = ENNReal.ofReal (a ^ 2)⁻¹ *
      (ENNReal.ofReal a ^ (2 : ℝ) * μ {x | ENNReal.ofReal a < ‖(T f) x‖ₑ}) by
    rw [← mul_assoc, ENNReal.rpow_two, ← ENNReal.ofReal_pow ha.le,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_mul]]
  exact (mul_le_mul_right (hcheb.trans hop) _).trans_eq (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div])
end LpHelpers

section CZHelpers
variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] {d : X → X → ℝ} {K C_d : ℝ} {μ : Measure X}
private lemma bounded_superlevel_of_bounded_support (h : IsDoublingQuasiMetricMeasure d K μ C_d)
    {f : X → E} (hf1 : Integrable f μ) {x₀ : X} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsupp : ∀ y, y ∉ qball d x₀ R₀ → f y = 0) {α_CZ : ℝ} (hα : 0 < α_CZ) :
    ∃ R_Ω > 0, ∀ x, ENNReal.ofReal α_CZ < qMaximalFunction d μ f x → d x₀ x ≤ R_Ω := by
  have hK := h.isQuasiMetric.one_le; set M₀ := (∫⁻ z, ‖f z‖ₑ ∂μ) / ENNReal.ofReal α_CZ
  rcases h.bounded_or_exists_measure_qball_gt x₀ with ⟨D, hD⟩ | hgrow
  · exact ⟨max D 1, lt_max_of_lt_right one_pos, fun x _ ↦ (hD x).trans (le_max_left D 1)⟩
  · obtain ⟨R₁, _, hμR₁⟩ := hgrow (ENNReal.ofReal (C_d ^ Nat.clog 2 ⌈2 * K ^ 2 + K⌉₊) * M₀)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.div_lt_top hf1.2.ne (ENNReal.ofReal_pos.mpr hα).ne'))
    set R₂ : ℝ := max R₀ R₁; refine ⟨K ^ 2 * R₀ + (K ^ 2 + K) * R₂, by positivity, fun x hx ↦ ?_⟩
    obtain ⟨y, r, hr, hxy, havg⟩ := lt_qMaximalFunction_iff.mp hx
    rw [setLAverage_eq] at havg; have hmul_lt := ENNReal.mul_lt_of_lt_div havg
    obtain ⟨w, hwy, hfw⟩ : ∃ w ∈ qball d y r, f w ≠ 0 := by_contra fun hzero ↦ by
      push Not at hzero
      have h0 : ∫⁻ z in qball d y r, ‖f z‖ₑ ∂μ = 0 :=
        (setLIntegral_congr_fun (h.isOpen_qball y r).measurableSet
          fun z hz ↦ by simp [hzero z hz]).trans lintegral_zero
      exact (zero_le.trans_lt hmul_lt).ne' h0
    have hwx₀ : w ∈ qball d x₀ R₀ := by_contra fun hn ↦ hfw (hsupp w hn)
    have hμy_le : μ (qball d y r) ≤ M₀ := (ENNReal.le_div_iff_mul_le
      (.inl (ENNReal.ofReal_pos.mpr hα).ne') (.inl ENNReal.ofReal_ne_top)).mpr
      (by rw [mul_comm (μ _)]; exact hmul_lt.le.trans (setLIntegral_le_lintegral _ _))
    have hr_le : r ≤ R₂ := by_contra fun hgt ↦ by
      push Not at hgt
      have hsub : qball d x₀ R₁ ⊆ qball d y ((2 * K ^ 2 + K) * r) := fun u hu ↦ by
        have ht : d y x₀ ≤ K * (d y w + d x₀ w) := by
          simpa [h.isQuasiMetric.symm w x₀] using h.isQuasiMetric.triangle y w x₀
        have hdyx₀ : d y x₀ < 2 * K * r := (ht.trans_lt (mul_lt_mul_of_pos_left
          (add_lt_add hwy hwx₀) h.isQuasiMetric.pos_K)).trans (by nlinarith [le_max_left R₀ R₁])
        exact ((h.isQuasiMetric.triangle y x₀ u).trans_lt (mul_lt_mul_of_pos_left
          (add_lt_add hdyx₀ hu) h.isQuasiMetric.pos_K)).trans (by nlinarith [le_max_right R₀ R₁])
      exact hμR₁.not_ge ((measure_mono hsub).trans
        ((h.measure_qball_mul_le y hr (2 * K ^ 2 + K)).trans (mul_le_mul_right hμy_le _)))
    have ht : d x₀ y ≤ K * (d x₀ w + d y w) := by
      simpa [h.isQuasiMetric.symm w y] using h.isQuasiMetric.triangle x₀ w y
    have hdx₀y : d x₀ y ≤ K * (R₀ + R₂) := ht.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mem_qball.mp hwx₀).le ((mem_qball.mp hwy).le.trans hr_le))
      h.isQuasiMetric.pos_K.le)
    exact (h.isQuasiMetric.triangle x₀ y x).trans (by nlinarith [(mem_qball.mp hxy).le.trans hr_le])
variable {F : Type*} [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F] {α B : ℝ} {T : Lp E 2 μ →L[ℂ] Lp F 2 μ} {K_op : X → X → E →L[ℂ] F}
private lemma setLIntegral_bad_piece_le (h : IsDoublingQuasiMetricMeasure d K μ C_d)
    (hK : HasOffSupportKernel d μ α T K_op) (hH : SatisfiesQuasiHormander d μ α B K_op)
    {b : X → E} (hb1 : Integrable b μ) (hb2 : MemLp b 2 μ) {y₀ : X} {r : ℝ} (hr : 0 < r)
    (hsupp : ∀ y, y ∉ qball d y₀ r → b y = 0) (hmean : ∫ y, b y ∂μ = 0) :
    ∫⁻ x in {x | α * r ≤ d x y₀}, ‖(T (hb2.toLp b)) x‖ₑ ∂μ ≤
      ENNReal.ofReal B * ∫⁻ y, ‖b y‖ₑ ∂μ := by
  have : SigmaFinite μ := h.sigmaFinite; have : SFinite μ := inferInstance
  set A : Set X := {x | α * r ≤ d x y₀}
  have hA_meas : MeasurableSet A := by
    rw [show A = (qball d y₀ (α * r))ᶜ by ext x; simp [A, qball, h.isQuasiMetric.symm x y₀]]
    exact (h.isOpen_qball y₀ (α * r)).measurableSet.compl
  have hae : ∀ᵐ x ∂μ.restrict A,
      ‖(T (hb2.toLp b)) x‖ₑ ≤ ∫⁻ y in qball d y₀ r, ‖K_op x y - K_op x y₀‖ₑ * ‖b y‖ₑ ∂μ := by
    filter_upwards [ae_restrict_of_ae (hK b hb1 hb2 y₀ r hr hsupp), ae_restrict_mem hA_meas] with
      x hx hxA
    obtain ⟨hint, hTx⟩ := hx hxA
    have hsub_eq : (T (hb2.toLp b)) x = ∫ y, (K_op x y - K_op x y₀) (b y) ∂μ := by
      rw [hTx, ← sub_zero (∫ y, K_op x y (b y) ∂μ), ← show ∫ y, K_op x y₀ (b y) ∂μ = 0 by
          rw [ContinuousLinearMap.integral_comp_comm _ hb1, hmean, map_zero],
        ← integral_sub hint ((K_op x y₀).integrable_comp hb1)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp)
    rw [hsub_eq]; exact ((eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun y ↦ (K_op x y - K_op x y₀).le_opENorm (b y))).trans_eq (by
        rw [← lintegral_indicator (h.isOpen_qball y₀ r).measurableSet]
        exact lintegral_congr fun y ↦ by by_cases hy : y ∈ qball d y₀ r <;> simp [hy, hsupp y])
  have hprod_meas : AEMeasurable (fun p : X × X ↦ ‖K_op p.1 p.2 - K_op p.1 y₀‖ₑ * ‖b p.2‖ₑ)
      ((μ.restrict A).prod (μ.restrict (qball d y₀ r))) :=
    ((Measure.prod_restrict (μ := μ) (ν := μ) A (qball d y₀ r) ▸ (hH.2.2.1 y₀).restrict).mul
      ((hb1.aestronglyMeasurable.eNorm.restrict (s := qball d y₀ r)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))
  refine (((lintegral_mono_ae hae).trans_eq (by
    rw [lintegral_lintegral_swap hprod_meas]
    exact lintegral_congr fun y ↦ lintegral_mul_const' _ _ eNorm_ne_top)).trans
    (setLIntegral_mono_ae' (h.isOpen_qball y₀ r).measurableSet (ae_of_all _ fun y hy ↦
      mul_le_mul_left (hH.2.2.2 y₀ y r hr
        (by rw [mem_qball] at hy; rwa [h.isQuasiMetric.symm])) _))).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
variable [SecondCountableTopology X]
private lemma exists_whitney_cz_partition (h : IsDoublingQuasiMetricMeasure d K μ C_d)
    {Ω : Set X} (hΩ_open : IsOpen Ω) (hΩc_ne : Ωᶜ.Nonempty) {x₀ : X} {R_Ω : ℝ}
    (hΩ_bdd : ∀ x ∈ Ω, d x₀ x ≤ R_Ω) :
    ∃ (J : Set Ω) (_ : Countable J) (r' : Ω → ℝ) (φ : J → ℕ) (Eset : J → Set X),
      Function.Injective φ ∧
        Pairwise (Function.onFun Disjoint fun i : J ↦ qball d i.val.val (r' i.val)) ∧
      (∀ i : J, 0 < r' i.val) ∧ (∀ i : J, MeasurableSet (Eset i)) ∧
      (∀ i : J, qball d i.val.val (r' i.val) ⊆ Eset i) ∧
      (∀ i : J, Eset i ⊆ qball d i.val.val ((3 * K ^ 2 + 2 * K) * r' i.val)) ∧
      Pairwise (Function.onFun Disjoint Eset) ∧ (⋃ i : J, Eset i) = Ω ∧
      (∀ i : J, ∃ z ∈ Ωᶜ, z ∈ qball d i.val.val (4 * (3 * K ^ 2 + 2 * K) * r' i.val)) := by
  set M_V : ℝ := 3 * K ^ 2 + 2 * K
  have hMV_ge : 1 ≤ M_V := by dsimp [M_V]; nlinarith [h.isQuasiMetric.one_le]
  obtain ⟨z₀, hz₀⟩ := hΩc_ne; let ρ (x : X) : ℝ := sInf ((fun z ↦ d x z) '' Ωᶜ)
  have hρ_bdd : ∀ x, BddBelow ((fun z ↦ d x z) '' Ωᶜ) :=
    fun x ↦ ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ h.isQuasiMetric.nonneg x z⟩
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦
    let ⟨r₁, hr₁, hsub⟩ := h.exists_qball_subset_of_mem_nhds (hΩ_open.mem_nhds hx)
    hr₁.trans_le (le_csInf ⟨d x z₀, z₀, hz₀, rfl⟩ fun _ ⟨z, hz, heq⟩ ↦
      heq ▸ by_contra fun hlt ↦ hz (hsub (not_le.mp hlt)))
  let r' (x : Ω) : ℝ := ρ x.val / (2 * M_V)
  have hr'_pos : ∀ x : Ω, 0 < r' x := fun x ↦ div_pos (hρ_pos x.val x.property) (by positivity)
  obtain ⟨J, hJ_disj, hJ_cov⟩ := vitali_quasiMetric h.isQuasiMetric (fun x : Ω ↦ x.val) r' hr'_pos
    ⟨K * (R_Ω + d x₀ z₀) / (2 * M_V), fun x ↦ div_le_div_of_nonneg_right
      ((csInf_le (hρ_bdd x.val) ⟨z₀, hz₀, rfl⟩).trans <|
        (by simpa [h.isQuasiMetric.symm x.val x₀] using h.isQuasiMetric.triangle x.val x₀ z₀ :
          d x.val z₀ ≤ K * (d x₀ x.val + d x₀ z₀)).trans
          (mul_le_mul_of_nonneg_left (add_le_add_left
            (hΩ_bdd x.val x.property) _) h.isQuasiMetric.pos_K.le))
      (by positivity)⟩
  have : Countable J := (hJ_disj.countable_of_isOpen (fun i _ ↦ h.isOpen_qball i.val (r' i))
    (fun i _ ↦ ⟨i.val, mem_qball_self h.isQuasiMetric (hr'_pos i)⟩)).to_subtype
  obtain ⟨φ, hφ⟩ := Countable.exists_injective_nat J
  let B' (i : J) := qball d i.val.val (r' i.val); let Bball (i : J) :=
    qball d i.val.val (M_V * r' i.val)
  have hB_sub_Ω : ∀ i : J, Bball i ⊆ Ω := fun i y hy ↦ by_contra fun hyc ↦
    (csInf_le (hρ_bdd i.val.val) ⟨y, hyc, rfl⟩).not_gt <| qball_mono (by
      dsimp [r']; have : M_V ≠ 0 := (zero_lt_one.trans_le hMV_ge).ne'
      have : M_V * (ρ i.val.val / (2 * M_V)) = ρ i.val.val / 2 := by field_simp
      linarith [hρ_pos i.val.val i.val.property]) hy
  have hB_cov_Ω : ⋃ i : J, Bball i = Ω := Subset.antisymm (iUnion_subset hB_sub_Ω) fun x hx ↦
    let ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hJ_cov (mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_qball_self h.isQuasiMetric (hr'_pos ⟨x, hx⟩)⟩))
    mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
  let Eset (i : J) := B' i ∪ ((Bball i \ ⋃ k : J, B' k) \ ⋃ (k : J) (_ : φ k < φ i), Bball k)
  have hE_sub : ∀ i : J, Eset i ⊆ Bball i := fun i ↦ union_subset
    (qball_mono (le_mul_of_one_le_left (hr'_pos i.val).le hMV_ge)) (sdiff_subset.trans sdiff_subset)
  refine ⟨J, this, r', φ, Eset, hφ,
    fun i j hij ↦ hJ_disj i.property j.property (Subtype.coe_injective.ne hij),
    fun i ↦ hr'_pos i.val, fun _ ↦ (h.isOpen_qball _ _).measurableSet.union
      (((h.isOpen_qball _ _).measurableSet.diff (MeasurableSet.iUnion fun _ ↦
        (h.isOpen_qball _ _).measurableSet)).diff (MeasurableSet.iUnion fun _ ↦
          MeasurableSet.iUnion fun _ ↦ (h.isOpen_qball _ _).measurableSet)),
    fun _ ↦ subset_union_left, hE_sub, fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_,
    Subset.antisymm (iUnion_subset fun i ↦ (hE_sub i).trans (hB_sub_Ω i)) fun x hx ↦ ?_,
    fun i ↦ ?_⟩
  · rcases hxi with hxi' | ⟨⟨hxiB, hxi_not⟩, hxi_lt⟩ <;>
      rcases hxj with hxj' | ⟨⟨hxjB, hxj_not⟩, hxj_lt⟩
    · exact Set.disjoint_left.mp (hJ_disj i.property j.property
        (Subtype.coe_injective.ne hij)) hxi' hxj'
    · exact hxj_not (mem_iUnion.mpr ⟨i, hxi'⟩)
    · exact hxi_not (mem_iUnion.mpr ⟨j, hxj'⟩)
    · exact (lt_or_gt_of_ne (hφ.ne hij)).elim (fun hlt ↦ hxj_lt (mem_iUnion₂.mpr ⟨i, hlt, hxiB⟩))
        (fun hgt ↦ hxi_lt (mem_iUnion₂.mpr ⟨j, hgt, hxjB⟩))
  · by_cases hB'x : ∃ i : J, x ∈ B' i
    · obtain ⟨i, hi⟩ := hB'x; exact mem_iUnion.mpr ⟨i, Or.inl hi⟩
    · have hex : ∃ n : ℕ, ∃ k : J, φ k = n ∧ x ∈ Bball k :=
        let ⟨k, hk⟩ := mem_iUnion.mp (hB_cov_Ω.symm ▸ hx); ⟨φ k, k, rfl, hk⟩
      classical
      obtain ⟨i, hφi, hxi⟩ := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨i, Or.inr ⟨⟨hxi, by simpa only [mem_iUnion] using hB'x⟩, fun hm ↦ ?_⟩⟩
      obtain ⟨k, hlt, hxk⟩ := mem_iUnion₂.mp hm; exact Nat.find_min hex (hφi ▸ hlt) ⟨k, rfl, hxk⟩
  · have h4 : 4 * M_V * r' i.val = 2 * ρ i.val.val := by
      dsimp [r']; have : M_V ≠ 0 := (zero_lt_one.trans_le hMV_ge).ne'; field_simp; ring
    obtain ⟨_, ⟨z, hz, rfl⟩, hdz⟩ := (csInf_lt_iff (hρ_bdd i.val.val)
      ⟨d i.val.val z₀, z₀, hz₀, rfl⟩).mp (lt_two_mul_self (hρ_pos i.val.val i.val.property))
    exact ⟨z, hz, h4.symm ▸ hdz⟩
private theorem weakOneOne_of_continuous_compactSupport (h : IsDoublingQuasiMetricMeasure d K μ C_d)
    (hK : HasOffSupportKernel d μ α T K_op) (hH : SatisfiesQuasiHormander d μ α B K_op)
    {f : X → E} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf1 : Integrable f μ) (hf2 : MemLp f 2 μ) {t : ℝ} (ht : 0 < t) (hTB_pos : 0 < ‖T‖ + B) :
    ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖(T (hf2.toLp f)) x‖ₑ} ≤
      ENNReal.ofReal (weakOneOneConst K C_d α * (‖T‖ + B)) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  by_cases hX : Nonempty X
  swap
  · have : IsEmpty X := not_nonempty_iff.mp hX; simp [Set.eq_empty_of_isEmpty]
  obtain ⟨x₀⟩ := hX
  let M_V : ℝ := 3 * K ^ 2 + 2 * K; let C_V : ℝ := C_d ^ Nat.clog 2 ⌈M_V⌉₊
  let C_4M : ℝ := C_d ^ Nat.clog 2 ⌈4 * M_V⌉₊; let C_αM : ℝ := C_d ^ Nat.clog 2 ⌈α * M_V⌉₊
  have hMV_ge : 1 ≤ M_V := by dsimp [M_V]; nlinarith [h.isQuasiMetric.one_le]
  have hC4M_ge : 1 ≤ C_4M := one_le_pow₀ h.one_le_C
  have hCV_nn : 0 ≤ C_V := zero_le_one.trans (one_le_pow₀ h.one_le_C)
  have : 0 ≤ C_4M := zero_le_one.trans hC4M_ge
  have hCαM_nn : 0 ≤ C_αM := zero_le_one.trans (one_le_pow₀ h.one_le_C)
  let α_CZ : ℝ := t / (‖T‖ + B); have hα_pos : 0 < α_CZ := div_pos ht hTB_pos
  have ht_eq : t = (‖T‖ + B) * α_CZ := by dsimp [α_CZ]; field_simp
  let Ω : Set X := {x | ENNReal.ofReal α_CZ < qMaximalFunction d μ f x}
  have hΩ_open : IsOpen Ω := isOpen_setOf_lt_qMaximalFunction h.isOpen_qball f _
  by_cases hΩ_univ : Ω = univ
  · have hCw_ge : C_V ≤ weakOneOneConst K C_d α := by
      rw [weakOneOneConst_def]
      nlinarith [one_le_pow₀ h.one_le_C (n := Nat.clog 2 ⌈α * M_V⌉₊),
        one_le_pow₀ h.one_le_C (n := Nat.clog 2 ⌈M_V⌉₊)]
    exact ((show ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖(T (hf2.toLp f)) x‖ₑ} ≤
        ENNReal.ofReal (‖T‖ + B) * (ENNReal.ofReal α_CZ * μ Ω) by
      rw [ht_eq, ENNReal.ofReal_mul hTB_pos.le, mul_assoc, hΩ_univ]
      exact mul_le_mul_right (mul_le_mul_right (measure_mono (subset_univ _)) _) _).trans
      ((mul_le_mul_right (mul_measure_lt_qMaximalFunction_le h f _) _).trans_eq (by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hTB_pos.le, mul_comm (‖T‖ + B)]))).trans (by gcongr)
  obtain ⟨R₀, hR₀, hsupp_f⟩ : ∃ R₀ > 0, ∀ y, y ∉ qball d x₀ R₀ → f y = 0 := by
    obtain ⟨s, hs⟩ := hf_supp.isCompact.elim_finite_subcover (fun n : ℕ ↦ qball d x₀ (n + 1 : ℝ))
      (fun n ↦ h.isOpen_qball x₀ (n + 1 : ℝ))
      (fun y _ ↦ mem_iUnion.mpr ⟨⌊d x₀ y⌋₊, mem_qball.mpr (Nat.lt_floor_add_one _)⟩)
    refine ⟨((s.sup id : ℕ) : ℝ) + 1, by positivity, fun y hy ↦ by_contra fun hfy ↦ ?_⟩
    obtain ⟨n, hn, hyn⟩ := mem_iUnion₂.mp (hs (subset_tsupport f hfy))
    exact hy (qball_mono (by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := id) hn) 1) hyn)
  obtain ⟨R_Ω, _, hΩ_bdd⟩ := bounded_superlevel_of_bounded_support h hf1 hR₀ hsupp_f hα_pos
  obtain ⟨J, _, r', φ, Eset, hφ, hdisj_B', hr'_pos, hE_meas, hB'_sub_E, hE_sub_B, hE_disj,
    hE_union, hex_compl⟩ :=
    exists_whitney_cz_partition h hΩ_open (nonempty_compl.mpr hΩ_univ) hΩ_bdd
  let rB (i : J) := M_V * r' i.val
  have hrB_pos : ∀ i : J, 0 < rB i := fun i ↦ mul_pos (by linarith) (hr'_pos i)
  have hE_pos : ∀ i : J, 0 < μ (Eset i) :=
    fun i ↦ (h.measure_qball_pos i.val.val (hr'_pos i)).trans_le (measure_mono (hB'_sub_E i))
  have hE_lt_top : ∀ i : J, μ (Eset i) < ⊤ :=
    fun i ↦ (measure_mono (hE_sub_B i)).trans_lt (h.measure_qball_lt_top i.val.val (hrB_pos i))
  let m (i : J) : E := (μ (Eset i)).toReal⁻¹ • ∫ y in Eset i, f y ∂μ
  have hm_enorm_le : ∀ i : J, μ (Eset i) * ‖m i‖ₑ ≤ ∫⁻ y in Eset i, ‖f y‖ₑ ∂μ := fun i ↦
    (show μ (Eset i) * ‖m i‖ₑ = ‖∫ y in Eset i, f y ∂μ‖ₑ by
      rw [← ENNReal.ofReal_toReal (hE_lt_top i).ne, eNorm_smul, Real.eNorm_eq_ofReal_abs,
        ← mul_assoc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
        mul_inv_cancel₀ (ENNReal.toReal_pos (hE_pos i).ne' (hE_lt_top i).ne).ne',
        ENNReal.ofReal_one, one_mul]).le.trans (eNorm_integral_le_lintegral_eNorm _)
  have hm_bound : ∀ i : J, ‖m i‖ₑ ≤ ENNReal.ofReal (C_4M * α_CZ) := fun i ↦ by
    obtain ⟨z, hzΩc, hzq⟩ := hex_compl i
    have h4 : 4 * M_V * r' i.val = 4 * rB i := by dsimp [rB]; ring
    have havg := (setLAverage_le_qMaximalFunction f (by linarith [hrB_pos i]) (h4 ▸ hzq)).trans
      (not_lt.mp hzΩc)
    rw [setLAverage_eq] at havg
    have hmul := (ENNReal.div_le_iff_le_mul (.inr ENNReal.ofReal_ne_top)
      (.inl (h.measure_qball_lt_top i.val.val (by linarith [hrB_pos i])).ne)).mp havg
    refine (ENNReal.mul_le_mul_iff_right (hE_pos i).ne' (hE_lt_top i).ne).mp
      (((hm_enorm_le i).trans (lintegral_mono_set
        ((hE_sub_B i).trans (qball_mono (by linarith [hrB_pos i]))))).trans (hmul.trans ?_))
    rw [← h4]
    refine (mul_le_mul_right (h.measure_qball_mul_le i.val.val (hr'_pos i) (4 * M_V)) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hα_pos.le, mul_comm α_CZ C_4M, mul_comm (μ _)]
    exact mul_le_mul_right (measure_mono (hB'_sub_E i)) _
  let F_fin (N : ℕ) : Finset J :=
    (Set.Finite.preimage hφ.injOn (Finset.range N).finite_toSet).toFinset
  have hmemF : ∀ (i : J) (N : ℕ), φ i < N → i ∈ F_fin N := fun i N hlt ↦ by
    simpa only [F_fin, Set.Finite.mem_toFinset, mem_preimage, Finset.mem_coe, Finset.mem_range]
  have hnot_E : ∀ {i j : J} {x : X}, x ∈ Eset i → j ≠ i → x ∉ Eset j :=
    fun hxi hji hxj ↦ Set.disjoint_left.mp (hE_disj hji) hxj hxi
  have hnot_Ω : ∀ {x : X} (j : J), x ∉ Ω → x ∉ Eset j :=
    fun j hx hxj ↦ hx (hE_union ▸ mem_iUnion.mpr ⟨j, hxj⟩)
  have hsum_E : ∀ (u : J → X → E) {i : J} {x : X}, x ∈ Eset i → ∀ {N}, i ∈ F_fin N →
      ∑ j ∈ F_fin N, (Eset j).indicator (u j) x = u i x := fun u {i _} hxi {_} hiN ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem (hnot_E hxi hji) _)
      (fun hn ↦ absurd hiN hn), indicator_of_mem hxi]
  have hsum_0 : ∀ (u : J → X → E) {x : X}, x ∉ Ω → ∀ N,
      ∑ j ∈ F_fin N, (Eset j).indicator (u j) x = 0 :=
    fun _ {_} hx _ ↦ Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hnot_Ω j hx) _
  let g (x : X) : E := Ωᶜ.indicator f x + ∑' i : J, (Eset i).indicator (fun _ ↦ m i) x
  have hg_compl : ∀ x ∈ Ωᶜ, g x = f x := fun x hx ↦ by
    simp [g, hx, fun i ↦ indicator_of_notMem (hnot_Ω i hx) (fun _ ↦ m i)]
  have hg_E : ∀ i : J, ∀ x ∈ Eset i, g x = m i := fun i x hx ↦ by
    have hts : ∑' j : J, (Eset j).indicator (fun _ ↦ m j) x = m i :=
      (tsum_eq_single i fun j hji ↦ indicator_of_notMem (hnot_E hx hji) _).trans (by simp [hx])
    simp [g, hE_union ▸ mem_iUnion.mpr ⟨i, hx⟩, hts]
  have hg_meas : StronglyMeasurable g :=
    (hf_cont.stronglyMeasurable.indicator hΩ_open.measurableSet.compl).add <|
      stronglyMeasurable_of_tendsto atTop
        (f := fun N ↦ ∑ i ∈ F_fin N, (Eset i).indicator (fun _ ↦ m i))
        (fun _ ↦ Finset.stronglyMeasurable_sum _ fun i _ ↦
          stronglyMeasurable_const.indicator (hE_meas i))
        (tendsto_pi_nhds.mpr fun x ↦ by
          by_cases hx : x ∈ Ω
          · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hE_union.symm ▸ hx)
            have hts : ∑' j : J, (Eset j).indicator (fun _ ↦ m j) x = m i :=
              (tsum_eq_single i fun j hji ↦ indicator_of_notMem (hnot_E hxi hji) _).trans
                (by simp [hxi])
            rw [hts]; exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨φ i + 1, fun N hN ↦ by
              simpa only [Finset.sum_apply] using
                (hsum_E (fun j _ ↦ m j) hxi (hmemF i N (by omega))).symm⟩)
          · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun N _ ↦ by
              simp [fun j ↦ indicator_of_notMem (hnot_Ω j hx) (fun _ ↦ m j)]⟩))
  have hg_L1 : ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [← lintegral_add_compl _ hΩ_open.measurableSet,
      ← lintegral_add_compl (fun x ↦ ‖f x‖ₑ) hΩ_open.measurableSet]
    refine add_le_add ?_ (le_of_eq (setLIntegral_congr_fun hΩ_open.measurableSet.compl fun x hx ↦
      congrArg eNorm (hg_compl x hx)))
    rw [← hE_union, lintegral_iUnion hE_meas hE_disj, lintegral_iUnion hE_meas hE_disj]
    exact _root_.tsum_le_tsum fun i ↦ by
      rw [setLIntegral_congr_fun (hE_meas i) fun x hx ↦ congrArg eNorm (hg_E i x hx),
        setLIntegral_const, mul_comm]; exact hm_enorm_le i
  have hg_L2 : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (C_4M * α_CZ) * ∫⁻ x, ‖f x‖ₑ ∂μ :=
    ((lintegral_mono fun x ↦ by
      rw [ENNReal.rpow_two, sq]; refine mul_le_mul_left ?_ _
      by_cases hx : x ∈ Ω
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hE_union.symm ▸ hx); rw [hg_E i x hxi]; exact hm_bound i
      · rw [hg_compl x hx]
        exact ((enorm_le_qMaximalFunction_of_continuous h hf_cont x).trans (not_lt.mp hx)).trans
          (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hα_pos.le hC4M_ge))).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans (mul_le_mul_right hg_L1 _)
  have hg2 : MemLp g 2 μ := (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hg_meas.aestronglyMeasurable).mpr <| by
    rw [ENNReal.toReal_ofNat]
    exact hg_L2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf1.2)
  have hgood_weak : ENNReal.ofReal t * μ {x | ENNReal.ofReal (t / 2) < ‖(T (hg2.toLp g)) x‖ₑ} ≤
      ENNReal.ofReal (4 * C_4M * (‖T‖ + B)) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    have hg_Lp : ∫⁻ x, ‖(hg2.toLp g) x‖ₑ ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal (C_4M * α_CZ) * ∫⁻ x, ‖f x‖ₑ ∂μ :=
      (lintegral_congr_ae (hg2.coeFn_toLp.mono fun x hx ↦ by simp [hx])).le.trans hg_L2
    have hconst : t * (‖T‖ ^ 2 / (t / 2) ^ 2) * (C_4M * α_CZ) ≤ 4 * C_4M * (‖T‖ + B) :=
      (show t * (‖T‖ ^ 2 / (t / 2) ^ 2) * (C_4M * α_CZ) = 4 * C_4M * (‖T‖ ^ 2 / (‖T‖ + B)) by
        rw [ht_eq]; field_simp; ring).le.trans <| mul_le_mul_of_nonneg_left
          ((div_le_iff₀ hTB_pos).mpr (by nlinarith [norm_nonneg T, hH.2.1])) (by positivity)
    exact (mul_le_mul_right ((chebyshev_apply_sq_le T (hg2.toLp g) (half_pos ht)).trans
      (mul_le_mul_right hg_Lp _)) _).trans <| by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ht.le,
          ← ENNReal.ofReal_mul (by positivity)]; gcongr
  let b (x : X) : E := f x - g x; have hb2 : MemLp b 2 μ := hf2.sub hg2
  let bi (i : J) (x : X) : E := (Eset i).indicator (fun y ↦ f y - m i) x
  have hbi_meas : ∀ i : J, StronglyMeasurable (bi i) :=
    fun i ↦ (hf_cont.stronglyMeasurable.sub stronglyMeasurable_const).indicator (hE_meas i)
  have hbi_L1 : ∀ i : J, ∫⁻ y, ‖bi i y‖ₑ ∂μ ≤ 2 * ∫⁻ y in Eset i, ‖f y‖ₑ ∂μ := fun i ↦ by
    rw [show ∫⁻ y, ‖bi i y‖ₑ ∂μ = ∫⁻ y in Eset i, ‖f y - m i‖ₑ ∂μ by
      rw [← lintegral_indicator (hE_meas i)]
      exact lintegral_congr fun y ↦ by by_cases hy : y ∈ Eset i <;> simp [bi, hy]]
    exact (((lintegral_mono fun _ ↦ eNorm_sub_le).trans_eq
      (by rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm])).trans
      (add_le_add le_rfl (hm_enorm_le i))).trans_eq (two_mul _).symm
  have hbi1 : ∀ i : J, Integrable (bi i) μ := fun i ↦ ⟨(hbi_meas i).aestronglyMeasurable,
    (hbi_L1 i).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      ((setLIntegral_le_lintegral _ _).trans_lt hf1.2))⟩
  have hbi2 : ∀ i : J, MemLp (bi i) 2 μ := fun i ↦ MemLp.mono hb2 (hbi_meas i).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Eset i <;> simp [bi, b, hx, hg_E i])
  have hS_tendsto :
      Tendsto (fun N ↦ ∑ i ∈ F_fin N, (hbi2 i).toLp (bi i)) atTop (𝓝 (hb2.toLp b)) := by
    refine tendsto_Lp_two_of_dominated (g := fun N x ↦ ∑ i ∈ F_fin N, bi i x) (h := b)
      (fun N ↦ by simpa only [← Finset.sum_apply] using
        Finset.stronglyMeasurable_sum (F_fin N) fun i _ ↦ hbi_meas i)
      (hf_cont.stronglyMeasurable.sub hg_meas) (fun N ↦ ?_) hb2.coeFn_toLp (fun N x ↦ ?_) fun x ↦ ?_
    · filter_upwards [coeFn_finset_sum (F_fin N) (fun i ↦ (hbi2 i).toLp (bi i)),
        ae_all_iff.mpr fun i : J ↦ (hbi2 i).coeFn_toLp] with x hsum hall
      rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ hall i
    · by_cases hx : x ∈ Ω
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hE_union.symm ▸ hx)
        by_cases hiN : i ∈ F_fin N
        · rw [hsum_E (fun j y ↦ f y - m j) hxi hiN]; simp [b, hg_E i x hxi]
        · rw [Finset.sum_eq_zero fun j hj ↦
            indicator_of_notMem (hnot_E hxi fun heq ↦ hiN (heq ▸ hj)) _, sub_zero]
      · rw [hsum_0 (fun j y ↦ f y - m j) hx N, sub_zero]
    · by_cases hx : x ∈ Ω
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hE_union.symm ▸ hx)
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨φ i + 1, fun N hN ↦ by
          dsimp only; rw [hsum_E (fun j y ↦ f y - m j) hxi (hmemF i N (by omega))]
          simp [b, hg_E i x hxi]⟩)
      · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun N _ ↦ by
          dsimp only; rw [hsum_0 (fun j y ↦ f y - m j) hx N]; simp [b, hg_compl x hx]⟩)
  let Ωstar : Set X := ⋃ i : J, qball d i.val.val (α * rB i)
  have hΩstar_weak : ENNReal.ofReal t * μ Ωstar ≤
      ENNReal.ofReal (C_αM * C_V * (‖T‖ + B)) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    have hμstar : μ Ωstar ≤ ENNReal.ofReal C_αM * μ Ω :=
      calc μ Ωstar ≤ ∑' i : J, μ (qball d i.val.val (α * rB i)) := measure_iUnion_le _
        _ ≤ ∑' i : J, ENNReal.ofReal C_αM * μ (qball d i.val.val (r' i.val)) :=
          _root_.tsum_le_tsum fun i ↦ by
            rw [show α * rB i = (α * M_V) * r' i.val by dsimp [rB]; ring]
            exact h.measure_qball_mul_le i.val.val (hr'_pos i) (α * M_V)
        _ = ENNReal.ofReal C_αM * μ (⋃ i : J, qball d i.val.val (r' i.val)) := by
          rw [ENNReal.tsum_mul_left,
            measure_iUnion hdisj_B' fun _ ↦ (h.isOpen_qball _ _).measurableSet]
        _ ≤ ENNReal.ofReal C_αM * μ Ω := mul_le_mul_right (measure_mono
          (iUnion_subset fun i ↦ (hB'_sub_E i).trans (hE_union ▸ subset_iUnion Eset i))) _
    have h1 : ENNReal.ofReal t * μ Ωstar ≤
        ENNReal.ofReal (C_αM * (‖T‖ + B)) * (ENNReal.ofReal α_CZ * μ Ω) :=
      (mul_le_mul_right hμstar _).trans_eq (by
        rw [ht_eq, ENNReal.ofReal_mul hTB_pos.le, ENNReal.ofReal_mul hCαM_nn]; ring)
    exact h1.trans ((mul_le_mul_right (mul_measure_lt_qMaximalFunction_le h f _) _).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hCαM_nn hTB_pos.le)]; congr 2; ring))
  have hbad_off : ENNReal.ofReal t *
      μ ({x | ENNReal.ofReal (t / 2) < ‖(T (hb2.toLp b)) x‖ₑ} ∩ Ωstarᶜ) ≤
      ENNReal.ofReal (4 * (‖T‖ + B)) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    have hTb_tsum : ∀ᵐ x ∂μ, ‖(T (hb2.toLp b)) x‖ₑ ≤ ∑' i : J, ‖(T ((hbi2 i).toLp (bi i))) x‖ₑ :=
      ae_enorm_le_tsum_of_tendsto_Lp <| by
        simpa only [Function.comp_def, map_sum] using (T.continuous.tendsto _).comp hS_tendsto
    have hint_bad : ∫⁻ x in Ωstarᶜ, ‖(T (hb2.toLp b)) x‖ₑ ∂μ ≤
        ENNReal.ofReal (2 * B) * ∫⁻ y, ‖f y‖ₑ ∂μ :=
      calc ∫⁻ x in Ωstarᶜ, ‖(T (hb2.toLp b)) x‖ₑ ∂μ
        _ ≤ ∑' i : J, ∫⁻ x in Ωstarᶜ, ‖(T ((hbi2 i).toLp (bi i))) x‖ₑ ∂μ :=
          (lintegral_mono_ae (ae_restrict_of_ae hTb_tsum)).trans_eq
            (lintegral_tsum fun _ ↦ (Lp.aestronglyMeasurable _).eNorm.restrict)
        _ ≤ ∑' i : J, ENNReal.ofReal (2 * B) * ∫⁻ y in Eset i, ‖f y‖ₑ ∂μ :=
          _root_.tsum_le_tsum fun i ↦ by
            have hsub_i : Ωstarᶜ ⊆ {x | α * rB i ≤ d x i.val.val} := fun x hx ↦ by
              have hn : x ∉ qball d i.val.val (α * rB i) := fun hm ↦ hx (mem_iUnion.mpr ⟨i, hm⟩)
              simpa only [mem_ofPred_eq, mem_qball, h.isQuasiMetric.symm x i.val.val,
                not_lt] using hn
            have hmean_i : ∫ y, bi i y ∂μ = 0 := by
              rw [integral_indicator (hE_meas i), integral_sub hf1.integrableOn
                (integrableOn_const (hE_lt_top i).ne), setIntegral_const, Measure.real, smul_smul,
                mul_inv_cancel₀ (ENNReal.toReal_pos (hE_pos i).ne' (hE_lt_top i).ne).ne',
                one_smul, sub_self]
            exact (((lintegral_mono_set hsub_i).trans (setLIntegral_bad_piece_le h hK hH (hbi1 i)
              (hbi2 i) (hrB_pos i) (fun y hy ↦ indicator_of_notMem (fun hyE ↦ hy (hE_sub_B i hyE))
                _) hmean_i)).trans (mul_le_mul_right (hbi_L1 i) _)).trans_eq
                (by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring)
        _ ≤ ENNReal.ofReal (2 * B) * ∫⁻ y, ‖f y‖ₑ ∂μ := by
          rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hE_meas hE_disj]
          exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    have hmarkov : ENNReal.ofReal (t / 2) *
        μ ({x | ENNReal.ofReal (t / 2) < ‖(T (hb2.toLp b)) x‖ₑ} ∩ Ωstarᶜ) ≤
        ∫⁻ x in Ωstarᶜ, ‖(T (hb2.toLp b)) x‖ₑ ∂μ := by
      rw [← Measure.restrict_apply'
        (MeasurableSet.iUnion fun _ ↦ (h.isOpen_qball _ _).measurableSet).compl]
      exact (mul_le_mul_right (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt))
        _).trans (mul_meas_ge_le_lintegral₀ (Lp.aestronglyMeasurable _).eNorm.restrict _)
    have h2B : (2 : ℝ≥0∞) * ENNReal.ofReal (2 * B) ≤ ENNReal.ofReal (4 * (‖T‖ + B)) :=
      calc (2 : ℝ≥0∞) * ENNReal.ofReal (2 * B)
        _ = ENNReal.ofReal (2 * (2 * B)) := by rw [ENNReal.ofReal_mul (by norm_num)]; simp
        _ ≤ ENNReal.ofReal (4 * (‖T‖ + B)) := ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg T])
    rw [show ENNReal.ofReal t = 2 * ENNReal.ofReal (t / 2) by
      rw [show t = 2 * (t / 2) by ring, ENNReal.ofReal_mul (by norm_num)]; simp, mul_assoc]
    exact ((mul_le_mul_right (hmarkov.trans hint_bad) 2).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_left h2B _)
  have hTf_eq : T (hf2.toLp f) = T (hg2.toLp g) + T (hb2.toLp b) := by
    rw [← map_add]; congr 1; refine Lp.ext ?_
    filter_upwards [hf2.coeFn_toLp, Lp.coeFn_add (hg2.toLp g) (hb2.toLp b), hg2.coeFn_toLp,
      hb2.coeFn_toLp] with x hfx hadd hgx hbx
    rw [hfx, hadd, Pi.add_apply, hgx, hbx]; simp [b]
  have hsub_ae : {x | ENNReal.ofReal t < ‖(T (hf2.toLp f)) x‖ₑ} ≤ᵐ[μ]
      Ωstar ∪ {x | ENNReal.ofReal (t / 2) < ‖(T (hg2.toLp g)) x‖ₑ} ∪
        ({x | ENNReal.ofReal (t / 2) < ‖(T (hb2.toLp b)) x‖ₑ} ∩ Ωstarᶜ) :=
    (ae_lt_add_subset_union hTf_eq (half_pos ht).le (half_pos ht).le (add_halves t)).mono
      fun x hx hlt ↦ by
        by_cases hxs : x ∈ Ωstar
        · exact Or.inl (Or.inl hxs)
        · exact (hx hlt).elim (fun h1 ↦ Or.inl (Or.inr h1)) (fun h2 ↦ Or.inr ⟨h2, hxs⟩)
  exact ((mul_le_mul_right ((measure_mono_ae hsub_ae).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))) _).trans_eq (by ring)).trans <|
      (add_le_add (add_le_add hΩstar_weak hgood_weak) hbad_off).trans_eq (by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), weakOneOneConst_def]
        congr 2; ring)
end CZHelpers

section WeakOneOneMain
variable {X E F : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
private lemma exists_continuous_compactSupport_approx {d : X → X → ℝ} {K C_d : ℝ} {μ : Measure X}
    (h : IsDoublingQuasiMetricMeasure d K μ C_d) (f : Lp E 2 μ) (hf1 : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → E, Continuous g ∧ HasCompactSupport g ∧ Integrable g μ ∧ MemLp g 2 μ ∧
      ∫⁻ x, ‖f x - g x‖ₑ ∂μ ≤ ENNReal.ofReal ε ∧
      ∫⁻ x, ‖f x - g x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ε := by
  have : IsLocallyFiniteMeasure μ := h.isLocallyFiniteMeasure
  have : Measure.Regular μ := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have hf_sm : StronglyMeasurable f := Lp.stronglyMeasurable f
  let S (M : ℕ) : Set X := {y | ‖f y‖ ≤ (M + 1 : ℝ)}
  have hS : ∀ M, MeasurableSet (S M) :=
    fun _ ↦ measurableSet_le hf_sm.norm.measurable measurable_const
  let fM (M : ℕ) : X → E := (S M).indicator f
  have hfM_sm : ∀ M, StronglyMeasurable (fM M) := fun M ↦ hf_sm.indicator (hS M)
  have hconv : ∀ (q : ℝ), 0 < q → ∫⁻ x, ‖f x‖ₑ ^ q ∂μ ≠ ⊤ →
      Tendsto (fun M ↦ ∫⁻ x, ‖f x - fM M x‖ₑ ^ q ∂μ) atTop (𝓝 0) := fun q hq hne ↦ by
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
      (F := fun M x ↦ ‖f x - fM M x‖ₑ ^ q) (f := fun _ ↦ (0 : ℝ≥0∞)) (fun x ↦ ‖f x‖ₑ ^ q)
      (fun M ↦ (hf_sm.sub (hfM_sm M)).eNorm.pow_const q)
      (fun M ↦ ae_of_all _ fun x ↦
        ENNReal.rpow_le_rpow (by by_cases hx : x ∈ S M <;> simp [fM, hx]) hq.le) hne
      (ae_of_all _ fun x ↦ let ⟨N, hN⟩ := exists_nat_ge ‖f x‖
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hM ↦ by
          have hx : x ∈ S M := hN.trans (by exact_mod_cast Nat.le_succ_of_le hM)
          simp [fM, hx, ENNReal.zero_rpow_of_pos hq]⟩))
  obtain ⟨M, hM1, hM2⟩ :=
    (((by simpa only [ENNReal.rpow_one] using hconv 1 one_pos (by simpa using hf1.2.ne) :
        Tendsto (fun M ↦ ∫⁻ x, ‖f x - fM M x‖ₑ ∂μ) atTop (𝓝 0)).eventually
        (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).and
      ((hconv 2 zero_lt_two (by
          rw [lintegral_sq_enorm_eq_eLpNorm_sq hf_sm.aestronglyMeasurable]
          exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top f)).ne)).eventually
        (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4))))).exists
  set R : ℝ := (M : ℝ) + 1; have hR_pos : 0 < R := by positivity
  have hfM_bdd : ∀ x, ‖fM M x‖ ≤ R := fun x ↦ by
    by_cases hx : x ∈ S M
    · simp only [fM, indicator_of_mem hx]; exact hx
    · simp [fM, hx, hR_pos.le]
  set η : ℝ := min (ε / 4) (ε / (16 * R))
  obtain ⟨g₀, hg₀_supp, hg₀_L1, hg₀_cont, _⟩ :=
    (hf1.indicator (hS M)).exists_hasCompactSupport_lintegral_sub_le
      (ENNReal.ofReal_pos.mpr (lt_min (by positivity) (by positivity) : 0 < η)).ne'
  let g (x : X) : E := (R / max R ‖g₀ x‖) • g₀ x
  have hg_cont : Continuous g := (continuous_const.div (continuous_const.max hg₀_cont.norm)
    fun x ↦ (lt_max_of_lt_left hR_pos : 0 < max R ‖g₀ x‖).ne').smul hg₀_cont
  have hg_supp : HasCompactSupport g := hg₀_supp.mono fun x hx h0 ↦ hx (by simp [g, h0])
  have hg_bdd : ∀ x, ‖g x‖ ≤ R := fun x ↦ by
    have hd : 0 < max R ‖g₀ x‖ := lt_max_of_lt_left hR_pos
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hd.le), div_mul_eq_mul_div,
      div_le_iff₀ hd]; exact mul_le_mul_of_nonneg_left (le_max_right R ‖g₀ x‖) hR_pos.le
  have hclip : ∀ x, ‖fM M x - g x‖ ≤ 2 * ‖fM M x - g₀ x‖ := fun x ↦ by
    by_cases hle : ‖g₀ x‖ ≤ R
    · rw [show g x = g₀ x by simp [g, max_eq_left hle, div_self hR_pos.ne']]
      linarith [norm_nonneg (fM M x - g₀ x)]
    · push Not at hle
      have hdiff : ‖g₀ x - g x‖ ≤ ‖fM M x - g₀ x‖ := by
        rw [show g₀ x - g x = (1 - R / ‖g₀ x‖) • g₀ x by simp [g, max_eq_right hle.le, sub_smul],
          norm_smul, Real.norm_of_nonneg
            (sub_nonneg.mpr ((div_le_one (hR_pos.trans hle)).mpr hle.le)),
          sub_mul, one_mul, div_mul_cancel₀ R (hR_pos.trans hle).ne']
        exact (sub_le_sub_left (hfM_bdd x) _).trans
          ((norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _))
      have := norm_add_le (fM M x - g₀ x) (g₀ x - g x); rw [sub_add_sub_cancel] at this; linarith
  have hL1_clip : ∫⁻ x, ‖fM M x - g x‖ₑ ∂μ ≤ ENNReal.ofReal (ε / 2) :=
    (((lintegral_mono (g := fun x ↦ ENNReal.ofReal 2 * ‖fM M x - g₀ x‖ₑ) fun x ↦ by
      dsimp only; rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hclip x)).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans (mul_le_mul_right hg₀_L1 _)).trans
      (by rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left (ε / 4) (ε / (16 * R))]))
  have hL2_clip : ∫⁻ x, ‖fM M x - g x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (ε / 4) :=
    (((lintegral_mono (g := fun x ↦ ENNReal.ofReal (4 * R) * ‖fM M x - g₀ x‖ₑ) fun x ↦ by
      dsimp only; rw [ENNReal.rpow_two, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        have : ‖fM M x - g x‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hfM_bdd x, hg_bdd x])
        nlinarith [hclip x, norm_nonneg (fM M x - g x)])).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans (mul_le_mul_right hg₀_L1 _)).trans
      (by rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (min_le_right _ _)
            (by positivity)).trans_eq (by field_simp; ring)))
  refine ⟨g, hg_cont, hg_supp, hg_cont.integrable_of_hasCompactSupport hg_supp,
    hg_cont.memLp_of_hasCompactSupport hg_supp,
    (((lintegral_mono (g := fun x ↦ ‖(f - fM M) x‖ₑ + ‖fM M x - g x‖ₑ) fun x ↦ by
      simpa only [Pi.sub_apply, sub_add_sub_cancel] using
        eNorm_add_le (f x - fM M x) (fM M x - g x)).trans_eq
      (lintegral_add_left (hf_sm.sub (hfM_sm M)).eNorm _)).trans
      (add_le_add hM1.le hL1_clip)).trans_eq
      (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]), ?_⟩
  have hsum : ∫⁻ x, ‖f x - g x‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal 2 * ∫⁻ x, ‖f x - fM M x‖ₑ ^ (2 : ℝ) ∂μ +
        ENNReal.ofReal 2 * ∫⁻ x, ‖fM M x - g x‖ₑ ^ (2 : ℝ) ∂μ :=
    (lintegral_mono (g := fun x ↦ ENNReal.ofReal 2 * ‖(f - fM M) x‖ₑ ^ (2 : ℝ) +
        ENNReal.ofReal 2 * ‖fM M x - g x‖ₑ ^ (2 : ℝ)) fun x ↦ by
      simp only [Pi.sub_apply, ENNReal.rpow_two, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : ‖f x - g x‖ ≤ ‖f x - fM M x‖ + ‖fM M x - g x‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (f x - fM M x) (fM M x - g x)
      nlinarith [sq_nonneg (‖f x - fM M x‖ - ‖fM M x - g x‖), norm_nonneg (f x - g x)]).trans_eq
    (by rw [lintegral_add_left (((hf_sm.sub (hfM_sm M)).eNorm.pow_const _).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl)
  exact (hsum.trans (add_le_add (mul_le_mul_right hM2.le _) (mul_le_mul_right hL2_clip _))).trans_eq
    (by rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring)
variable [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
/-- **Calderón–Zygmund weak-type `(1, 1)` theorem** on a locally compact second-countable doubling
quasi-metric measure space. -/
theorem weakOneOne_of_quasiHormander {d : X → X → ℝ} {K C_d α B : ℝ} {μ : Measure X}
    (h : IsDoublingQuasiMetricMeasure d K μ C_d)
    {T : Lp E 2 μ →L[ℂ] Lp F 2 μ} {K_op : X → X → E →L[ℂ] F}
    (hK : HasOffSupportKernel d μ α T K_op) (hH : SatisfiesQuasiHormander d μ α B K_op)
    (f : Lp E 2 μ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖(T f) x‖ₑ} ≤
      ENNReal.ofReal (weakOneOneConst K C_d α * (‖T‖ + B)) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  by_cases hTB_zero : ‖T‖ + B = 0
  · have hT0 : T = 0 := norm_eq_zero.mp (le_antisymm (by linarith [hH.2.1]) (norm_nonneg T))
    rw [measure_mono_null (t := {x | (T f) x ≠ 0}) (fun _ hx h0 ↦ by simp [h0] at hx)
      (ae_iff.mp ((Lp.coeFn_zero F 2 μ).mono fun _ hx ↦ by simpa [hT0] using hx)), mul_zero]
    exact zero_le
  have hTB_pos : 0 < ‖T‖ + B :=
    lt_of_le_of_ne (add_nonneg (norm_nonneg T) hH.2.1) (Ne.symm hTB_zero)
  set Cw : ℝ := weakOneOneConst K C_d α * (‖T‖ + B)
  have hCw_pos : 0 < Cw := mul_pos (weakOneOneConst_pos (zero_le_one.trans h.one_le_C)) hTB_pos
  by_cases hf_int : ∫⁻ x, ‖f x‖ₑ ∂μ = ⊤
  · rw [hf_int, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCw_pos).ne']; exact le_top
  have hf1 : Integrable f μ := ⟨Lp.aestronglyMeasurable f, lt_top_iff_ne_top.mpr hf_int⟩
  have hδ : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ENNReal.ofReal ((1 - δ) * t) * μ {x | ENNReal.ofReal t < ‖(T f) x‖ₑ} ≤
        ENNReal.ofReal Cw * ∫⁻ x, ‖f x‖ₑ ∂μ := fun δ hδ0 hδ1 ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    have : 0 < (η : ℝ) := NNReal.coe_pos.mpr hη; have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    set ε : ℝ := min ((η : ℝ) / (2 * Cw))
      ((η : ℝ) * (δ * t) ^ 2 / (2 * (1 - δ) * t * (‖T‖ + 1) ^ 2))
    obtain ⟨g, hg_cont, hg_supp, hg1, hg2, hL1, hL2⟩ :=
      exists_continuous_compactSupport_approx h f hf1
        (lt_min (by positivity) (by positivity) : 0 < ε)
    have hTf : T f = T (hg2.toLp g) + T (f - hg2.toLp g) := by rw [← map_add, add_sub_cancel]
    have hη2 : (η : ℝ≥0∞) / 2 = ENNReal.ofReal ((η : ℝ) / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hg_term : ENNReal.ofReal ((1 - δ) * t) *
        μ {x | ENNReal.ofReal ((1 - δ) * t) < ‖(T (hg2.toLp g)) x‖ₑ} ≤
        ENNReal.ofReal Cw * ∫⁻ x, ‖f x‖ₑ ∂μ + (η : ℝ≥0∞) / 2 :=
      ((weakOneOne_of_continuous_compactSupport h hK hH hg_cont hg_supp hg1 hg2
        (mul_pos h1δ ht) hTB_pos).trans (mul_le_mul_right ((lintegral_mono fun x ↦ by
          simpa only [sub_sub_cancel] using eNorm_sub_le (a := f x) (b := f x - g x)).trans <|
          (lintegral_add_left' (Lp.aestronglyMeasurable f).eNorm _).le.trans
            (add_le_add le_rfl hL1)) _)).trans (by
        rw [mul_add]; refine add_le_add le_rfl ?_
        rw [← ENNReal.ofReal_mul hCw_pos.le, hη2]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (min_le_left _ _)
          hCw_pos.le).trans_eq (by field_simp)))
    have herr_term : ENNReal.ofReal ((1 - δ) * t) *
        μ {x | ENNReal.ofReal (δ * t) < ‖(T (f - hg2.toLp g)) x‖ₑ} ≤ (η : ℝ≥0∞) / 2 := by
      have hsub_int : ∫⁻ x, ‖(f - hg2.toLp g : Lp E 2 μ) x‖ₑ ^ (2 : ℝ) ∂μ =
          ∫⁻ x, ‖f x - g x‖ₑ ^ (2 : ℝ) ∂μ := lintegral_congr_ae <| by
        filter_upwards [Lp.coeFn_sub f (hg2.toLp g), hg2.coeFn_toLp] with x hsub hgx
        simp only [hsub, Pi.sub_apply, hgx]
      refine (mul_le_mul_right ((chebyshev_apply_sq_le T _ (mul_pos hδ0 ht)).trans
        (mul_le_mul_right (hsub_int.le.trans hL2) _)) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        hη2]; refine ENNReal.ofReal_le_ofReal ?_
      have hTle : ‖T‖ ^ 2 ≤ (‖T‖ + 1) ^ 2 := by nlinarith [norm_nonneg T]
      calc (1 - δ) * t * (‖T‖ ^ 2 / (δ * t) ^ 2) * ε
        _ ≤ (1 - δ) * t * ((‖T‖ + 1) ^ 2 / (δ * t) ^ 2) *
            ((η : ℝ) * (δ * t) ^ 2 / (2 * (1 - δ) * t * (‖T‖ + 1) ^ 2)) := by
          gcongr; exact min_le_right _ _
        _ = (η : ℝ) / 2 := by field_simp
    exact ((mul_le_mul_right ((measure_mono_ae (ae_lt_add_subset_union hTf (t := t)
      (mul_pos h1δ ht).le (mul_pos hδ0 ht).le (by ring))).trans (measure_union_le _ _)) _).trans_eq
      (mul_add _ _ _)).trans ((add_le_add hg_term herr_term).trans_eq
        (by rw [add_assoc, ENNReal.add_halves]))
  have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / (n + 2)) * t) atTop (𝓝 t) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
      sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))).mul_const t
  exact le_of_tendsto (ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto t).comp h1)
    (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')) (Eventually.of_forall fun n ↦
      hδ (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith))
end WeakOneOneMain

/-! ### 4. Geometric-Mean Marcinkiewicz Interpolation, Adjoint Duality, and `Lp` Extension -/
section MarcinkiewiczAndDuality
/-- Explicit Marcinkiewicz interpolation prefactor for `1 < p < 2`. -/
@[expose] noncomputable def marcinkiewiczConst (p : ℝ) : ℝ :=
  (2 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p)
/-- Definitional unfolding of `PaperLib.CoifmanWeiss.marcinkiewiczConst`. -/
theorem marcinkiewiczConst_def (p : ℝ) :
    marcinkiewiczConst p = (2 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p) := rfl
theorem marcinkiewiczConst_pos {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) : 0 < marcinkiewiczConst p :=
  Real.rpow_pos_of_pos (add_pos (div_pos (by linarith) (sub_pos.mpr hp1))
    (div_pos (by linarith) (sub_pos.mpr hp2))) _
/-- **Exact geometric-mean Marcinkiewicz interpolation (`1 < p < 2`).** -/
theorem eLpNorm_le_geometricMean_of_weakOneOne {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {μ : Measure X} (T : Lp E 2 μ →L[ℂ] Lp F 2 μ) {A₁ A₂ p : ℝ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hT_norm : ‖T‖ ≤ A₂)
    (hweak : ∀ (g : Lp E 2 μ) (t : ℝ), 0 < t →
      ENNReal.ofReal t * μ {y | ENNReal.ofReal t < ‖(T g) y‖ₑ} ≤
        ENNReal.ofReal A₁ * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (hp1 : 1 < p) (hp2 : p < 2) (f : Lp E 2 μ) :
    eLpNorm (T f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (marcinkiewiczConst p * A₁ ^ (1 - (2 - 2 / p)) * A₂ ^ (2 - 2 / p)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  by_cases hA₂_0 : A₂ = 0
  · rw [norm_eq_zero.mp (le_antisymm (hT_norm.trans_eq hA₂_0) (norm_nonneg T)), zero_apply,
      eLpNorm_congr_ae (Lp.coeFn_zero F 2 μ), eLpNorm_zero]; exact zero_le
  by_cases hA₁_0 : A₁ = 0
  · have hae0 : (T f : X → F) =ᵐ[μ] 0 := ae_iff.mpr <| measure_mono_null
      (t := ⋃ k : ℕ, {y | ENNReal.ofReal ((k : ℝ) + 1)⁻¹ < ‖(T f) y‖ₑ})
      (fun y hy ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hy)
        mem_iUnion.mpr ⟨k, by rw [mem_ofPred_eq, ← ofReal_norm]
                              exact (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr hy)).mpr
                                (by simpa [one_div] using hk)⟩)
      (measure_iUnion_null fun k ↦ (mul_eq_zero.mp (le_antisymm
        (by simpa [hA₁_0] using hweak f ((k : ℝ) + 1)⁻¹ (by positivity)) zero_le)).resolve_left
        (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)).ne')
    rw [eLpNorm_congr_ae hae0, eLpNorm_zero]; exact zero_le
  have hA₁_pos : 0 < A₁ := lt_of_le_of_ne hA₁ (Ne.symm hA₁_0)
  have hA₂_pos : 0 < A₂ := lt_of_le_of_ne hA₂ (Ne.symm hA₂_0)
  set c : ℝ := A₁ / A₂ ^ 2; have hc_pos : 0 < c := by positivity
  have hdist : ∀ t : ℝ, 0 < t →
      μ {y | ENNReal.ofReal t < ‖(T f) y‖ₑ} ≤
        ENNReal.ofReal (2 * A₁) * ENNReal.ofReal (t ^ (-1 : ℝ)) *
            ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ) ∂μ +
          ENNReal.ofReal (4 * A₂ ^ 2) * ENNReal.ofReal (t ^ (-2 : ℝ)) *
            ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (c * t)}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := fun t ht ↦ by
    set S : Set X := {x | ENNReal.ofReal (c * t) < ‖f x‖ₑ}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (Lp.stronglyMeasurable f).eNorm
    have hm₁ := (Lp.memLp f).indicator hS.nullMeasurableSet
    have hm₂ := (Lp.memLp f).indicator hS.compl.nullMeasurableSet
    set f₁ := hm₁.toLp (S.indicator f); set f₂ := hm₂.toLp (Sᶜ.indicator f)
    have hTf : T f = T f₁ + T f₂ := by
      rw [← map_add]; congr 1; refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add f₁ f₂, hm₁.coeFn_toLp, hm₂.coeFn_toLp] with x ha h₁ h₂
      rw [ha, Pi.add_apply, h₁, h₂, indicator_self_add_compl_apply]
    have h₁ : μ {y | ENNReal.ofReal (t / 2) < ‖(T f₁) y‖ₑ} ≤
        ENNReal.ofReal (2 * A₁) * ENNReal.ofReal (t ^ (-1 : ℝ)) *
          ∫⁻ x in S, ‖f x‖ₑ ^ (1 : ℝ) ∂μ := by
      have hint1 : ∫⁻ x, ‖f₁ x‖ₑ ∂μ = ∫⁻ x in S, ‖f x‖ₑ ^ (1 : ℝ) ∂μ :=
        (show ∫⁻ x, ‖f₁ x‖ₑ ∂μ = ∫⁻ x, ‖S.indicator f x‖ₑ ∂μ from
          lintegral_congr_ae (hm₁.coeFn_toLp.mono fun x hx ↦ by simp [f₁, hx])).trans <| by
            rw [← lintegral_indicator hS]
            exact lintegral_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
      rw [show μ {y | ENNReal.ofReal (t / 2) < ‖(T f₁) y‖ₑ} = ENNReal.ofReal (2 * t ^ (-1 : ℝ)) *
          (ENNReal.ofReal (t / 2) * μ {y | ENNReal.ofReal (t / 2) < ‖(T f₁) y‖ₑ}) by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg_one,
          show 2 * t⁻¹ * (t / 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul]]
      exact (mul_le_mul_right (hweak f₁ (t / 2) (half_pos ht)) _).trans_eq (by
        rw [hint1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring)
    have h₂ : μ {y | ENNReal.ofReal (t / 2) < ‖(T f₂) y‖ₑ} ≤
        ENNReal.ofReal (4 * A₂ ^ 2) * ENNReal.ofReal (t ^ (-2 : ℝ)) *
          ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (c * t)}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
      have hint2 : ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) ∂μ =
          ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (c * t)}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ :=
        (show ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ‖Sᶜ.indicator f x‖ₑ ^ (2 : ℝ) ∂μ from
          lintegral_congr_ae (hm₂.coeFn_toLp.mono fun x hx ↦ by simp [f₂, hx])).trans <| by
            rw [show {x | ‖f x‖ₑ ≤ ENNReal.ofReal (c * t)} = Sᶜ by ext x; simp [S],
              ← lintegral_indicator hS.compl]
            exact lintegral_congr fun x ↦ by by_cases hx : x ∈ Sᶜ <;> simp [hx]
      refine (chebyshev_apply_sq_le T f₂ (half_pos ht)).trans ?_
      rw [hint2, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [Real.rpow_neg ht.le, Real.rpow_two,
        show ‖T‖ ^ 2 / (t / 2) ^ 2 = 4 * ‖T‖ ^ 2 * (t ^ 2)⁻¹ by field_simp; ring]
      gcongr
    exact ((measure_mono_ae (ae_lt_add_subset_union hTf (half_pos ht).le (half_pos ht).le
      (add_halves t))).trans (measure_union_le _ _)).trans (add_le_add h₁ h₂)
  have key := TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le
    (Lp.aestronglyMeasurable f).eNorm (Lp.aestronglyMeasurable (T f)).eNorm
    one_pos hp1 hp2 hc_pos hdist
  have hconst_eq :
      ENNReal.ofReal (p * c ^ (1 - p) / (p - 1)) * ENNReal.ofReal (2 * A₁) +
        ENNReal.ofReal (p * c ^ (2 - p) / (2 - p)) * ENNReal.ofReal (4 * A₂ ^ 2) =
      ENNReal.ofReal ((2 * p / (p - 1) + 4 * p / (2 - p)) * A₁ ^ (2 - p) * A₂ ^ (2 * p - 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1
    have hc1 : c ^ (1 - p) * A₁ = A₁ ^ (2 - p) * A₂ ^ (2 * p - 2) := by
      dsimp [c]; rw [Real.div_rpow hA₁_pos.le (sq_nonneg A₂), div_mul_eq_mul_div,
        ← Real.rpow_add_one hA₁_pos.ne', ← Real.rpow_natCast A₂ 2, ← Real.rpow_mul hA₂_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hA₂_pos.le]; congr 2 <;> ring
    have hc2 : c ^ (2 - p) * A₂ ^ 2 = A₁ ^ (2 - p) * A₂ ^ (2 * p - 2) := by
      dsimp [c]; rw [Real.div_rpow hA₁_pos.le (sq_nonneg A₂), div_mul_eq_mul_div,
        ← Real.rpow_natCast A₂ 2, ← Real.rpow_mul hA₂_pos.le, mul_div_assoc,
        ← Real.rpow_sub hA₂_pos]; congr 2; ring
    linear_combination (2 * p / (p - 1)) * hc1 + (4 * p / (2 - p)) * hc2
  rw [hconst_eq] at key; have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable _), eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hp0.le]
  refine ((ENNReal.rpow_le_rpow key (by positivity)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))).trans_eq ?_
  have hbase : 0 ≤ 2 * p / (p - 1) + 4 * p / (2 - p) := add_nonneg
    (div_nonneg (by linarith) (sub_pos.mpr hp1).le) (div_nonneg (by linarith) (sub_pos.mpr hp2).le)
  congr 1; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]; congr 1
  rw [Real.mul_rpow (mul_nonneg hbase (Real.rpow_nonneg hA₁_pos.le _))
      (Real.rpow_nonneg hA₂_pos.le _), Real.mul_rpow hbase (Real.rpow_nonneg hA₁_pos.le _),
    ← Real.rpow_mul hA₁_pos.le, ← Real.rpow_mul hA₂_pos.le, marcinkiewiczConst_def]
  congr 2
  · congr 1; field_simp; ring
  · field_simp
/-- **Calderón–Zygmund strong-type `(p, p)` estimate for `1 < p < 2`**. -/
theorem eLpNorm_le_of_quasiHormander {X E F : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {d : X → X → ℝ} {K C_d α B p : ℝ} {μ : Measure X}
    (h : IsDoublingQuasiMetricMeasure d K μ C_d)
    {T : Lp E 2 μ →L[ℂ] Lp F 2 μ} {K_op : X → X → E →L[ℂ] F}
    (hK : HasOffSupportKernel d μ α T K_op) (hH : SatisfiesQuasiHormander d μ α B K_op)
    (hp1 : 1 < p) (hp2 : p < 2) (f : Lp E 2 μ) :
    eLpNorm (T f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (marcinkiewiczConst p *
        (weakOneOneConst K C_d α * (‖T‖ + B)) ^ (1 - (2 - 2 / p)) * ‖T‖ ^ (2 - 2 / p)) *
        eLpNorm f (ENNReal.ofReal p) μ :=
  eLpNorm_le_geometricMean_of_weakOneOne T
    (mul_nonneg (weakOneOneConst_pos (zero_le_one.trans h.one_le_C)).le
      (add_nonneg (norm_nonneg T) hH.2.1))
    (norm_nonneg T) le_rfl (fun g _ ht ↦ weakOneOne_of_quasiHormander h hK hH g ht) hp1 hp2 f
/-- **Calderón–Zygmund strong-type `(p, p)` estimate for `2 < p < ∞`** via Hilbert-space adjoint
duality. -/
theorem eLpNorm_le_of_adjoint_quasiHormander {X E F : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {d : X → X → ℝ} {K C_d α B p : ℝ} {μ : Measure X}
    (h : IsDoublingQuasiMetricMeasure d K μ C_d)
    {T : Lp E 2 μ →L[ℂ] Lp F 2 μ} {K_adj : X → X → F →L[ℂ] E}
    (hK_adj : HasOffSupportKernel d μ α (ContinuousLinearMap.adjoint T) K_adj)
    (hH_adj : SatisfiesQuasiHormander d μ α B K_adj) (hp2 : 2 < p) (f : Lp E 2 μ) :
    eLpNorm (T f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (marcinkiewiczConst (p / (p - 1)) *
        (weakOneOneConst K C_d α * (‖T‖ + B)) ^ (1 - 2 / p) * ‖T‖ ^ (2 / p)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have : SigmaFinite μ := h.sigmaFinite; set q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by rw [one_lt_div (by linarith)]; linarith
  have hq2 : q < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    (Real.holderConjugate_iff.mpr ⟨by linarith, by dsimp [q]; field_simp; ring⟩).ennrealOfReal
  simpa only [ContinuousLinearMap.adjoint.norm_map T,
    show 2 - 2 / q = 2 / p by dsimp [q]; field_simp; ring] using
    ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le (𝕜 := ℂ) (p := ENNReal.ofReal p)
      (p' := ENNReal.ofReal q) (q := ENNReal.ofReal p) (q' := ENNReal.ofReal q) T
      (fun g ↦ eLpNorm_le_of_quasiHormander h hK_adj hH_adj hq1 hq2 g) f
end MarcinkiewiczAndDuality
end

public section
section ExtendToLp
variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
private def lpTwoInterSubmodule (μ : Measure X) (p : ℝ≥0∞) :
    Submodule ℂ (Lp E p μ) where
  carrier := {f : Lp E p μ | MemLp f 2 μ}
  add_mem' {f g} hf hg := (hf.add hg).ae_eq (Lp.coeFn_add f g).symm
  zero_mem' := (MemLp.zero (p := 2) (μ := μ)).ae_eq (Lp.coeFn_zero E p μ).symm
  smul_mem' c {f} hf := (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm
variable {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ}
private lemma denseRange_lpTwoInterSubmodule (hp_top : p ≠ ∞) :
    DenseRange (lpTwoInterSubmodule (E := E) μ p).subtype := by
  rw [Submodule.coe_subtype, denseRange_subtypeVal]
  exact (Lp.simpleFunc.dense (E := E) hp_top).mono fun f hf ↦
    ((SimpleFunc.memLp_iff (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mpr
      ((SimpleFunc.memLp_iff hp_top).mp
        (Lp.simpleFunc.memLp (⟨f, hf⟩ : Lp.simpleFunc E p μ)))).ae_eq
      (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨f, hf⟩)
private noncomputable def restrictToLpTwoInter (T : Lp E 2 μ →L[ℂ] Lp F 2 μ)
    (hT : ∀ f : Lp E 2 μ, eLpNorm (T f) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ) :
    lpTwoInterSubmodule (E := E) μ p →ₗ[ℂ] Lp F p μ :=
  let hmem : ∀ f : lpTwoInterSubmodule (E := E) μ p, MemLp (T (f.property.toLp f.val)) p μ :=
    fun f ↦ (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').mpr
      ((hT (f.property.toLp f.val)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by rw [eLpNorm_congr_ae f.property.coeFn_toLp]; exact Lp.eLpNorm_lt_top f.val)))
  { toFun := fun f ↦ (hmem f).toLp (T (f.property.toLp f.val))
    map_add' := fun f g ↦ Lp.ext <| by
      have hadd : (f + g).property.toLp (f + g).val =
          f.property.toLp f.val + g.property.toLp g.val := Lp.ext <| by
        filter_upwards [(f + g).property.coeFn_toLp, Lp.coeFn_add (f : Lp E p μ) g,
          Lp.coeFn_add (f.property.toLp f.val) (g.property.toLp g.val), f.property.coeFn_toLp,
          g.property.coeFn_toLp] with x h1 h2 h3 h4 h5
        rw [h1, Submodule.coe_add, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
        (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
        Lp.coeFn_add (T (f.property.toLp f.val)) (T (g.property.toLp g.val))] with x h1 h2 h3 h4 h5
      rw [h1, hadd, map_add, h5, h2, Pi.add_apply, Pi.add_apply, h3, h4]
    map_smul' := fun c f ↦ Lp.ext <| by
      have hsm : (c • f).property.toLp (c • f).val = c • f.property.toLp f.val := Lp.ext <| by
        filter_upwards [(c • f).property.coeFn_toLp, Lp.coeFn_smul c (f : Lp E p μ),
          Lp.coeFn_smul c (f.property.toLp f.val), f.property.coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, Submodule.coe_smul, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]
      filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _),
        (hmem f).coeFn_toLp, Lp.coeFn_smul c (T (f.property.toLp f.val))] with x h1 h2 h3 h4
      rw [RingHom.id_apply, h1, hsm, map_smul, h4, h2, Pi.smul_apply, Pi.smul_apply, h3] }
private lemma restrictToLpTwoInter_ae (T : Lp E 2 μ →L[ℂ] Lp F 2 μ)
    (hT : ∀ f : Lp E 2 μ, eLpNorm (T f) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ)
    (f : lpTwoInterSubmodule (E := E) μ p) :
    (restrictToLpTwoInter T hT f : X → F) =ᵐ[μ] T (f.property.toLp f.val) := by
  dsimp [restrictToLpTwoInter]; exact MemLp.coeFn_toLp _
private lemma norm_restrictToLpTwoInter_le (hC : 0 ≤ C) (T : Lp E 2 μ →L[ℂ] Lp F 2 μ)
    (hT : ∀ f : Lp E 2 μ, eLpNorm (T f) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ)
    (f : lpTwoInterSubmodule (E := E) μ p) :
    ‖restrictToLpTwoInter T hT f‖ ≤ C * ‖(lpTwoInterSubmodule (E := E) μ p).subtype f‖ := by
  rw [Lp.norm_def, Lp.norm_def, Submodule.coe_subtype]
  have hle : eLpNorm (restrictToLpTwoInter T hT f) p μ ≤ ENNReal.ofReal C * eLpNorm f.val p μ := by
    rw [eLpNorm_congr_ae (restrictToLpTwoInter_ae T hT f)]
    exact (hT (f.property.toLp f.val)).trans_eq (by rw [eLpNorm_congr_ae f.property.coeFn_toLp])
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f.val))
    hle).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])
variable [CompleteSpace F]
/-- **Unique continuous linear extension of `T : Lp E 2 μ →L[ℂ] Lp F 2 μ` to
`Lp E p μ →L[ℂ] Lp F p μ`** (`1 ≤ p < ∞`) given an a priori `L^p` bound with constant `C`. -/
noncomputable def extendToLp (T : Lp E 2 μ →L[ℂ] Lp F 2 μ)
    (hT : ∀ f : Lp E 2 μ, eLpNorm (T f) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ) :
    Lp E p μ →L[ℂ] Lp F p μ :=
  (restrictToLpTwoInter T hT).extendOfNorm (lpTwoInterSubmodule (E := E) μ p).subtype
/-- Operator norm bound `‖extendToLp T hT‖ ≤ C` for `1 ≤ p < ∞` and `0 ≤ C`. -/
theorem opNorm_extendToLp_le (hp_top : p ≠ ∞) (hC : 0 ≤ C) (T : Lp E 2 μ →L[ℂ] Lp F 2 μ)
    (hT : ∀ f : Lp E 2 μ, eLpNorm (T f) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ) :
    ‖extendToLp T hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ LinearMap.norm_extendOfNorm_apply_le
    (denseRange_lpTwoInterSubmodule hp_top) C (norm_restrictToLpTwoInter_le hC T hT) x
/-- Agreement of `extendToLp T hT` with `T` on `L² ∩ L^p`. -/
theorem extendToLp_apply_of_memLp (hp_top : p ≠ ∞) (hC : 0 ≤ C) (T : Lp E 2 μ →L[ℂ] Lp F 2 μ)
    (hT : ∀ f : Lp E 2 μ, eLpNorm (T f) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ)
    (f : Lp E p μ) (hf2 : MemLp f 2 μ) :
    (extendToLp T hT f : X → F) =ᵐ[μ] T (hf2.toLp f) :=
  (LinearMap.extendOfNorm_eq (denseRange_lpTwoInterSubmodule hp_top)
    ⟨C, norm_restrictToLpTwoInter_le hC T hT⟩ ⟨f, hf2⟩).symm ▸
    restrictToLpTwoInter_ae T hT ⟨f, hf2⟩
/-- Uniqueness of the continuous linear extension `extendToLp T hT` on `Lp E p μ` (`1 ≤ p < ∞`). -/
theorem extendToLp_unique (hp_top : p ≠ ∞) (hC : 0 ≤ C) (T : Lp E 2 μ →L[ℂ] Lp F 2 μ)
    (hT : ∀ f : Lp E 2 μ, eLpNorm (T f) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ)
    (S : Lp E p μ →L[ℂ] Lp F p μ)
    (hS : ∀ (f : Lp E p μ) (hf2 : MemLp f 2 μ), (S f : X → F) =ᵐ[μ] T (hf2.toLp f)) :
    S = extendToLp T hT :=
  (LinearMap.extendOfNorm_unique (denseRange_lpTwoInterSubmodule hp_top) C
    (norm_restrictToLpTwoInter_le hC T hT) S <| by
      ext ⟨f, hf2⟩ : 1; change S f = restrictToLpTwoInter T hT ⟨f, hf2⟩
      exact Lp.ext ((hS f hf2).trans (restrictToLpTwoInter_ae T hT ⟨f, hf2⟩).symm)).symm
end ExtendToLp

/-! ### 5. Nontrivial Positive and Negative Witnesses on `ℝ` -/
section Witnesses
/-- Positive witness: `ℝ` with `dist`, `volume`, `K = 1`, and `C_d = 2`. -/
theorem isDoublingQuasiMetricMeasure_real :
    IsDoublingQuasiMetricMeasure (dist : ℝ → ℝ → ℝ) 1 (volume : Measure ℝ) 2 := by
  have hb : ∀ (x r : ℝ), qball (dist : ℝ → ℝ → ℝ) x r = Metric.ball x r :=
    fun x r ↦ by ext y; simp [qball, Metric.mem_ball, dist_comm]
  refine ⟨⟨le_rfl, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, fun _ _ ↦ dist_comm _ _,
    fun x y z ↦ by simpa only [one_mul] using dist_triangle x y z⟩, by norm_num,
    fun x r ↦ by rw [hb]; exact Metric.isOpen_ball,
    fun x U hU ↦ let ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hU; ⟨r, hr, by rwa [hb]⟩,
    fun x r hr ↦ by rw [hb, Real.volume_ball]; exact ⟨ENNReal.ofReal_pos.mpr (by positivity),
      ENNReal.ofReal_lt_top⟩, fun x r _ ↦ by
      rw [hb, hb, Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_mul (by norm_num)]⟩
/-- Positive witness: `id` on `L²(ℝ; ℂ)` has off-support kernel `K_op = 0` at `α = 2`. -/
theorem hasOffSupportKernel_id_real :
    HasOffSupportKernel (dist : ℝ → ℝ → ℝ) (volume : Measure ℝ) 2
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ))) (fun _ _ ↦ (0 : ℂ →L[ℂ] ℂ)) :=
  fun f _ hf2 x₀ r _ hsupp ↦ hf2.coeFn_toLp.mono fun x hfx hxdist ↦
    ⟨integrable_zero _ _ _, by simp [hfx, hsupp x (by rw [mem_qball, dist_comm]; linarith)]⟩
/-- Positive witness: the zero kernel on `ℝ` satisfies `SatisfiesQuasiHormander`. -/
theorem satisfiesQuasiHormander_zero_real :
    SatisfiesQuasiHormander (dist : ℝ → ℝ → ℝ) (volume : Measure ℝ) 2 0
      (fun _ _ ↦ (0 : ℂ →L[ℂ] ℂ)) :=
  ⟨by norm_num, le_rfl, fun _ ↦ aemeasurable_const, fun _ _ _ _ _ ↦ by
    simp [ENNReal.ofReal_zero]⟩
/-- Negative witness on `ℝ`: the zero function fails `IsQuasiMetric`. -/
theorem not_isQuasiMetric_zero_real : ¬ IsQuasiMetric (fun (_ _ : ℝ) ↦ (0 : ℝ)) 1 := fun h ↦ by
  have : (0 : ℝ) = 1 := (h.eq_zero_iff 0 1).mp rfl; norm_num at this
/-- Negative witness on `ℝ`: `Measure.dirac 0` fails `IsDoublingQuasiMetricMeasure`. -/
theorem not_isDoublingQuasiMetricMeasure_dirac_real :
    ¬ ∃ C_d : ℝ, IsDoublingQuasiMetricMeasure (dist : ℝ → ℝ → ℝ) 1 (Measure.dirac (0 : ℝ)) C_d := by
  rintro ⟨C_d, h⟩; have hpos := h.measure_qball_pos (1 : ℝ) (r := 2⁻¹) (by norm_num)
  rw [Measure.dirac_apply' _ (h.isOpen_qball _ _).measurableSet,
    indicator_of_notMem (by simp [qball, Real.dist_eq]; norm_num :
      (0 : ℝ) ∉ qball (dist : ℝ → ℝ → ℝ) 1 2⁻¹)] at hpos
  exact lt_irrefl 0 hpos
/-- Negative witness on `ℝ`: `SatisfiesQuasiHormander` fails when `α ≤ 1`. -/
theorem not_satisfiesQuasiHormander_le_one_real :
    ¬ SatisfiesQuasiHormander (dist : ℝ → ℝ → ℝ) (volume : Measure ℝ) 1 0
      (fun _ _ ↦ (0 : ℂ →L[ℂ] ℂ)) := fun h ↦ by linarith [h.1]
/-- Negative witness on `ℝ`: the zero operator on `L²(ℝ; ℂ)` does not have kernel `id`. -/
theorem not_hasOffSupportKernel_zero_id_real :
    ¬ HasOffSupportKernel (dist : ℝ → ℝ → ℝ) (volume : Measure ℝ) 2
      (0 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
      (fun _ _ ↦ ContinuousLinearMap.id ℂ ℂ) := fun hK ↦ by
  let f : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))
  have hμ : volume (Ioo (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), 2 * (1 : ℝ) ≤ dist x (1 / 2) → (0 : ℂ) = 1 := by
    filter_upwards [hK f ((integrableOn_const hμ).integrable_indicator measurableSet_Ioo)
      (memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet (1 : ℂ) (Or.inr hμ)) (1 / 2) 1
      one_pos (fun y hy ↦ indicator_of_notMem (fun hyI ↦ hy (by
        rw [mem_qball, Real.dist_eq, abs_lt]; constructor <;> linarith [hyI.1, hyI.2])) _),
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx h0 hxdist
    have heq := (hx hxdist).2
    rw [zero_apply, h0, show ∫ y, (ContinuousLinearMap.id ℂ ℂ) (f y) ∂volume = (1 : ℂ) by
      simp [f, integral_indicator measurableSet_Ioo]] at heq; exact heq
  exact (by simp : (0 : ℝ≥0∞) < volume (Ioi (3 : ℝ))).ne' <| measure_mono_null (fun x hx ↦ by
    simp only [mem_ofPred_eq, not_imp]
    exact ⟨by rw [Real.dist_eq, abs_of_pos (by linarith [mem_Ioi.mp hx])]; linarith [mem_Ioi.mp hx],
      zero_ne_one⟩) (ae_iff.mp hae)
end Witnesses
end
end PaperLib.CoifmanWeiss
