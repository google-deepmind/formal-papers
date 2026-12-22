module

public import PaperLib.NumberTheory.Multiplicative.Random.EulerEnergy

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.Multiplicative.Random.CriticalChaosRegimes
import PaperLib.NumberTheory.Multiplicative.Random.EulerTilt
import PaperLib.NumberTheory.Multiplicative.Random.SobolevMajorant

/-!
# Proof of Harper's Punctured Local Euler-Energy Fractional-Moment Bound

Assembles the Rademacher dyadic puncture decomposition at $N = 0$ and shifted
subinterval splitting for $1 \le |N| \le (\log \log y)^2$ with the Steinhaus
regime and uniform Mertens bounds from `CriticalChaosRegimes` to prove
Harper's unified critical-chaos moment theorem under standard Lean axioms.

## Main declarations

- `PaperLib.RandomMultiplicative.harper_puncturedLocalEulerEnergy_moment_proved`:
  unconditional proof (under standard Lean axioms) of the unified Steinhaus
  and Rademacher punctured local Euler-energy fractional-moment bound.

## References

- A. J. Harper, *Moments of random multiplicative functions, I: Low moments,
  better than squareroot cancellation, and critical multiplicative chaos*,
  Forum of Mathematics, Pi **8** (2020), e1, Section 4 (Key Propositions 1–4),
  DOI: `10.1017/fmp.2019.7`.
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal Real
open RandomMultiplicative

namespace PaperLib.RandomMultiplicative

/-! ### 1. Large-`y`, High-`q` Rademacher Critical-Chaos Regime -/

private lemma integrable_rademacher_subinterval_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hR : IsRademacherRandomMult μ f)
    {y q a b : ℝ} (hy : 16 ≤ y) (hq0 : 0 ≤ q) (hab : a < b) :
    Integrable (fun ω ↦ ((1 / Real.log y) *
      ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q) μ := by
  have := hR.isProbabilityMeasure
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hSp : ∀ p ∈ Nat.primesLE ⌊y⌋₊, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  obtain ⟨B_y, _, hbd_y⟩ := norm_rademacherProd_sq_bound hR hSp
  have hFy : Measurable (Function.uncurry fun ω (t : ℝ) ↦
      ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) := by
    have h := ((measurable_rademacherProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
      ((Measurable.of_eval fun p : Nat.primesLE ⌊y⌋₊ ↦
        (hR.measurable p.val).comp measurable_fst).prodMk measurable_snd)
    convert h using 1; ext ⟨ω, t⟩; simp [rademacherProd_eq_coord]
  have hm := ((measurable_const (a := 1 / Real.log y)).mul
    (measurable_setIntegral_Icc_of_joint hFy a b)).pow_const q
  have hvol : volume.real (Set.Icc a b) = b - a := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  refine Integrable.of_bound hm.aestronglyMeasurable
    (((1 / Real.log y) * ((b - a) * B_y)) ^ q) (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) hnn) q)]
  refine Real.rpow_le_rpow (mul_nonneg (by positivity) hnn)
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq0
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have ht_int : IntegrableOn (fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2)
      (Set.Icc a b) :=
    Integrable.of_bound
      ((hFy.comp ((measurable_const (a := ω)).prodMk measurable_id)).aestronglyMeasurable) B_y
      (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_y ω t)
  calc ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2
      ≤ ∫ _t in Set.Icc a b, B_y :=
        setIntegral_mono_on ht_int
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Icc fun t _ ↦ hbd_y ω t
    _ = (b - a) * B_y := by rw [setIntegral_const, smul_eq_mul, hvol]

private lemma integrableOn_rademacher_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hR : IsRademacherRandomMult μ f)
    {y : ℝ} (ω : Ω) (u v : ℝ) :
    IntegrableOn (fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) (Set.Icc u v) := by
  have hSp : ∀ p ∈ Nat.primesLE ⌊y⌋₊, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  obtain ⟨B_y, _, hbd_y⟩ := norm_rademacherProd_sq_bound hR hSp
  have hFy_t : Measurable (fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) := by
    have h := ((measurable_rademacherProd_coord (Nat.primesLE ⌊y⌋₊)).norm.pow_const 2).comp
      ((measurable_const (a := fun p : Nat.primesLE ⌊y⌋₊ ↦ f p.val ω)).prodMk measurable_id)
    convert h using 1; ext t; simp [rademacherProd_eq_coord]
  have : IsFiniteMeasure (volume.restrict (Set.Icc u v)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound hFy_t.aestronglyMeasurable B_y (Eventually.of_forall fun t ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_y ω t)

private lemma rademacher_large_regime_zero :
    ∃ (C_Rad L_Rad : ℝ), 0 < C_Rad ∧ 200 ≤ L_Rad ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
        IsRademacherRandomMult μ f →
        ∀ {y q : ℝ}, 16 ≤ y → L_Rad ≤ Real.log (Real.log y) → 2 / 3 ≤ q → q < 1 →
          ∫ ω, (puncturedLocalEulerEnergy f y 0 ω) ^ q ∂μ ≤
            C_Rad * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q := by
  obtain ⟨C_sub, Δ_R, hCsub_pos, hΔR, hsub_R⟩ := rademacher_subinterval_moment_exists
  have hexp2_gt : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hexp2_lt : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  let r₀ : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hr₀_lt1 : r₀ < 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    rw [show r₀ = ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ by rw [← Real.rpow_neg (by norm_num)]]
    exact inv_lt_one_of_one_lt₀ this
  let L_Rad : ℝ := max 200 (8 * (10 + Δ_R))
  let C_Rad : ℝ := 8 * C_sub / (1 - r₀)
  have hCRad_pos : 0 < C_Rad := by
    have : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt1
    positivity
  refine ⟨C_Rad, L_Rad, hCRad_pos, le_max_left _ _,
    fun {Ω} _ {μ} {f} hR {y q} hy hL hq_lo hq_hi ↦ ?_⟩
  have := hR.isProbabilityMeasure
  have hy1 : 1 ≤ y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  set L : ℝ := Real.log (Real.log y)
  have hL200 : 200 ≤ L := (le_max_left _ _).trans hL
  have hL_gap : 8 * (10 + Δ_R) ≤ L := (le_max_right _ _).trans hL
  have hL_pos : 0 < L := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_le1 : q ≤ 1 := hq_hi.le
  obtain ⟨hmeas_p, hint_p, hnn_p, _⟩ :=
    measurable_and_integrable_punctured hR.isRandomMultiplicative hy 0
  have hint_nn : 0 ≤ ∫ ω, puncturedLocalEulerEnergy f y 0 ω ∂μ := integral_nonneg hnn_p
  obtain ⟨hq_int, _⟩ := jensen_rpow_le hmeas_p hnn_p hint_p hq_pos.le hq_le1
    (by linarith : 0 < 1 + ∫ ω, puncturedLocalEulerEnergy f y 0 ω ∂μ) (by linarith)
  have hint_sub : ∀ a b : ℝ, a < b → Integrable (fun ω ↦ ((1 / Real.log y) *
      ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q) μ :=
    fun a b hab ↦ integrable_rademacher_subinterval_rpow hR hy hq_pos.le hab
  have hint_t_Icc : ∀ ω (u v : ℝ),
      IntegrableOn (fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) (Set.Icc u v) :=
    fun ω u v ↦ integrableOn_rademacher_Icc hR ω u v
  · -- Case 1: N = 0 (dyadic puncture decomposition)
    set ε : ℝ := L ^ (-(1 / 2 : ℝ))
    have hε_eq : ε = 1 / Real.sqrt L := by
      rw [show ε = L ^ (-(1 / 2 : ℝ)) from rfl, Real.rpow_neg hL_pos.le,
        ← Real.sqrt_eq_rpow, one_div]
    set J : ℕ := max 1 ⌈Real.log (Real.sqrt L) / Real.log 2⌉₊
    have hJ_ge1 : 1 ≤ J := le_max_left _ _
    have h2J_ge : Real.sqrt L ≤ (2 : ℝ) ^ J := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hceil : Real.log (Real.sqrt L) / Real.log 2 ≤ (J : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hmul : Real.log (Real.sqrt L) ≤ (J : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2).mp hceil
      rw [← Real.log_pow] at hmul
      exact (Real.log_le_log_iff (Real.sqrt_pos.mpr hL_pos) (by positivity)).mp hmul
    have hinv2J_le_ε : 1 / (2 : ℝ) ^ J ≤ ε := by
      rw [hε_eq]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hL_pos) h2J_ge
    -- Index set: (j ∈ Icc 1 J, m ∈ range 4, sgn ∈ Bool)
    let idxSet : Finset (ℕ × ℕ × Bool) :=
      (Finset.Icc 1 J) ×ˢ ((Finset.range 4) ×ˢ Finset.univ)
    let lo_of : ℕ × ℕ × Bool → ℝ := fun ⟨j, m, sgn⟩ ↦
      let base := (1 : ℝ) / (2 : ℝ) ^ (j + 1)
      let step := (1 : ℝ) / (8 * (2 : ℝ) ^ j)
      if sgn then base + (m : ℝ) * step else -(base + ((m : ℝ) + 1) * step)
    let hi_of : ℕ × ℕ × Bool → ℝ := fun ⟨j, m, sgn⟩ ↦
      let base := (1 : ℝ) / (2 : ℝ) ^ (j + 1)
      let step := (1 : ℝ) / (8 * (2 : ℝ) ^ j)
      if sgn then base + ((m : ℝ) + 1) * step else -(base + (m : ℝ) * step)
    have hlen_of : ∀ idx : ℕ × ℕ × Bool,
        hi_of idx - lo_of idx = 1 / (8 * (2 : ℝ) ^ idx.1) := fun ⟨j, m, sgn⟩ ↦ by
      cases sgn <;> simp only [lo_of, hi_of, ↓reduceIte, Bool.false_eq_true] <;> ring
    have hlt_of : ∀ idx : ℕ × ℕ × Bool, lo_of idx < hi_of idx := fun idx ↦ by
      have hpos : (0 : ℝ) < 1 / (8 * (2 : ℝ) ^ idx.1) := by positivity
      linarith [hlen_of idx]
    set P : Set ℝ := {t : ℝ | t ∈ Set.Icc ((0 : ℝ) - 1 / 2) ((0 : ℝ) + 1 / 2) ∧ ε < |t|}
    have hP_meas : MeasurableSet P :=
      measurableSet_Icc.inter (measurableSet_lt measurable_const continuous_abs.measurable)
    have hP_sub : P ⊆ Set.Icc ((0 : ℝ) - 1 / 2) ((0 : ℝ) + 1 / 2) := fun _ ht ↦ ht.1
    have hcov : P ⊆ ⋃ idx ∈ idxSet, Set.Icc (lo_of idx) (hi_of idx) := fun t ht ↦ by
      rw [Set.mem_iUnion₂]
      have habs_hi : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
      have habs_lo : 1 / (2 : ℝ) ^ J < |t| := lt_of_le_of_lt hinv2J_le_ε ht.2
      -- Find j ∈ Icc 1 J with 1 / 2^(j+1) ≤ |t| ≤ 1 / 2^j
      let S_u := (Finset.Icc 1 J).filter (fun j ↦ |t| ≤ 1 / (2 : ℝ) ^ j)
      have hne : S_u.Nonempty := ⟨1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, hJ_ge1⟩, by simpa using habs_hi⟩⟩
      set j := S_u.max' hne
      have hj_mem : j ∈ S_u := Finset.max'_mem S_u hne
      have hj_Icc : j ∈ Finset.Icc 1 J := (Finset.mem_filter.mp hj_mem).1
      have hj_hi : |t| ≤ 1 / (2 : ℝ) ^ j := (Finset.mem_filter.mp hj_mem).2
      have hj_lo : 1 / (2 : ℝ) ^ (j + 1) ≤ |t| := by
        by_cases hjJ : j = J
        · rw [hjJ]
          have : (1 : ℝ) / (2 : ℝ) ^ (J + 1) ≤ 1 / (2 : ℝ) ^ J :=
            one_div_le_one_div_of_le (by positivity)
              (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) J])
          linarith
        · have hj1_Icc : j + 1 ∈ Finset.Icc 1 J := by
            rw [Finset.mem_Icc] at hj_Icc ⊢; omega
          have hj1_not : j + 1 ∉ S_u := fun h ↦ by
            have := Finset.le_max' S_u (j + 1) h; omega
          rw [Finset.mem_filter] at hj1_not
          push Not at hj1_not
          exact (hj1_not hj1_Icc).le
      -- Find quarter m ∈ range 4
      have hlen_j : 1 / (2 : ℝ) ^ j - 1 / (2 : ℝ) ^ (j + 1) = 4 * (1 / (8 * (2 : ℝ) ^ j)) := by
        rw [pow_succ]; field_simp; ring
      have hstep_pos : (0 : ℝ) < 1 / (8 * (2 : ℝ) ^ j) := by positivity
      have hm_exists : ∃ m ∈ Finset.range 4,
          1 / (2 : ℝ) ^ (j + 1) + (m : ℝ) * (1 / (8 * (2 : ℝ) ^ j)) ≤ |t| ∧
          |t| ≤ 1 / (2 : ℝ) ^ (j + 1) + ((m : ℝ) + 1) * (1 / (8 * (2 : ℝ) ^ j)) := by
        by_cases htop : |t| = 1 / (2 : ℝ) ^ j
        · refine ⟨3, Finset.mem_range.mpr (by omega), ?_, ?_⟩ <;>
            (rw [htop]; push_cast; linarith)
        · have hlt : |t| < 1 / (2 : ℝ) ^ j := lt_of_le_of_ne hj_hi htop
          set u := (|t| - 1 / (2 : ℝ) ^ (j + 1)) / (1 / (8 * (2 : ℝ) ^ j))
          have hu_nn : 0 ≤ u := div_nonneg (by linarith) hstep_pos.le
          have hu_lt4 : u < 4 := (div_lt_iff₀ hstep_pos).mpr (by linarith)
          set m := ⌊u⌋₊
          have hm_lt : m < 4 := (Nat.floor_lt hu_nn).mpr (by exact_mod_cast hu_lt4)
          refine ⟨m, Finset.mem_range.mpr hm_lt, ?_, ?_⟩
          · have h1 : (m : ℝ) ≤ u := Nat.floor_le hu_nn
            have h2 := (le_div_iff₀ hstep_pos).mp h1
            linarith
          · have h1 : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
            have h2 := (div_lt_iff₀ hstep_pos).mp h1
            linarith
      obtain ⟨m, hm_mem, hm_lo, hm_hi⟩ := hm_exists
      by_cases ht_nn : 0 ≤ t
      · refine ⟨(j, m, true), Finset.mem_product.mpr ⟨hj_Icc, Finset.mem_product.mpr
            ⟨hm_mem, Finset.mem_univ _⟩⟩, ?_⟩
        rw [abs_of_nonneg ht_nn] at hm_lo hm_hi
        simp only [lo_of, hi_of, ↓reduceIte, Set.mem_Icc]
        exact ⟨hm_lo, hm_hi⟩
      · push Not at ht_nn
        refine ⟨(j, m, false), Finset.mem_product.mpr ⟨hj_Icc, Finset.mem_product.mpr
            ⟨hm_mem, Finset.mem_univ _⟩⟩, ?_⟩
        rw [abs_of_neg ht_nn] at hm_lo hm_hi
        simp only [lo_of, hi_of, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
        constructor <;> linarith
    -- Bound each subinterval via hsub_R with X_j = exp(exp 2 * 2^j)
    have hterm_le : ∀ idx ∈ idxSet,
        ∫ ω, ((1 / Real.log y) *
          ∫ t in Set.Icc (lo_of idx) (hi_of idx),
            ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q ∂μ ≤
        C_sub * (r₀ ^ idx.1) * (1 / ((1 - q) * Real.sqrt L)) ^ q := fun ⟨j, m, sgn⟩ hidx ↦ by
      have hj_Icc : j ∈ Finset.Icc 1 J := (Finset.mem_product.mp hidx).1
      have hm_mem : m ∈ Finset.range 4 := (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).1
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_Icc).1
      have hjJ : j ≤ J := (Finset.mem_Icc.mp hj_Icc).2
      have hm_lt4 : m < 4 := Finset.mem_range.mp hm_mem
      set X_j : ℝ := Real.exp (Real.exp 2 * (2 : ℝ) ^ j)
      have hXj_pos : 0 < X_j := Real.exp_pos _
      have hlogXj : Real.log X_j = Real.exp 2 * (2 : ℝ) ^ j := Real.log_exp _
      have h2j_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj1
      have hlogXj_ge : Real.exp 2 ≤ Real.log X_j := by
        rw [hlogXj]; nlinarith [Real.exp_pos (2 : ℝ)]
      have hloglogXj : Real.log (Real.log X_j) = 2 + (j : ℝ) * Real.log 2 := by
        rw [hlogXj, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
      have hJlog2_le : (J : ℝ) * Real.log 2 ≤ 3 + L / 32 := by
        have hlogL : Real.log L ≤ 3 + L / 16 := by
          have h1 : Real.log (L / 16) ≤ L / 16 := (Real.log_le_sub_one_of_pos (by positivity)).trans
            (by linarith)
          have h2 : Real.log L = Real.log 16 + Real.log (L / 16) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
          have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith [Real.log_two_lt_d9]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hmax : (J : ℝ) = max (1 : ℝ) (⌈Real.log (Real.sqrt L) / Real.log 2⌉₊ : ℝ) := by
          simp [J, Nat.cast_max]
        rw [hmax]
        rcases le_total (1 : ℝ) (⌈Real.log (Real.sqrt L) / Real.log 2⌉₊ : ℝ) with h1 | h1
        · rw [max_eq_right h1]
          have hsqrtL_ge1 : 1 ≤ Real.sqrt L := by
            rw [Real.le_sqrt zero_le_one hL_pos.le]; linarith
          have hceil_lt := Nat.ceil_lt_add_one
            (div_nonneg (Real.log_nonneg hsqrtL_ge1) hlog2_pos.le)
          have hmul : (⌈Real.log (Real.sqrt L) / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤
              (Real.log (Real.sqrt L) / Real.log 2 + 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hceil_lt.le hlog2_pos.le
          have hsimp : (Real.log (Real.sqrt L) / Real.log 2 + 1) * Real.log 2 =
              (1 / 2 : ℝ) * Real.log L + Real.log 2 := by
            rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul, Real.log_sqrt hL_pos.le]
            ring
          linarith [Real.log_two_lt_d9]
        · rw [max_eq_left h1, one_mul]
          linarith [Real.log_two_lt_d9]
      have hloglogXj_le : Real.log (Real.log X_j) ≤ 5 + L / 32 := by
        rw [hloglogXj]
        have h1 : (j : ℝ) * Real.log 2 ≤ (J : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hjJ) (Real.log_pos (by norm_num)).le
        linarith
      have hgap_j : Real.log (Real.log X_j) + Δ_R ≤ L := by linarith
      have hhalf_j : (1 / 2 : ℝ) * L ≤ L - Real.log (Real.log X_j) := by linarith
      have hXj_le_y : X_j ≤ y := by
        have h1 : Real.log X_j ≤ Real.log y :=
          (Real.log_le_log_iff (by rw [hlogXj]; positivity) hlogy_pos).mp (by linarith)
        exact (Real.log_le_log_iff hXj_pos (by linarith)).mp h1
      have hlen_j : (hi_of (j, m, sgn) - lo_of (j, m, sgn)) * Real.log X_j ≤ 1 := by
        rw [hlen_of (j, m, sgn), hlogXj]
        have h2p : (2 : ℝ) ^ j ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) j).ne'
        have hsimp : (1 / (8 * (2 : ℝ) ^ j)) * (Real.exp 2 * (2 : ℝ) ^ j) = Real.exp 2 / 8 := by
          field_simp [h2p]
        rw [hsimp]; linarith
      have ht_cond : ∀ t ∈ Set.Icc (lo_of (j, m, sgn)) (hi_of (j, m, sgn)),
          t ≠ 0 ∧ |t|⁻¹ ≤ Real.log X_j ∧ (1 + |t|) ^ (1 / 10 : ℝ) ≤ Real.log X_j := fun t ht ↦ by
        have habs_bounds : 1 / (2 : ℝ) ^ (j + 1) ≤ |t| ∧ |t| ≤ 1 / (2 : ℝ) ^ j := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hm1_le4 : (m : ℝ) + 1 ≤ 4 := by exact_mod_cast hm_lt4
          have hstep_pos : (0 : ℝ) < 1 / (8 * (2 : ℝ) ^ j) := by positivity
          have hbase_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (j + 1) := by positivity
          have hms_nn : 0 ≤ (m : ℝ) * (1 / (8 * (2 : ℝ) ^ j)) := mul_nonneg hm_nn hstep_pos.le
          have hm1_ub : ((m : ℝ) + 1) * (1 / (8 * (2 : ℝ) ^ j)) ≤ 4 * (1 / (8 * (2 : ℝ) ^ j)) :=
            mul_le_mul_of_nonneg_right hm1_le4 hstep_pos.le
          have htop_eq : 1 / (2 : ℝ) ^ (j + 1) + 4 * (1 / (8 * (2 : ℝ) ^ j)) =
              1 / (2 : ℝ) ^ j := by rw [pow_succ]; field_simp; ring
          cases sgn
          · simp only [lo_of, hi_of, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] at ht
            have ht_neg : t < 0 := by linarith
            rw [abs_of_neg ht_neg]
            exact ⟨by linarith, by linarith⟩
          · simp only [lo_of, hi_of, ↓reduceIte, Set.mem_Icc] at ht
            have ht_pos : 0 < t := by linarith
            rw [abs_of_pos ht_pos]
            exact ⟨by linarith, by linarith⟩
        have habs_pos : 0 < |t| := lt_of_lt_of_le (by positivity) habs_bounds.1
        refine ⟨abs_pos.mp habs_pos, ?_, ?_⟩
        · have hinv : |t|⁻¹ ≤ (2 : ℝ) ^ (j + 1) := by
            have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (j + 1)) habs_bounds.1
            simpa using this
          rw [hlogXj]
          calc |t|⁻¹ ≤ (2 : ℝ) ^ (j + 1) := hinv
            _ = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
            _ ≤ Real.exp 2 * (2 : ℝ) ^ j := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
        · have habs_le1 : |t| ≤ 1 := habs_bounds.2.trans
            ((one_div_le_one_div_of_le (by norm_num) h2j_ge2).trans (by norm_num))
          calc (1 + |t|) ^ (1 / 10 : ℝ) ≤ (1 + |t|) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)
            _ = 1 + |t| := Real.rpow_one _
            _ ≤ 2 := by linarith
            _ ≤ Real.log X_j := by linarith
      have hres := hsub_R hR hXj_pos hlogXj_ge hXj_le_y (hlt_of (j, m, sgn)) hlen_j ht_cond
        hgap_j hhalf_j hq_lo hq_hi
      refine hres.trans ?_
      have hpow_le : (hi_of (j, m, sgn) - lo_of (j, m, sgn)) ^ q ≤ r₀ ^ j := by
        rw [hlen_of (j, m, sgn)]
        have hle1 : 1 / (8 * (2 : ℝ) ^ j) ≤ 1 / (2 : ℝ) ^ j :=
          one_div_le_one_div_of_le (by positivity)
            (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j])
        calc (1 / (8 * (2 : ℝ) ^ j)) ^ q
            ≤ (1 / (2 : ℝ) ^ j) ^ q := Real.rpow_le_rpow (by positivity) hle1 hq_pos.le
          _ = ((2 : ℝ) ^ (-q)) ^ j := by
              rw [one_div, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_neg (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-q)) j,
                ← Real.rpow_mul (by norm_num)]
              congr 1; ring
          _ ≤ r₀ ^ j := pow_le_pow_left₀ (by positivity)
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) j
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le hCsub_pos.le) (by positivity)
    -- Pointwise domination + integration + geometric series sum
    have hpt : ∀ ω, (puncturedLocalEulerEnergy f y 0 ω) ^ q ≤
        ∑ idx ∈ idxSet, ((1 / Real.log y) *
          ∫ t in Set.Icc (lo_of idx) (hi_of idx),
            ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q := fun ω ↦ by
      have h1 : puncturedLocalEulerEnergy f y 0 ω ≤
          ∑ idx ∈ idxSet, (1 / Real.log y) *
            ∫ t in Set.Icc (lo_of idx) (hi_of idx),
              ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 := by
        rw [puncturedLocalEulerEnergy_def, Int.cast_zero]
        change (1 / Real.log y) *
            ∫ t in P, ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 ≤ _
        have heq_P : ∫ t in P, ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 =
            ∫ t in P, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 :=
          setIntegral_congr_fun hP_meas fun t _ ↦ by
            rw [rademacherProd_eq_eulerProd hR hy1]
        rw [heq_P]
        have hP_int : IntegrableOn (fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) P :=
          (hint_t_Icc ω _ _).mono_set hP_sub
        have h2 := setIntegral_le_sum_Icc idxSet
          (g := fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2)
          (fun _ ↦ sq_nonneg _) hP_meas hP_int (fun idx _ ↦ hint_t_Icc ω _ _) hcov
        simpa only [Finset.mul_sum] using
          mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / Real.log y)
      calc (puncturedLocalEulerEnergy f y 0 ω) ^ q
          ≤ (∑ idx ∈ idxSet, (1 / Real.log y) *
              ∫ t in Set.Icc (lo_of idx) (hi_of idx),
                ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q :=
            Real.rpow_le_rpow (hnn_p ω) h1 hq_pos.le
        _ ≤ ∑ idx ∈ idxSet, ((1 / Real.log y) *
              ∫ t in Set.Icc (lo_of idx) (hi_of idx),
                ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q :=
            rpow_sum_le_sum_rpow idxSet (fun idx _ ↦ mul_nonneg (by positivity)
              (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)) hq_pos hq_le1
    have hsum_int : ∀ idx ∈ idxSet, Integrable (fun ω ↦ ((1 / Real.log y) *
        ∫ t in Set.Icc (lo_of idx) (hi_of idx),
          ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q) μ :=
      fun idx _ ↦ hint_sub _ _ (hlt_of idx)
    have hgeom : ∑ j ∈ Finset.Icc 1 J, r₀ ^ j ≤ 1 / (1 - r₀) := by
      have hsub_fin : Finset.Icc 1 J ⊆ Finset.range (J + 1) := fun j hj ↦
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
      calc ∑ j ∈ Finset.Icc 1 J, r₀ ^ j
          ≤ ∑ j ∈ Finset.range (J + 1), r₀ ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ pow_nonneg hr₀_pos.le _
        _ = (1 - r₀ ^ (J + 1)) / (1 - r₀) := by
            rw [geom_sum_eq hr₀_lt1.ne, ← neg_div_neg_eq]; ring
        _ ≤ 1 / (1 - r₀) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr₀_pos.le (J + 1)])
            (sub_pos.mpr hr₀_lt1).le
    calc ∫ ω, (puncturedLocalEulerEnergy f y 0 ω) ^ q ∂μ
        ≤ ∫ ω, ∑ idx ∈ idxSet, ((1 / Real.log y) *
            ∫ t in Set.Icc (lo_of idx) (hi_of idx),
              ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q ∂μ :=
          integral_mono hq_int (integrable_finsetSum _ hsum_int) hpt
      _ = ∑ idx ∈ idxSet, ∫ ω, ((1 / Real.log y) *
            ∫ t in Set.Icc (lo_of idx) (hi_of idx),
              ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q ∂μ :=
          integral_finsetSum _ hsum_int
      _ ≤ ∑ idx ∈ idxSet, C_sub * (r₀ ^ idx.1) * (1 / ((1 - q) * Real.sqrt L)) ^ q :=
          Finset.sum_le_sum hterm_le
      _ = 8 * C_sub * (∑ j ∈ Finset.Icc 1 J, r₀ ^ j) * (1 / ((1 - q) * Real.sqrt L)) ^ q := by
          simp only [idxSet, Finset.sum_product, Finset.sum_const, Finset.card_product,
            Finset.card_range, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
          have hterm_rw : ∀ x : ℕ,
              ((4 * 2 : ℕ) : ℝ) * (C_sub * r₀ ^ x * (1 / ((1 - q) * Real.sqrt L)) ^ q) =
                (8 * C_sub * (1 / ((1 - q) * Real.sqrt L)) ^ q) * r₀ ^ x := fun x ↦ by
            push_cast; ring
          simp_rw [hterm_rw, ← Finset.mul_sum]
          ring
      _ ≤ (8 * C_sub / (1 - r₀)) * (1 / ((1 - q) * Real.sqrt L)) ^ q := by
          rw [show 8 * C_sub / (1 - r₀) = 8 * C_sub * (1 / (1 - r₀)) by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgeom (by positivity)) (by positivity)
      _ = C_Rad * (1 / ((1 - q) * Real.sqrt L)) ^ q := rfl

private lemma rademacher_large_regime_nonzero :
    ∃ (C_Rad L_Rad : ℝ), 0 < C_Rad ∧ 200 ≤ L_Rad ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
        IsRademacherRandomMult μ f →
        ∀ {y q : ℝ}, 16 ≤ y → L_Rad ≤ Real.log (Real.log y) → 2 / 3 ≤ q → q < 1 →
        ∀ N : ℤ, N ≠ 0 → |(N : ℝ)| ≤ (Real.log (Real.log y)) ^ 2 →
          ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ ≤
            C_Rad * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q *
              (1 + |(N : ℝ)|) ^ (q / 4) := by
  obtain ⟨C_sub, Δ_R, hCsub_pos, hΔR, hsub_R⟩ := rademacher_subinterval_moment_exists
  have hexp2_gt : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hexp2_lt : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  let L_Rad : ℝ := max 200 (8 * (10 + Δ_R))
  let C_Rad : ℝ := 4 * Real.exp 2 * C_sub
  refine ⟨C_Rad, L_Rad, by positivity, le_max_left _ _,
    fun {Ω} _ {μ} {f} hR {y q} hy hL hq_lo hq_hi N hN0 hN ↦ ?_⟩
  have := hR.isProbabilityMeasure
  have hy1 : 1 ≤ y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  set L : ℝ := Real.log (Real.log y)
  have hL200 : 200 ≤ L := (le_max_left _ _).trans hL
  have hL_gap : 8 * (10 + Δ_R) ≤ L := (le_max_right _ _).trans hL
  have hL_pos : 0 < L := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_le1 : q ≤ 1 := hq_hi.le
  have h1q : 0 < 1 - q := sub_pos.mpr hq_hi
  obtain ⟨hmeas_p, hint_p, hnn_p, hle_loc⟩ :=
    measurable_and_integrable_punctured hR.isRandomMultiplicative hy N
  have hint_nn : 0 ≤ ∫ ω, puncturedLocalEulerEnergy f y N ω ∂μ := integral_nonneg hnn_p
  obtain ⟨hq_int, _⟩ := jensen_rpow_le hmeas_p hnn_p hint_p hq_pos.le hq_le1
    (by linarith : 0 < 1 + ∫ ω, puncturedLocalEulerEnergy f y N ω ∂μ) (by linarith)
  have hint_sub : ∀ a b : ℝ, a < b → Integrable (fun ω ↦ ((1 / Real.log y) *
      ∫ t in Set.Icc a b, ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q) μ :=
    fun a b hab ↦ integrable_rademacher_subinterval_rpow hR hy hq_pos.le hab
  have hint_t_Icc : ∀ ω (u v : ℝ),
      IntegrableOn (fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) (Set.Icc u v) :=
    fun ω u v ↦ integrableOn_rademacher_Icc hR ω u v
  · -- Case 2: N ≠ 0 (uniform subdivision of [N - 1/2, N + 1/2])
    have hN_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by
      have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN0
      exact_mod_cast this
    set X_N : ℝ := Real.exp (Real.exp 2 * (2 * (1 + |(N : ℝ)|)) ^ (1 / 10 : ℝ))
    have hXN_pos : 0 < X_N := Real.exp_pos _
    have hlogXN : Real.log X_N = Real.exp 2 * (2 * (1 + |(N : ℝ)|)) ^ (1 / 10 : ℝ) :=
      Real.log_exp _
    have hbase_ge1 : (1 : ℝ) ≤ (2 * (1 + |(N : ℝ)|)) ^ (1 / 10 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hlogXN_ge : Real.exp 2 ≤ Real.log X_N := by
      rw [hlogXN]; nlinarith [Real.exp_pos (2 : ℝ)]
    have hloglogXN_le : Real.log (Real.log X_N) ≤ 3 + L / 80 := by
      have h1 : Real.log (Real.log X_N) = 2 + (1 / 10 : ℝ) * Real.log (2 * (1 + |(N : ℝ)|)) := by
        rw [hlogXN, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
          Real.log_rpow (by linarith)]
      have h2 : 2 * (1 + |(N : ℝ)|) ≤ (2 * L) ^ 2 := by nlinarith
      have h3 : Real.log (2 * (1 + |(N : ℝ)|)) ≤ 2 * Real.log (2 * L) := by
        calc Real.log (2 * (1 + |(N : ℝ)|)) ≤ Real.log ((2 * L) ^ 2) :=
              Real.log_le_log (by linarith) h2
          _ = 2 * Real.log (2 * L) := by rw [Real.log_pow]; norm_num
      have h4 : Real.log (2 * L) ≤ 4 + L / 16 := by
        have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
        have hdiv : Real.log (L / 16) ≤ L / 16 :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have heq : Real.log (2 * L) = Real.log 32 + Real.log (L / 16) := by
          rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
        linarith [Real.log_two_lt_d9]
      linarith
    have hgap_N : Real.log (Real.log X_N) + Δ_R ≤ L := by linarith
    have hhalf_N : (1 / 2 : ℝ) * L ≤ L - Real.log (Real.log X_N) := by linarith
    have hXN_le_y : X_N ≤ y := by
      have h1 : Real.log X_N ≤ Real.log y :=
        (Real.log_le_log_iff (by rw [hlogXN]; positivity) hlogy_pos).mp (by linarith)
      exact (Real.log_le_log_iff hXN_pos (by linarith)).mp h1
    set M : ℕ := ⌈Real.log X_N⌉₊
    have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.ceil_eq_zero.mp h0
      linarith)
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hlogXN_le_M : Real.log X_N ≤ (M : ℝ) := Nat.le_ceil _
    have hM_le : (M : ℝ) ≤ 2 * Real.log X_N := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log X_N)
      linarith
    let a_m : ℕ → ℝ := fun m ↦ ((N : ℝ) - 1 / 2) + (m : ℝ) * (1 / (M : ℝ))
    let b_m : ℕ → ℝ := fun m ↦ ((N : ℝ) - 1 / 2) + ((m : ℝ) + 1) * (1 / (M : ℝ))
    have hlen_m : ∀ m, b_m m - a_m m = 1 / (M : ℝ) := fun m ↦ by dsimp [a_m, b_m]; ring
    have hab_m : ∀ m, a_m m < b_m m := fun m ↦ by
      have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
      linarith [hlen_m m]
    have hcov : Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ⊆
        ⋃ m ∈ Finset.range M, Set.Icc (a_m m) (b_m m) := fun t ht ↦ by
      rw [Set.mem_iUnion₂]
      by_cases htop : t = (N : ℝ) + 1 / 2
      · refine ⟨M - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub hM_pos, Nat.cast_one]
        dsimp [a_m, b_m]
        rw [hM1]
        have hMne : (M : ℝ) ≠ 0 := hM_posR.ne'
        constructor
        · rw [htop]; field_simp [hMne]; linarith
        · rw [htop]; field_simp [hMne]; ring_nf; linarith
      · have hlt : t < (N : ℝ) + 1 / 2 := lt_of_le_of_ne ht.2 htop
        set u := (M : ℝ) * (t - ((N : ℝ) - 1 / 2))
        have hu_nn : 0 ≤ u := mul_nonneg hM_posR.le (by linarith [ht.1])
        have hu_lt : u < (M : ℝ) := by
          have : t - ((N : ℝ) - 1 / 2) < 1 := by linarith
          calc u = (M : ℝ) * (t - ((N : ℝ) - 1 / 2)) := rfl
            _ < (M : ℝ) * 1 := mul_lt_mul_of_pos_left this hM_posR
            _ = (M : ℝ) := mul_one _
        set m := ⌊u⌋₊
        have hm_lt : m < M := (Nat.floor_lt hu_nn).mpr hu_lt
        refine ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
        have hfl_le : (m : ℝ) ≤ (t - ((N : ℝ) - 1 / 2)) * (M : ℝ) := by
          rw [mul_comm]; exact Nat.floor_le hu_nn
        have hlt_fl : (t - ((N : ℝ) - 1 / 2)) * (M : ℝ) < (m : ℝ) + 1 := by
          rw [mul_comm]; exact Nat.lt_floor_add_one u
        dsimp [a_m, b_m]
        constructor
        · have := (div_le_iff₀ hM_posR).mpr hfl_le
          rw [mul_one_div]; linarith
        · have := (lt_div_iff₀ hM_posR).mpr hlt_fl
          rw [mul_one_div]; linarith
    have hterm_le : ∀ m ∈ Finset.range M,
        ∫ ω, ((1 / Real.log y) *
          ∫ t in Set.Icc (a_m m) (b_m m),
            ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q ∂μ ≤
        C_sub * (1 / (M : ℝ)) ^ q * (1 / ((1 - q) * Real.sqrt L)) ^ q := fun m hm ↦ by
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hlen_ok : (b_m m - a_m m) * Real.log X_N ≤ 1 := by
        rw [hlen_m m, one_div_mul_eq_div, div_le_one hM_posR]; exact hlogXN_le_M
      have ht_cond : ∀ t ∈ Set.Icc (a_m m) (b_m m),
          t ≠ 0 ∧ |t|⁻¹ ≤ Real.log X_N ∧ (1 + |t|) ^ (1 / 10 : ℝ) ≤ Real.log X_N := fun t ht ↦ by
        have ht_in : t ∈ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) := by
          dsimp [a_m, b_m] at ht
          have hm1_le : ((m : ℝ) + 1) / (M : ℝ) ≤ 1 :=
            (div_le_one hM_posR).mpr (by exact_mod_cast hm_lt)
          have hm_nn : 0 ≤ (m : ℝ) * (1 / (M : ℝ)) :=
            mul_nonneg (Nat.cast_nonneg m) (by positivity)
          refine ⟨by linarith [ht.1], ?_⟩
          have h2 := ht.2
          rw [mul_one_div] at h2
          linarith
        have habs_diff : |t - (N : ℝ)| ≤ 1 / 2 :=
          abs_le.mpr ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩
        have habs_lo : (1 / 2 : ℝ) ≤ |t| := by
          have := abs_sub_abs_le_abs_sub (N : ℝ) t
          rw [abs_sub_comm] at this; linarith
        have habs_hi : |t| ≤ |(N : ℝ)| + 1 / 2 := by
          have := abs_sub_abs_le_abs_sub t (N : ℝ); linarith
        refine ⟨abs_pos.mp (by linarith), ?_, ?_⟩
        · have : |t|⁻¹ ≤ 2 := by
            have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) habs_lo; norm_num at this; exact this
          linarith
        · have hle : 1 + |t| ≤ 2 * (1 + |(N : ℝ)|) := by linarith
          calc (1 + |t|) ^ (1 / 10 : ℝ)
              ≤ (2 * (1 + |(N : ℝ)|)) ^ (1 / 10 : ℝ) :=
                Real.rpow_le_rpow (by linarith [abs_nonneg t]) hle (by norm_num)
            _ ≤ Real.log X_N := by rw [hlogXN]; nlinarith [hbase_ge1]
      have hres := hsub_R hR hXN_pos hlogXN_ge hXN_le_y (hab_m m) hlen_ok ht_cond
        hgap_N hhalf_N hq_lo hq_hi
      simpa [hlen_m m] using hres
    have hpt : ∀ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ≤
        ∑ m ∈ Finset.range M, ((1 / Real.log y) *
          ∫ t in Set.Icc (a_m m) (b_m m),
            ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q := fun ω ↦ by
      have h1 : puncturedLocalEulerEnergy f y N ω ≤
          ∑ m ∈ Finset.range M, (1 / Real.log y) *
            ∫ t in Set.Icc (a_m m) (b_m m),
              ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 := by
        refine (hle_loc ω).trans ?_
        rw [localEulerEnergy_def]
        have heq_I : ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
            ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 =
            ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
              ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2 :=
          setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
            rw [rademacherProd_eq_eulerProd hR hy1]
        rw [heq_I]
        have h2 := setIntegral_le_sum_Icc (Finset.range M)
          (g := fun t ↦ ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2)
          (fun _ ↦ sq_nonneg _) measurableSet_Icc (hint_t_Icc ω _ _)
          (fun m _ ↦ hint_t_Icc ω _ _) hcov
        simpa only [Finset.mul_sum] using
          mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / Real.log y)
      calc (puncturedLocalEulerEnergy f y N ω) ^ q
          ≤ (∑ m ∈ Finset.range M, (1 / Real.log y) *
              ∫ t in Set.Icc (a_m m) (b_m m),
                ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q :=
            Real.rpow_le_rpow (hnn_p ω) h1 hq_pos.le
        _ ≤ ∑ m ∈ Finset.range M, ((1 / Real.log y) *
              ∫ t in Set.Icc (a_m m) (b_m m),
                ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q :=
            rpow_sum_le_sum_rpow (Finset.range M) (fun m _ ↦ mul_nonneg (by positivity)
              (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)) hq_pos hq_le1
    have hsum_int : ∀ m ∈ Finset.range M, Integrable (fun ω ↦ ((1 / Real.log y) *
        ∫ t in Set.Icc (a_m m) (b_m m),
          ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q) μ :=
      fun m _ ↦ hint_sub _ _ (hab_m m)
    have hM_rpow : (M : ℝ) * (1 / (M : ℝ)) ^ q ≤ (4 * Real.exp 2) * (1 + |(N : ℝ)|) ^ (q / 4) := by
      have hpow_eq : (M : ℝ) * (1 / (M : ℝ)) ^ q = (M : ℝ) ^ (1 - q) := by
        rw [one_div, Real.inv_rpow hM_posR.le, ← div_eq_mul_inv,
          Real.rpow_sub hM_posR, Real.rpow_one]
      rw [hpow_eq]
      have h210 : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 10 : ℝ) ≤ 1)
      have hM_bound : (M : ℝ) ≤ (4 * Real.exp 2) * (1 + |(N : ℝ)|) ^ (1 / 10 : ℝ) := by
        calc (M : ℝ) ≤ 2 * (Real.exp 2 * (2 * (1 + |(N : ℝ)|)) ^ (1 / 10 : ℝ)) := by
              rw [← hlogXN]; exact hM_le
          _ = (2 * Real.exp 2 * (2 : ℝ) ^ (1 / 10 : ℝ)) * (1 + |(N : ℝ)|) ^ (1 / 10 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
          _ ≤ (4 * Real.exp 2) * (1 + |(N : ℝ)|) ^ (1 / 10 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              nlinarith [Real.exp_pos (2 : ℝ)]
      have h4e2_ge1 : (1 : ℝ) ≤ 4 * Real.exp 2 := by linarith
      calc (M : ℝ) ^ (1 - q)
          ≤ ((4 * Real.exp 2) * (1 + |(N : ℝ)|) ^ (1 / 10 : ℝ)) ^ (1 - q) :=
            Real.rpow_le_rpow hM_posR.le hM_bound h1q.le
        _ = (4 * Real.exp 2) ^ (1 - q) * ((1 + |(N : ℝ)|) ^ (1 / 10 : ℝ)) ^ (1 - q) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (4 * Real.exp 2) * (1 + |(N : ℝ)|) ^ ((1 - q) / 10) := by
            have hA : (4 * Real.exp 2) ^ (1 - q) ≤ 4 * Real.exp 2 := by
              simpa [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le h4e2_ge1 (by linarith : 1 - q ≤ 1)
            have hB : ((1 + |(N : ℝ)|) ^ (1 / 10 : ℝ)) ^ (1 - q) =
                (1 + |(N : ℝ)|) ^ ((1 - q) / 10) := by
              rw [← Real.rpow_mul (by linarith)]; congr 1; ring
            rw [hB]; exact mul_le_mul_of_nonneg_right hA (by positivity)
        _ ≤ (4 * Real.exp 2) * (1 + |(N : ℝ)|) ^ (q / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ
        ≤ ∫ ω, ∑ m ∈ Finset.range M, ((1 / Real.log y) *
            ∫ t in Set.Icc (a_m m) (b_m m),
              ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q ∂μ :=
          integral_mono hq_int (integrable_finsetSum _ hsum_int) hpt
      _ = ∑ m ∈ Finset.range M, ∫ ω, ((1 / Real.log y) *
            ∫ t in Set.Icc (a_m m) (b_m m),
              ‖rademacherProd f (Nat.primesLE ⌊y⌋₊) t ω‖ ^ 2) ^ q ∂μ :=
          integral_finsetSum _ hsum_int
      _ ≤ ∑ _m ∈ Finset.range M, C_sub * (1 / (M : ℝ)) ^ q *
            (1 / ((1 - q) * Real.sqrt L)) ^ q := Finset.sum_le_sum hterm_le
      _ = C_sub * ((M : ℝ) * (1 / (M : ℝ)) ^ q) * (1 / ((1 - q) * Real.sqrt L)) ^ q := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ C_sub * ((4 * Real.exp 2) * (1 + |(N : ℝ)|) ^ (q / 4)) *
            (1 / ((1 - q) * Real.sqrt L)) ^ q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_rpow hCsub_pos.le) (by positivity)
      _ = (4 * Real.exp 2 * C_sub) * (1 / ((1 - q) * Real.sqrt L)) ^ q *
            (1 + |(N : ℝ)|) ^ (q / 4) := by ring
      _ = C_Rad * (1 / ((1 - q) * Real.sqrt L)) ^ q * (1 + |(N : ℝ)|) ^ (q / 4) := rfl

private lemma rademacher_large_regime_moment :
    ∃ (C_Rad L_Rad : ℝ), 0 < C_Rad ∧ 200 ≤ L_Rad ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
        IsRademacherRandomMult μ f →
        ∀ {y q : ℝ}, 16 ≤ y → L_Rad ≤ Real.log (Real.log y) → 2 / 3 ≤ q → q < 1 →
        ∀ N : ℤ, |(N : ℝ)| ≤ (Real.log (Real.log y)) ^ 2 →
          ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ ≤
            C_Rad * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q *
              (1 + |(N : ℝ)|) ^ (q / 4) := by
  obtain ⟨C₀, L₀, hC₀, hL₀, h0⟩ := rademacher_large_regime_zero
  obtain ⟨C₁, L₁, hC₁, hL₁, h1⟩ := rademacher_large_regime_nonzero
  refine ⟨max C₀ C₁, max L₀ L₁, lt_of_lt_of_le hC₀ (le_max_left _ _),
    hL₀.trans (le_max_left _ _), fun {Ω} _ {μ} {f} hR {y q} hy hL hq_lo hq_hi N hN ↦ ?_⟩
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, mul_one]
    exact (h0 hR hy ((le_max_left _ _).trans hL) hq_lo hq_hi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (h1 hR hy ((le_max_right _ _).trans hL) hq_lo hq_hi N hN0 hN).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

/-! ### 2. Main Unified Critical-Chaos Moment Theorem -/

/-- **Unconditional proof of Harper's punctured local Euler-energy fractional-moment bound**
(A. J. Harper, *Forum Math. Pi* **8** (2020), e1, Section 4, Key Propositions 1–4):
there exists an absolute constant $C > 0$ such that for every Steinhaus or Rademacher
random multiplicative function $f$ on $(\Omega, \mu)$, every $y \ge 16$, every
$0 \le q < 1$, and every $N \in \mathbb{Z}$ with $|N| \le (\log \log y)^2$,
$\mathbb{E}[H_N^\circ(y)^q] \le C \, D_q(y)^q (1 + |N|)^{q / 4}$. -/
theorem harper_puncturedLocalEulerEnergy_moment_proved {Ω : Type*} [MeasurableSpace Ω] :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Ω) (f : ℕ → Ω → ℂ), IsRandomMultiplicative μ f →
      ∀ ⦃y q : ℝ⦄, 16 ≤ y → 0 ≤ q → q < 1 → ∀ N : ℤ,
        |(N : ℝ)| ≤ (Real.log (Real.log y)) ^ 2 →
        ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ ≤
          C * (criticalChaosScale q y) ^ q * (1 + |(N : ℝ)|) ^ (q / 4) := by
  obtain ⟨M₀, hM₀_ge1, hmert_bd⟩ := exists_mertens_punctured_moment_bound
  obtain ⟨C_St, L_St, hCSt_pos, hLSt_ge, hSt_large⟩ := steinhaus_large_regime_moment
  obtain ⟨C_Rad, L_Rad, hCRad_pos, hLRad_ge, hRad_large⟩ := rademacher_large_regime_moment
  let L₀ : ℝ := max L_St L_Rad
  have hL₀_ge1 : 1 ≤ L₀ := le_trans (by norm_num) ((le_max_right _ _).trans_eq' rfl |>.trans'
    (by linarith : (1 : ℝ) ≤ L_Rad))
  have hL₀_pos : 0 < L₀ := by linarith
  -- High-q constant C_hi for 2/3 ≤ q < 1, all y ≥ 16
  let C_hi : ℝ := max (M₀ * Real.sqrt L₀) (max C_St C_Rad)
  have hChi_ge1 : 1 ≤ C_hi := by
    have h1 : 1 ≤ M₀ * Real.sqrt L₀ := by
      have : 1 ≤ Real.sqrt L₀ := by rw [Real.le_sqrt zero_le_one hL₀_pos.le]; linarith
      nlinarith
    exact h1.trans (le_max_left _ _)
  have hChi_pos : 0 < C_hi := by linarith
  have hhigh_q : ∀ (μ : Measure Ω) (f : ℕ → Ω → ℂ), IsRandomMultiplicative μ f →
      ∀ ⦃y q : ℝ⦄, 16 ≤ y → 2 / 3 ≤ q → q < 1 → ∀ N : ℤ,
        |(N : ℝ)| ≤ (Real.log (Real.log y)) ^ 2 →
        ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ ≤
          C_hi * (criticalChaosScale q y) ^ q * (1 + |(N : ℝ)|) ^ (q / 4) := by
    intro μ f hf y q hy hq_lo hq_hi N hN
    have hq_pos : 0 < q := by linarith
    have hq_le1 : q ≤ 1 := hq_hi.le
    have hN_pow_ge1 : (1 : ℝ) ≤ (1 + |(N : ℝ)|) ^ (q / 4) :=
      Real.one_le_rpow (by linarith [abs_nonneg (N : ℝ)]) (by positivity)
    have hLL_gt1 : 1 < Real.log (Real.log y) := one_lt_log_log_of_sixteen_le hy
    have hLL_pos : 0 < Real.log (Real.log y) := by linarith
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_hi
    by_cases hD1 : (1 - q) * Real.sqrt (Real.log (Real.log y)) ≤ 1
    · -- Trivial regime: D_q(y) = 1
      have hD_eq : criticalChaosScale q y = 1 := by
        rw [criticalChaosScale_def, min_eq_left]
        exact (one_le_div (by positivity)).mpr hD1
      rw [hD_eq, Real.one_rpow, mul_one]
      have h1 := (hmert_bd hf hy hq_pos.le hq_le1 N).2
      have hM_le : M₀ ≤ C_hi := by
        have hs : 1 ≤ Real.sqrt L₀ := by rw [Real.le_sqrt zero_le_one hL₀_pos.le]; linarith
        exact (by nlinarith : M₀ ≤ M₀ * Real.sqrt L₀).trans (le_max_left _ _)
      calc ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ
          ≤ M₀ := h1
        _ ≤ C_hi * 1 := by linarith
        _ ≤ C_hi * (1 + |(N : ℝ)|) ^ (q / 4) := mul_le_mul_of_nonneg_left hN_pow_ge1 hChi_pos.le
    · push Not at hD1
      have hD_eq : criticalChaosScale q y = 1 / ((1 - q) * Real.sqrt (Real.log (Real.log y))) := by
        rw [criticalChaosScale_def, min_eq_right]
        exact (div_le_one (by positivity)).mpr hD1.le
      by_cases hL_small : Real.log (Real.log y) ≤ L₀
      · -- Small-y regime: D_q(y) ≥ 1 / √L₀
        have hD_ge : 1 / Real.sqrt L₀ ≤ criticalChaosScale q y := by
          rw [hD_eq]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h1 : (1 - q) ≤ 1 := by linarith
          have h2 : Real.sqrt (Real.log (Real.log y)) ≤ Real.sqrt L₀ :=
            Real.sqrt_le_sqrt hL_small
          nlinarith [Real.sqrt_nonneg (Real.log (Real.log y))]
        have hDq_ge : 1 / Real.sqrt L₀ ≤ (criticalChaosScale q y) ^ q := by
          have hs_ge1 : 1 ≤ Real.sqrt L₀ := by
            rw [Real.le_sqrt zero_le_one hL₀_pos.le]; linarith
          calc 1 / Real.sqrt L₀ = (1 / Real.sqrt L₀) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (1 / Real.sqrt L₀) ^ q :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity)
                  ((div_le_one (by positivity)).mpr hs_ge1) hq_le1
            _ ≤ (criticalChaosScale q y) ^ q :=
                Real.rpow_le_rpow (by positivity) hD_ge hq_pos.le
        have h1 := (hmert_bd hf hy hq_pos.le hq_le1 N).2
        have hM_le : M₀ ≤ C_hi * (criticalChaosScale q y) ^ q := by
          have hs_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀_pos
          calc M₀ = (M₀ * Real.sqrt L₀) * (1 / Real.sqrt L₀) := by field_simp [hs_pos.ne']
            _ ≤ C_hi * (criticalChaosScale q y) ^ q :=
                mul_le_mul (le_max_left _ _) hDq_ge (by positivity) hChi_pos.le
        exact h1.trans (hM_le.trans (by
          have hDq_nn : 0 ≤ (criticalChaosScale q y) ^ q := le_trans (by positivity) hDq_ge
          calc C_hi * (criticalChaosScale q y) ^ q
              = C_hi * (criticalChaosScale q y) ^ q * 1 := (mul_one _).symm
            _ ≤ C_hi * (criticalChaosScale q y) ^ q * (1 + |(N : ℝ)|) ^ (q / 4) :=
                mul_le_mul_of_nonneg_left hN_pow_ge1 (mul_nonneg hChi_pos.le hDq_nn)))
      · -- Large-y regime: L₀ < log log y
        push Not at hL_small
        rw [hD_eq]
        rcases isRandomMultiplicative_iff.mp hf with hS | hR
        · have hres := hSt_large hS hy ((le_max_left _ _).trans hL_small.le) hq_lo hq_hi N
          refine hres.trans ?_
          have hC : C_St ≤ C_hi := (le_max_left _ _).trans (le_max_right _ _)
          calc C_St * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q
              ≤ C_hi * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q :=
                mul_le_mul_of_nonneg_right hC (by positivity)
            _ = C_hi * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q * 1 :=
                (mul_one _).symm
            _ ≤ C_hi * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) ^ q *
                  (1 + |(N : ℝ)|) ^ (q / 4) :=
                mul_le_mul_of_nonneg_left hN_pow_ge1 (by positivity)
        · have hres := hRad_large hR hy ((le_max_right _ _).trans hL_small.le) hq_lo hq_hi N hN
          have hC : C_Rad ≤ C_hi := (le_max_right _ _).trans (le_max_right _ _)
          exact hres.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))
  -- Extend from 2/3 ≤ q < 1 to all 0 ≤ q < 1 via Jensen
  refine ⟨3 * C_hi, by positivity, fun μ f hf y q hy hq0 hq_hi N hN ↦ ?_⟩
  by_cases hq_ge : 2 / 3 ≤ q
  · refine (hhigh_q μ f hf hy hq_ge hq_hi N hN).trans ?_
    have hy_e : Real.exp 1 < y := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hy
    have hD_pos : 0 < criticalChaosScale q y := criticalChaosScale_pos hq_hi hy_e
    have hN_pos : 0 < (1 + |(N : ℝ)|) ^ (q / 4) :=
      Real.rpow_pos_of_pos (by linarith [abs_nonneg (N : ℝ)]) _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hD_pos q).le) hN_pos.le
  · push Not at hq_ge
    have := hf.isProbabilityMeasure
    obtain ⟨hmeas_p, _, hnn_p, _⟩ := measurable_and_integrable_punctured hf hy N
    have h23_int : Integrable (fun ω ↦ (puncturedLocalEulerEnergy f y N ω) ^ (2 / 3 : ℝ)) μ :=
      (hmert_bd hf hy (by norm_num) (by norm_num) N).1
    have h23_bd := hhigh_q μ f hf hy le_rfl (by norm_num : (2 / 3 : ℝ) < 1) N hN
    set r : ℝ := q / (2 / 3)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := by dsimp [r]; linarith
    have hy_e : Real.exp 1 < y := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hy
    have hD23_pos : 0 < criticalChaosScale (2 / 3) y := criticalChaosScale_pos (by norm_num) hy_e
    have hDq_pos : 0 < criticalChaosScale q y := criticalChaosScale_pos hq_hi hy_e
    set A : ℝ := C_hi * (criticalChaosScale (2 / 3) y) ^ (2 / 3 : ℝ) *
      (1 + |(N : ℝ)|) ^ ((2 / 3 : ℝ) / 4)
    have hA_pos : 0 < A := by
      have : 0 < (1 + |(N : ℝ)|) ^ ((2 / 3 : ℝ) / 4) :=
        Real.rpow_pos_of_pos (by linarith [abs_nonneg (N : ℝ)]) _
      exact mul_pos (mul_pos hChi_pos (Real.rpow_pos_of_pos hD23_pos _)) this
    have hjen := (jensen_rpow_le (hmeas_p.pow_const (2 / 3 : ℝ))
      (fun ω ↦ Real.rpow_nonneg (hnn_p ω) _) h23_int hr0 hr1 hA_pos h23_bd).2
    have heq_fn : (fun ω ↦ ((puncturedLocalEulerEnergy f y N ω) ^ (2 / 3 : ℝ)) ^ r) =
        fun ω ↦ (puncturedLocalEulerEnergy f y N ω) ^ q := by
      ext ω
      rw [← Real.rpow_mul (hnn_p ω)]
      congr 1; dsimp [r]; ring
    rw [heq_fn] at hjen
    refine hjen.trans ?_
    have hD_cmp : criticalChaosScale (2 / 3) y ≤ 3 * criticalChaosScale q y := by
      have hLL_pos : 0 < Real.log (Real.log y) := by
        linarith [one_lt_log_log_of_sixteen_le hy]
      rw [criticalChaosScale_def, criticalChaosScale_def, mul_min_of_nonneg _ _ (by norm_num)]
      refine min_le_min (by norm_num) ?_
      have h1q_le : 1 - q ≤ 3 * (1 - 2 / 3) := by linarith
      have hs : 0 < Real.sqrt (Real.log (Real.log y)) := Real.sqrt_pos.mpr hLL_pos
      rw [show 3 * (1 / ((1 - q) * Real.sqrt (Real.log (Real.log y)))) =
          1 / (((1 - q) / 3) * Real.sqrt (Real.log (Real.log y))) by
        have h1q : 0 < 1 - q := sub_pos.mpr hq_hi
        field_simp [h1q.ne', hs.ne']]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) hs.le)
    have hA_rpow : A ^ r = C_hi ^ r * (criticalChaosScale (2 / 3) y) ^ q *
        (1 + |(N : ℝ)|) ^ (q / 4) := by
      dsimp [A]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hChi_pos.le (by positivity),
        ← Real.rpow_mul hD23_pos.le,
        ← Real.rpow_mul (by linarith [abs_nonneg (N : ℝ)])]
      have h1 : (2 / 3 : ℝ) * r = q := by dsimp [r]; ring
      have h2 : (2 / 3 : ℝ) / 4 * r = q / 4 := by dsimp [r]; ring
      rw [h1, h2]
    rw [hA_rpow]
    have hC_r : C_hi ^ r ≤ C_hi := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hChi_ge1 hr1
    have hD_q : (criticalChaosScale (2 / 3) y) ^ q ≤ 3 * (criticalChaosScale q y) ^ q := by
      calc (criticalChaosScale (2 / 3) y) ^ q
          ≤ (3 * criticalChaosScale q y) ^ q :=
            Real.rpow_le_rpow hD23_pos.le hD_cmp hq0
        _ = (3 : ℝ) ^ q * (criticalChaosScale q y) ^ q :=
            Real.mul_rpow (by norm_num) hDq_pos.le
        _ ≤ 3 * (criticalChaosScale q y) ^ q :=
            mul_le_mul_of_nonneg_right
              (by simpa [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hq_hi.le)
              (by positivity)
    calc C_hi ^ r * (criticalChaosScale (2 / 3) y) ^ q * (1 + |(N : ℝ)|) ^ (q / 4)
        ≤ C_hi * (3 * (criticalChaosScale q y) ^ q) * (1 + |(N : ℝ)|) ^ (q / 4) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hC_r hD_q (by positivity) hChi_pos.le) (by positivity)
      _ = 3 * C_hi * (criticalChaosScale q y) ^ q * (1 + |(N : ℝ)|) ^ (q / 4) := by ring

end PaperLib.RandomMultiplicative

end

end
