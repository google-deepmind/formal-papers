module

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Stieltjes Tail Kernel and Bernstein Convolution Fractional Operators

Defines the Stieltjes tail kernel $\nu_f(t) = a + \nu((t, \infty))$ attached to a Bernstein
Lévy–Khintchine triplet $(a, b, \nu)$ on $\mathbb{R}_{\ge 0}$, establishes its finiteness guard on
$(0, \infty)$, antitonicity, almost-everywhere continuity, local integrability, and exact unilateral
Laplace transform, and defines the generalized Caputo–Bernstein and Riemann–Liouville–Bernstein
convolution derivatives $\mathcal{D}_t^f u$ and $\mathbb{D}_t^f u$.

## Main declarations

- `MeasureTheory.bernsteinTail`, `MeasureTheory.bernsteinTail_def`: Stieltjes tail kernel
  $\nu_f(t)$.
- `MeasureTheory.bernsteinTail_measure_Ioi_lt_top`: finiteness guard $\nu((t, \infty)) < \infty$ on
  $(0, \infty)$.
- `MeasureTheory.bernsteinTail_nonneg`, `MeasureTheory.bernsteinTail_antitoneOn`,
  `MeasureTheory.measurable_bernsteinTail`, `MeasureTheory.eventually_continuousAt_bernsteinTail`:
  monotonicity, measurability, and almost-everywhere continuity on $(0, \infty)$.
- `MeasureTheory.integrableOn_bernsteinTail_Ioc`, `MeasureTheory.integral_Ioc_bernsteinTail`:
  local integrability and explicit integral $\int_0^T \nu_f(t)\,\mathrm{d}t$.
- `MeasureTheory.integrableOn_exp_neg_mul_bernsteinTail`,
  `MeasureTheory.integral_Ioi_exp_neg_mul_bernsteinTail`,
  `MeasureTheory.laplace_bernsteinTail_eq`:
  exponential integrability and exact Laplace identity
  $x\bigl(b + \int_0^\infty \mathrm{e}^{-x s} \nu_f(s)\,\mathrm{d}s\bigr) = f(x)$.
- `MeasureTheory.bernsteinCaputoDeriv`, `MeasureTheory.bernsteinCaputoDeriv_def`,
  `MeasureTheory.bernsteinRLDeriv`, `MeasureTheory.bernsteinRLDeriv_def`: generalized
  Caputo–Bernstein and Riemann–Liouville–Bernstein convolution derivatives with linearity and
  scaling API.

## References

* Fabrizio Cinque, Enzo Orsingher, *Interacting point processes*, arXiv:2510.12531 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Stieltjes Tail Function and Its Laplace Transform -/

section Tail

private lemma sigmaFinite_of_isBernsteinLevyMeasure {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) : SigmaFinite ν := by
  let S : ℕ → Set ℝ≥0 := fun n ↦
    if n = 0 then {0} else {u : ℝ≥0 | (1 / (n : ℝ)) ≤ min 1 (u : ℝ)}
  refine ⟨⟨⟨S, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · dsimp only [S]
    split_ifs
    · simp only [hν.measure_singleton_zero, ENNReal.zero_lt_top]
    · exact hν.integrable_min_one.measure_ge_lt_top (by positivity)
  · ext u
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hu : u = 0
    · exact ⟨0, by simp [S, hu]⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (lt_min zero_lt_one (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)))
      exact ⟨n + 1, by
        simpa only [S, Nat.succ_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, Nat.cast_add,
          Nat.cast_one] using hn.le⟩

/-- Stieltjes tail kernel $\nu_f(t) = a + \nu((t, \infty))$ attached to a killing coefficient
$a \in \mathbb{R}$ and a measure $\nu$ on $\mathbb{R}_{\ge 0}$. Guarded on $(0, \infty)$ by
`bernsteinTail_measure_Ioi_lt_top` when $\nu$ is a Bernstein Lévy measure; at $t \le 0$ the tail
set reduces to $(0, \infty)$, where an infinite measure hits `ENNReal.toReal ⊤ = 0`. -/
noncomputable def bernsteinTail (a : ℝ) (ν : Measure ℝ≥0) (t : ℝ) : ℝ :=
  a + (ν (Ioi t.toNNReal)).toReal

/-- Definitional unfolding of `MeasureTheory.bernsteinTail`. -/
lemma bernsteinTail_def (a : ℝ) (ν : Measure ℝ≥0) (t : ℝ) :
    bernsteinTail a ν t = a + (ν (Ioi t.toNNReal)).toReal := rfl

/-- At nonpositive $t$, `bernsteinTail a ν t` collapses to its value at $0$. -/
@[simp, grind =]
theorem bernsteinTail_of_nonpos (a : ℝ) (ν : Measure ℝ≥0) {t : ℝ} (ht : t ≤ 0) :
    bernsteinTail a ν t = a + (ν (Ioi 0)).toReal := by
  simp [bernsteinTail_def, Real.toNNReal_of_nonpos ht]

/-- Value of `bernsteinTail` at $t = 0$. -/
@[grind =]
theorem bernsteinTail_zero (a : ℝ) (ν : Measure ℝ≥0) :
    bernsteinTail a ν 0 = a + (ν (Ioi 0)).toReal :=
  bernsteinTail_of_nonpos a ν le_rfl

/-- For the zero Lévy measure, `bernsteinTail a 0 t = a`. -/
@[simp, grind =]
theorem bernsteinTail_zero_measure (a t : ℝ) :
    bernsteinTail a (0 : Measure ℝ≥0) t = a := by
  simp [bernsteinTail_def]

/-- Finiteness guard on $(0, \infty)$: for any Bernstein Lévy measure $\nu$ and $t > 0$,
$\nu((t, \infty)) < \infty$. -/
theorem bernsteinTail_measure_Ioi_lt_top {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    {t : ℝ} (ht : 0 < t) : ν (Ioi t.toNNReal) < ⊤ := by
  have hsub : Ioi t.toNNReal ⊆ {w : ℝ≥0 | min 1 t ≤ min 1 (w : ℝ)} := by
    intro w hw
    have htw : t < (w : ℝ) := by
      rw [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le] at hw
      exact hw
    exact min_le_min_left 1 htw.le
  exact (measure_mono hsub).trans_lt (hν.integrable_min_one.measure_ge_lt_top (lt_min one_pos ht))

/-- When $a \ge 0$, `bernsteinTail a ν t` is nonnegative everywhere. -/
theorem bernsteinTail_nonneg {a : ℝ} (ha : 0 ≤ a) (ν : Measure ℝ≥0) (t : ℝ) :
    0 ≤ bernsteinTail a ν t :=
  add_nonneg ha ENNReal.toReal_nonneg

/-- On $(0, \infty)$, `bernsteinTail a ν` is antitone whenever $\nu$ is a Bernstein Lévy measure. -/
theorem bernsteinTail_antitoneOn (a : ℝ) {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν) :
    AntitoneOn (bernsteinTail a ν) (Ioi 0) := by
  intro s hs t _ hst
  rw [bernsteinTail_def, bernsteinTail_def]
  refine add_le_add_right ?_ a
  exact ENNReal.toReal_mono (bernsteinTail_measure_Ioi_lt_top hν hs).ne
    (measure_mono (Ioi_subset_Ioi (Real.toNNReal_mono hst)))

/-- `bernsteinTail a ν` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_bernsteinTail (a : ℝ) (ν : Measure ℝ≥0) :
    Measurable (bernsteinTail a ν) := by
  have hanti : Antitone fun t : ℝ ↦ ν (Ioi t.toNNReal) := fun _ _ hst ↦
    measure_mono (Ioi_subset_Ioi (Real.toNNReal_mono hst))
  exact measurable_const.add hanti.measurable.ennreal_toReal

/-- `bernsteinTail a ν` is strongly measurable with respect to any measure on $\mathbb{R}$. -/
theorem aestronglyMeasurable_bernsteinTail (a : ℝ) (ν : Measure ℝ≥0) (μ : Measure ℝ) :
    AEStronglyMeasurable (bernsteinTail a ν) μ :=
  (measurable_bernsteinTail a ν).aestronglyMeasurable

/-- Because `bernsteinTail a ν` is antitone on $(0, \infty)$, it is continuous almost everywhere on
$(0, \infty)$. -/
theorem eventually_continuousAt_bernsteinTail (a : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (bernsteinTail a ν) t := by
  let S : Set ℝ := {t ∈ Ioi (0 : ℝ) | ¬ ContinuousAt (bernsteinTail a ν) t}
  have hS_cnt : S.Countable := by
    have hsub : S ⊆ ⋃ n : ℕ, {t ∈ Ioi (1 / ((n : ℝ) + 1)) |
        ¬ ContinuousAt (bernsteinTail a ν) t} := by
      intro t ⟨ht0, hnc⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht0
      refine mem_iUnion.mpr ⟨n, ⟨mem_Ioi.mpr ?_, hnc⟩⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hn
    refine Set.Countable.mono hsub (Set.countable_iUnion fun n ↦ ?_)
    let c : ℝ := 1 / ((n : ℝ) + 1)
    have hc : 0 < c := one_div_pos.mpr (Nat.cast_add_one_pos n)
    let g : ℝ → ℝ := fun t ↦ if c ≤ t then bernsteinTail a ν t else bernsteinTail a ν c
    have hg_anti : Antitone g := by
      intro s t hst
      dsimp only [g]
      split_ifs with ht hs hs
      · exact bernsteinTail_antitoneOn a hν (hc.trans_le hs) (hc.trans_le ht) hst
      · exact bernsteinTail_antitoneOn a hν hc (hc.trans_le ht) ht
      · exact absurd (hs.trans hst) ht
      · exact le_rfl
    refine hg_anti.countable_not_continuousAt.mono ?_
    rintro t ⟨htc, hnt⟩
    refine fun hct ↦ hnt (hct.congr ?_)
    filter_upwards [Ioi_mem_nhds htc] with y hy
    have hcy : c ≤ y := (mem_Ioi.mp hy).le
    dsimp only [g]
    split_ifs
    rfl
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
  exact (hS_cnt.mono (show {t | ¬ ContinuousAt (bernsteinTail a ν) t} ∩ Ioi 0 ⊆ S from
    fun _ ht ↦ ⟨ht.2, ht.1⟩)).measure_zero volume

private lemma lintegral_Ioc_tail_eq {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    (T : ℝ) :
    ∫⁻ t in Ioc (0 : ℝ) T, ν (Ioi t.toNNReal) =
      ∫⁻ w : ℝ≥0, ENNReal.ofReal (min (w : ℝ) T) ∂ν := by
  have : SigmaFinite ν := sigmaFinite_of_isBernsteinLevyMeasure hν
  let K : ℝ → ℝ≥0 → ℝ≥0∞ := fun t w ↦ if t < (w : ℝ) then 1 else 0
  have hlt_meas : MeasurableSet {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)} :=
    measurableSet_lt measurable_fst (by fun_prop)
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite hlt_meas measurable_const measurable_const
  have hinner_t : ∀ t ∈ Ioc (0 : ℝ) T, ν (Ioi t.toNNReal) = ∫⁻ w : ℝ≥0, K t w ∂ν := by
    intro t ht
    have heq : Ioi t.toNNReal = {w : ℝ≥0 | t < (w : ℝ)} := by
      ext w
      rw [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.1.le, Set.mem_ofPred_eq]
    have hset : MeasurableSet {w : ℝ≥0 | t < (w : ℝ)} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [heq, ← lintegral_indicator_one hset]
    refine lintegral_congr fun w ↦ ?_
    by_cases htw : t < (w : ℝ) <;> simp [K, htw]
  rw [setLIntegral_congr_fun measurableSet_Ioc hinner_t,
    lintegral_lintegral_swap hK_meas.aemeasurable]
  refine lintegral_congr fun w ↦ ?_
  have heq_i : ∀ t : ℝ, K t w = (Iio (w : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := fun t ↦ by
    by_cases htw : t < (w : ℝ) <;> simp [K, htw]
  simp_rw [heq_i]
  rw [setLIntegral_indicator measurableSet_Iio,
    show Iio (w : ℝ) ∩ Ioc (0 : ℝ) T =
      if (w : ℝ) ≤ T then Ioo (0 : ℝ) (w : ℝ) else Ioc (0 : ℝ) T by
      ext t
      split_ifs with hwT
      · simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
        exact ⟨fun ⟨htw, ⟨ht0, _⟩⟩ ↦ ⟨ht0, htw⟩,
          fun ⟨ht0, htw⟩ ↦ ⟨htw, ⟨ht0, htw.le.trans hwT⟩⟩⟩
      · push Not at hwT
        simp only [mem_inter_iff, mem_Iio, mem_Ioc, and_iff_right_iff_imp]
        intro ht
        exact ht.2.trans_lt hwT]
  split_ifs with hwT
  · simp [Real.volume_Ioo, sub_zero, min_eq_left hwT]
  · push Not at hwT
    simp [Real.volume_Ioc, sub_zero, min_eq_right hwT.le]

/-- `bernsteinTail a ν` is integrable on `(0, T]` for every $T \in \mathbb{R}$ whenever $\nu$ is a
Bernstein Lévy measure. -/
theorem integrableOn_bernsteinTail_Ioc (a : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) (T : ℝ) :
    IntegrableOn (bernsteinTail a ν) (Ioc 0 T) := by
  have hmeas_tail : AEStronglyMeasurable (fun t : ℝ ↦ (ν (Ioi t.toNNReal)).toReal)
      (volume.restrict (Ioc 0 T)) :=
    ((measurable_bernsteinTail 0 ν).comp measurable_id).aestronglyMeasurable.congr
      (Eventually.of_forall fun t ↦ by simp [bernsteinTail_def])
  have hfin_int : ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal ‖(ν (Ioi t.toNNReal)).toReal‖ < ⊤ := by
    have hcongr : ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal ‖(ν (Ioi t.toNNReal)).toReal‖ =
        ∫⁻ t in Ioc (0 : ℝ) T, ν (Ioi t.toNNReal) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (bernsteinTail_measure_Ioi_lt_top hν ht.1).ne]
    rw [hcongr, lintegral_Ioc_tail_eq hν T]
    have hle : ∫⁻ w : ℝ≥0, ENNReal.ofReal (min (w : ℝ) T) ∂ν ≤
        ENNReal.ofReal (max 1 T) * ∫⁻ w : ℝ≥0, ENNReal.ofReal (min 1 (w : ℝ)) ∂ν := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono fun w ↦ ?_
      rw [← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_left 1 T))]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hw : (w : ℝ) ≤ 1
      · rw [min_eq_right hw]
        exact (min_le_left _ _).trans (le_mul_of_one_le_left w.coe_nonneg (le_max_left 1 T))
      · push Not at hw
        rw [min_eq_left hw.le, mul_one]
        exact (min_le_right _ _).trans (le_max_right 1 T)
    refine hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    have hmin_nn : 0 ≤ᵐ[ν] fun w : ℝ≥0 ↦ min 1 (w : ℝ) :=
      Eventually.of_forall fun w ↦ le_min zero_le_one w.coe_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hν.integrable_min_one hmin_nn]
    exact ENNReal.ofReal_lt_top
  have hint_tail : IntegrableOn (fun t : ℝ ↦ (ν (Ioi t.toNNReal)).toReal) (Ioc 0 T) :=
    ⟨hmeas_tail, by simpa [hasFiniteIntegral_iff_norm] using hfin_int⟩
  exact ((integrableOn_const (C := a) (hs := measure_Ioc_lt_top.ne)).add hint_tail).congr_fun
    (fun _ _ ↦ rfl) measurableSet_Ioc

/-- Exact integral of `bernsteinTail a ν` on `(0, T]`:
$\int_0^T \nu_f(t)\,\mathrm{d}t = a T + \int_{[0, \infty)} \min(w, T)\,\mathrm{d}\nu(w)$. -/
theorem integral_Ioc_bernsteinTail (a : ℝ) {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Ioc 0 T, bernsteinTail a ν t = a * T + ∫ w : ℝ≥0, min (w : ℝ) T ∂ν := by
  have hint_min : Integrable (fun w : ℝ≥0 ↦ min (w : ℝ) T) ν := by
    refine (hν.integrable_min_one.const_mul (max 1 T)).mono' (by fun_prop) ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (le_min w.coe_nonneg hT)]
    by_cases hw : (w : ℝ) ≤ 1
    · rw [min_eq_right hw]
      exact (min_le_left _ _).trans (le_mul_of_one_le_left w.coe_nonneg (le_max_left 1 T))
    · push Not at hw
      rw [min_eq_left hw.le, mul_one]
      exact (min_le_right _ _).trans (le_max_right 1 T)
  have hint_tail : IntegrableOn (fun t : ℝ ↦ (ν (Ioi t.toNNReal)).toReal) (Ioc 0 T) := by
    have hsub := (integrableOn_bernsteinTail_Ioc a hν T).sub
      (integrableOn_const (C := a) (hs := measure_Ioc_lt_top.ne))
    refine hsub.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    simp [bernsteinTail_def]
  have htail_eq : ∫ t in Ioc 0 T, (ν (Ioi t.toNNReal)).toReal = ∫ w : ℝ≥0, min (w : ℝ) T ∂ν := by
    have heq_enn : ENNReal.ofReal (∫ t in Ioc 0 T, (ν (Ioi t.toNNReal)).toReal) =
        ENNReal.ofReal (∫ w : ℝ≥0, min (w : ℝ) T ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_tail
            (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
        ofReal_integral_eq_lintegral_ofReal hint_min
          (Eventually.of_forall fun w ↦ le_min w.coe_nonneg hT)]
      have hcongr : ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (ν (Ioi t.toNNReal)).toReal =
          ∫⁻ t in Ioc (0 : ℝ) T, ν (Ioi t.toNNReal) :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          ENNReal.ofReal_toReal (bernsteinTail_measure_Ioi_lt_top hν ht.1).ne
      rw [hcongr, lintegral_Ioc_tail_eq hν T]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ ENNReal.toReal_nonneg)
      (integral_nonneg fun w ↦ le_min w.coe_nonneg hT)).mp heq_enn
  rw [show (fun t ↦ bernsteinTail a ν t) = fun t ↦ a + (ν (Ioi t.toNNReal)).toReal from
      funext fun _ ↦ rfl,
    integral_add (integrableOn_const (C := a) (hs := measure_Ioc_lt_top.ne)) hint_tail,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT, sub_zero, mul_comm _ a,
    htail_eq]

private lemma lintegral_Ioi_exp_neg_mul_tail_eq {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {x : ℝ} (hx : 0 < x) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x * s))) * ν (Ioi s.toNNReal) =
      ENNReal.ofReal (bernsteinLevyJumpExponent ν x / x) := by
  have : SigmaFinite ν := sigmaFinite_of_isBernsteinLevyMeasure hν
  let K : ℝ → ℝ≥0 → ℝ≥0∞ := fun s w ↦
    if s < (w : ℝ) then ENNReal.ofReal (Real.exp (-(x * s))) else 0
  have hlt_meas : MeasurableSet {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)} :=
    measurableSet_lt measurable_fst (by fun_prop)
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite hlt_meas (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const
  have hinner_s : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(x * s))) * ν (Ioi s.toNNReal) = ∫⁻ w : ℝ≥0, K s w ∂ν := by
    intro s hs
    have hiff : ∀ w : ℝ≥0, w ∈ Ioi s.toNNReal ↔ s < (w : ℝ) := fun w ↦ by
      rw [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal s (mem_Ioi.mp hs).le]
    have heq_s : ∀ w : ℝ≥0, K s w = (Ioi s.toNNReal).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-(x * s)))) w := fun w ↦ by
      by_cases hw : w ∈ Ioi s.toNNReal
      · simp [K, (hiff w).mp hw, indicator_of_mem hw]
      · simp [K, mt (hiff w).mpr hw, indicator_of_notMem hw]
    simp_rw [heq_s]
    rw [lintegral_indicator_const measurableSet_Ioi, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_s,
    lintegral_lintegral_swap hK_meas.aemeasurable]
  have hinner_w : ∀ w : ℝ≥0,
      (∫⁻ s in Ioi (0 : ℝ), K s w) = ENNReal.ofReal ((1 - Real.exp (-(x * (w : ℝ)))) / x) := by
    intro w
    by_cases hw : w = 0
    · subst hw
      have h0 : ∀ s ∈ Ioi (0 : ℝ), K s (0 : ℝ≥0) = 0 := fun s hs ↦ by
        simp [K, not_lt.mpr (mem_Ioi.mp hs).le]
      rw [setLIntegral_congr_fun measurableSet_Ioi h0]
      simp
    · have hw_pos : 0 < (w : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
      have hcongr : ∫⁻ s in Ioi (0 : ℝ), K s w =
          ∫⁻ s in Ioi (0 : ℝ), (Ioo (0 : ℝ) (w : ℝ)).indicator
            (fun s ↦ ENNReal.ofReal (Real.exp (-(x * s)))) s := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        by_cases hsw : s < (w : ℝ)
        · simp [K, hsw, indicator_of_mem (show s ∈ Ioo 0 (w : ℝ) from ⟨hs, hsw⟩)]
        · simp [K, hsw]
      rw [hcongr, setLIntegral_indicator measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self]
      have hint_exp : IntegrableOn (fun s : ℝ ↦ Real.exp (-(x * s))) (Ioo 0 (w : ℝ)) :=
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw_pos.le,
        show (fun s : ℝ ↦ Real.exp (-(x * s))) = fun s ↦ Real.exp (-x * s) by
          ext s; ring_nf,
        intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hx.ne'),
        integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hx.ne']
      ring
  simp_rw [hinner_w]
  have hint_jump : Integrable (fun w : ℝ≥0 ↦ (1 - Real.exp (-(x * (w : ℝ)))) / x) ν :=
    (integrable_one_sub_exp_neg_mul_of_integrable_min_one hν.integrable_min_one hx.le).div_const x
  have hjump_nn : 0 ≤ᵐ[ν] fun w : ℝ≥0 ↦ (1 - Real.exp (-(x * (w : ℝ)))) / x :=
    Eventually.of_forall fun w ↦
      div_nonneg (sub_nonneg.mpr (exp_neg_mul_le_one hx.le w)) hx.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_jump hjump_nn, integral_div,
    bernsteinLevyJumpExponent_apply]

/-- For $x > 0$ and a Bernstein Lévy measure $\nu$, $s \mapsto \mathrm{e}^{-x s} \nu_f(s)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_bernsteinTail (a : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s ↦ Real.exp (-(x * s)) * bernsteinTail a ν s) (Ioi 0) := by
  have hint_a : IntegrableOn (fun s : ℝ ↦ Real.exp (-(x * s)) * a) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).mul_const a).congr
      (Eventually.of_forall fun s ↦ by simp only [neg_mul])
  have hmeas_exp : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (-(x * s)))
      (volume.restrict (Ioi 0)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable
  have hmeas_tail : AEStronglyMeasurable
      (fun s : ℝ ↦ Real.exp (-(x * s)) * (ν (Ioi s.toNNReal)).toReal)
      (volume.restrict (Ioi 0)) :=
    (hmeas_exp.mul (aestronglyMeasurable_bernsteinTail 0 ν (volume.restrict (Ioi 0)))).congr
      (Eventually.of_forall fun s ↦ by simp [bernsteinTail_def])
  have hfin : ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal ‖Real.exp (-(x * s)) * (ν (Ioi s.toNNReal)).toReal‖ < ⊤ := by
    have hcongr : ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal ‖Real.exp (-(x * s)) * (ν (Ioi s.toNNReal)).toReal‖ =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x * s))) * ν (Ioi s.toNNReal) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_toReal (bernsteinTail_measure_Ioi_lt_top hν hs).ne]
    rw [hcongr, lintegral_Ioi_exp_neg_mul_tail_eq hν hx]
    exact ENNReal.ofReal_lt_top
  have hint_tail : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(x * s)) * (ν (Ioi s.toNNReal)).toReal) (Ioi 0) :=
    ⟨hmeas_tail, by simpa [hasFiniteIntegral_iff_norm] using hfin⟩
  exact (hint_a.add hint_tail).congr_fun (fun s _ ↦ by
    rw [Pi.add_apply, bernsteinTail_def, mul_add]) measurableSet_Ioi

/-- Exact unilateral Laplace transform of the tail kernel `bernsteinTail a ν` at $x > 0$:
$\int_0^\infty \mathrm{e}^{-x s} \nu_f(s)\,\mathrm{d}s =
\frac{a + \int_{[0, \infty)} (1 - \mathrm{e}^{-x w})\,\mathrm{d}\nu(w)}{x}$. -/
theorem integral_Ioi_exp_neg_mul_bernsteinTail (a : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {x : ℝ} (hx : 0 < x) :
    ∫ s in Ioi 0, Real.exp (-(x * s)) * bernsteinTail a ν s =
      (a + bernsteinLevyJumpExponent ν x) / x := by
  have hint_a : IntegrableOn (fun s : ℝ ↦ Real.exp (-(x * s)) * a) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).mul_const a).congr
      (Eventually.of_forall fun s ↦ by simp only [neg_mul])
  have hint_tail : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(x * s)) * (ν (Ioi s.toNNReal)).toReal) (Ioi 0) := by
    have hsub := (integrableOn_exp_neg_mul_bernsteinTail a hν hx).sub hint_a
    refine hsub.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    simp [bernsteinTail_def, mul_add]
  have heq_a : ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * a = a / x := by
    have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hx) 0
    simp only [mul_zero, Real.exp_zero] at h
    calc ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * a
        = (∫ s in Ioi (0 : ℝ), Real.exp (-x * s)) * a := by
          rw [← integral_mul_const]
          exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring_nf
      _ = (-1 / -x) * a := by rw [h]
      _ = a / x := by ring
  have heq_tail : ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * (ν (Ioi s.toNNReal)).toReal =
      bernsteinLevyJumpExponent ν x / x := by
    have heq_enn : ENNReal.ofReal
        (∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * (ν (Ioi s.toNNReal)).toReal) =
        ENNReal.ofReal (bernsteinLevyJumpExponent ν x / x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_tail
        (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)]
      have hcongr : ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(x * s)) * (ν (Ioi s.toNNReal)).toReal) =
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x * s))) * ν (Ioi s.toNNReal) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_toReal (bernsteinTail_measure_Ioi_lt_top hν hs).ne]
      rw [hcongr, lintegral_Ioi_exp_neg_mul_tail_eq hν hx]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
      (div_nonneg (bernsteinLevyJumpExponent_nonneg ν hx.le) hx.le)).mp heq_enn
  rw [show (fun s ↦ Real.exp (-(x * s)) * bernsteinTail a ν s) =
      fun s ↦ Real.exp (-(x * s)) * a + Real.exp (-(x * s)) * (ν (Ioi s.toNNReal)).toReal from
      funext fun s ↦ by simp [bernsteinTail_def, mul_add],
    integral_add hint_a hint_tail, heq_a, heq_tail, add_div]

/-- Exact Lévy–Khintchine identity via the Stieltjes tail Laplace transform: for $x > 0$,
$x \bigl(b + \int_0^\infty \mathrm{e}^{-x s} \nu_f(s)\,\mathrm{d}s\bigr) = f(x)$. -/
theorem laplace_bernsteinTail_eq (a b : ℝ) {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    {x : ℝ} (hx : 0 < x) :
    x * (b + ∫ s in Ioi 0, Real.exp (-(x * s)) * bernsteinTail a ν s) =
      bernsteinLevyKhintchineExponent a b ν x := by
  rw [integral_Ioi_exp_neg_mul_bernsteinTail a hν hx, bernsteinLevyKhintchineExponent_apply]
  field_simp [hx.ne']
  ring

end Tail

/-! ### Generalized Caputo–Bernstein and Riemann–Liouville–Bernstein Derivatives -/

section Operators

/-- Generalized Caputo–Bernstein convolution derivative
$(\mathcal{D}_t^f u)(t) = b\,u'(t) + \int_{(0, t]} u'(t - s)\,\nu_f(s)\,\mathrm{d}s$. -/
noncomputable def bernsteinCaputoDeriv (a b : ℝ) (ν : Measure ℝ≥0) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  b * deriv u t + ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s

/-- Definitional unfolding of `MeasureTheory.bernsteinCaputoDeriv`. -/
lemma bernsteinCaputoDeriv_def (a b : ℝ) (ν : Measure ℝ≥0) (u : ℝ → ℝ) (t : ℝ) :
    bernsteinCaputoDeriv a b ν u t =
      b * deriv u t + ∫ s in Ioc 0 t, deriv u (t - s) * bernsteinTail a ν s := rfl

/-- Generalized Riemann–Liouville–Bernstein convolution derivative
$(\mathbb{D}_t^f u)(t) = b\,u'(t) + \frac{\mathrm{d}}{\mathrm{d}t}\int_{(0, t]}
u(t - s)\,\nu_f(s)\,\mathrm{d}s$. -/
noncomputable def bernsteinRLDeriv (a b : ℝ) (ν : Measure ℝ≥0) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  b * deriv u t + deriv (fun τ ↦ ∫ s in Ioc 0 τ, u (τ - s) * bernsteinTail a ν s) t

/-- Definitional unfolding of `MeasureTheory.bernsteinRLDeriv`. -/
lemma bernsteinRLDeriv_def (a b : ℝ) (ν : Measure ℝ≥0) (u : ℝ → ℝ) (t : ℝ) :
    bernsteinRLDeriv a b ν u t =
      b * deriv u t + deriv (fun τ ↦ ∫ s in Ioc 0 τ, u (τ - s) * bernsteinTail a ν s) t := rfl

/-- For $t \le 0$, the integral term of `bernsteinCaputoDeriv` vanishes, leaving $b\,u'(t)$. -/
@[grind =]
theorem bernsteinCaputoDeriv_of_nonpos (a b : ℝ) (ν : Measure ℝ≥0) (u : ℝ → ℝ) {t : ℝ}
    (ht : t ≤ 0) :
    bernsteinCaputoDeriv a b ν u t = b * deriv u t := by
  rw [bernsteinCaputoDeriv_def, Ioc_eq_empty_of_le ht, setIntegral_empty, add_zero]

/-- For $t < 0$, the integral term of `bernsteinRLDeriv` vanishes in a neighborhood of $t$,
leaving $b\,u'(t)$. -/
@[grind =]
theorem bernsteinRLDeriv_of_lt_zero (a b : ℝ) (ν : Measure ℝ≥0) (u : ℝ → ℝ) {t : ℝ}
    (ht : t < 0) :
    bernsteinRLDeriv a b ν u t = b * deriv u t := by
  rw [bernsteinRLDeriv_def]
  have hev : (fun τ ↦ ∫ s in Ioc 0 τ, u (τ - s) * bernsteinTail a ν s) =ᶠ[𝓝 t] 0 := by
    filter_upwards [Iio_mem_nhds ht] with τ hτ
    rw [Ioc_eq_empty_of_le (mem_Iio.mp hτ).le, setIntegral_empty, Pi.zero_apply]
  rw [hev.deriv_eq, Pi.zero_def, deriv_const', add_zero]

/-- `bernsteinCaputoDeriv` vanishes on the zero function. -/
@[simp, grind =]
theorem bernsteinCaputoDeriv_zero (a b : ℝ) (ν : Measure ℝ≥0) (t : ℝ) :
    bernsteinCaputoDeriv a b ν 0 t = 0 := by
  simp [bernsteinCaputoDeriv_def]

/-- `bernsteinCaputoDeriv` vanishes identically on constant functions. -/
@[simp]
theorem bernsteinCaputoDeriv_const (a b : ℝ) (ν : Measure ℝ≥0) (c t : ℝ) :
    bernsteinCaputoDeriv a b ν (fun _ ↦ c) t = 0 := by
  simp [bernsteinCaputoDeriv_def]

/-- `bernsteinCaputoDeriv` commutes with negation. -/
@[simp, grind =]
theorem bernsteinCaputoDeriv_neg (a b : ℝ) (ν : Measure ℝ≥0) (u : ℝ → ℝ) (t : ℝ) :
    bernsteinCaputoDeriv a b ν (-u) t = -bernsteinCaputoDeriv a b ν u t := by
  simp only [bernsteinCaputoDeriv_def, deriv.neg, neg_mul, integral_neg]
  ring

/-- `bernsteinCaputoDeriv` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem bernsteinCaputoDeriv_const_smul (a b : ℝ) (ν : Measure ℝ≥0) (c : ℝ) (u : ℝ → ℝ)
    (t : ℝ) :
    bernsteinCaputoDeriv a b ν (c • u) t = c * bernsteinCaputoDeriv a b ν u t := by
  rw [bernsteinCaputoDeriv_def, bernsteinCaputoDeriv_def]
  have hd : ∀ r : ℝ, deriv (c • u) r = c * deriv u r := fun r ↦ by
    change deriv (fun y ↦ c * u y) r = c * deriv u r
    exact deriv_const_mul_field c
  simp_rw [hd]
  rw [show (fun s ↦ c * deriv u (t - s) * bernsteinTail a ν s) =
      fun s ↦ c * (deriv u (t - s) * bernsteinTail a ν s) from funext fun _ ↦ by ring,
    integral_const_mul]
  ring

/-- Additivity of `bernsteinCaputoDeriv` under differentiability and convolution integrability. -/
theorem bernsteinCaputoDeriv_add {a b : ℝ} {ν : Measure ℝ≥0} {u v : ℝ → ℝ} {t : ℝ}
    (hu_diff : DifferentiableAt ℝ u t ∧ ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ u τ)
    (hv_diff : DifferentiableAt ℝ v t ∧ ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ v τ)
    (hu_int : IntegrableOn (fun s ↦ deriv u (t - s) * bernsteinTail a ν s) (Ioc 0 t))
    (hv_int : IntegrableOn (fun s ↦ deriv v (t - s) * bernsteinTail a ν s) (Ioc 0 t)) :
    bernsteinCaputoDeriv a b ν (u + v) t =
      bernsteinCaputoDeriv a b ν u t + bernsteinCaputoDeriv a b ν v t := by
  rw [bernsteinCaputoDeriv_def, bernsteinCaputoDeriv_def, bernsteinCaputoDeriv_def,
    deriv_add hu_diff.1 hv_diff.1, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ s in Ioo 0 t, deriv (u + v) (t - s) * bernsteinTail a ν s =
      ∫ s in Ioo 0 t, (deriv u (t - s) * bernsteinTail a ν s +
        deriv v (t - s) * bernsteinTail a ν s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : t - s ∈ Ioo 0 t := ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩
    rw [deriv_add (hu_diff.2 (t - s) hts) (hv_diff.2 (t - s) hts), add_mul]
  have hu_oo : IntegrableOn (fun s ↦ deriv u (t - s) * bernsteinTail a ν s) (Ioo 0 t) := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hv_oo : IntegrableOn (fun s ↦ deriv v (t - s) * bernsteinTail a ν s) (Ioo 0 t) := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hcongr, integral_add hu_oo hv_oo]
  ring

/-- Evaluation of `bernsteinCaputoDeriv` using an explicit derivative $u'$ on $(0, t]$ when
`HasDerivAt u (u' t) t` and `∀ τ ∈ Ioo 0 t, HasDerivAt u (u' τ) τ`. -/
theorem bernsteinCaputoDeriv_eq_of_hasDerivAt {a b : ℝ} {ν : Measure ℝ≥0} {u u' : ℝ → ℝ}
    {t : ℝ} (hdt : HasDerivAt u (u' t) t) (hd : ∀ τ ∈ Ioo 0 t, HasDerivAt u (u' τ) τ) :
    bernsteinCaputoDeriv a b ν u t =
      b * u' t + ∫ s in Ioc 0 t, u' (t - s) * bernsteinTail a ν s := by
  rw [bernsteinCaputoDeriv_def, hdt.deriv, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [(hd (t - s) ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩).deriv]

/-- `bernsteinRLDeriv` vanishes on the zero function. -/
@[simp, grind =]
theorem bernsteinRLDeriv_zero (a b : ℝ) (ν : Measure ℝ≥0) (t : ℝ) :
    bernsteinRLDeriv a b ν 0 t = 0 := by
  simp [bernsteinRLDeriv_def]

/-- `bernsteinRLDeriv` commutes with negation. -/
@[simp, grind =]
theorem bernsteinRLDeriv_neg (a b : ℝ) (ν : Measure ℝ≥0) (u : ℝ → ℝ) (t : ℝ) :
    bernsteinRLDeriv a b ν (-u) t = -bernsteinRLDeriv a b ν u t := by
  rw [bernsteinRLDeriv_def, bernsteinRLDeriv_def, deriv.neg]
  have heq : (fun τ ↦ ∫ s in Ioc 0 τ, (-u) (τ - s) * bernsteinTail a ν s) =
      -fun τ ↦ ∫ s in Ioc 0 τ, u (τ - s) * bernsteinTail a ν s := by
    ext τ
    simp [integral_neg]
  rw [heq, deriv.neg]
  ring

/-- `bernsteinRLDeriv` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem bernsteinRLDeriv_const_smul (a b : ℝ) (ν : Measure ℝ≥0) (c : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    bernsteinRLDeriv a b ν (c • u) t = c * bernsteinRLDeriv a b ν u t := by
  rw [bernsteinRLDeriv_def, bernsteinRLDeriv_def]
  have hd : deriv (c • u) t = c * deriv u t := by
    change deriv (fun y ↦ c * u y) t = c * deriv u t
    exact deriv_const_mul_field c
  have heq : (fun τ ↦ ∫ s in Ioc 0 τ, (c • u) (τ - s) * bernsteinTail a ν s) =
      fun τ ↦ c * ∫ s in Ioc 0 τ, u (τ - s) * bernsteinTail a ν s := by
    ext τ
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ ?_
    simp [smul_eq_mul, mul_assoc]
  rw [hd, heq, deriv_const_mul_field]
  ring

/-- Additivity of `bernsteinRLDeriv` when the convolution integrals are differentiable at $t$ and
locally integrable. -/
theorem bernsteinRLDeriv_add {a b : ℝ} {ν : Measure ℝ≥0} {u v : ℝ → ℝ} {t : ℝ}
    (hu_diff : DifferentiableAt ℝ u t) (hv_diff : DifferentiableAt ℝ v t)
    (hu_int : ∀ᶠ τ in 𝓝 t, IntegrableOn (fun s ↦ u (τ - s) * bernsteinTail a ν s) (Ioc 0 τ))
    (hv_int : ∀ᶠ τ in 𝓝 t, IntegrableOn (fun s ↦ v (τ - s) * bernsteinTail a ν s) (Ioc 0 τ))
    (hFu : DifferentiableAt ℝ (fun τ ↦ ∫ s in Ioc 0 τ, u (τ - s) * bernsteinTail a ν s) t)
    (hFv : DifferentiableAt ℝ (fun τ ↦ ∫ s in Ioc 0 τ, v (τ - s) * bernsteinTail a ν s) t) :
    bernsteinRLDeriv a b ν (u + v) t =
      bernsteinRLDeriv a b ν u t + bernsteinRLDeriv a b ν v t := by
  rw [bernsteinRLDeriv_def, bernsteinRLDeriv_def, bernsteinRLDeriv_def,
    deriv_add hu_diff hv_diff]
  have hev : (fun τ ↦ ∫ s in Ioc 0 τ, (u + v) (τ - s) * bernsteinTail a ν s) =ᶠ[𝓝 t]
      (fun τ ↦ ∫ s in Ioc 0 τ, u (τ - s) * bernsteinTail a ν s) +
        fun τ ↦ ∫ s in Ioc 0 τ, v (τ - s) * bernsteinTail a ν s := by
    filter_upwards [hu_int, hv_int] with τ hτu hτv
    simp only [Pi.add_apply, add_mul]
    exact integral_add hτu hτv
  rw [hev.deriv_eq, deriv_add hFu hFv]
  ring

end Operators

end MeasureTheory
