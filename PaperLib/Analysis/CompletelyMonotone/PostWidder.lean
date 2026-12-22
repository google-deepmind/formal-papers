module

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power

/-!
# Laplace Boundary Asymptotics, All-Order Moments, and Widder–Feller Inversion

This module develops the Abelian boundary asymptotics of open-half-line Laplace transforms as
$t \to \infty$ and $t \to 0^+$, the equivalence between smooth closed-half-line complete
monotonicity and existence of finite moments of all orders for the Bernstein representing measure,
the stretched-exponential separation witness $t \mapsto \mathrm{e}^{-\sqrt{t}}$, and the
Widder–Feller cumulative real Laplace inversion formula.

## Main declarations

- `TauCeti.RepresentsLaplaceOnIoi.measure_singleton_zero_lt_top`,
  `TauCeti.RepresentsLaplaceOnIoi.tendsto_atTop`: atom finiteness $\mu(\{0\}) < \infty$ and
  large-parameter Abelian limit $\lim_{t \to \infty} f(t) = \mu(\{0\})$.
- `TauCeti.RepresentsLaplaceOnIoi.iSup_ofReal_eq_measure_univ`,
  `TauCeti.RepresentsLaplaceOnIoi.tendsto_nhdsGT_zero_ennreal`,
  `TauCeti.RepresentsLaplaceOnIoi.isFiniteMeasure_iff_bddAbove`,
  `TauCeti.RepresentsLaplaceOnIoi.csSup_image_Ioi_eq_measureReal_univ`: small-parameter Abelian
  limit $\lim_{t \to 0^+} f(t) = \mu([0, \infty))$ in $[0, \infty]$ and finite-measure boundedness
  characterization.
- `TauCeti.exists_isContinuousCompletelyMonotoneOnIoi_eqOn_iff`: continuous boundary extension
  criterion for functions completely monotone on $(0, \infty)$.
- `TauCeti.RepresentsLaplaceOnIoi.integrable_pow_mul_exp_neg_mul`,
  `TauCeti.RepresentsLaplaceOnIoi.neg_one_pow_mul_iteratedDeriv_eq_integral`: integrability of
  $x \mapsto x^n \mathrm{e}^{-t x}$ and iterated derivative integral formula on $(0, \infty)$.
- `TauCeti.isCompletelyMonotone_iff_representsLaplace_and_moments`,
  `TauCeti.IsCompletelyMonotone.integrable_pow_bernsteinMeasure`,
  `TauCeti.IsCompletelyMonotone.neg_one_pow_mul_iteratedDerivWithin_eq_integral_bernsteinMeasure`,
  `TauCeti.IsCompletelyMonotone.integral_pow_bernsteinMeasure`: equivalence between smooth
  complete monotonicity on $[0, \infty)$ and existence of all moments of `bernsteinMeasure f`.
- `TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_sqrt`,
  `TauCeti.not_differentiableWithinAt_exp_neg_sqrt`, `TauCeti.not_contDiffOn_exp_neg_sqrt`,
  `TauCeti.not_isCompletelyMonotone_exp_neg_sqrt`: boundary smoothness separation witness
  $t \mapsto \mathrm{e}^{-\sqrt{t}}$.
- `TauCeti.widderCdfApprox`, `TauCeti.RepresentsLaplace.widderCdfApprox_eq_integral`,
  `TauCeti.RepresentsLaplace.tendsto_widderCdfApprox`,
  `TauCeti.IsContinuousCompletelyMonotoneOnIoi.tendsto_widderCdfApprox_bernsteinMeasure`,
  `TauCeti.tendsto_widderCdfApprox_exp_neg_mul`: Widder–Feller cumulative inversion approximant
  $W_n(f, x)$ and real cumulative Laplace inversion at continuity points $\mu(\{x\}) = 0$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace TauCeti

/-! ### Abelian boundary limits and finite-measure boundedness criterion -/

namespace RepresentsLaplaceOnIoi

variable {μ : Measure ℝ≥0} {f : ℝ → ℝ}

/-- For a positive Borel measure `μ` on `ℝ≥0` representing `f` via the Laplace transform on
`(0, ∞)`, the atom at the origin has finite mass: `μ {0} < ⊤`. -/
theorem measure_singleton_zero_lt_top (h : RepresentsLaplaceOnIoi μ f) : μ {0} < ⊤ := by
  have hint : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(1 * (p : ℝ)))) μ := h.integrable one_pos
  have hsub : ({0} : Set ℝ≥0) ⊆ {p : ℝ≥0 | (1 : ℝ) ≤ Real.exp (-(1 * (p : ℝ)))} := by
    intro p hp
    rw [mem_singleton_iff.mp hp]
    simp
  exact (measure_mono hsub).trans_lt (hint.measure_ge_lt_top one_pos)

/-- **Large-parameter Abelian theorem for open-half-line Laplace transforms.** If `μ` represents `f`
on `(0, ∞)` via the Laplace transform, then `f(t) → μ.real {0}` as `t → ∞`. -/
theorem tendsto_atTop (h : RepresentsLaplaceOnIoi μ f) :
    Tendsto f Filter.atTop (𝓝 (μ.real {0})) := by
  have hint1 : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(p : ℝ))) μ := by
    simpa using h.integrable one_pos
  have hlim_int : Tendsto (fun t : ℝ ↦ ∫ p : ℝ≥0, Real.exp (-(t * (p : ℝ))) ∂μ) Filter.atTop
      (𝓝 (∫ p : ℝ≥0, ({0} : Set ℝ≥0).indicator (1 : ℝ≥0 → ℝ) p ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun p : ℝ≥0 ↦ Real.exp (-(p : ℝ))) ?_ ?_ hint1 ?_
    · exact Eventually.of_forall fun t ↦ (continuous_exp_neg_mul t).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      refine Eventually.of_forall fun p ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left p.coe_nonneg ht))
    · refine Eventually.of_forall fun p ↦ ?_
      by_cases hp : p = 0
      · subst hp; simp
      · have hp_pos : 0 < (p : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp)
        rw [indicator_of_notMem (mem_singleton_iff.not.mpr hp)]
        exact Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hp_pos))
  rw [← integral_indicator_one (measurableSet_singleton (0 : ℝ≥0))]
  refine hlim_int.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [h.eq_laplaceTransform ht, laplaceTransform_apply]

private lemma ofReal_eq_laplaceTransformENN (h : RepresentsLaplaceOnIoi μ f) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (f t) = laplaceTransformENN μ t.toNNReal := by
  rw [h.eq_laplaceTransform ht, laplaceTransform_apply, laplaceTransformENN_apply,
    ofReal_integral_eq_lintegral_ofReal (h.integrable ht) (.of_forall fun _ ↦ Real.exp_nonneg _)]
  congr 1
  ext p
  rw [Real.coe_toNNReal t ht.le, neg_mul]

private lemma ofReal_le_measure_univ (h : RepresentsLaplaceOnIoi μ f) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (f t) ≤ μ univ := by
  rw [h.ofReal_eq_laplaceTransformENN ht]
  exact laplaceTransformENN_le_apply_univ μ t.toNNReal

/-- If `μ` represents `f` on `(0, ∞)` via the Laplace transform, the extended-real supremum of
`f` over `(0, ∞)` equals the total mass `μ Set.univ`. -/
theorem iSup_ofReal_eq_measure_univ (h : RepresentsLaplaceOnIoi μ f) :
    (⨆ t : Ioi (0 : ℝ), ENNReal.ofReal (f t)) = μ univ := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_anti : Antitone ε := fun m n hmn ↦ by dsimp [ε]; gcongr
  have hseq : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (f (ε n))) Filter.atTop (𝓝 (μ univ)) := by
    have h1 := tendsto_lintegral_ofReal_exp_mul (σ := μ) (q := fun _ ↦ (1 : ℝ))
      hε_anti tendsto_one_div_add_atTop_nhds_zero_nat aemeasurable_const
    simp only [mul_one, ENNReal.ofReal_one, lintegral_one] at h1
    refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [h.ofReal_eq_laplaceTransformENN (hε_pos n), laplaceTransformENN_apply]
    congr 1
    ext p
    rw [Real.coe_toNNReal _ (hε_pos n).le, neg_mul]
  refine le_antisymm (iSup_le fun t ↦ h.ofReal_le_measure_univ t.property) ?_
  exact le_of_tendsto hseq (Eventually.of_forall fun n ↦
    le_iSup (fun t : Ioi (0 : ℝ) ↦ ENNReal.ofReal (f t)) ⟨ε n, hε_pos n⟩)

/-- **Small-parameter Abelian theorem for open-half-line Laplace transforms.** Viewing values in
`ℝ≥0∞`, `ENNReal.ofReal (f t) → μ Set.univ` as `t → 0⁺`. -/
theorem tendsto_nhdsGT_zero_ennreal (h : RepresentsLaplaceOnIoi μ f) :
    Tendsto (fun t : ℝ ↦ ENNReal.ofReal (f t)) (𝓝[>] 0) (𝓝 (μ univ)) := by
  have hanti : AntitoneOn (fun t : ℝ ↦ ENNReal.ofReal (f t)) (Ioi 0) := by
    intro s hs t ht hst
    dsimp only
    rw [h.ofReal_eq_laplaceTransformENN ht, h.ofReal_eq_laplaceTransformENN hs]
    exact laplaceTransformENN_antitone μ (Real.toNNReal_le_toNNReal hst)
  let g : ℝ → ℝ≥0∞ := fun t ↦ if 0 < t then ENNReal.ofReal (f t) else μ univ
  have hg_anti : Antitone g := by
    intro s t hst
    dsimp only [g]
    split_ifs with ht hs hs
    · exact hanti hs ht hst
    · exact h.ofReal_le_measure_univ ht
    · linarith
    · exact le_rfl
  have hg_lim := hg_anti.tendsto_nhdsGT 0
  have hsSup_g : sSup (g '' Ioi 0) = ⨆ t : Ioi (0 : ℝ), ENNReal.ofReal (f t) := by
    rw [sSup_image, iSup_subtype']
    exact iSup_congr fun t ↦ ite_eq_left t.property
  rw [hsSup_g, h.iSup_ofReal_eq_measure_univ] at hg_lim
  refine hg_lim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact ite_eq_left ht

/-- For a measure `μ` representing `f` on `(0, ∞)` via the Laplace transform, `μ` is a finite
measure if and only if `f` is bounded above on `(0, ∞)`. -/
theorem isFiniteMeasure_iff_bddAbove (h : RepresentsLaplaceOnIoi μ f) :
    IsFiniteMeasure μ ↔ BddAbove (f '' Ioi 0) := by
  constructor
  · intro hfin
    refine ⟨μ.real univ, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    have hle := h.ofReal_le_measure_univ ht
    have hf_nonneg : 0 ≤ f t := h.isCompletelyMonotoneOnIoi.nonneg ht
    have hle_real := ENNReal.toReal_mono (measure_ne_top μ univ) hle
    rwa [ENNReal.toReal_ofReal hf_nonneg, ← measureReal_def] at hle_real
  · rintro ⟨C, hC⟩
    refine ⟨?_⟩
    rw [← h.iSup_ofReal_eq_measure_univ]
    exact (iSup_le fun (t : Ioi (0 : ℝ)) ↦
      ENNReal.ofReal_le_ofReal (hC ⟨t.val, t.property, rfl⟩)).trans_lt ENNReal.ofReal_lt_top

/-- When `μ` is finite and represents `f` on `(0, ∞)`, the real supremum `sSup (f '' Ioi 0)` equals
`μ.real Set.univ`. -/
theorem csSup_image_Ioi_eq_measureReal_univ (h : RepresentsLaplaceOnIoi μ f) [IsFiniteMeasure μ] :
    sSup (f '' Ioi 0) = μ.real univ := by
  have hbdd : BddAbove (f '' Ioi 0) := h.isFiniteMeasure_iff_bddAbove.mp inferInstance
  refine le_antisymm (csSup_le ⟨f 1, 1, mem_Ioi.mpr one_pos, rfl⟩ ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    have hle := ENNReal.toReal_mono (measure_ne_top μ univ) (h.ofReal_le_measure_univ ht)
    rwa [ENNReal.toReal_ofReal (h.isCompletelyMonotoneOnIoi.nonneg ht), ← measureReal_def] at hle
  · have hsup_nonneg : 0 ≤ sSup (f '' Ioi 0) :=
      le_trans (h.isCompletelyMonotoneOnIoi.nonneg one_pos)
        (le_csSup hbdd ⟨1, mem_Ioi.mpr one_pos, rfl⟩)
    have hle : μ univ ≤ ENNReal.ofReal (sSup (f '' Ioi 0)) := by
      rw [← h.iSup_ofReal_eq_measure_univ]
      exact iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨t.val, t.property, rfl⟩)
    have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hsup_nonneg, ← measureReal_def] at hle_real

end RepresentsLaplaceOnIoi

/-- **Boundary extension criterion for completely monotone functions on `(0, ∞)`.** An arbitrary
function `f : ℝ → ℝ` agrees on `(0, ∞)` with a function continuous on `[0, ∞)` and completely
monotone on `(0, ∞)` if and only if `f` is completely monotone on `(0, ∞)` and bounded above on
`(0, ∞)`. -/
theorem exists_isContinuousCompletelyMonotoneOnIoi_eqOn_iff {f : ℝ → ℝ} :
    (∃ g : ℝ → ℝ, IsContinuousCompletelyMonotoneOnIoi g ∧ EqOn g f (Ioi 0)) ↔
      IsCompletelyMonotoneOnIoi f ∧ BddAbove (f '' Ioi 0) := by
  constructor
  · rintro ⟨g, hg, heq⟩
    refine ⟨hg.isCompletelyMonotoneOnIoi.congr heq.symm, g 0, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    rw [← heq ht]
    exact hg.le_apply_zero ht.le
  · rintro ⟨hf_cm, hbdd⟩
    obtain ⟨μ, hμ⟩ := (hausdorff_bernstein_widder_onIoi f).mp hf_cm
    have : IsFiniteMeasure μ := hμ.isFiniteMeasure_iff_bddAbove.mpr hbdd
    exact ⟨laplaceTransform μ, isContinuousCompletelyMonotoneOnIoi_laplaceTransform μ,
      fun t ht ↦ (hμ.eq_laplaceTransform ht).symm⟩

/-! ### Iterated moment derivatives and boundary smoothness equivalence -/

namespace RepresentsLaplaceOnIoi

variable {μ : Measure ℝ≥0} {f : ℝ → ℝ}

/-- If `μ` represents `f` via the Laplace transform on `(0, ∞)`, then for every `n : ℕ` and `0 < t`
the exponentially damped moment `x ↦ x^n e^{-t x}` is `μ`-integrable. -/
theorem integrable_pow_mul_exp_neg_mul (h : RepresentsLaplaceOnIoi μ f) (n : ℕ) {t : ℝ}
    (ht : 0 < t) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n * Real.exp (-(t * (x : ℝ)))) μ := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hint_half : Integrable (fun x : ℝ≥0 ↦ Real.exp (-((t / 2) * (x : ℝ)))) μ :=
    h.integrable ht2
  refine (hint_half.const_mul ((n.factorial : ℝ) * (2 / t) ^ n)).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun x ↦ ?_
  have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx n) (Real.exp_nonneg _))]
  have hterm : ((t / 2) * (x : ℝ)) ^ n / (n.factorial : ℝ) ≤ Real.exp ((t / 2) * (x : ℝ)) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (mul_nonneg ht2.le hx) (n + 1))
    exact Finset.single_le_sum (f := fun k ↦ ((t / 2) * (x : ℝ)) ^ k / (k.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1 : ((t / 2) * (x : ℝ)) ^ n ≤ Real.exp ((t / 2) * (x : ℝ)) * (n.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hterm
  have hpow_le : (x : ℝ) ^ n ≤
      (n.factorial : ℝ) * (2 / t) ^ n * Real.exp ((t / 2) * (x : ℝ)) := by
    calc
      (x : ℝ) ^ n = (2 / t) ^ n * ((t / 2) * (x : ℝ)) ^ n := by
        rw [mul_pow, ← mul_assoc, ← mul_pow]
        have hmul : (2 / t) * (t / 2) = 1 := by field_simp [ht.ne']
        rw [hmul, one_pow, one_mul]
      _ ≤ (2 / t) ^ n * (Real.exp ((t / 2) * (x : ℝ)) * (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (n.factorial : ℝ) * (2 / t) ^ n * Real.exp ((t / 2) * (x : ℝ)) := by ring
  calc
    (x : ℝ) ^ n * Real.exp (-(t * (x : ℝ)))
        ≤ ((n.factorial : ℝ) * (2 / t) ^ n * Real.exp ((t / 2) * (x : ℝ))) *
            Real.exp (-(t * (x : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
    _ = (n.factorial : ℝ) * (2 / t) ^ n * Real.exp (-((t / 2) * (x : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- If `μ` represents `f` via the Laplace transform on `(0, ∞)`, then for every `n : ℕ` and `0 < t`,
`(-1)^n f^{(n)}(t) = ∫ x^n e^{-t x} dμ(x)`. -/
theorem neg_one_pow_mul_iteratedDeriv_eq_integral (h : RepresentsLaplaceOnIoi μ f) (n : ℕ) {t : ℝ}
    (ht : 0 < t) :
    (-1 : ℝ) ^ n * iteratedDeriv n f t =
      ∫ x : ℝ≥0, (x : ℝ) ^ n * Real.exp (-(t * (x : ℝ))) ∂μ := by
  have hev : f =ᶠ[𝓝 t] mgf (fun p : ℝ≥0 ↦ -(p : ℝ)) μ := by
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr ht)] with s hs
    rw [h.eq_laplaceTransform (mem_Ioi.mp hs), laplaceTransform_eq_mgf]
  have hmem_int : t ∈ interior (integrableExpSet (fun p : ℝ≥0 ↦ -(p : ℝ)) μ) := by
    refine interior_mono (s := Ioi (0 : ℝ)) (fun u hu ↦ ?_) (by rwa [interior_Ioi])
    simpa [integrableExpSet, mul_neg] using h.integrable hu
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_mgf hmem_int n, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]

end RepresentsLaplaceOnIoi

private lemma contDiffOn_iteratedDerivWithin_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ici 0))
    (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDerivWithin n f (Ici 0)) (Ici 0) := by
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  induction n with
  | zero => simpa [iteratedDerivWithin_zero] using hf
  | succ k ih => simpa [iteratedDerivWithin_succ] using ih.derivWithin (m := ∞) hu (by simp)

private lemma tendsto_iteratedDeriv_nhdsGT_zero {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ici 0))
    (n : ℕ) :
    Tendsto (fun t : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n f t) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ n * iteratedDerivWithin n f (Ici 0) 0)) := by
  have hc : ContinuousOn (fun t ↦ (-1 : ℝ) ^ n * iteratedDerivWithin n f (Ici 0) t) (Ici 0) :=
    continuousOn_const.mul (contDiffOn_iteratedDerivWithin_Ici hf n).continuousOn
  have h0 := (hc.continuousWithinAt (mem_Ici.mpr le_rfl)).tendsto.mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  refine h0.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hnhds : Ici (0 : ℝ) ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioi.mem_nhds (mem_Ioi.mpr ht)) Ioi_subset_Ici_self
  have hca : ContDiffAt ℝ (n : WithTop ℕ∞) f t :=
    (hf.contDiffAt hnhds).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hca (mem_Ici.mpr ht.le)]

namespace IsCompletelyMonotone

variable {f : ℝ → ℝ}

/-- If `f` is smooth and completely monotone on `[0, ∞)`, then its Bernstein representing measure
has finite moments of every order `n : ℕ`. -/
theorem integrable_pow_bernsteinMeasure (hf : IsCompletelyMonotone f) (n : ℕ) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) (bernsteinMeasure f) := by
  have hrep : RepresentsLaplaceOnIoi (bernsteinMeasure f) f :=
    (representsLaplace_bernsteinMeasure (.of_isCompletelyMonotone hf)).representsLaplaceOnIoi
  have hlim_zero := tendsto_iteratedDeriv_nhdsGT_zero hf.contDiffOn n
  have hfatou : ∫⁻ x : ℝ≥0, ENNReal.ofReal ((x : ℝ) ^ n) ∂(bernsteinMeasure f) < ⊤ := by
    have hpt : ∀ x : ℝ≥0, ENNReal.ofReal ((x : ℝ) ^ n) =
        liminf (fun t : ℝ ↦ ENNReal.ofReal ((x : ℝ) ^ n * Real.exp (-(t * (x : ℝ)))))
          (𝓝[>] 0) := by
      intro x
      have hc : Continuous fun t : ℝ ↦
          ENNReal.ofReal ((x : ℝ) ^ n * Real.exp (-(t * (x : ℝ)))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have htend : Tendsto
          (fun t : ℝ ↦ ENNReal.ofReal ((x : ℝ) ^ n * Real.exp (-(t * (x : ℝ)))))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((x : ℝ) ^ n))) := by
        have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [zero_mul, neg_zero, Real.exp_zero, mul_one] at h0
      exact htend.liminf_eq.symm
    have hle := calc
      ∫⁻ x : ℝ≥0, ENNReal.ofReal ((x : ℝ) ^ n) ∂(bernsteinMeasure f)
          = ∫⁻ x : ℝ≥0,
              liminf (fun t : ℝ ↦ ENNReal.ofReal ((x : ℝ) ^ n * Real.exp (-(t * (x : ℝ)))))
                (𝓝[>] 0) ∂(bernsteinMeasure f) := lintegral_congr hpt
      _ ≤ liminf (fun t : ℝ ↦
            ∫⁻ x : ℝ≥0, ENNReal.ofReal ((x : ℝ) ^ n * Real.exp (-(t * (x : ℝ))))
              ∂(bernsteinMeasure f)) (𝓝[>] 0) :=
          lintegral_liminf_le fun t ↦ ENNReal.measurable_ofReal.comp (by fun_prop)
      _ = ENNReal.ofReal ((-1 : ℝ) ^ n * iteratedDerivWithin n f (Ici 0) 0) := by
          have hev_lin : (fun t : ℝ ↦
              ∫⁻ x : ℝ≥0, ENNReal.ofReal ((x : ℝ) ^ n * Real.exp (-(t * (x : ℝ))))
                ∂(bernsteinMeasure f)) =ᶠ[𝓝[>] 0]
              fun t : ℝ ↦ ENNReal.ofReal ((-1 : ℝ) ^ n * iteratedDeriv n f t) := by
            filter_upwards [eventually_mem_nhdsWithin] with t ht
            rw [← ofReal_integral_eq_lintegral_ofReal (hrep.integrable_pow_mul_exp_neg_mul n ht)
              (.of_forall fun x ↦ mul_nonneg (pow_nonneg x.coe_nonneg n) (Real.exp_nonneg _)),
              ← hrep.neg_one_pow_mul_iteratedDeriv_eq_integral n ht]
          exact ((ENNReal.tendsto_ofReal hlim_zero).congr' hev_lin.symm).liminf_eq
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_congr fun x ↦ ?_).trans_lt hfatou
  exact Real.eNorm_eq_ofReal (pow_nonneg x.coe_nonneg n)

/-- For a function `f` smooth and completely monotone on `[0, ∞)`, its `n`-th boundary moment
against `bernsteinMeasure f` equals `(-1)^n` times its `n`-th iterated derivative within `[0, ∞)`
at `0`. -/
theorem integral_pow_bernsteinMeasure (hf : IsCompletelyMonotone f) (n : ℕ) :
    ∫ x : ℝ≥0, (x : ℝ) ^ n ∂(bernsteinMeasure f) =
      (-1 : ℝ) ^ n * iteratedDerivWithin n f (Ici 0) 0 := by
  have hrep : RepresentsLaplaceOnIoi (bernsteinMeasure f) f :=
    (representsLaplace_bernsteinMeasure (.of_isCompletelyMonotone hf)).representsLaplaceOnIoi
  have hdct : Tendsto
      (fun t : ℝ ↦ ∫ x : ℝ≥0, (x : ℝ) ^ n * Real.exp (-(t * (x : ℝ))) ∂(bernsteinMeasure f))
      (𝓝[>] 0) (𝓝 (∫ x : ℝ≥0, (x : ℝ) ^ n ∂(bernsteinMeasure f))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun x : ℝ≥0 ↦ (x : ℝ) ^ n) ?_ ?_ (hf.integrable_pow_bernsteinMeasure n) ?_
    · exact Eventually.of_forall fun t ↦ by fun_prop
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun x ↦ ?_
      have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx n) (Real.exp_nonneg _))]
      exact mul_le_of_le_one_right (pow_nonneg hx n) (exp_neg_mul_le_one ht.le x)
    · refine Eventually.of_forall fun x ↦ ?_
      have hc : Continuous fun t : ℝ ↦ (x : ℝ) ^ n * Real.exp (-(t * (x : ℝ))) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun t : ℝ ↦ (-1 : ℝ) ^ n * iteratedDeriv n f t) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ≥0, (x : ℝ) ^ n ∂(bernsteinMeasure f))) := by
    refine hdct.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (hrep.neg_one_pow_mul_iteratedDeriv_eq_integral n ht).symm
  exact tendsto_nhds_unique hlim' (tendsto_iteratedDeriv_nhdsGT_zero hf.contDiffOn n)

/-- For `f` smooth and completely monotone on `[0, ∞)` and every `n : ℕ` and `0 ≤ t`,
`(-1)^n` times the `n`-th iterated derivative within `[0, ∞)` at `t` equals
`∫ x^n e^{-t x} d(bernsteinMeasure f)(x)`. -/
theorem neg_one_pow_mul_iteratedDerivWithin_eq_integral_bernsteinMeasure
    (hf : IsCompletelyMonotone f) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (-1 : ℝ) ^ n * iteratedDerivWithin n f (Ici 0) t =
      ∫ x : ℝ≥0, (x : ℝ) ^ n * Real.exp (-(t * (x : ℝ))) ∂(bernsteinMeasure f) := by
  rcases ht.lt_or_eq with ht_pos | rfl
  · have hrep : RepresentsLaplaceOnIoi (bernsteinMeasure f) f :=
      (representsLaplace_bernsteinMeasure (.of_isCompletelyMonotone hf)).representsLaplaceOnIoi
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 t :=
      mem_of_superset (isOpen_Ioi.mem_nhds (mem_Ioi.mpr ht_pos)) Ioi_subset_Ici_self
    have hca : ContDiffAt ℝ (n : WithTop ℕ∞) f t :=
      (hf.contDiffOn.contDiffAt hnhds).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hca (mem_Ici.mpr ht)]
    exact hrep.neg_one_pow_mul_iteratedDeriv_eq_integral n ht_pos
  · simpa using (hf.integral_pow_bernsteinMeasure n).symm

end IsCompletelyMonotone

/-- **All-order moment characterization of closed-half-line smooth complete monotonicity.** A
function `f : ℝ → ℝ` is smooth and completely monotone on `[0, ∞)` if and only if there exists a
finite Borel measure `μ` on `ℝ≥0` representing `f` on `[0, ∞)` via the Laplace transform such that
`x ↦ x^n` is `μ`-integrable for every `n : ℕ`. -/
theorem isCompletelyMonotone_iff_representsLaplace_and_moments {f : ℝ → ℝ} :
    IsCompletelyMonotone f ↔
      ∃ μ : Measure ℝ≥0,
        RepresentsLaplace μ f ∧ ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) μ := by
  constructor
  · intro hf
    exact ⟨bernsteinMeasure f, representsLaplace_bernsteinMeasure (.of_isCompletelyMonotone hf),
      hf.integrable_pow_bernsteinMeasure⟩
  · rintro ⟨μ, hμ, hmom⟩
    exact (isCompletelyMonotone_laplaceTransform_of_moments μ hmom).congr fun t ht ↦
      hμ.eq_laplaceTransform ht

/-! ### Boundary smoothness separation witness: `t ↦ exp (-sqrt t)` -/

/-- The stretched exponential `t ↦ Real.exp (-Real.sqrt t)` is continuous on `[0, ∞)` and
completely monotone on `(0, ∞)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_exp_neg_sqrt :
    IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ Real.exp (-Real.sqrt t)) := by
  have h := isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow (x := 1) (s := 1 / 2)
    zero_le_one (by positivity) (by norm_num)
  refine h.congr fun t _ ↦ ?_
  rw [Real.sqrt_eq_rpow]
  ring_nf

/-- The stretched exponential `t ↦ Real.exp (-Real.sqrt t)` is **not** right-differentiable at `0`
within `[0, ∞)` because its right difference quotient `(exp (-√t) - 1) / t` diverges to `-∞` as
`t → 0⁺`. -/
theorem not_differentiableWithinAt_exp_neg_sqrt :
    ¬ DifferentiableWithinAt ℝ (fun t : ℝ ↦ Real.exp (-Real.sqrt t)) (Ici 0) 0 := by
  intro hd
  set f : ℝ → ℝ := fun t ↦ Real.exp (-Real.sqrt t)
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
  have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[>] 0) (𝓝[Ici (0 : ℝ) \ {0}] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun s : ℝ ↦ s ^ 2 := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
      exact ⟨mem_Ici.mpr (sq_nonneg s), ne_of_gt (sq_pos_of_pos hs)⟩
  set L := derivWithin f (Ici 0) 0
  have hev_gt : ∀ᶠ s : ℝ in 𝓝[>] 0, L - 1 < slope f 0 (s ^ 2) :=
    (hslope.comp hsq).eventually (Ioi_mem_nhds (sub_one_lt L))
  have hinv : Tendsto (fun s : ℝ ↦ (2 * s)⁻¹) (𝓝[>] 0) Filter.atTop := by
    have hmul : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun s : ℝ ↦ 2 * s := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s) using mul_pos two_pos hs
    exact tendsto_inv_nhdsGT_zero.comp hmul
  have hev_big : ∀ᶠ s : ℝ in 𝓝[>] 0, 2 - L ≤ (2 * s)⁻¹ :=
    hinv.eventually (eventually_ge_atTop (2 - L))
  have hev_lt1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hbot : ∀ᶠ _ : ℝ in 𝓝[>] 0, False := by
    filter_upwards [hev_gt, hev_big, hev_lt1] with s hgt hbig ⟨hs_pos, hs_lt1⟩
    have hexp_prod : (s + 1) * Real.exp (-s) ≤ 1 := by
      calc (s + 1) * Real.exp (-s)
          ≤ Real.exp s * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp s) (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_sub : Real.exp (-s) - 1 ≤ -(s / 2) := by
      have hnonneg : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      nlinarith
    have hsl_le : slope f 0 (s ^ 2) ≤ -(2 * s)⁻¹ := by
      rw [slope_def_field]
      simp only [f, Real.sqrt_zero, neg_zero, Real.exp_zero, sub_zero, Real.sqrt_sq hs_pos.le]
      calc (Real.exp (-s) - 1) / s ^ 2
          ≤ -(s / 2) / s ^ 2 := div_le_div_of_nonneg_right hexp_sub (by positivity)
        _ = -(2 * s)⁻¹ := by field_simp
    linarith
  exact absurd hbot.exists (by simp)

/-- The stretched exponential `t ↦ Real.exp (-Real.sqrt t)` is **not** smooth (`C^∞`) on
`[0, ∞)`. -/
theorem not_contDiffOn_exp_neg_sqrt :
    ¬ ContDiffOn ℝ ∞ (fun t : ℝ ↦ Real.exp (-Real.sqrt t)) (Ici 0) :=
  fun hf ↦ not_differentiableWithinAt_exp_neg_sqrt
    (hf.differentiableOn (by simp) 0 (mem_Ici.mpr le_rfl))

/-- The stretched exponential `t ↦ Real.exp (-Real.sqrt t)` is **not** smooth and completely
monotone on `[0, ∞)`. -/
theorem not_isCompletelyMonotone_exp_neg_sqrt :
    ¬ IsCompletelyMonotone (fun t : ℝ ↦ Real.exp (-Real.sqrt t)) :=
  fun hf ↦ not_contDiffOn_exp_neg_sqrt hf.contDiffOn

/-! ### Widder–Feller cumulative real Laplace inversion -/

/-- The **Widder–Feller cumulative inversion approximant** of order `n : ℕ` for `f : ℝ → ℝ` at
`x : ℝ`:
$W_n(f, x) = \sum_{k=0}^{n} \frac{(-1)^k}{k!} (n / x)^k f^{(k)}(n / x).$ -/
noncomputable def widderCdfApprox (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k / (k.factorial : ℝ) * ((n : ℝ) / x) ^ k * iteratedDeriv k f ((n : ℝ) / x)

/-- Defining formula for `TauCeti.widderCdfApprox`. -/
lemma widderCdfApprox_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    widderCdfApprox f n x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k / (k.factorial : ℝ) * ((n : ℝ) / x) ^ k *
          iteratedDeriv k f ((n : ℝ) / x) := by
  rw [widderCdfApprox]

/-- At order `0`, the Widder–Feller cumulative inversion approximant evaluates to `f 0`. -/
@[simp, grind =]
lemma widderCdfApprox_zero (f : ℝ → ℝ) (x : ℝ) :
    widderCdfApprox f 0 x = f 0 := by
  simp [widderCdfApprox]

/-- At `x = 0`, the Widder–Feller cumulative inversion approximant evaluates to `f 0`. -/
@[simp, grind =]
lemma widderCdfApprox_zero_right (f : ℝ → ℝ) (n : ℕ) :
    widderCdfApprox f n 0 = f 0 := by
  rw [widderCdfApprox, Finset.sum_range_succ']
  simp

private noncomputable def poissonTailKernel (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ)

private lemma poissonTailKernel_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ poissonTailKernel n t :=
  mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma poissonTailKernel_le_one (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    poissonTailKernel n t ≤ 1 := by
  dsimp [poissonTailKernel]
  calc
    Real.exp (-t) * ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ)
        ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ht (n + 1)) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Elementary Poisson second-moment identity:
$\mathrm{e}^{-t} \sum_{k=0}^{\infty} (k - t)^2 \frac{t^k}{k!} = t$. -/
private lemma poisson_second_moment (t : ℝ) :
    Real.exp (-t) * (∑' k : ℕ, ((k : ℝ) - t) ^ 2 * (t ^ k / (k.factorial : ℝ))) = t ∧
      Summable (fun k : ℕ ↦ ((k : ℝ) - t) ^ 2 * (t ^ k / (k.factorial : ℝ))) := by
  have hexp0 : HasSum (fun k : ℕ ↦ t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial t).hasSum
  have hexp1 : HasSum (fun k : ℕ ↦ (k : ℝ) * (t ^ k / (k.factorial : ℝ))) (t * Real.exp t) := by
    let F : ℕ → ℝ := fun k ↦ (k : ℝ) * (t ^ k / (k.factorial : ℝ))
    have hsucc : HasSum (fun k : ℕ ↦ F (k + 1)) (t * Real.exp t) := by
      refine (hexp0.mul_left t).congr_fun fun k ↦ ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      dsimp [F]
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      field_simp [hk1]
    have hF0 : F 0 = 0 := by simp [F]
    simpa only [hF0, zero_add] using HasSum.zero_add (f := F) hsucc
  have hexp2 : HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * (t ^ k / (k.factorial : ℝ)))
      (t ^ 2 * Real.exp t) := by
    let G : ℕ → ℝ := fun k ↦ (k : ℝ) * ((k : ℝ) - 1) * (t ^ k / (k.factorial : ℝ))
    have hsucc2 : HasSum (fun k : ℕ ↦ G (k + 2)) (t ^ 2 * Real.exp t) := by
      refine (hexp0.mul_left (t ^ 2)).congr_fun fun k ↦ ?_
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      dsimp [G]
      rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_mul, pow_succ', pow_succ']
      push_cast
      rw [show (k : ℝ) + 1 + 1 - 1 = (k : ℝ) + 1 by ring]
      field_simp [hk1, hk2]
    have hsucc1 : HasSum (fun k : ℕ ↦ G (k + 1)) (t ^ 2 * Real.exp t) := by
      simpa [G] using HasSum.zero_add (f := fun k ↦ G (k + 1)) hsucc2
    simpa [G] using HasSum.zero_add (f := G) hsucc1
  have hcomb : HasSum (fun k : ℕ ↦ ((k : ℝ) - t) ^ 2 * (t ^ k / (k.factorial : ℝ)))
      (t ^ 2 * Real.exp t + (1 - 2 * t) * (t * Real.exp t) + t ^ 2 * Real.exp t) := by
    refine ((hexp2.add (hexp1.mul_left (1 - 2 * t))).add (hexp0.mul_left (t ^ 2))).congr_fun
      fun _ ↦ ?_
    ring
  refine ⟨?_, hcomb.summable⟩
  rw [hcomb.tsum_eq]
  have hring : t ^ 2 * Real.exp t + (1 - 2 * t) * (t * Real.exp t) + t ^ 2 * Real.exp t =
      t * Real.exp t := by ring
  rw [hring, mul_comm t (Real.exp t), ← mul_assoc, Real.exp_neg,
    inv_mul_cancel₀ (Real.exp_ne_zero t), one_mul]

private lemma tendsto_div_natCast_mul_zero (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ a / ((n : ℝ) * b)) Filter.atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (a / b) * ((n : ℝ))⁻¹) Filter.atTop (𝓝 ((a / b) * 0)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (a / b)
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h1

private lemma tendsto_poissonTailKernel_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ poissonTailKernel n ((n : ℝ) * r)) Filter.atTop (𝓝 1) := by
  have hsub_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |poissonTailKernel n ((n : ℝ) * r) - 1| ≤ r / ((n : ℝ) * (1 - r) ^ 2) := by
    intro n hn
    set t : ℝ := (n : ℝ) * r
    have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) hr0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    rw [abs_of_nonpos (sub_nonpos.mpr (poissonTailKernel_le_one n ht0)), neg_sub]
    have hsum_exp : Real.exp t = ∑' k : ℕ, t ^ k / (k.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsplit := (Real.summable_pow_div_factorial t).sum_add_tsum_nat_add (n + 1)
    have h1_sub : 1 - poissonTailKernel n t =
        Real.exp (-t) * ∑' j : ℕ, t ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) := by
      dsimp [poissonTailKernel]
      have hexp_inv : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [← hexp_inv, hsum_exp, ← hsplit, mul_add, add_sub_cancel_left]
    rw [h1_sub]
    obtain ⟨hmom_eq, hmom_sum⟩ := poisson_second_moment t
    have hmom_shift := (summable_nat_add_iff (n + 1)).mpr hmom_sum
    have hterm_le : ∀ j : ℕ,
        ((n : ℝ) * (1 - r)) ^ 2 * (t ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) ≤
          (((j + (n + 1) : ℕ) : ℝ) - t) ^ 2 *
            (t ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) := by
      intro j
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hj : (n : ℝ) * (1 - r) ≤ ((j + (n + 1) : ℕ) : ℝ) - t := by
        dsimp [t]; push_cast; linarith
      exact pow_le_pow_left₀ (mul_nonneg hn_pos.le hsub_pos.le) hj 2
    have htsum_le : ((n : ℝ) * (1 - r)) ^ 2 *
        (∑' j : ℕ, t ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) ≤
        ∑' k : ℕ, ((k : ℝ) - t) ^ 2 * (t ^ k / (k.factorial : ℝ)) := by
      rw [← tsum_mul_left]
      have hle1 := Summable.tsum_le_tsum hterm_le
        (((summable_nat_add_iff (n + 1)).mpr (Real.summable_pow_div_factorial t)).mul_left _)
        hmom_shift
      refine hle1.trans ?_
      rw [← hmom_sum.sum_add_tsum_nat_add (n + 1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hden_pos : 0 < ((n : ℝ) * (1 - r)) ^ 2 := sq_pos_of_pos (mul_pos hn_pos hsub_pos)
    have h2 : Real.exp (-t) * ∑' j : ℕ, t ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) ≤
        t / ((n : ℝ) * (1 - r)) ^ 2 := by
      rw [le_div_iff₀ hden_pos]
      calc
        (Real.exp (-t) * ∑' j : ℕ, t ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) *
            ((n : ℝ) * (1 - r)) ^ 2
            = Real.exp (-t) * (((n : ℝ) * (1 - r)) ^ 2 *
                ∑' j : ℕ, t ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) := by ring
        _ ≤ Real.exp (-t) * ∑' k : ℕ, ((k : ℝ) - t) ^ 2 * (t ^ k / (k.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left htsum_le (Real.exp_nonneg _)
        _ = t := hmom_eq
    refine h2.trans_eq ?_
    dsimp [t]
    field_simp [hn_pos.ne', hsub_pos.ne']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (tendsto_div_natCast_mul_zero r ((1 - r) ^ 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [norm_norm, Real.norm_eq_abs]
  exact hbound n hn

private lemma tendsto_poissonTailKernel_of_gt_one {r : ℝ} (hr1 : 1 < r) :
    Tendsto (fun n : ℕ ↦ poissonTailKernel n ((n : ℝ) * r)) Filter.atTop (𝓝 0) := by
  have hr0 : 0 ≤ r := by linarith
  have hsub_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |poissonTailKernel n ((n : ℝ) * r)| ≤ r / ((n : ℝ) * (r - 1) ^ 2) := by
    intro n hn
    set t : ℝ := (n : ℝ) * r
    have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) hr0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    rw [abs_of_nonneg (poissonTailKernel_nonneg n ht0)]
    obtain ⟨hmom_eq, hmom_sum⟩ := poisson_second_moment t
    have hden_pos : 0 < ((n : ℝ) * (r - 1)) ^ 2 := sq_pos_of_pos (mul_pos hn_pos hsub_pos)
    have hsum_le : ((n : ℝ) * (r - 1)) ^ 2 *
        (∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ)) ≤
        ∑' k : ℕ, ((k : ℝ) - t) ^ 2 * (t ^ k / (k.factorial : ℝ)) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_)
        (hmom_sum.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hk_le : (k : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hdiff : (n : ℝ) * (r - 1) ≤ t - (k : ℝ) := by dsimp [t]; linarith
      calc
        ((n : ℝ) * (r - 1)) ^ 2 ≤ (t - (k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hn_pos.le hsub_pos.le) hdiff 2
        _ = ((k : ℝ) - t) ^ 2 := by ring
    have h2 : poissonTailKernel n t ≤ t / ((n : ℝ) * (r - 1)) ^ 2 := by
      rw [le_div_iff₀ hden_pos]
      dsimp [poissonTailKernel]
      calc
        (Real.exp (-t) * ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ)) *
            ((n : ℝ) * (r - 1)) ^ 2
            = Real.exp (-t) * (((n : ℝ) * (r - 1)) ^ 2 *
                ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ)) := by ring
        _ ≤ Real.exp (-t) * ∑' k : ℕ, ((k : ℝ) - t) ^ 2 * (t ^ k / (k.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_le (Real.exp_nonneg _)
        _ = t := hmom_eq
    refine h2.trans_eq ?_
    dsimp [t]
    field_simp [hn_pos.ne', hsub_pos.ne']
  refine squeeze_zero_norm' ?_ (tendsto_div_natCast_mul_zero r ((r - 1) ^ 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact hbound n hn

namespace RepresentsLaplace

variable {μ : Measure ℝ≥0} {f : ℝ → ℝ}

private lemma widder_integrand_eq (n k : ℕ) (x : ℝ) (u : ℝ≥0) :
    ((n : ℝ) / x) ^ k / (k.factorial : ℝ) *
        ((u : ℝ) ^ k * Real.exp (-(((n : ℝ) / x) * (u : ℝ)))) =
      Real.exp (-((n : ℝ) * (u : ℝ) / x)) *
        (((n : ℝ) * (u : ℝ) / x) ^ k / (k.factorial : ℝ)) := by
  have hexp : -(((n : ℝ) / x) * (u : ℝ)) = -((n : ℝ) * (u : ℝ) / x) := by ring
  have hpow : ((n : ℝ) / x) ^ k * (u : ℝ) ^ k = ((n : ℝ) * (u : ℝ) / x) ^ k := by
    rw [← mul_pow, div_mul_eq_mul_div]
  rw [hexp]
  calc
    ((n : ℝ) / x) ^ k / (k.factorial : ℝ) *
        ((u : ℝ) ^ k * Real.exp (-((n : ℝ) * (u : ℝ) / x)))
        = Real.exp (-((n : ℝ) * (u : ℝ) / x)) *
            ((((n : ℝ) / x) ^ k * (u : ℝ) ^ k) / (k.factorial : ℝ)) := by ring
    _ = Real.exp (-((n : ℝ) * (u : ℝ) / x)) *
          (((n : ℝ) * (u : ℝ) / x) ^ k / (k.factorial : ℝ)) := by rw [hpow]

/-- **Integral representation of the Widder–Feller cumulative inversion approximant.** If a finite
measure `μ` represents `f` on `[0, ∞)`, then for `1 ≤ n` and `0 < x`,
`W_n(f, x) = ∫ e^{-n u / x} (∑_{k=0}^n (n u / x)^k / k!) dμ(u)`. -/
theorem widderCdfApprox_eq_integral (h : RepresentsLaplace μ f) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    widderCdfApprox f n x =
      ∫ u : ℝ≥0, Real.exp (-((n : ℝ) * (u : ℝ) / x)) *
        (∑ k ∈ Finset.range (n + 1), ((n : ℝ) * (u : ℝ) / x) ^ k / (k.factorial : ℝ)) ∂μ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hlam : 0 < (n : ℝ) / x := div_pos hn_pos hx
  have hrep := h.representsLaplaceOnIoi
  rw [widderCdfApprox_def]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k / (k.factorial : ℝ) * ((n : ℝ) / x) ^ k * iteratedDeriv k f ((n : ℝ) / x) =
        ∫ u : ℝ≥0, Real.exp (-((n : ℝ) * (u : ℝ) / x)) *
          (((n : ℝ) * (u : ℝ) / x) ^ k / (k.factorial : ℝ)) ∂μ := by
    intro k _
    have hiter := hrep.neg_one_pow_mul_iteratedDeriv_eq_integral k hlam
    calc
      (-1 : ℝ) ^ k / (k.factorial : ℝ) * ((n : ℝ) / x) ^ k * iteratedDeriv k f ((n : ℝ) / x)
          = (((n : ℝ) / x) ^ k / (k.factorial : ℝ)) *
              ((-1 : ℝ) ^ k * iteratedDeriv k f ((n : ℝ) / x)) := by ring
      _ = (((n : ℝ) / x) ^ k / (k.factorial : ℝ)) *
            ∫ u : ℝ≥0, (u : ℝ) ^ k * Real.exp (-(((n : ℝ) / x) * (u : ℝ))) ∂μ := by rw [hiter]
      _ = ∫ u : ℝ≥0, (((n : ℝ) / x) ^ k / (k.factorial : ℝ)) *
            ((u : ℝ) ^ k * Real.exp (-(((n : ℝ) / x) * (u : ℝ)))) ∂μ :=
          (integral_const_mul _ _).symm
      _ = ∫ u : ℝ≥0, Real.exp (-((n : ℝ) * (u : ℝ) / x)) *
            (((n : ℝ) * (u : ℝ) / x) ^ k / (k.factorial : ℝ)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun u ↦ widder_integrand_eq n k x u)
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]
  · exact integral_congr_ae (Eventually.of_forall fun u ↦ (Finset.mul_sum _ _ _).symm)
  · intro k _
    have hint_k := hrep.integrable_pow_mul_exp_neg_mul k hlam
    exact (hint_k.const_mul (((n : ℝ) / x) ^ k / (k.factorial : ℝ))).congr
      (Eventually.of_forall fun u ↦ widder_integrand_eq n k x u)

/-- **Widder–Feller cumulative real Laplace inversion.** Let `μ` be a finite Borel measure on
`ℝ≥0` representing `f` via the Laplace transform on `[0, ∞)`. For every continuity point `x : ℝ≥0`
satisfying `0 < x` and `μ {x} = 0`, `widderCdfApprox f n x` converges as `n → ∞` to
`μ.real (Iic x)`. -/
theorem tendsto_widderCdfApprox (h : RepresentsLaplace μ f) {x : ℝ≥0} (hx : 0 < x)
    (hx_atom : μ {x} = 0) :
    Tendsto (fun n : ℕ ↦ widderCdfApprox f n (x : ℝ)) Filter.atTop (𝓝 (μ.real (Iic x))) := by
  have := h.isFiniteMeasure
  have hx_real : 0 < (x : ℝ) := NNReal.coe_pos.mpr hx
  let K : ℕ → ℝ≥0 → ℝ := fun n u ↦ poissonTailKernel n ((n : ℝ) * ((u : ℝ) / (x : ℝ)))
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ u : ℝ≥0, K n u ∂μ) Filter.atTop
      (𝓝 (∫ u : ℝ≥0, (Iic x).indicator (1 : ℝ≥0 → ℝ) u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ : ℝ≥0 ↦ (1 : ℝ))
      ?_ ?_ (integrable_const (1 : ℝ)) ?_
    · refine Eventually.of_forall fun n ↦ ?_
      dsimp only [K, poissonTailKernel]
      fun_prop
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun u ↦ ?_
      have ht : 0 ≤ (n : ℝ) * ((u : ℝ) / (x : ℝ)) := by positivity
      rw [Real.norm_of_nonneg (poissonTailKernel_nonneg n ht)]
      exact poissonTailKernel_le_one n ht
    · have hae_ne : ∀ᵐ u ∂μ, u ≠ x := by
        rw [ae_iff]
        simpa [Set.ofPred_eq_eq_singleton] using hx_atom
      refine hae_ne.mono fun u hu ↦ ?_
      rcases lt_trichotomy u x with hlt | rfl | hgt
      · rw [indicator_of_mem (mem_Iic.mpr hlt.le)]
        have hr0 : 0 ≤ (u : ℝ) / (x : ℝ) := div_nonneg u.coe_nonneg hx_real.le
        have hr1 : (u : ℝ) / (x : ℝ) < 1 := (div_lt_one hx_real).mpr (NNReal.coe_lt_coe.mpr hlt)
        exact tendsto_poissonTailKernel_of_lt_one hr0 hr1
      · exact absurd rfl hu
      · rw [indicator_of_notMem (not_le.mpr hgt)]
        have hr1 : 1 < (u : ℝ) / (x : ℝ) := (one_lt_div hx_real).mpr (NNReal.coe_lt_coe.mpr hgt)
        exact tendsto_poissonTailKernel_of_gt_one hr1
  rw [← integral_indicator_one (measurableSet_Iic : MeasurableSet (Iic x))]
  refine hlim_int.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [h.widderCdfApprox_eq_integral hn hx_real]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [K, poissonTailKernel]
  have harg : (n : ℝ) * ((u : ℝ) / (x : ℝ)) = (n : ℝ) * (u : ℝ) / (x : ℝ) :=
    (mul_div_assoc (n : ℝ) (u : ℝ) (x : ℝ)).symm
  rw [harg]

end RepresentsLaplace

/-- **Widder–Feller cumulative real Laplace inversion for `bernsteinMeasure f`.** If `f` is
continuous on `[0, ∞)` and completely monotone on `(0, ∞)`, then at every `x > 0` where
`bernsteinMeasure f {x} = 0`, `widderCdfApprox f n x` converges to
`(bernsteinMeasure f).real (Iic x)`. -/
theorem IsContinuousCompletelyMonotoneOnIoi.tendsto_widderCdfApprox_bernsteinMeasure {f : ℝ → ℝ}
    (hf : IsContinuousCompletelyMonotoneOnIoi f) {x : ℝ≥0} (hx : 0 < x)
    (hx_atom : bernsteinMeasure f {x} = 0) :
    Tendsto (fun n : ℕ ↦ widderCdfApprox f n (x : ℝ)) Filter.atTop
      (𝓝 ((bernsteinMeasure f).real (Iic x))) :=
  (representsLaplace_bernsteinMeasure hf).tendsto_widderCdfApprox hx hx_atom

/-- Explicit verification of Widder–Feller cumulative inversion on the Dirac mass `Measure.dirac p`
(`f t = Real.exp (-(t * p))`) at any point `x > 0` with `x ≠ p`: `widderCdfApprox` converges to `1`
for `p < x` and to `0` for `x < p`. -/
theorem tendsto_widderCdfApprox_exp_neg_mul (p : ℝ≥0) {x : ℝ≥0} (hx : 0 < x) (hxp : x ≠ p) :
    Tendsto (fun n : ℕ ↦ widderCdfApprox (fun t : ℝ ↦ Real.exp (-(t * (p : ℝ)))) n (x : ℝ))
      Filter.atTop (𝓝 (if p ≤ x then 1 else 0)) := by
  have hatom : (Measure.dirac p : Measure ℝ≥0) {x} = 0 := by
    simp [Measure.dirac_apply' p (measurableSet_singleton x), mem_singleton_iff, hxp.symm]
  have hlim := (representsLaplace_dirac p).tendsto_widderCdfApprox hx hatom
  have hval : (Measure.dirac p : Measure ℝ≥0).real (Iic x) = if p ≤ x then 1 else 0 := by
    rw [measureReal_def, Measure.dirac_apply' p measurableSet_Iic]
    split_ifs with hp
    · simp [mem_Iic.mpr hp]
    · simp [mem_Iic, hp]
  rwa [hval] at hlim

end TauCeti
