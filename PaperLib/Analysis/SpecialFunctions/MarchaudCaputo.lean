module

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Marchaud / Integration-by-Parts Caputo Fractional Derivative

Develops the Marchaud (integration-by-parts) representation of the left-sided Caputo fractional
derivative of order $\alpha \in (0, 1)$ for Banach-space-valued functions $y : \mathbb{R} \to E$:
$${}^C D_{0^+, M}^\alpha y(t) = \frac{1}{\Gamma(1 - \alpha)} \left(
t^{-\alpha} \bigl(y(t) - y(0)\bigr) +
\int_{(0, t)} \alpha (t - s)^{-\alpha - 1} \bigl(y(t) - y(s)\bigr)\,\mathrm{d}s \right).$$

Unlike the classical integral formula $I_{0^+}^{1 - \alpha} y'$, the Marchaud form requires no
global $W^{1, 1}$ regularity near $0$: it is finite whenever $y$ is bounded and measurable on
$(0, t/2)$ (or admits a right limit at $0^+$) and locally $\beta$-Hölder (in particular locally
Lipschitz or $W^{1, \infty}_{\mathrm{loc}}$) near $t$ with $\beta > \alpha$. This enables
extremum and comparison principles, Hilbert-space Cauchy–Schwarz dissipation estimates, and
explicit barrier evaluations on functions with jump discontinuities at $t = 0$ or weak
singularities $t^\beta$ ($0 < \beta < 1$).

## Main declarations

- `MeasureTheory.marchaudCaputoZeroDeriv`, `MeasureTheory.marchaudCaputoZeroDeriv_def`,
  `MeasureTheory.MarchaudCaputoZeroIntegrable`, `MeasureTheory.marchaudCaputoZeroIntegrable_iff`:
  Marchaud Caputo fractional derivative, integrability predicate, and unfolding lemmas.
- `MeasureTheory.marchaudCaputoZeroDeriv_congr`, `MeasureTheory.marchaudCaputoZeroDeriv_same`,
  `MeasureTheory.marchaudCaputoZeroDeriv_zero`, `MeasureTheory.marchaudCaputoZeroDeriv_const`,
  `MeasureTheory.marchaudCaputoZeroDeriv_neg`, `MeasureTheory.marchaudCaputoZeroDeriv_smul`,
  `MeasureTheory.marchaudCaputoZeroDeriv_add`, `MeasureTheory.marchaudCaputoZeroDeriv_sub`,
  `MeasureTheory.MarchaudCaputoZeroIntegrable.norm`: locality, linearity, and norm closure.
- `MeasureTheory.marchaudCaputoZeroDeriv_indicator_Ioi_const`,
  `MeasureTheory.exists_marchaudCaputoZeroIntegrable`,
  `MeasureTheory.exists_not_marchaudCaputoZeroIntegrable`: jump-indicator evaluation and witnesses.
- `MeasureTheory.marchaudCaputoZeroIntegrable_of_bddAbove_of_holderOnWith`,
  `MeasureTheory.marchaudCaputoZeroIntegrable_of_bddAbove_of_lipschitzOnWith`,
  `MeasureTheory.marchaudCaputoZeroIntegrable_of_tendsto_of_holderOnWith`,
  `MeasureTheory.marchaudCaputoZeroIntegrable_of_continuousOn_of_holderOnWith`,
  `MeasureTheory.lipschitzOnWith_of_hasWeakLineDerivOn`,
  `MeasureTheory.lipschitzOnWith_of_hasWeakLineDerivOn_memLp`,
  `MeasureTheory.marchaudCaputoZeroIntegrable_of_bddAbove_of_hasWeakLineDerivOn`,
  `MeasureTheory.continuousOn_marchaudCaputoZeroDeriv`: Hölder, Lipschitz, and $W^{1, \infty}$
  integrability criteria and continuity on $(0, T]$.
- `MeasureTheory.marchaudCaputoZeroDeriv_eq_caputoDeriv_of_hasDerivAt`,
  `MeasureTheory.marchaudCaputoZeroDeriv_eq_caputoDeriv_of_holderOnWith`,
  `MeasureTheory.marchaudCaputoZeroDeriv_eq_caputoDeriv_of_contDiffOn`,
  `MeasureTheory.marchaudCaputoZeroDeriv_eq_riemannLiouvilleIntegral_of_hasWeakLineDerivOn`,
  `MeasureTheory.marchaudCaputoZeroDeriv_eq_caputoDeriv_of_absolutelyContinuousOnInterval`,
  `MeasureTheory.marchaudCaputoZeroDeriv_max_rpow`: integration-by-parts agreement with
  `MeasureTheory.caputoDeriv` (classical, Hölder, $C^1$, weak-derivative, and AC) and power rule.
- `MeasureTheory.marchaudCaputoZeroDeriv_neg_of_isMin`,
  `MeasureTheory.marchaudCaputoZeroDeriv_neg_of_tilted_isMin`,
  `MeasureTheory.marchaudCaputoZeroDeriv_nonpos_of_antitoneOn`,
  `MeasureTheory.marchaudCaputoZeroDeriv_nonneg_of_monotoneOn`,
  `MeasureTheory.marchaudCaputoZeroDeriv_norm_mul_norm_le_inner`: extremum, tilted-extremum,
  monotonicity, and Hilbert-space Cauchy–Schwarz inequalities.
- `MeasureTheory.caputoDeriv_mittagLefflerOne`,
  `MeasureTheory.marchaudCaputoZeroDeriv_mittagLefflerOne`,
  `MeasureTheory.marchaudCaputoZeroDeriv_mittagLefflerOne_nonpos`: Mittag-Leffler eigenfunction
  identities and negative-axis decay witness.

## References

* Natalia Kopteva, Martin Stynes, *A posteriori error analysis for variable-coefficient
  multiterm time-fractional subdiffusion equations*, arXiv:2202.13357 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace MeasureTheory

/-! ### Definition, Integrability Guard, Basic API, and Jump Evaluation -/

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Marchaud / integration-by-parts Caputo fractional derivative of order $\alpha \in (0, 1)$
anchored at $0$, evaluated at $t$:
$${}^C D_{0^+, M}^\alpha y(t) = \frac{1}{\Gamma(1 - \alpha)} \left(
t^{-\alpha} \bigl(y(t) - y(0)\bigr) +
\int_{(0, t)} \alpha (t - s)^{-\alpha - 1} \bigl(y(t) - y(s)\bigr)\,\mathrm{d}s \right).$$ -/
noncomputable def marchaudCaputoZeroDeriv (α : ℝ) (y : ℝ → E) (t : ℝ) : E :=
  (Real.Gamma (1 - α))⁻¹ •
    (t ^ (-α) • (y t - y 0) + ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y t - y s))

/-- Definitional unfolding of `MeasureTheory.marchaudCaputoZeroDeriv`. -/
lemma marchaudCaputoZeroDeriv_def (α : ℝ) (y : ℝ → E) (t : ℝ) :
    marchaudCaputoZeroDeriv α y t = (Real.Gamma (1 - α))⁻¹ •
      (t ^ (-α) • (y t - y 0) + ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y t - y s)) := rfl

/-- Integrability predicate for the Marchaud Caputo singular integral on $(0, t)$. -/
def MarchaudCaputoZeroIntegrable (α : ℝ) (y : ℝ → E) (t : ℝ) : Prop :=
  IntegrableOn (fun s ↦ (α * (t - s) ^ (-α - 1)) • (y t - y s)) (Ioo 0 t)

/-- Unfolding equivalence for `MeasureTheory.MarchaudCaputoZeroIntegrable`. -/
@[simp, grind =] theorem marchaudCaputoZeroIntegrable_iff {α : ℝ} {y : ℝ → E} {t : ℝ} :
    MarchaudCaputoZeroIntegrable α y t ↔
      IntegrableOn (fun s ↦ (α * (t - s) ^ (-α - 1)) • (y t - y s)) (Ioo 0 t) := Iff.rfl

/-- `MarchaudCaputoZeroIntegrable α y t` depends only on `y t` and `EqOn y y' (Ioo 0 t)`. -/
theorem marchaudCaputoZeroIntegrable_congr {α t : ℝ} {y y' : ℝ → E}
    (ht : y t = y' t) (h : EqOn y y' (Ioo 0 t)) :
    MarchaudCaputoZeroIntegrable α y t ↔ MarchaudCaputoZeroIntegrable α y' t :=
  integrableOn_congr_fun (fun s hs ↦ by rw [ht, h hs]) measurableSet_Ioo

/-- Whenever $t \le 0$, every function is vacuously `MarchaudCaputoZeroIntegrable` at `t`. -/
theorem marchaudCaputoZeroIntegrable_of_le {α t : ℝ} (ht : t ≤ 0) (y : ℝ → E) :
    MarchaudCaputoZeroIntegrable α y t := by
  rw [marchaudCaputoZeroIntegrable_iff, Ioo_eq_empty_of_le ht]; exact integrableOn_empty

/-- The zero function is `MarchaudCaputoZeroIntegrable` everywhere. -/
theorem marchaudCaputoZeroIntegrable_zero (α t : ℝ) :
    MarchaudCaputoZeroIntegrable α (0 : ℝ → E) t := by simp [MarchaudCaputoZeroIntegrable]

/-- Every constant function is `MarchaudCaputoZeroIntegrable` everywhere. -/
theorem marchaudCaputoZeroIntegrable_const (α t : ℝ) (c : E) :
    MarchaudCaputoZeroIntegrable α (fun _ ↦ c) t := by simp [MarchaudCaputoZeroIntegrable]

/-- `MarchaudCaputoZeroIntegrable` is closed under negation. -/
theorem MarchaudCaputoZeroIntegrable.neg {α t : ℝ} {y : ℝ → E}
    (hy : MarchaudCaputoZeroIntegrable α y t) : MarchaudCaputoZeroIntegrable α (-y) t := by
  rw [marchaudCaputoZeroIntegrable_iff] at hy ⊢
  exact IntegrableOn.congr_fun hy.neg
    (fun s _ ↦ by simp only [Pi.neg_apply, neg_sub_neg, ← smul_neg]; congr 1; abel)
    measurableSet_Ioo

/-- `MarchaudCaputoZeroIntegrable` is closed under real scalar multiplication. -/
theorem MarchaudCaputoZeroIntegrable.smul {α t : ℝ} {y : ℝ → E} (c : ℝ)
    (hy : MarchaudCaputoZeroIntegrable α y t) : MarchaudCaputoZeroIntegrable α (c • y) t := by
  rw [marchaudCaputoZeroIntegrable_iff] at hy ⊢
  exact IntegrableOn.congr_fun (hy.smul c)
    (fun s _ ↦ by simp only [Pi.smul_apply, ← smul_sub, smul_comm _ c]) measurableSet_Ioo

/-- `MarchaudCaputoZeroIntegrable` is closed under pointwise addition. -/
theorem MarchaudCaputoZeroIntegrable.add {α t : ℝ} {y₁ y₂ : ℝ → E}
    (hy₁ : MarchaudCaputoZeroIntegrable α y₁ t) (hy₂ : MarchaudCaputoZeroIntegrable α y₂ t) :
    MarchaudCaputoZeroIntegrable α (y₁ + y₂) t := by
  rw [marchaudCaputoZeroIntegrable_iff] at hy₁ hy₂ ⊢
  exact IntegrableOn.congr_fun (hy₁.add hy₂)
    (fun s _ ↦ by simp only [Pi.add_apply, add_sub_add_comm, smul_add]) measurableSet_Ioo

/-- `MarchaudCaputoZeroIntegrable` is closed under pointwise subtraction. -/
theorem MarchaudCaputoZeroIntegrable.sub {α t : ℝ} {y₁ y₂ : ℝ → E}
    (hy₁ : MarchaudCaputoZeroIntegrable α y₁ t) (hy₂ : MarchaudCaputoZeroIntegrable α y₂ t) :
    MarchaudCaputoZeroIntegrable α (y₁ - y₂) t := by
  rw [marchaudCaputoZeroIntegrable_iff] at hy₁ hy₂ ⊢
  exact IntegrableOn.congr_fun (hy₁.sub hy₂)
    (fun s _ ↦ by simp only [Pi.sub_apply, sub_sub_sub_comm, smul_sub]) measurableSet_Ioo

/-- If $r$ satisfies `MarchaudCaputoZeroIntegrable α r t`, then so does $s \mapsto \|r(s)\|$. -/
theorem MarchaudCaputoZeroIntegrable.norm {α t : ℝ} {r : ℝ → E}
    (hr : MarchaudCaputoZeroIntegrable α r t) :
    MarchaudCaputoZeroIntegrable α (fun s ↦ ‖r s‖) t := by
  rcases eq_or_ne α 0 with rfl | hα0
  · simp [MarchaudCaputoZeroIntegrable]
  · rcases le_or_gt t 0 with hle | ht
    · exact marchaudCaputoZeroIntegrable_of_le hle _
    · rw [marchaudCaputoZeroIntegrable_iff] at hr ⊢
      let w : ℝ → ℝ := fun s ↦ α * (t - s) ^ (-α - 1)
      have hw_meas : Measurable w :=
        measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)
      have hdiff_meas : AEStronglyMeasurable (fun s ↦ r t - r s) (volume.restrict (Ioo 0 t)) := by
        refine ((hw_meas.inv.aestronglyMeasurable).smul hr.aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact inv_smul_smul₀ (mul_ne_zero hα0 (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).ne') _
      have hr_meas : AEStronglyMeasurable r (volume.restrict (Ioo 0 t)) :=
        (aestronglyMeasurable_const.sub hdiff_meas).congr
          (Eventually.of_forall fun s ↦ sub_sub_cancel (r t) (r s))
      refine hr.norm.mono'
        (hw_meas.aestronglyMeasurable.smul (aestronglyMeasurable_const.sub hr_meas.norm)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (r t) (r s)) (abs_nonneg _)

/-- `marchaudCaputoZeroDeriv α y t` depends only on `y 0`, `y t`, and `EqOn y y' (Ioo 0 t)`. -/
theorem marchaudCaputoZeroDeriv_congr {α t : ℝ} {y y' : ℝ → E}
    (h0 : y 0 = y' 0) (ht : y t = y' t) (h : EqOn y y' (Ioo 0 t)) :
    marchaudCaputoZeroDeriv α y t = marchaudCaputoZeroDeriv α y' t := by
  rw [marchaudCaputoZeroDeriv_def, marchaudCaputoZeroDeriv_def, h0, ht]
  congr 2; exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- At $t = 0$, `marchaudCaputoZeroDeriv α y 0 = 0`. -/
@[simp, grind =] theorem marchaudCaputoZeroDeriv_same (α : ℝ) (y : ℝ → E) :
    marchaudCaputoZeroDeriv α y 0 = 0 := by simp [marchaudCaputoZeroDeriv_def]

/-- `marchaudCaputoZeroDeriv` maps the zero function to `0`. -/
@[simp, grind =] theorem marchaudCaputoZeroDeriv_zero (α t : ℝ) :
    marchaudCaputoZeroDeriv α (0 : ℝ → E) t = 0 := by simp [marchaudCaputoZeroDeriv_def]

/-- `marchaudCaputoZeroDeriv` vanishes identically on constant functions. -/
@[simp] theorem marchaudCaputoZeroDeriv_const (α : ℝ) (c : E) (t : ℝ) :
    marchaudCaputoZeroDeriv α (fun _ ↦ c) t = 0 := by simp [marchaudCaputoZeroDeriv_def]

/-- `marchaudCaputoZeroDeriv` commutes with pointwise negation. -/
@[simp, grind =] theorem marchaudCaputoZeroDeriv_neg (α : ℝ) (y : ℝ → E) (t : ℝ) :
    marchaudCaputoZeroDeriv α (-y) t = -marchaudCaputoZeroDeriv α y t := by
  rw [marchaudCaputoZeroDeriv_def, marchaudCaputoZeroDeriv_def, ← smul_neg]
  congr 1
  have hbd : t ^ (-α) • ((-y) t - (-y) 0) = -(t ^ (-α) • (y t - y 0)) := by
    simp only [Pi.neg_apply, neg_sub_neg, ← smul_neg]; congr 1; abel
  have hint : (∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • ((-y) t - (-y) s)) =
      -∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y t - y s) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      simp only [Pi.neg_apply, neg_sub_neg, ← smul_neg]; congr 1; abel
  rw [hbd, hint, neg_add]

/-- `marchaudCaputoZeroDeriv` commutes with real scalar multiplication. -/
@[simp, grind =] theorem marchaudCaputoZeroDeriv_smul (α c : ℝ) (y : ℝ → E) (t : ℝ) :
    marchaudCaputoZeroDeriv α (c • y) t = c • marchaudCaputoZeroDeriv α y t := by
  rw [marchaudCaputoZeroDeriv_def, marchaudCaputoZeroDeriv_def, smul_comm c (Real.Gamma (1 - α))⁻¹]
  congr 1; rw [smul_add, ← integral_smul]; congr 1
  · simp only [Pi.smul_apply, ← smul_sub, smul_comm _ c]
  · exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      simp only [Pi.smul_apply, ← smul_sub, smul_comm _ c]

/-- Additivity of `marchaudCaputoZeroDeriv` on `MarchaudCaputoZeroIntegrable` functions. -/
theorem marchaudCaputoZeroDeriv_add {α t : ℝ} {y₁ y₂ : ℝ → E}
    (hy₁ : MarchaudCaputoZeroIntegrable α y₁ t) (hy₂ : MarchaudCaputoZeroIntegrable α y₂ t) :
    marchaudCaputoZeroDeriv α (y₁ + y₂) t =
      marchaudCaputoZeroDeriv α y₁ t + marchaudCaputoZeroDeriv α y₂ t := by
  rw [marchaudCaputoZeroDeriv_def, marchaudCaputoZeroDeriv_def, marchaudCaputoZeroDeriv_def,
    ← smul_add]
  congr 1
  have hlin : (∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • ((y₁ + y₂) t - (y₁ + y₂) s)) =
      (∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y₁ t - y₁ s)) +
        ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y₂ t - y₂ s) := by
    rw [← integral_add hy₁ hy₂]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      simp only [Pi.add_apply, add_sub_add_comm, smul_add]
  rw [hlin]; simp only [Pi.add_apply, add_sub_add_comm, smul_add]; abel

/-- Subtractivity of `marchaudCaputoZeroDeriv` on `MarchaudCaputoZeroIntegrable` functions. -/
theorem marchaudCaputoZeroDeriv_sub {α t : ℝ} {y₁ y₂ : ℝ → E}
    (hy₁ : MarchaudCaputoZeroIntegrable α y₁ t) (hy₂ : MarchaudCaputoZeroIntegrable α y₂ t) :
    marchaudCaputoZeroDeriv α (y₁ - y₂) t =
      marchaudCaputoZeroDeriv α y₁ t - marchaudCaputoZeroDeriv α y₂ t := by
  rw [marchaudCaputoZeroDeriv_def, marchaudCaputoZeroDeriv_def, marchaudCaputoZeroDeriv_def,
    ← smul_sub]
  congr 1
  have hlin : (∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • ((y₁ - y₂) t - (y₁ - y₂) s)) =
      (∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y₁ t - y₁ s)) -
        ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y₂ t - y₂ s) := by
    rw [← integral_sub hy₁ hy₂]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      simp only [Pi.sub_apply, sub_sub_sub_comm, smul_sub]
  rw [hlin]; simp only [Pi.sub_apply, smul_sub]; abel

/-- Exact evaluation of `marchaudCaputoZeroDeriv` on $\mathbf{1}_{(0, \infty)} c$ for
$\alpha < 1$ and $t > 0$. -/
theorem marchaudCaputoZeroDeriv_indicator_Ioi_const {α t : ℝ} (hα : α < 1) (ht : 0 < t) (c : E) :
    marchaudCaputoZeroDeriv α (indicator (Ioi 0) (fun _ ↦ c)) t =
      (t ^ (-α) / Real.Gamma (1 - α)) • c := by
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  have hint : (∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) •
      (indicator (Ioi 0) (fun _ ↦ c) t - indicator (Ioi 0) (fun _ ↦ c) s)) =
      ∫ _ in Ioo 0 t, (0 : E) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      simp [indicator_of_mem (mem_Ioi.mpr ht), indicator_of_mem (mem_Ioi.mpr hs.1)]
  rw [marchaudCaputoZeroDeriv_def, hint, integral_zero, add_zero, indicator_of_mem (mem_Ioi.mpr ht),
    indicator_of_notMem (notMem_Ioi.mpr le_rfl), sub_zero, smul_smul]
  congr 1; field_simp [hG]

/-- Positive non-vacuity witness: on any `[Nontrivial E]` space, there exists a nonzero function
satisfying `MarchaudCaputoZeroIntegrable α y t`. -/
theorem exists_marchaudCaputoZeroIntegrable [Nontrivial E] (α t : ℝ) :
    ∃ y : ℝ → E, y ≠ 0 ∧ MarchaudCaputoZeroIntegrable α y t := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v, fun h ↦ hv (congrFun h 0), marchaudCaputoZeroIntegrable_const α t v⟩

/-- Negative non-tautology witness: on any `[Nontrivial E]` space, for $\alpha > 0$ and
$t > 0$, $s \mapsto (t - s)^\alpha \bullet v$ fails `MarchaudCaputoZeroIntegrable α · t`. -/
theorem exists_not_marchaudCaputoZeroIntegrable [Nontrivial E] {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) : ∃ y : ℝ → E, ¬ MarchaudCaputoZeroIntegrable α y t := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun s ↦ (t - s) ^ α • v, fun h ↦ ?_⟩
  rw [marchaudCaputoZeroIntegrable_iff] at h
  have hcongr : IntegrableOn (fun s : ℝ ↦ (α * ‖v‖) * (t - s)⁻¹) (Ioo 0 t) := by
    refine IntegrableOn.congr_fun h.norm (fun s hs ↦ ?_) measurableSet_Ioo
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [sub_self, Real.zero_rpow hα.ne', zero_smul, zero_sub, smul_neg, norm_neg, smul_smul,
      norm_smul, Real.norm_eq_abs, mul_assoc, ← Real.rpow_add hts,
      show -α - 1 + α = -1 by ring, Real.rpow_neg_one,
      abs_of_pos (mul_pos hα (inv_pos.mpr hts))]; ring
  have hinv : IntegrableOn (fun s : ℝ ↦ (t - s)⁻¹) (Ioo 0 t) :=
    (integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (mul_pos hα (norm_pos_iff.mpr hv)).ne') _).mp hcongr
  have hI : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 t := by
    simpa [sub_self] using
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr hinv).comp_sub_left t).symm
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h0 | h1
  · linarith
  · exact h1 (by rw [uIcc_of_le ht.le]; exact ⟨le_rfl, ht.le⟩)

end BasicDefs

/-! ### Integrability Criteria, Weak-Derivative Lipschitz Criteria, and Continuity in $t$ -/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_sub_rpow_Ioo {γ a b : ℝ} (hγ : -1 < γ) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ γ) (Ioo a b) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ γ) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' hγ
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ γ) volume a b := by
    simpa [sub_self] using (h0.comp_sub_left b).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h1

private lemma integrableOn_rpow_Ioo {γ b : ℝ} (hγ : -1 < γ) (hb : 0 ≤ b) :
    IntegrableOn (fun s : ℝ ↦ s ^ γ) (Ioo 0 b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' hγ)

private lemma integrableOn_sub_rpow_mul_rpow_Ioo {γ₁ γ₂ t : ℝ}
    (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ γ₁ * s ^ γ₂) (Ioo 0 t) := by
  have h0 := (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
    (p := t) (q := 0) hγ₁ hγ₂).symm
  refine IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp h0)
    (fun s hs ↦ ?_) measurableSet_Ioo
  rw [sub_zero, abs_of_pos hs.1, abs_of_neg (sub_neg.mpr hs.2), neg_sub]

/-- **Hölder integrability criterion**: for $\alpha > 0$, $\beta > \alpha$, and $t > 0$, if
$y : \mathbb{R} \to E$ is strongly measurable and norm-bounded on $(0, t/2)$ and $\beta$-Hölder
on $[t/2, t]$, then `MarchaudCaputoZeroIntegrable α y t` holds. -/
theorem marchaudCaputoZeroIntegrable_of_bddAbove_of_holderOnWith
    {α t : ℝ} {C β : ℝ≥0} {y : ℝ → E}
    (hα : 0 < α) (hαβ : α < (β : ℝ)) (ht : 0 < t)
    (hmeas : AEStronglyMeasurable y (volume.restrict (Ioo 0 (t / 2))))
    (hbdd : BddAbove ((fun s ↦ ‖y s‖) '' Ioo 0 (t / 2)))
    (hhold : HolderOnWith C β y (Icc (t / 2) t)) :
    MarchaudCaputoZeroIntegrable α y t := by
  rw [marchaudCaputoZeroIntegrable_iff]
  have ht2 : 0 < t / 2 := half_pos ht
  have ht2_le : t / 2 ≤ t := by linarith
  rw [(Ioo_union_Ico_eq_Ioo ht2 ht2_le).symm, integrableOn_union]
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := hbdd
    have hdom : IntegrableOn
        (fun _ : ℝ ↦ α * (t / 2) ^ (-α - 1) * (‖y t‖ + M)) (Ioo 0 (t / 2)) :=
      integrableOn_const measure_Ioo_lt_top.ne
    have hm_left : AEStronglyMeasurable
        (fun s ↦ (α * (t - s) ^ (-α - 1)) • (y t - y s)) (volume.restrict (Ioo 0 (t / 2))) :=
      ((continuousOn_const.mul (ContinuousOn.rpow_const
        ((continuousOn_const (s := Ioo 0 (t / 2))).sub continuousOn_id)
        fun s hs ↦ Or.inl (by change t - s ≠ 0; linarith [hs.2]))).aestronglyMeasurable
          measurableSet_Ioo).smul (aestronglyMeasurable_const.sub hmeas)
    refine hdom.mono' hm_left ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : t / 2 < t - s := by linarith [hs.2]
    have hpow := Real.rpow_le_rpow_of_nonpos ht2 hts.le (by linarith : -α - 1 ≤ 0)
    have hys : ‖y s‖ ≤ M := hM ⟨s, hs, rfl⟩
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hα (Real.rpow_pos_of_pos (ht2.trans hts) _))]
    calc α * (t - s) ^ (-α - 1) * ‖y t - y s‖
        ≤ α * (t / 2) ^ (-α - 1) * (‖y t‖ + ‖y s‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hα.le) (norm_sub_le _ _)
            (norm_nonneg _) (by positivity)
      _ ≤ α * (t / 2) ^ (-α - 1) * (‖y t‖ + M) := by gcongr
  · rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    have hy_cont : ContinuousOn y (Icc (t / 2) t) :=
      hhold.continuousOn (by exact_mod_cast hα.trans hαβ)
    have hm_right : AEStronglyMeasurable
        (fun s ↦ (α * (t - s) ^ (-α - 1)) • (y t - y s)) (volume.restrict (Ioo (t / 2) t)) :=
      ((continuousOn_const.mul (ContinuousOn.rpow_const
        ((continuousOn_const (s := Ioo (t / 2) t)).sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne')).smul
          (continuousOn_const.sub (hy_cont.mono Ioo_subset_Icc_self))).aestronglyMeasurable
            measurableSet_Ioo
    have hdom : IntegrableOn (fun s : ℝ ↦ α * (C : ℝ) * (t - s) ^ ((β : ℝ) - α - 1))
        (Ioo (t / 2) t) := (integrableOn_sub_rpow_Ioo (by linarith) ht2_le).const_mul _
    refine hdom.mono' hm_right ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hdist : ‖y t - y s‖ ≤ (C : ℝ) * (t - s) ^ (β : ℝ) := by
      have hd := hhold.dist_le (right_mem_Icc.mpr ht2_le) (Ioo_subset_Icc_self hs)
      rwa [dist_eq_norm, Real.dist_eq, abs_of_pos hts] at hd
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hα (Real.rpow_pos_of_pos hts _))]
    calc α * (t - s) ^ (-α - 1) * ‖y t - y s‖
        ≤ α * (t - s) ^ (-α - 1) * ((C : ℝ) * (t - s) ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = α * (C : ℝ) * (t - s) ^ ((β : ℝ) - α - 1) := by
          rw [mul_comm (C : ℝ), ← mul_assoc, mul_assoc α, ← Real.rpow_add hts,
            show -α - 1 + (β : ℝ) = (β : ℝ) - α - 1 by ring]; ring

/-- **Local Lipschitz integrability criterion**: specialization of
`marchaudCaputoZeroIntegrable_of_bddAbove_of_holderOnWith` to Lipschitz maps on $[t/2, t]$. -/
theorem marchaudCaputoZeroIntegrable_of_bddAbove_of_lipschitzOnWith
    {α t : ℝ} {C : ℝ≥0} {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hmeas : AEStronglyMeasurable y (volume.restrict (Ioo 0 (t / 2))))
    (hbdd : BddAbove ((fun s ↦ ‖y s‖) '' Ioo 0 (t / 2)))
    (hlip : LipschitzOnWith C y (Icc (t / 2) t)) : MarchaudCaputoZeroIntegrable α y t :=
  marchaudCaputoZeroIntegrable_of_bddAbove_of_holderOnWith hα0 (by simpa using hα1) ht hmeas hbdd
    hlip.holderOnWith

omit [NormedSpace ℝ E] in
private lemma aestronglyMeasurable_and_bddAbove_of_tendsto
    {t : ℝ} {y : ℝ → E} {L : E} (ht : 0 < t)
    (hlim : Tendsto y (𝓝[>] 0) (𝓝 L)) (hcont : ContinuousOn y (Ioc 0 t)) :
    AEStronglyMeasurable y (volume.restrict (Ioo 0 t)) ∧
      BddAbove ((fun s ↦ ‖y s‖) '' Ioo 0 t) := by
  let y_ext : ℝ → E := Function.update y 0 L
  have hy_ext_cont : ContinuousOn y_ext (Icc 0 t) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [show Icc 0 t = insert 0 (Ioc 0 t) from (insert_left_Ioc ht.le).symm,
        continuousWithinAt_insert_self, ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT ht]
      dsimp only [y_ext]; rw [Function.update_self]
      exact hlim.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT ht) fun z hz ↦
        (Function.update_of_ne hz.1.ne' _ _).symm)
    · have hmem : Ioc 0 t ∈ 𝓝[Icc 0 t] s := mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs0)) self_mem_nhdsWithin)
        fun _ hz ↦ ⟨hz.1, hz.2.2⟩
      exact ((hcont s ⟨hs0, hs.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (eventuallyEq_of_mem hmem fun z hz ↦ Function.update_of_ne hz.1.ne' _ _)
        (Function.update_of_ne hs0.ne' _ _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_ext_cont
  refine ⟨(hcont.mono Ioo_subset_Ioc_self).aestronglyMeasurable measurableSet_Ioo, M, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hval := hM s (Ioo_subset_Icc_self hs)
  dsimp only [y_ext] at hval; rwa [Function.update_of_ne hs.1.ne'] at hval

/-- **Right-limit and local Hölder integrability criterion**: for $\alpha > 0$, $\beta > \alpha$,
and $t > 0$, if $y$ has a right limit at $0^+$, is continuous on $(0, t]$, and is $\beta$-Hölder
on $[t/2, t]$, then `MarchaudCaputoZeroIntegrable α y t` holds. -/
theorem marchaudCaputoZeroIntegrable_of_tendsto_of_holderOnWith
    {α t : ℝ} {C β : ℝ≥0} {y : ℝ → E} {L : E}
    (hα : 0 < α) (hαβ : α < (β : ℝ)) (ht : 0 < t)
    (hlim : Tendsto y (𝓝[>] 0) (𝓝 L)) (hcont : ContinuousOn y (Ioc 0 t))
    (hhold : HolderOnWith C β y (Icc (t / 2) t)) : MarchaudCaputoZeroIntegrable α y t := by
  obtain ⟨hmeas, hbdd⟩ := aestronglyMeasurable_and_bddAbove_of_tendsto (half_pos ht) hlim
    (hcont.mono (Ioc_subset_Ioc_right (by linarith)))
  exact marchaudCaputoZeroIntegrable_of_bddAbove_of_holderOnWith hα hαβ ht hmeas hbdd hhold

/-- **Right-limit and local Lipschitz integrability criterion**: specialization of
`marchaudCaputoZeroIntegrable_of_tendsto_of_holderOnWith` to Lipschitz maps on $[t/2, t]$. -/
theorem marchaudCaputoZeroIntegrable_of_tendsto_of_lipschitzOnWith
    {α t : ℝ} {C : ℝ≥0} {y : ℝ → E} {L : E} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hlim : Tendsto y (𝓝[>] 0) (𝓝 L)) (hcont : ContinuousOn y (Ioc 0 t))
    (hlip : LipschitzOnWith C y (Icc (t / 2) t)) : MarchaudCaputoZeroIntegrable α y t :=
  marchaudCaputoZeroIntegrable_of_tendsto_of_holderOnWith hα0 (by simpa using hα1) ht hlim hcont
    hlip.holderOnWith

/-- **Continuous and local Hölder integrability criterion**: for $\alpha > 0$, $\beta > \alpha$,
and $t > 0$, if $y$ is continuous on $[0, t]$ and $\beta$-Hölder on $[t/2, t]$, then
`MarchaudCaputoZeroIntegrable α y t` holds. -/
theorem marchaudCaputoZeroIntegrable_of_continuousOn_of_holderOnWith
    {α t : ℝ} {C β : ℝ≥0} {y : ℝ → E}
    (hα : 0 < α) (hαβ : α < (β : ℝ)) (ht : 0 < t)
    (hcont : ContinuousOn y (Icc 0 t)) (hhold : HolderOnWith C β y (Icc (t / 2) t)) :
    MarchaudCaputoZeroIntegrable α y t :=
  marchaudCaputoZeroIntegrable_of_tendsto_of_holderOnWith hα hαβ ht
    ((hcont 0 ⟨le_rfl, ht.le⟩).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT ht) Ioc_subset_Icc_self)))
    (hcont.mono Ioc_subset_Icc_self) hhold

/-- **Continuous and local Lipschitz integrability criterion**: specialization of
`marchaudCaputoZeroIntegrable_of_continuousOn_of_holderOnWith` to Lipschitz maps on $[t/2, t]$. -/
theorem marchaudCaputoZeroIntegrable_of_continuousOn_of_lipschitzOnWith
    {α t : ℝ} {C : ℝ≥0} {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hcont : ContinuousOn y (Icc 0 t)) (hlip : LipschitzOnWith C y (Icc (t / 2) t)) :
    MarchaudCaputoZeroIntegrable α y t :=
  marchaudCaputoZeroIntegrable_of_continuousOn_of_holderOnWith hα0 (by simpa using hα1) ht hcont
    hlip.holderOnWith

/-- A continuous curve on $[a, b]$ with an essentially bounded weak derivative on $(a, b)$ is
Lipschitz on $[a, b]$ with Lipschitz constant equal to the $L^\infty$ bound. -/
theorem lipschitzOnWith_of_hasWeakLineDerivOn
    {a b : ℝ} {C : ℝ≥0} {y y' : ℝ → E} (_hab : a ≤ b)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ y y' 1)
    (hy : ContinuousOn y (Icc a b))
    (hbdd : ∀ᵐ s ∂volume.restrict (Ioo a b), ‖y' s‖ ≤ (C : ℝ)) :
    LipschitzOnWith C y (Icc a b) := by
  have := hw.completeSpace
  have hy'_int : IntegrableOn y' (Ioo a b) :=
    (integrableOn_const (C := (C : ℝ)) measure_Ioo_lt_top.ne).mono'
      hw.locallyIntegrableOn_deriv.aestronglyMeasurable hbdd
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rw [dist_eq_norm, Real.dist_eq]
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), norm_sub_rev,
    ← hw.integral_eq_sub hy'_int hy EventuallyEq.rfl hs ht,
    intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
  have hsub : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo hs.1 ht.2
  calc ‖∫ r in Ioo s t, y' r‖
      ≤ ∫ r in Ioo s t, ‖y' r‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioo s t, (C : ℝ) :=
        integral_mono_ae (hy'_int.mono_set hsub).norm (integrableOn_const measure_Ioo_lt_top.ne)
          (ae_restrict_of_ae_restrict_of_subset hsub hbdd)
    _ = (C : ℝ) * (t - s) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hst), mul_comm]

/-- A continuous curve on $[a, b]$ whose weak derivative belongs to $L^\infty(a, b)$ is Lipschitz on
$[a, b]$. -/
theorem lipschitzOnWith_of_hasWeakLineDerivOn_memLp
    {a b : ℝ} {y y' : ℝ → E} (hab : a ≤ b)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ y y' 1)
    (hy : ContinuousOn y (Icc a b)) (hy' : MemLp y' ⊤ (volume.restrict (Ioo a b))) :
    LipschitzOnWith (eLpNorm y' ⊤ (volume.restrict (Ioo a b))).toNNReal y (Icc a b) := by
  refine lipschitzOnWith_of_hasWeakLineDerivOn hab hw hy ?_
  have hlt : eLpNorm y' ⊤ (volume.restrict (Ioo a b)) < ⊤ := hy'.eLpNorm_lt_top
  filter_upwards [ae_le_eLpNormEssSup (f := y') (μ := volume.restrict (Ioo a b))] with s hs
  rw [← eLpNorm_exponent_top hy'.aestronglyMeasurable, ← ofReal_norm,
    ← ENNReal.coe_toNNReal hlt.ne] at hs
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.coe_toReal] using
    ENNReal.toReal_mono ENNReal.coe_ne_top hs

/-- **$W^{1, \infty}$ local weak-derivative integrability criterion**: for $0 < \alpha < 1$ and
$t > 0$, if $y$ is bounded and measurable on $(0, t/2)$, continuous on $[t/2, t]$, and admits an
essentially bounded weak derivative on $(t/2, t)$, then `MarchaudCaputoZeroIntegrable α y t`
holds. -/
theorem marchaudCaputoZeroIntegrable_of_bddAbove_of_hasWeakLineDerivOn
    {α t : ℝ} {C : ℝ≥0} {y y' : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hmeas : AEStronglyMeasurable y (volume.restrict (Ioo 0 (t / 2))))
    (hbdd : BddAbove ((fun s ↦ ‖y s‖) '' Ioo 0 (t / 2))) (hy_cont : ContinuousOn y (Icc (t / 2) t))
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (t / 2) t, isOpen_Ioo⟩ y y' 1)
    (hy' : ∀ᵐ s ∂volume.restrict (Ioo (t / 2) t), ‖y' s‖ ≤ (C : ℝ)) :
    MarchaudCaputoZeroIntegrable α y t :=
  marchaudCaputoZeroIntegrable_of_bddAbove_of_lipschitzOnWith hα0 hα1 ht hmeas hbdd
    (lipschitzOnWith_of_hasWeakLineDerivOn (by linarith) hw hy_cont hy')

omit [NormedSpace ℝ E] in
private lemma continuousOn_Ioc_of_locally_lipschitz {T : ℝ} {y : ℝ → E}
    (hlip : ∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Icc ε t)) :
    ContinuousOn y (Ioc 0 T) := fun t₀ ht₀ ↦ by
  obtain ⟨_, hK⟩ := hlip (t₀ / 2) T (half_pos ht₀.1) (by linarith [ht₀.1, ht₀.2]) le_rfl
  exact (hK.continuousOn.continuousWithinAt ⟨by linarith [ht₀.1], ht₀.2⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [ht₀.1])))
      self_mem_nhdsWithin) fun _ hs ↦ ⟨hs.1.le, hs.2.2⟩)

/-- **Continuity of the Marchaud Caputo derivative on $(0, T]$**: if $0 < \alpha < 1$, $y$ is
bounded on $(0, T]$, and $y$ is Lipschitz on every compact subinterval $[\varepsilon, t] \subseteq
(0, T]$, then $t \mapsto {}^C D_{0^+, M}^\alpha y(t)$ is continuous on $(0, T]$. -/
theorem continuousOn_marchaudCaputoZeroDeriv {α T : ℝ} {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hbdd : BddAbove ((fun s ↦ ‖y s‖) '' Ioc 0 T))
    (hlip : ∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Icc ε t)) :
    ContinuousOn (marchaudCaputoZeroDeriv α y) (Ioc 0 T) := by
  have hy_cont := continuousOn_Ioc_of_locally_lipschitz hlip
  intro t₀ ht₀
  let a := t₀ / 3; let b := min (4 * t₀ / 3) T; let J := Icc (2 * t₀ / 3) b
  have ha : 0 < a := div_pos ht₀.1 (by norm_num)
  have hab : a < b := by
    dsimp only [a, b]; exact lt_min (by linarith [ht₀.1]) (by linarith [ht₀.1, ht₀.2])
  have ht₀_mem : t₀ ∈ J := by
    dsimp only [J, b]; exact ⟨by linarith [ht₀.1], le_min (by linarith [ht₀.1]) ht₀.2⟩
  have hJ_nhds : J ∈ 𝓝[Ioc 0 T] t₀ := mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith [ht₀.1] : 2 * t₀ / 3 < t₀) (by linarith [ht₀.1] : t₀ < 4 * t₀ / 3)))
    self_mem_nhdsWithin) (by
      dsimp only [J, b]; rintro t ⟨⟨h1, h2⟩, ⟨_, hT⟩⟩; exact ⟨h1.le, le_min h2.le hT⟩)
  have hJ_sub : J ⊆ Ioc 0 T := fun t ht ↦ ⟨by linarith [ht₀.1, ht.1], ht.2.trans (min_le_right _ _)⟩
  obtain ⟨K, hK⟩ := hlip a b ha hab (min_le_right _ _)
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM : ∀ s ∈ Ioc 0 T, ‖y s‖ ≤ M := fun s hs ↦ (hM₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  let μ := volume.restrict (Ioo 0 b)
  let F : ℝ → ℝ → E := fun t u ↦
    (Ioo 0 t).indicator (fun u ↦ (α * u ^ (-α - 1)) • (y t - y (t - u))) u
  let bound : ℝ → ℝ := fun u ↦ if u < a then α * (K : ℝ) * u ^ (-α) else α * a ^ (-α - 1) * (2 * M)
  have hbound_int : Integrable bound μ := by
    change IntegrableOn bound (Ioo 0 b)
    rw [(Ioo_union_Ico_eq_Ioo ha hab.le).symm, integrableOn_union]
    have h1 : IntegrableOn (fun u : ℝ ↦ α * (K : ℝ) * u ^ (-α)) (Ioo 0 a) :=
      (integrableOn_rpow_Ioo (by linarith) ha.le).const_mul _
    have h2 : IntegrableOn (fun _ : ℝ ↦ α * a ^ (-α - 1) * (2 * M)) (Ico a b) :=
      integrableOn_const measure_Ico_lt_top.ne
    exact ⟨IntegrableOn.congr_fun h1 (fun u hu ↦ by simp [bound, hu.2]) measurableSet_Ioo,
      IntegrableOn.congr_fun h2 (fun u hu ↦ by simp [bound, not_lt_of_ge hu.1]) measurableSet_Ico⟩
  have hF_meas : ∀ᶠ t in 𝓝[J] t₀, AEStronglyMeasurable (F t) μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2)]
    exact ((continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id (s := Ioo 0 t))
      fun u hu ↦ Or.inl hu.1.ne')).smul (continuousOn_const.sub (hy_cont.comp
      (continuousOn_const.sub continuousOn_id) fun u hu ↦ ⟨sub_pos.mpr hu.2,
      (sub_lt_self t hu.1).le.trans (ht.2.trans (min_le_right _ _))⟩))).aestronglyMeasurable
      measurableSet_Ioo
  have hF_bound : ∀ᶠ t in 𝓝[J] t₀, ∀ᵐ u ∂μ, ‖F t u‖ ≤ bound u := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 ≤ u := hu.1.le
    by_cases hut : u ∈ Ioo 0 t
    · simp only [F, indicator_of_mem hut, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hα0 (Real.rpow_pos_of_pos hut.1 _))]
      by_cases hua : u < a
      · simp only [bound, hua, ↓reduceIte]
        have hdist : ‖y t - y (t - u)‖ ≤ (K : ℝ) * u := by
          have hd := hK.dist_le_mul t (by dsimp only [a]; exact ⟨by linarith [ht₀.1, ht.1], ht.2⟩)
            (t - u) (by
              dsimp only [a] at hua ⊢; exact ⟨by linarith [ht.1], by linarith [ht.2, hut.1]⟩)
          rwa [dist_eq_norm, Real.dist_eq, show t - (t - u) = u by ring, abs_of_pos hut.1] at hd
        have hu_pow : u ^ (-α - 1) * u = u ^ (-α) := by
          nth_rw 2 [← Real.rpow_one u]; rw [← Real.rpow_add hut.1]; congr 1; ring
        calc α * u ^ (-α - 1) * ‖y t - y (t - u)‖ ≤ α * u ^ (-α - 1) * ((K : ℝ) * u) :=
              mul_le_mul_of_nonneg_left hdist (by positivity)
          _ = α * (K : ℝ) * u ^ (-α) := by
              rw [mul_comm (K : ℝ), ← mul_assoc, mul_assoc α, hu_pow]; ring
      · simp only [bound, hua, ↓reduceIte]
        have hpow := Real.rpow_le_rpow_of_nonpos ha (le_of_not_gt hua) (by linarith : -α - 1 ≤ 0)
        have hnorm : ‖y t - y (t - u)‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
          have ht_Ioc := hJ_sub ht
          linarith [hM t ht_Ioc, hM (t - u) ⟨sub_pos.mpr hut.2,
            (sub_lt_self t hut.1).le.trans ht_Ioc.2⟩])
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hα0.le) hnorm (norm_nonneg _)
          (by positivity)
    · simp only [F, indicator_of_notMem hut, norm_zero]
      dsimp only [bound]; split_ifs
      · positivity
      · exact mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg ha.le _)) (by positivity)
  have hF_cont : ∀ᵐ u ∂μ, ContinuousWithinAt (fun t ↦ F t u) J t₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t₀)] with u hu hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hy_at : ContinuousAt y (t₀ - u) := hy_cont.continuousAt
        (mem_of_superset (isOpen_Ioo.mem_nhds
          ⟨sub_pos.mpr hlt, (sub_lt_self t₀ hu.1).trans_le ht₀.2⟩) Ioo_subset_Ioc_self)
      have hy_sub_at : ContinuousAt (fun t ↦ y (t - u)) t₀ :=
        ContinuousAt.comp (g := y) (f := fun t ↦ t - u) hy_at
          ((hasDerivAt_id' t₀).sub_const u).continuousAt
      have hcont_pt : ContinuousWithinAt (fun t ↦ (α * u ^ (-α - 1)) • (y t - y (t - u))) J t₀ :=
        continuousWithinAt_const.smul
          (((hy_cont t₀ ht₀).mono hJ_sub).sub hy_sub_at.continuousWithinAt)
      refine hcont_pt.congr_of_eventuallyEq ?_
        (by dsimp only [F]; rw [indicator_of_mem (s := Ioo 0 t₀) ⟨hu.1, hlt⟩])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with t ht_u
      dsimp only [F]; rw [indicator_of_mem (s := Ioo 0 t) ⟨hu.1, mem_Ioi.mp ht_u⟩]
    · refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ ↦ (0 : E)) J t₀).congr_of_eventuallyEq
        ?_ (by dsimp only [F]; rw [indicator_of_notMem (s := Ioo 0 t₀) fun h ↦ h.2.not_ge hgt.le])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hgt)] with t ht_u
      dsimp only [F]
      rw [indicator_of_notMem (s := Ioo 0 t) fun h ↦ h.2.not_ge (mem_Iio.mp ht_u).le]
  have heq_int : EqOn (fun t ↦ ∫ u, F t u ∂μ)
      (fun t ↦ ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y t - y s)) J := fun t ht ↦ by
    have ht0 : 0 < t := (hJ_sub ht).1
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2),
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht0.le, ← intervalIntegral.integral_of_le ht0.le]
    simpa [sub_self] using intervalIntegral.integral_comp_sub_left
      (fun s ↦ (α * (t - s) ^ (-α - 1)) • (y t - y s)) t (a := 0) (b := t)
  have hmain : ContinuousWithinAt (marchaudCaputoZeroDeriv α y) J t₀ := by
    have hrpow : ContinuousWithinAt (fun t : ℝ ↦ t ^ (-α)) J t₀ :=
      (Real.continuousAt_rpow_const t₀ (-α) (Or.inl ht₀.1.ne')).continuousWithinAt
    have hsum := (hrpow.smul (((hy_cont t₀ ht₀).mono hJ_sub).sub
        (continuousWithinAt_const : ContinuousWithinAt (fun _ ↦ y 0) J t₀))).add
      ((continuousWithinAt_of_dominated hF_meas hF_bound hbound_int hF_cont).congr_of_eventuallyEq
        (eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ (heq_int ht).symm)
        (heq_int ht₀_mem).symm)
    change ContinuousWithinAt (fun t ↦ (Real.Gamma (1 - α))⁻¹ •
      (t ^ (-α) • (y t - y 0) + ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y t - y s))) J t₀
    exact continuousWithinAt_const.smul hsum
  exact hmain.mono_of_mem_nhdsWithin hJ_nhds

/-- **Continuity on $(0, T]$ from `[0, T]` continuity**: if $0 < \alpha < 1$, $y$ is continuous
on $[0, T]$, and $y$ is Lipschitz on every compact subinterval $[\varepsilon, t] \subseteq (0, T]$,
then `marchaudCaputoZeroDeriv α y` is continuous on $(0, T]$. -/
theorem continuousOn_marchaudCaputoZeroDeriv_of_continuousOn {α T : ℝ} {y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hcont : ContinuousOn y (Icc 0 T))
    (hlip : ∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Icc ε t)) :
    ContinuousOn (marchaudCaputoZeroDeriv α y) (Ioc 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioc_eq_empty_of_le hT]; exact continuousOn_empty _
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact continuousOn_marchaudCaputoZeroDeriv hα0 hα1
      ⟨M, fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hM s (Ioc_subset_Icc_self hs)⟩ hlip

/-- **Continuity on $(0, T]$ from right limit at $0^+$**: if $0 < \alpha < 1$, $y$ admits a right
limit at $0^+$, and $y$ is Lipschitz on every compact subinterval $[\varepsilon, t] \subseteq
(0, T]$, then `marchaudCaputoZeroDeriv α y` is continuous on $(0, T]$. -/
theorem continuousOn_marchaudCaputoZeroDeriv_of_tendsto {α T : ℝ} {y : ℝ → E} {L : E}
    (hα0 : 0 < α) (hα1 : α < 1) (hlim : Tendsto y (𝓝[>] 0) (𝓝 L))
    (hlip : ∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Icc ε t)) :
    ContinuousOn (marchaudCaputoZeroDeriv α y) (Ioc 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioc_eq_empty_of_le hT]; exact continuousOn_empty _
  · obtain ⟨_, M, hM⟩ := aestronglyMeasurable_and_bddAbove_of_tendsto hT hlim
      (continuousOn_Ioc_of_locally_lipschitz hlip)
    refine continuousOn_marchaudCaputoZeroDeriv hα0 hα1 ⟨max M ‖y T‖, ?_⟩ hlip
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.eq_or_lt with rfl | hsT
    · exact le_max_right _ _
    · exact (hM ⟨s, ⟨hs.1, hsT⟩, rfl⟩).trans (le_max_left _ _)

end Regularity

/-! ### Integration by Parts, Agreement with `caputoDeriv`, and Power Rule -/

section IBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_setIntegral_Ioo_shrink {t : ℝ} {F : ℝ → E} {ε t' : ℕ → ℝ}
    (hF : IntegrableOn F (Ioo 0 t))
    (hε_pos : ∀ n, 0 < ε n) (ht'_lt : ∀ n, t' n < t) (hε_lt_t' : ∀ n, ε n < t' n)
    (hε_lim : Tendsto ε atTop (𝓝[>] 0)) (ht'_lim : Tendsto t' atTop (𝓝[<] t)) :
    Tendsto (fun n ↦ ∫ s in ε n..t' n, F s) atTop (𝓝 (∫ s in Ioo 0 t, F s)) := by
  have heq : (fun n ↦ ∫ s in ε n..t' n, F s) =
      fun n ↦ ∫ s in Ioo 0 t, (Ioo (ε n) (t' n)).indicator F s := funext fun n ↦ by
    have hsub : Ioo (ε n) (t' n) ⊆ Ioo 0 t := Ioo_subset_Ioo (hε_pos n).le (ht'_lt n).le
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hε_lt_t' n).le]
  rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖F s‖)
    (fun n ↦ (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (by
      rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo (hε_pos n).le (ht'_lt n).le)]
      exact (hF.mono_set (Ioo_subset_Ioo (hε_pos n).le (ht'_lt n).le)).aestronglyMeasurable))
    hF.norm ?_ ?_
  · intro n; filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    by_cases hs : s ∈ Ioo (ε n) (t' n)
    · simp [indicator_of_mem hs]
    · simp [indicator_of_notMem hs]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hev : ∀ᶠ n in atTop, s ∈ Ioo (ε n) (t' n) :=
      ((hε_lim.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hs.1)).and
        ((ht'_lim.mono_right nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hs.2))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn; rw [indicator_of_mem hn]

private lemma integrableOn_deriv_of_rl {α t ε t' : ℝ} {y' : ℝ → E}
    (hε : 0 < ε) (ht' : t' < t)
    (hrl : IntegrableOn (fun s ↦ (t - s) ^ (-α) • y' s) (Ioo 0 t)) :
    IntegrableOn y' (Ioc ε t') := by
  have hsub : Icc ε t' ⊆ Ioo 0 t := fun s hs ↦ ⟨hε.trans_le hs.1, hs.2.trans_lt ht'⟩
  have h1 := hrl.mono_set (Ioc_subset_Icc_self.trans hsub)
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ (t - s) ^ α) (Icc ε t') :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (hsub hs).2.ne')
  rcases le_or_gt t' ε with hle | hlt
  · rw [Ioc_eq_empty_of_le hle]; exact integrableOn_empty
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hpow_cont
    have hmeas_d : AEStronglyMeasurable y' (volume.restrict (Ioc ε t')) := by
      have hw_meas : Measurable (fun s : ℝ ↦ (t - s) ^ α) :=
        ((measurable_const (a := t)).sub measurable_id).pow_const α
      refine (hw_meas.aestronglyMeasurable.smul h1.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hts : 0 < t - s := sub_pos.mpr (hsub (Ioc_subset_Icc_self hs)).2
      change (t - s) ^ α • ((t - s) ^ (-α) • y' s) = y' s
      rw [smul_smul, ← Real.rpow_add hts, add_neg_cancel, Real.rpow_zero, one_smul]
    refine (h1.norm.const_mul C).mono' hmeas_d ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hts : 0 < t - s := sub_pos.mpr (hsub (Ioc_subset_Icc_self hs)).2
    calc ‖y' s‖ = ‖(t - s) ^ α • ((t - s) ^ (-α) • y' s)‖ := by
          rw [smul_smul, ← Real.rpow_add hts, add_neg_cancel, Real.rpow_zero, one_smul]
      _ ≤ C * ‖(t - s) ^ (-α) • y' s‖ := by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC s (Ioc_subset_Icc_self hs))
            (norm_nonneg _)

private lemma marchaud_ibp_limit {α t : ℝ} {y y' : ℝ → E}
    (hα1 : α < 1) (ht : 0 < t)
    (hy0 : Tendsto y (𝓝[>] 0) (𝓝 (y 0)))
    (hyt : Tendsto (fun s ↦ (t - s) ^ (-α) • (y s - y t)) (𝓝[<] t) (𝓝 0))
    (hy_rl : RiemannLiouvilleIntegrable (1 - α) 0 y' t)
    (hy_mc : MarchaudCaputoZeroIntegrable α y t)
    (hibp_on : ∀ ε t', 0 < ε → ε < t' → t' < t →
      IntegrableOn (fun s ↦ (t - s) ^ (-α) • y' s) (Ioo 0 t) →
      ∫ s in ε..t', (t - s) ^ (-α) • y' s =
        (t - t') ^ (-α) • (y t' - y t) + (t - ε) ^ (-α) • (y t - y ε) +
          ∫ s in ε..t', (α * (t - s) ^ (-α - 1)) • (y t - y s)) :
    marchaudCaputoZeroDeriv α y t = riemannLiouvilleIntegral (1 - α) 0 y' t := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hrl_int : IntegrableOn (fun s ↦ (t - s) ^ (-α) • y' s) (Ioo 0 t) := by
    rw [riemannLiouvilleIntegrable_iff] at hy_rl
    refine IntegrableOn.congr_fun (hy_rl.smul (Real.Gamma (1 - α))) (fun s _ ↦ ?_)
      measurableSet_Ioo
    rw [show (1 : ℝ) - α - 1 = -α by ring]
    change Real.Gamma (1 - α) • (((t - s) ^ (-α) / Real.Gamma (1 - α)) • y' s) =
      (t - s) ^ (-α) • y' s
    rw [smul_smul, mul_div_cancel₀ _ hG.ne']
  rw [marchaudCaputoZeroDeriv_def, riemannLiouvilleIntegral_def]
  have hcap_eq : (∫ s in Ioo 0 t, ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • y' s) =
      (Real.Gamma (1 - α))⁻¹ • ∫ s in Ioo 0 t, (t - s) ^ (-α) • y' s := by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [show (1 : ℝ) - α - 1 = -α by ring, div_eq_inv_mul, mul_smul]
  rw [hcap_eq]; congr 1
  let ε : ℕ → ℝ := fun n ↦ (t / 4) / ((n : ℝ) + 1)
  let t' : ℕ → ℝ := fun n ↦ t - (t / 4) / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have ht'_lt : ∀ n, t' n < t := fun n ↦ by dsimp only [t']; linarith [hε_pos n]
  have hε_lt_t' : ∀ n, ε n < t' n := fun n ↦ by
    have hdiv : (t / 4) / ((n : ℝ) + 1) ≤ t / 4 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [ε, t']; linarith
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hε_pos⟩
    simpa [ε] using (tendsto_const_nhds (x := t / 4)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht'_lim : Tendsto t' atTop (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ht'_lt⟩
    simpa [t', sub_zero] using
      (tendsto_const_nhds (x := t)).sub (hε_lim.mono_right nhdsWithin_le_nhds)
  have hlim_lhs := tendsto_setIntegral_Ioo_shrink hrl_int hε_pos ht'_lt hε_lt_t' hε_lim ht'_lim
  have hlim_rhs_int := tendsto_setIntegral_Ioo_shrink
    ((marchaudCaputoZeroIntegrable_iff).mp hy_mc) hε_pos ht'_lt hε_lt_t' hε_lim ht'_lim
  have hlim_bd0 : Tendsto (fun n ↦ (t - ε n) ^ (-α) • (y t - y (ε n))) atTop
      (𝓝 (t ^ (-α) • (y t - y 0))) := by
    have hc : ContinuousAt (fun s : ℝ ↦ (t - s) ^ (-α)) 0 :=
      (Real.continuousAt_rpow_const (t - 0) (-α) (Or.inl (by linarith))).comp
        (continuousAt_const.sub continuousAt_id)
    have hpow : Tendsto (fun n ↦ (t - ε n) ^ (-α)) atTop (𝓝 (t ^ (-α))) := by
      simpa [Function.comp_def] using hc.tendsto.comp (hε_lim.mono_right nhdsWithin_le_nhds)
    exact hpow.smul (tendsto_const_nhds.sub (hy0.comp hε_lim))
  have hlim_rhs : Tendsto (fun n ↦ (t - t' n) ^ (-α) • (y (t' n) - y t) +
        (t - ε n) ^ (-α) • (y t - y (ε n)) +
        ∫ s in ε n..t' n, (α * (t - s) ^ (-α - 1)) • (y t - y s)) atTop
      (𝓝 (t ^ (-α) • (y t - y 0) +
        ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y t - y s))) := by
    simpa [Function.comp_def, zero_add] using ((hyt.comp ht'_lim).add hlim_bd0).add hlim_rhs_int
  exact (tendsto_nhds_unique (hlim_lhs.congr fun n ↦
    hibp_on (ε n) (t' n) (hε_pos n) (hε_lt_t' n) (ht'_lt n) hrl_int) hlim_rhs).symm

/-- **Integration-by-parts agreement with `caputoDeriv` (general derivative form)**: on a real
Banach space $E$, for $\alpha < 1$ and $t > 0$, if $y(s) \to y(0)$ as $s \to 0^+$,
$(t - s)^{-\alpha}(y(s) - y(t)) \to 0$ as $s \to t^-$, $y$ is differentiable on $(0, t)$,
$y'$ is Riemann–Liouville integrable of order $1 - \alpha$ at $(0, t)$, and $y$ satisfies
`MarchaudCaputoZeroIntegrable α y t`, then `marchaudCaputoZeroDeriv α y t = caputoDeriv α 0 y t`. -/
theorem marchaudCaputoZeroDeriv_eq_caputoDeriv_of_hasDerivAt [CompleteSpace E] {α t : ℝ} {y : ℝ → E}
    (hα1 : α < 1) (ht : 0 < t)
    (hy0 : Tendsto y (𝓝[>] 0) (𝓝 (y 0)))
    (hyt : Tendsto (fun s ↦ (t - s) ^ (-α) • (y s - y t)) (𝓝[<] t) (𝓝 0))
    (hy_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ y s)
    (hy_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t)
    (hy_mc : MarchaudCaputoZeroIntegrable α y t) :
    marchaudCaputoZeroDeriv α y t = caputoDeriv α 0 y t := by
  rw [caputoDeriv_def]
  refine marchaud_ibp_limit hα1 ht hy0 hyt hy_rl hy_mc fun ε t' hε hεt' ht't hrl ↦ ?_
  have hsub : Icc ε t' ⊆ Ioo 0 t := fun s hs ↦ ⟨hε.trans_le hs.1, hs.2.trans_lt ht't⟩
  have hu : ∀ s ∈ [[ε, t']],
      HasDerivAt (fun s : ℝ ↦ (t - s) ^ (-α)) (α * (t - s) ^ (-α - 1)) s := fun s hs ↦ by
    rw [uIcc_of_le hεt'.le] at hs
    exact (((hasDerivAt_id' s).const_sub t).rpow_const (p := -α)
      (Or.inl (sub_ne_zero.mpr (hsub hs).2.ne'))).congr_deriv (by ring)
  have hv : ∀ s ∈ [[ε, t']], HasDerivAt (fun s ↦ y s - y t) (deriv y s) s := fun s hs ↦ by
    rw [uIcc_of_le hεt'.le] at hs
    simpa using (hy_diff s (hsub hs)).hasDerivAt.sub_const (y t)
  have hu' : IntervalIntegrable (fun s : ℝ ↦ α * (t - s) ^ (-α - 1)) volume ε t' := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hεt'.le]
    exact continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (hsub hs).2.ne'))
  have hv' : IntervalIntegrable (deriv y) volume ε t' :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hεt'.le).mpr
      (integrableOn_deriv_of_rl hε ht't hrl)
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul hu hv hu' hv']
  have hflip : ∫ s in ε..t', (α * (t - s) ^ (-α - 1)) • (y s - y t) =
      -∫ s in ε..t', (α * (t - s) ^ (-α - 1)) • (y t - y s) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [← smul_neg, neg_sub]
  rw [hflip, sub_neg_eq_add, sub_eq_add_neg, ← smul_neg, neg_sub]

private lemma tendsto_rpow_holder_zero {α t : ℝ} {C β : ℝ≥0} {y : ℝ → E}
    (hαβ : α < (β : ℝ)) (ht : 0 < t) (hy_hold : HolderOnWith C β y (Icc (t / 2) t)) :
    Tendsto (fun s ↦ (t - s) ^ (-α) • (y s - y t)) (𝓝[<] t) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsub : Tendsto (fun s : ℝ ↦ t - s) (𝓝[<] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [sub_self] using (tendsto_const_nhds (x := t)).sub
        ((tendsto_id : Tendsto id (𝓝 t) (𝓝 t)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with _ (hs : _ < t); exact sub_pos.mpr hs
  have hc : ContinuousAt (fun u : ℝ ↦ u ^ ((β : ℝ) - α)) 0 :=
    Real.continuousAt_rpow_const 0 ((β : ℝ) - α) (Or.inr (sub_pos.mpr hαβ).le)
  have hpow0 : Tendsto (fun u : ℝ ↦ u ^ ((β : ℝ) - α)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr hαβ).ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℝ ↦ (C : ℝ) * (t - s) ^ ((β : ℝ) - α)) (𝓝[<] t) (𝓝 0) := by
    simpa using (hpow0.comp hsub).const_mul (C : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : t / 2 < t)] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hdist : ‖y s - y t‖ ≤ (C : ℝ) * (t - s) ^ (β : ℝ) := by
    have hd := hy_hold.dist_le (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr (by linarith))
    rwa [dist_eq_norm, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub] at hd
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts _)]
  calc (t - s) ^ (-α) * ‖y s - y t‖ ≤ (t - s) ^ (-α) * ((C : ℝ) * (t - s) ^ (β : ℝ)) :=
        mul_le_mul_of_nonneg_left hdist (Real.rpow_nonneg hts.le _)
    _ = (C : ℝ) * (t - s) ^ ((β : ℝ) - α) := by
        rw [← mul_assoc, mul_comm ((t - s) ^ (-α)), mul_assoc, ← Real.rpow_add hts]; congr 2; ring

/-- **Integration-by-parts agreement under Hölder continuity**: on a real Banach space $E$, for
$0 < \alpha < 1$, $\beta > \alpha$, and $t > 0$, if $y$ is continuous on $[0, t]$, $\beta$-Hölder
on $[t/2, t]$, differentiable on $(0, t)$, and $y'$ is Riemann–Liouville integrable of order
$1 - \alpha$ at $(0, t)$, then `marchaudCaputoZeroDeriv α y t = caputoDeriv α 0 y t`. -/
theorem marchaudCaputoZeroDeriv_eq_caputoDeriv_of_holderOnWith [CompleteSpace E]
    {α t : ℝ} {C β : ℝ≥0} {y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < (β : ℝ)) (ht : 0 < t)
    (hy_cont : ContinuousOn y (Icc 0 t)) (hy_hold : HolderOnWith C β y (Icc (t / 2) t))
    (hy_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ y s)
    (hy_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t) :
    marchaudCaputoZeroDeriv α y t = caputoDeriv α 0 y t :=
  marchaudCaputoZeroDeriv_eq_caputoDeriv_of_hasDerivAt hα1 ht
    ((hy_cont 0 ⟨le_rfl, ht.le⟩).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT ht) Ioc_subset_Icc_self)))
    (tendsto_rpow_holder_zero hαβ ht hy_hold) hy_diff hy_rl
    (marchaudCaputoZeroIntegrable_of_continuousOn_of_holderOnWith hα0 hαβ ht hy_cont hy_hold)

/-- **Integration-by-parts agreement on $C^1$ functions**: on a real Banach space $E$, for
$0 < \alpha < 1$, $t > 0$, and $y \in C^1([0, t]; E)$,
`marchaudCaputoZeroDeriv α y t = caputoDeriv α 0 y t`. -/
theorem marchaudCaputoZeroDeriv_eq_caputoDeriv_of_contDiffOn [CompleteSpace E]
    {α t : ℝ} {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hy : ContDiffOn ℝ 1 y (Icc 0 t)) : marchaudCaputoZeroDeriv α y t = caputoDeriv α 0 y t := by
  obtain ⟨C, hC⟩ := hy.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 t) isCompact_Icc
  have hy_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t := by
    have hrl := ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1)
      (hy.continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl)
    rw [riemannLiouvilleIntegrable_iff] at hrl ⊢
    exact hrl.congr_fun
      (fun s hs ↦ by dsimp only; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)])
      measurableSet_Ioo
  exact marchaudCaputoZeroDeriv_eq_caputoDeriv_of_holderOnWith hα0 hα1 (by simpa using hα1) ht
    hy.continuousOn (hC.mono (Icc_subset_Icc_left (by positivity))).holderOnWith
    (fun s hs ↦ (hy.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)) hy_rl

/-- **Weak-derivative integration-by-parts agreement**: on a real Banach space $E$, for
$0 < \alpha < 1$, $\beta > \alpha$, and $t > 0$, if $y$ is continuous on $[0, t]$, $\beta$-Hölder
on $[t/2, t]$, has weak derivative $y'$ on every $(\varepsilon, t') \subset (0, t)$, and $y'$ is
Riemann–Liouville integrable of order $1 - \alpha$ at $(0, t)$, then
`marchaudCaputoZeroDeriv α y t = riemannLiouvilleIntegral (1 - α) 0 y' t`. -/
theorem marchaudCaputoZeroDeriv_eq_riemannLiouvilleIntegral_of_hasWeakLineDerivOn
    {α t : ℝ} {C β : ℝ≥0} {y y' : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < (β : ℝ)) (ht : 0 < t)
    (hy_cont : ContinuousOn y (Icc 0 t)) (hy_hold : HolderOnWith C β y (Icc (t / 2) t))
    (hw : ∀ ε t', 0 < ε → ε < t' → t' < t →
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo ε t', isOpen_Ioo⟩ y y' 1)
    (hy_rl : RiemannLiouvilleIntegrable (1 - α) 0 y' t) :
    marchaudCaputoZeroDeriv α y t = riemannLiouvilleIntegral (1 - α) 0 y' t := by
  have := (hw (t / 4) (t / 2) (by positivity) (by linarith) (by linarith)).completeSpace
  refine marchaud_ibp_limit hα1 ht
    ((hy_cont 0 ⟨le_rfl, ht.le⟩).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT ht) Ioc_subset_Icc_self)))
    (tendsto_rpow_holder_zero hαβ ht hy_hold) hy_rl
    (marchaudCaputoZeroIntegrable_of_continuousOn_of_holderOnWith hα0 hαβ ht hy_cont hy_hold)
    fun ε t' hε hεt' ht't hrl ↦ ?_
  let m := (t' + t) / 2
  have hmt : m < t := by dsimp only [m]; linarith
  have ht'm : t' ≤ m := by dsimp only [m]; linarith
  let φ : ℝ → ℝ := fun s ↦
    if s ≤ m then (t - s) ^ (-α) else (t - m) ^ (-α) + α * (t - m) ^ (-α - 1) * (s - m)
  let φ' : ℝ → ℝ := fun s ↦ if s ≤ m then α * (t - s) ^ (-α - 1) else α * (t - m) ^ (-α - 1)
  have hφ_deriv : ∀ s, HasDerivAt φ (φ' s) s := fun s ↦ by
    have hL : ∀ x ≤ m, HasDerivAt (fun z : ℝ ↦ (t - z) ^ (-α)) (α * (t - x) ^ (-α - 1)) x :=
      fun x hx ↦ (((hasDerivAt_id' x).const_sub t).rpow_const (p := -α)
        (Or.inl (sub_ne_zero.mpr (hx.trans_lt hmt).ne'))).congr_deriv (by ring)
    have hR : ∀ x, HasDerivAt
        (fun z : ℝ ↦ (t - m) ^ (-α) + α * (t - m) ^ (-α - 1) * (z - m))
        (α * (t - m) ^ (-α - 1)) x := fun x ↦ by
      simpa using (((hasDerivAt_id' x).sub_const m).const_mul (α * (t - m) ^ (-α - 1))).const_add
        ((t - m) ^ (-α))
    rcases lt_trichotomy s m with hsm | rfl | hms
    · simp only [φ', hsm.le, ↓reduceIte]
      exact (hL s hsm.le).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iio_mem_nhds hsm) fun z hz ↦ by simp [φ, (mem_Iio.mp hz).le])
    · simp only [φ', le_rfl, ↓reduceIte]
      have hleft : HasDerivWithinAt φ (α * (t - m) ^ (-α - 1)) (Iic m) m :=
        (hL m le_rfl).hasDerivWithinAt.congr (fun z hz ↦ by simp [φ, mem_Iic.mp hz]) (by simp [φ])
      have hright : HasDerivWithinAt φ (α * (t - m) ^ (-α - 1)) (Ici m) m :=
        (hR m).hasDerivWithinAt.congr (fun z (hz : m ≤ z) ↦ by
          rcases hz.eq_or_lt with rfl | hlt <;> simp [φ, not_le.mpr, *]) (by simp [φ])
      exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := m)]; exact hleft.union hright)
    · simp only [φ', not_le.mpr hms, ↓reduceIte]
      exact (hR s).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioi_mem_nhds hms) fun z hz ↦ by simp [φ, not_le.mpr (mem_Ioi.mp hz)])
  have hφ'_cont : Continuous φ' := continuous_if_le continuous_id continuous_const
    (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (lt_of_le_of_lt hs hmt).ne')))
    continuousOn_const fun s hs ↦ by subst hs; rfl
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hφ_deriv s).differentiableAt, hφ'_cont.congr fun s ↦ (hφ_deriv s).deriv.symm⟩
  have hw' : TauCeti.HasWeakLineDerivOn volume ⟨Ioo ε t', isOpen_Ioo⟩ (fun s ↦ y s - y t) y' 1 :=
    ((hw ε t' hε hεt' ht't).sub (TauCeti.hasWeakLineDerivOn_const (y t))).congr_ae_deriv
      (EventuallyEq.of_eq (sub_zero y'))
  have hibp := hw'.integral_deriv_smul_eq_sub
    ((integrableOn_deriv_of_rl hε ht't hrl).mono_set Ioo_subset_Ioc_self)
    ((hy_cont.mono (Icc_subset_Icc hε.le ht't.le)).sub continuousOn_const)
    EventuallyEq.rfl hεt'.le hφ_cd
  have hφ_eq : ∀ s ∈ [[ε, t']], φ s = (t - s) ^ (-α) := fun s hs ↦ by
    rw [uIcc_of_le hεt'.le] at hs; simp [φ, hs.2.trans ht'm]
  have hφ'_eq : ∀ s ∈ [[ε, t']], deriv φ s = α * (t - s) ^ (-α - 1) := fun s hs ↦ by
    rw [uIcc_of_le hεt'.le] at hs; simp [(hφ_deriv s).deriv, φ', hs.2.trans ht'm]
  change ∫ s in ε..t', deriv φ s • (y s - y t) =
    φ t' • (y t' - y t) - φ ε • (y ε - y t) - ∫ s in ε..t', φ s • y' s at hibp
  have hL_eq : ∫ s in ε..t', deriv φ s • (y s - y t) =
      -∫ s in ε..t', (α * (t - s) ^ (-α - 1)) • (y t - y s) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s hs ↦ by rw [hφ'_eq s hs, ← smul_neg, neg_sub]
  have hR_eq : ∫ s in ε..t', φ s • y' s = ∫ s in ε..t', (t - s) ^ (-α) • y' s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [hφ_eq s hs]
  rw [hL_eq, hR_eq, hφ_eq ε left_mem_uIcc, hφ_eq t' right_mem_uIcc] at hibp
  have h_sub : (t - t') ^ (-α) • (y t' - y t) - (t - ε) ^ (-α) • (y ε - y t) =
      (t - t') ^ (-α) • (y t' - y t) + (t - ε) ^ (-α) • (y t - y ε) := by
    rw [sub_eq_add_neg, ← smul_neg, neg_sub]
  rw [h_sub] at hibp
  have hibp' := congrArg Neg.neg hibp
  simp only [neg_neg, neg_sub] at hibp'
  rw [hibp']; abel

/-- **Absolutely continuous integration-by-parts agreement**: on a finite-dimensional real normed
space $E$, for $0 < \alpha < 1$, $\beta > \alpha$, and $t > 0$, if $y$ is absolutely continuous on
$[0, t']$ for every $t' \in (0, t)$, $\beta$-Hölder on $[t/2, t]$, and `deriv y` is
Riemann–Liouville integrable of order $1 - \alpha$ at $(0, t)$, then
`marchaudCaputoZeroDeriv α y t = caputoDeriv α 0 y t`. -/
theorem marchaudCaputoZeroDeriv_eq_caputoDeriv_of_absolutelyContinuousOnInterval
    [FiniteDimensional ℝ E] {α t : ℝ} {C β : ℝ≥0} {y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < (β : ℝ)) (ht : 0 < t)
    (hy_ac : ∀ t' ∈ Ioo 0 t, AbsolutelyContinuousOnInterval y 0 t')
    (hy_hold : HolderOnWith C β y (Icc (t / 2) t))
    (hy_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t) :
    marchaudCaputoZeroDeriv α y t = caputoDeriv α 0 y t := by
  have hy_cont : ContinuousOn y (Icc 0 t) := by
    have hc1 : ContinuousOn y (Icc 0 (3 * t / 4)) := by
      simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ 3 * t / 4)] using
        (hy_ac (3 * t / 4) ⟨by linarith, by linarith⟩).continuousOn
    have hc2 : ContinuousOn y (Icc (t / 2) t) :=
      hy_hold.continuousOn (by exact_mod_cast hα0.trans hαβ)
    intro s hs
    rcases lt_or_ge s (3 * t / 4) with h1 | h2
    · exact (hc1 s ⟨hs.1, h1.le⟩).mono_of_mem_nhdsWithin (mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)) self_mem_nhdsWithin)
        fun _ hz ↦ ⟨hz.2.1, hz.1.le⟩)
    · exact (hc2 s ⟨by linarith, hs.2⟩).mono_of_mem_nhdsWithin (mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : t / 2 < s)))
          self_mem_nhdsWithin) fun _ hz ↦ ⟨hz.1.le, hz.2.2⟩)
  rw [caputoDeriv_def]
  refine marchaudCaputoZeroDeriv_eq_riemannLiouvilleIntegral_of_hasWeakLineDerivOn hα0 hα1 hαβ ht
    hy_cont hy_hold (fun ε t' hε hεt' ht't ↦ ?_) hy_rl
  refine ((hy_ac t' ⟨hε.trans hεt', ht't⟩).mono ?_).hasWeakLineDerivOn
  rw [uIcc_of_le hεt'.le, uIcc_of_le (by linarith : (0 : ℝ) ≤ t')]
  exact Icc_subset_Icc hε.le le_rfl

/-- Power rule for `marchaudCaputoZeroDeriv`: for $0 < \alpha < 1$, $\alpha < \beta$, and $t > 0$,
$${}^C D_{0^+, M}^\alpha \bigl(s \mapsto (\max s\, 0)^\beta\bigr)(t) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \alpha)} t^{\beta - \alpha}.$$ -/
theorem marchaudCaputoZeroDeriv_max_rpow {α β t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < β) (ht : 0 < t) :
    marchaudCaputoZeroDeriv α (fun s ↦ (max s 0) ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * t ^ (β - α) := by
  have hβ : 0 < β := hα0.trans hαβ
  let y : ℝ → ℝ := fun s ↦ (max s 0) ^ β
  have hy_eq : EqOn y (fun s ↦ s ^ β) (Icc 0 t) := fun s hs ↦ by simp only [y, max_eq_left hs.1]
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hβ.le).congr fun _ hs ↦ hy_eq hs
  have hy_cd : ContDiffOn ℝ 1 y (Icc (t / 2) t) :=
    ContDiffOn.congr (fun s hs ↦
      (Real.contDiffAt_rpow_const_of_ne ((half_pos ht).trans_le hs.1).ne').contDiffWithinAt)
      fun _ hs ↦ hy_eq ⟨(half_pos ht).le.trans hs.1, hs.2⟩
  obtain ⟨C, hC⟩ := hy_cd.exists_lipschitzOnWith one_ne_zero (convex_Icc (t / 2) t) isCompact_Icc
  have hpow_d : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s : ℝ ↦ s ^ β) (β * s ^ (β - 1)) s := fun s hs ↦
    (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).congr_deriv (by ring)
  have hy_deriv : EqOn (deriv y) (fun s ↦ β * s ^ (β - 1)) (Ioo 0 t) := fun s hs ↦
    ((hpow_d s hs).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
      fun z hz ↦ hy_eq (Ioo_subset_Icc_self hz))).deriv
  have hy_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t := by
    rw [riemannLiouvilleIntegrable_iff]
    have hbeta : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-α) * s ^ (β - 1)) (Ioo 0 t) :=
      integrableOn_sub_rpow_mul_rpow_Ioo (by linarith) (by linarith) ht.le
    refine IntegrableOn.congr_fun (hbeta.const_mul (β / Real.Gamma (1 - α)))
      (fun s hs ↦ ?_) measurableSet_Ioo
    rw [hy_deriv hs, smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring]; ring
  rw [marchaudCaputoZeroDeriv_eq_caputoDeriv_of_holderOnWith hα0 hα1 (by simpa using hα1) ht
    hy_cont hC.holderOnWith (fun s hs ↦ ((hpow_d s hs).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
        fun z hz ↦ hy_eq (Ioo_subset_Icc_self hz))).differentiableAt) hy_rl,
    caputoDeriv_def, riemannLiouvilleIntegral_congr (g := deriv (fun s : ℝ ↦ s ^ β)) fun s hs ↦
      (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
        fun z hz ↦ hy_eq (Ioo_subset_Icc_self hz)).deriv_eq,
    ← caputoDeriv_def]
  simpa using caputoDeriv_sub_rpow hα1 hβ ht

end IBP

/-! ### Extremum Principles, Monotonicity, Hilbert Cauchy–Schwarz, and Mittag-Leffler -/

section ComparisonAndHilbert

/-- **Extremum sign principle**: for $y : \mathbb{R} \to \mathbb{R}$, $0 < \alpha < 1$, $t_0 > 0$,
and `MarchaudCaputoZeroIntegrable α y t₀`, if $y(t_0) < 0 \le y(0)$ and $y(t_0) \le y(s)$ for all
$s \in (0, t_0)$, then ${}^C D_{0^+, M}^\alpha y(t_0) < 0$. -/
theorem marchaudCaputoZeroDeriv_neg_of_isMin {α t₀ : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht₀ : 0 < t₀) (hy_int : MarchaudCaputoZeroIntegrable α y t₀)
    (hy_neg : y t₀ < 0) (hy₀ : 0 ≤ y 0) (hy_min : ∀ s ∈ Ioo 0 t₀, y t₀ ≤ y s) :
    marchaudCaputoZeroDeriv α y t₀ < 0 := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hbd : t₀ ^ (-α) • (y t₀ - y 0) < 0 := by
    rw [smul_eq_mul]; exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht₀ _) (by linarith)
  have hint : ∫ s in Ioo 0 t₀, (α * (t₀ - s) ^ (-α - 1)) • (y t₀ - y s) ≤ 0 := by
    simpa only [integral_zero] using setIntegral_mono_on hy_int integrableOn_zero
      measurableSet_Ioo fun s hs ↦ by
        rw [smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hα0.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
          (sub_nonpos.mpr (hy_min s hs))
  rw [marchaudCaputoZeroDeriv_def, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hG) (by linarith)

/-- **Tilted extremum sign principle**: for $y : \mathbb{R} \to \mathbb{R}$, $0 < \alpha < 1$,
$t_0 > 0$, $\mu > 0$, and $\hat{y}(s) := e^{-\mu s} y(s)$, if $\hat{y}(t_0) < 0 \le y(0)$,
$\hat{y}(t_0) \le \hat{y}(s)$ for all $s \in (0, t_0)$, and `MarchaudCaputoZeroIntegrable α y t₀`,
then ${}^C D_{0^+, M}^\alpha y(t_0) < 0$. -/
theorem marchaudCaputoZeroDeriv_neg_of_tilted_isMin {α t₀ μ : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht₀ : 0 < t₀) (hμ : 0 < μ)
    (hy_int : MarchaudCaputoZeroIntegrable α y t₀)
    (hy_neg : Real.exp (-μ * t₀) * y t₀ < 0) (hy₀ : 0 ≤ y 0)
    (hy_min : ∀ s ∈ Ioo 0 t₀, Real.exp (-μ * t₀) * y t₀ ≤ Real.exp (-μ * s) * y s) :
    marchaudCaputoZeroDeriv α y t₀ < 0 := by
  have hyt₀ : y t₀ < 0 := (mul_neg_iff.mp hy_neg).elim
    (fun h ↦ h.2) (fun h ↦ False.elim (h.1.not_gt (Real.exp_pos _)))
  refine marchaudCaputoZeroDeriv_neg_of_isMin hα0 hα1 ht₀ hy_int hyt₀ hy₀ fun s hs ↦ ?_
  have hexp : Real.exp (-μ * t₀) < Real.exp (-μ * s) :=
    Real.exp_lt_exp.mpr (by nlinarith [hs.2])
  have hmul : Real.exp (-μ * s) * y t₀ < Real.exp (-μ * t₀) * y t₀ := by nlinarith
  exact (lt_of_mul_lt_mul_left (hmul.trans_le (hy_min s hs)) (Real.exp_pos _).le).le

/-- **Antitone sign principle**: for $y : \mathbb{R} \to \mathbb{R}$, $0 < \alpha < 1$, and
$t \ge 0$, if $y$ is antitone on $[0, t]$ and `MarchaudCaputoZeroIntegrable α y t` holds, then
${}^C D_{0^+, M}^\alpha y(t) \le 0$. -/
theorem marchaudCaputoZeroDeriv_nonpos_of_antitoneOn {α t : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t)
    (hy_anti : AntitoneOn y (Icc 0 t)) (hy_int : MarchaudCaputoZeroIntegrable α y t) :
    marchaudCaputoZeroDeriv α y t ≤ 0 := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
    have hbd : t ^ (-α) • (y t - y 0) ≤ 0 := by
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hpos.le _)
        (sub_nonpos.mpr (hy_anti ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩ hpos.le))
    have hint : ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (y t - y s) ≤ 0 := by
      simpa only [integral_zero] using setIntegral_mono_on hy_int integrableOn_zero
        measurableSet_Ioo fun s hs ↦ by
          rw [smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hα0.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
            (sub_nonpos.mpr (hy_anti (Ioo_subset_Icc_self hs) ⟨hpos.le, le_rfl⟩ hs.2.le))
    rw [marchaudCaputoZeroDeriv_def, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hG.le) (add_nonpos hbd hint)

/-- **Monotone sign principle**: for $y : \mathbb{R} \to \mathbb{R}$, $0 < \alpha < 1$, and
$t \ge 0$, if $y$ is monotone on $[0, t]$ and `MarchaudCaputoZeroIntegrable α y t` holds, then
$0 \le {}^C D_{0^+, M}^\alpha y(t)$. -/
theorem marchaudCaputoZeroDeriv_nonneg_of_monotoneOn {α t : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t)
    (hy_mono : MonotoneOn y (Icc 0 t)) (hy_int : MarchaudCaputoZeroIntegrable α y t) :
    0 ≤ marchaudCaputoZeroDeriv α y t := by
  have h := marchaudCaputoZeroDeriv_nonpos_of_antitoneOn hα0 hα1 ht hy_mono.neg hy_int.neg
  rw [show (fun x ↦ -y x) = -y from rfl, marchaudCaputoZeroDeriv_neg] at h; linarith

/-- **Hilbert-space Cauchy–Schwarz inequality**: on a real Hilbert space $H$, for $0 < \alpha < 1$,
$t > 0$, and any $r : \mathbb{R} \to H$ satisfying `MarchaudCaputoZeroIntegrable α r t`,
$$\bigl({}^C D_{0^+, M}^\alpha \|r\|(t)\bigr)\,\|r(t)\| \le
\bigl\langle {}^C D_{0^+, M}^\alpha r(t),\, r(t) \bigr\rangle.$$ -/
theorem marchaudCaputoZeroDeriv_norm_mul_norm_le_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α t : ℝ} {r : ℝ → H} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hr : MarchaudCaputoZeroIntegrable α r t) :
    marchaudCaputoZeroDeriv α (fun s ↦ ‖r s‖) t * ‖r t‖ ≤
      ⟪marchaudCaputoZeroDeriv α r t, r t⟫_ℝ := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hrn : MarchaudCaputoZeroIntegrable α (fun s ↦ ‖r s‖) t := hr.norm
  simp only [marchaudCaputoZeroDeriv_def, smul_eq_mul, real_inner_smul_left, inner_add_left]
  rw [show (Real.Gamma (1 - α))⁻¹ * (t ^ (-α) * (‖r t‖ - ‖r 0‖) +
      ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) * (‖r t‖ - ‖r s‖)) * ‖r t‖ =
      (Real.Gamma (1 - α))⁻¹ * (t ^ (-α) * ((‖r t‖ - ‖r 0‖) * ‖r t‖) +
      (∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) * (‖r t‖ - ‖r s‖)) * ‖r t‖) by ring]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (inv_nonneg.mpr hG.le)
  · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_mul, sq]
    linarith [real_inner_le_norm (r 0) (r t)]
  · have hleft : (∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) * (‖r t‖ - ‖r s‖)) * ‖r t‖ =
        ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) * ((‖r t‖ - ‖r s‖) * ‖r t‖) := by
      rw [← integral_mul_const]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    have hright : ⟪∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (r t - r s), r t⟫_ℝ =
        ∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) * ⟪r t - r s, r t⟫_ℝ := by
      rw [real_inner_comm, ← integral_inner hr]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [real_inner_comm, real_inner_smul_left]
    rw [hleft, hright]
    refine setIntegral_mono_on
      (IntegrableOn.congr_fun (hrn.mul_const ‖r t‖) (fun s _ ↦ by rw [smul_eq_mul]; ring)
        measurableSet_Ioo)
      (IntegrableOn.congr_fun (hr.inner_const (r t)) (fun s _ ↦ by rw [real_inner_smul_left])
        measurableSet_Ioo) measurableSet_Ioo fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hα0.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_mul, sq]
    linarith [real_inner_le_norm (r s) (r t)]

private lemma integral_mittagLeffler_term_eval {α t a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (n : ℕ) :
    (a ^ (n + 1) / Real.Gamma (α * (n : ℝ) + α)) *
      ∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
        (s - 0) ^ (α * ((n : ℝ) + 1) - 1) =
      a * ((a * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1)) := by
  have hrl := riemannLiouvilleIntegral_sub_rpow (α := 1 - α) (β := α * ((n : ℝ) + 1) - 1)
    (a := 0) (x := t) (sub_pos.mpr hα1)
    (by linarith [show 0 < α * ((n : ℝ) + 1) by positivity]) ht
  rw [riemannLiouvilleIntegral_def] at hrl
  rw [hrl, sub_zero, show α * ((n : ℝ) + 1) - 1 + 1 = α * (n : ℝ) + α by ring,
    show 1 - α + (α * ((n : ℝ) + 1) - 1) + 1 = α * (n : ℝ) + 1 by ring,
    show 1 - α + (α * ((n : ℝ) + 1) - 1) = α * (n : ℝ) by ring,
    mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le, pow_succ']
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < α * (n : ℝ) + α)).ne']

/-- Caputo fractional derivative of the Mittag-Leffler eigenfunction: for $0 < \alpha < 1$,
$c \in \mathbb{R}$, and $t > 0$,
$${}^C D_{0^+}^\alpha \bigl(s \mapsto E_\alpha(-c (\max s\, 0)^\alpha)\bigr)(t) =
-c\,E_\alpha(-c t^\alpha).$$ -/
theorem caputoDeriv_mittagLefflerOne {α c t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    caputoDeriv α 0 (fun s ↦ Real.mittagLefflerOne α (-c * (max s 0) ^ α)) t =
      -c * Real.mittagLefflerOne α (-c * t ^ α) := by
  let y : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α (-c * (max s 0) ^ α)
  have hderiv : ∀ s ∈ Ioo 0 t,
      deriv y s = (-c) * s ^ (α - 1) * Real.mittagLeffler α α (-c * s ^ α) := fun s hs ↦
    ((Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-c) hs.1).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
        fun z hz ↦ by simp [y, max_eq_left hz.1.le])).deriv
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hderiv]
  let F : ℕ → ℝ → ℝ := fun n s ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) *
    ((-c) ^ (n + 1) / Real.Gamma (α * (n : ℝ) + α) * s ^ (α * ((n : ℝ) + 1) - 1))
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 t) := fun n ↦ by
    have hbeta : IntegrableOn
        (fun s : ℝ ↦ (t - s) ^ (-α) * s ^ (α * ((n : ℝ) + 1) - 1)) (Ioo 0 t) :=
      integrableOn_sub_rpow_mul_rpow_Ioo (by linarith)
        (by linarith [show 0 < α * ((n : ℝ) + 1) by positivity]) ht.le
    exact IntegrableOn.congr_fun
      (hbeta.const_mul ((-c) ^ (n + 1) / (Real.Gamma (1 - α) * Real.Gamma (α * (n : ℝ) + α))))
      (fun s _ ↦ by dsimp only [F]; ring) measurableSet_Ioo
  have hF_val : ∀ n : ℕ, ∫ s in Ioo 0 t, F n s =
      (-c) * ((-c * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1)) := fun n ↦ by
    have hsub : ∫ s in Ioo 0 t, F n s = ((-c) ^ (n + 1) / Real.Gamma (α * (n : ℝ) + α)) *
        ∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
          (s - 0) ^ (α * ((n : ℝ) + 1) - 1) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        dsimp only [F]; rw [sub_zero, smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring]; ring
    rw [hsub, integral_mittagLeffler_term_eval hα0 hα1 ht n]
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Ioo 0 t, ‖F n s‖ := by
    refine ((Real.hasSum_mittagLeffler hα0 1 (|c| * t ^ α)).summable.mul_left |c|).congr fun n ↦ ?_
    have heq_n : ∫ s in Ioo 0 t, ‖F n s‖ = (|c| ^ (n + 1) / Real.Gamma (α * (n : ℝ) + α)) *
        ∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
          (s - 0) ^ (α * ((n : ℝ) + 1) - 1) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
      have hGa : 0 < Real.Gamma (α * (n : ℝ) + α) := Real.Gamma_pos_of_pos (by positivity)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_neg,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG1, abs_of_pos hGa,
        abs_of_pos (Real.rpow_pos_of_pos hs.1 _), sub_zero, smul_eq_mul,
        show (1 : ℝ) - α - 1 = -α by ring]; ring
    rw [heq_n, integral_mittagLeffler_term_eval hα0 hα1 ht n]
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hint_eq : riemannLiouvilleIntegral (1 - α) 0
      (fun s ↦ (-c) * s ^ (α - 1) * Real.mittagLeffler α α (-c * s ^ α)) t =
      ∫ s in Ioo 0 t, ∑' n : ℕ, F n s := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [show (1 : ℝ) - α - 1 = -α by ring, smul_eq_mul,
      ← (Real.hasSum_mittagLeffler hα0 α (-c * s ^ α)).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext n; dsimp only [F]
    rw [mul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.1.le, pow_succ']
    have hpow : s ^ (α - 1) * s ^ (α * (n : ℝ)) = s ^ (α * ((n : ℝ) + 1) - 1) := by
      rw [← Real.rpow_add hs.1]; congr 1; ring
    linear_combination ((t - s) ^ (-α) / Real.Gamma (1 - α)) *
      ((-c) ^ (n + 1) / Real.Gamma (α * (n : ℝ) + α)) * hpow
  rw [hint_eq]
  exact htsum.unique (by
    rw [funext hF_val, Real.mittagLefflerOne_def]
    exact (Real.hasSum_mittagLeffler hα0 1 (-c * t ^ α)).mul_left (-c))

/-- **Mittag-Leffler eigenfunction identity for `marchaudCaputoZeroDeriv`**: for $0 < \alpha < 1$,
$c \in \mathbb{R}$, and $t > 0$,
$${}^C D_{0^+, M}^\alpha \bigl(s \mapsto E_\alpha(-c (\max s\, 0)^\alpha)\bigr)(t) =
-c\,E_\alpha(-c t^\alpha).$$ -/
theorem marchaudCaputoZeroDeriv_mittagLefflerOne {α c t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    marchaudCaputoZeroDeriv α (fun s ↦ Real.mittagLefflerOne α (-c * (max s 0) ^ α)) t =
      -c * Real.mittagLefflerOne α (-c * t ^ α) := by
  let y : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α (-c * (max s 0) ^ α)
  have hy_eq : EqOn y (fun s ↦ Real.mittagLefflerOne α (-c * s ^ α)) (Icc 0 t) := fun s hs ↦ by
    simp only [y, max_eq_left hs.1]
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
      (continuousOn_const.mul ((continuous_id.max continuous_const).continuousOn.rpow_const
        fun _ _ ↦ Or.inr hα0.le))
  have hy_cd : ContDiffOn ℝ 1 y (Icc (t / 2) t) := by
    have hrpow0 : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ α) (Icc (t / 2) t) := fun s hs ↦
      (Real.contDiffAt_rpow_const_of_ne ((half_pos ht).trans_le hs.1).ne').contDiffWithinAt
    exact (((Real.contDiff_mittagLefflerOne hα0).of_le (by simp)).contDiffOn.comp
      (contDiffOn_const.mul hrpow0) (mapsTo_univ _ _)).congr
      fun _ hs ↦ hy_eq ⟨(half_pos ht).le.trans hs.1, hs.2⟩
  obtain ⟨C, hC⟩ := hy_cd.exists_lipschitzOnWith one_ne_zero (convex_Icc (t / 2) t) isCompact_Icc
  have hy_d : ∀ s ∈ Ioo 0 t, HasDerivAt y
      ((-c) * s ^ (α - 1) * Real.mittagLeffler α α (-c * s ^ α)) s := fun s hs ↦
    (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-c) hs.1).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun z hz ↦ hy_eq (Ioo_subset_Icc_self hz))
  have hy_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t := by
    rw [riemannLiouvilleIntegrable_iff]
    have hml_cont : ContinuousOn (fun s : ℝ ↦ Real.mittagLeffler α α (-c * s ^ α)) (Icc 0 t) :=
      (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun _ _ ↦ Or.inr hα0.le))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hml_cont
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ((t - s) ^ ((1 : ℝ) - α - 1) / Real.Gamma (1 - α)) • deriv y s)
        (volume.restrict (Ioo 0 t)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hw : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-α) / Real.Gamma (1 - α)) (Ioo 0 t) :=
        (ContinuousOn.rpow_const ((continuousOn_const (s := Ioo 0 t)).sub continuousOn_id)
          fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _
      have hd : ContinuousOn (fun s ↦ (-c) * s ^ (α - 1) * Real.mittagLeffler α α (-c * s ^ α))
          (Ioo 0 t) :=
        (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id (s := Ioo 0 t))
          fun s hs ↦ Or.inl hs.1.ne')).mul (hml_cont.mono Ioo_subset_Icc_self)
      exact (hw.mul hd).congr fun s hs ↦ by
        rw [(hy_d s hs).deriv, smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring]; rfl
    have hbeta : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-α) * s ^ (α - 1)) (Ioo 0 t) :=
      integrableOn_sub_rpow_mul_rpow_Ioo (by linarith) (by linarith) ht.le
    refine (hbeta.const_mul (|c| * max M 0 / Real.Gamma (1 - α))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [(hy_d s hs).deriv, smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring, Real.norm_eq_abs,
      abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG, abs_mul, abs_mul,
      abs_neg, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    have hMs : |Real.mittagLeffler α α (-c * s ^ α)| ≤ max M 0 :=
      (hM s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
    calc (t - s) ^ (-α) / Real.Gamma (1 - α) *
          (|c| * s ^ (α - 1) * |Real.mittagLeffler α α (-c * s ^ α)|)
        ≤ (t - s) ^ (-α) / Real.Gamma (1 - α) * (|c| * s ^ (α - 1) * max M 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMs
            (mul_nonneg (abs_nonneg c) (Real.rpow_nonneg hs.1.le _)))
            (div_nonneg (Real.rpow_nonneg hts.le _) hG.le)
      _ = |c| * max M 0 / Real.Gamma (1 - α) * ((t - s) ^ (-α) * s ^ (α - 1)) := by ring
  rw [marchaudCaputoZeroDeriv_eq_caputoDeriv_of_holderOnWith hα0 hα1 (by simpa using hα1) ht
    hy_cont hC.holderOnWith (fun s hs ↦ (hy_d s hs).differentiableAt) hy_rl]
  exact caputoDeriv_mittagLefflerOne hα0 hα1 ht

/-- **Mittag-Leffler decay and nonpositive derivative witness**: for $0 < \alpha < 1$, $c \ge 0$,
and $t > 0$, the eigenfunction $s \mapsto E_\alpha(-c (\max s\, 0)^\alpha)$ is strictly positive,
antitone on $[0, \infty)$, and has nonpositive Marchaud Caputo derivative at $t$. -/
theorem marchaudCaputoZeroDeriv_mittagLefflerOne_nonpos {α c t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 ≤ c) (ht : 0 < t) :
    marchaudCaputoZeroDeriv α (fun s ↦ Real.mittagLefflerOne α (-c * (max s 0) ^ α)) t ≤ 0 ∧
      0 < Real.mittagLefflerOne α (-c * t ^ α) ∧
      AntitoneOn (fun s ↦ Real.mittagLefflerOne α (-c * (max s 0) ^ α)) (Ici 0) := by
  have hpos : 0 < Real.mittagLefflerOne α (-c * t ^ α) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact Real.mittagLeffler_neg_pos hα0 hα1.le (by linarith)
      (mul_nonneg hc (Real.rpow_nonneg ht.le _))
  have hanti : AntitoneOn (fun s ↦ Real.mittagLefflerOne α (-c * (max s 0) ^ α)) (Ici 0) := by
    intro s₁ hs₁ s₂ hs₂ h12; dsimp only
    rw [max_eq_left (mem_Ici.mp hs₁), max_eq_left (mem_Ici.mp hs₂),
      Real.mittagLefflerOne_def, neg_mul, neg_mul]
    exact Real.antitoneOn_mittagLeffler_neg hα0 hα1.le (by linarith)
      (mul_nonneg hc (Real.rpow_nonneg (mem_Ici.mp hs₁) _))
      (mul_nonneg hc (Real.rpow_nonneg (mem_Ici.mp hs₂) _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mem_Ici.mp hs₁) h12 hα0.le) hc)
  refine ⟨?_, hpos, hanti⟩
  rw [marchaudCaputoZeroDeriv_mittagLefflerOne hα0 hα1 ht]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hpos.le

end ComparisonAndHilbert

end MeasureTheory
