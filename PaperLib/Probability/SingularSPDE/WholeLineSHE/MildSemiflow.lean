module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral

/-!
# Time-Shift Semiflow / Cocycle Identity for Whole-Line and Narrow-Wedge Mild SHE

Under standard Lean axioms, time-shift semiflow theorems for whole-line mild SHE solutions with
possibly random
initial profiles (`IsRandomInitMildSheSolution.shift`) and for narrow-wedge ($\delta_0$) mild SHE
solutions (`IsNarrowWedgeMildSheSolution.shift`), established via `walsh_fubini_ae` and the
Chapman–Kolmogorov semigroup identity for `lineHeatKernel`.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

section MildSemiflow

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma integral_abs_sq_le_integral_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ om, |f om| ∂μ) ^ 2 ≤ ∫ om, (f om) ^ 2 ∂μ := by
  let m : ℝ := ∫ om, |f om| ∂μ
  have h1 : Integrable (fun om ↦ |f om|) μ := (hf.integrable one_le_two).norm
  have h2 : Integrable (fun om ↦ (f om) ^ 2) μ := hf.integrable_sq
  have hvar : 0 ≤ ∫ om, (|f om| - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun om ↦ (|f om| - m) ^ 2) =
      fun om ↦ ((f om) ^ 2 - (2 * m) * |f om|) + m ^ 2 := by
    ext om; rw [sub_sq, sq_abs]; ring
  have h12 : Integrable (fun om ↦ (f om) ^ 2 - (2 * m) * |f om|) μ :=
    h2.sub (h1.const_mul (2 * m))
  rw [hexp, integral_add h12 (integrable_const (m ^ 2)),
    integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hvar
  change 0 ≤ (∫ om, (f om) ^ 2 ∂μ) - (2 * m) * m + m ^ 2 at hvar
  dsimp only [m] at hvar ⊢
  nlinarith

/-- Time-shift map $C([0, T], C(\mathbb{R})) \to C([0, T - t_0], C(\mathbb{R}))$,
$F \mapsto (r \mapsto F(t_0 + r))$. -/
def shiftPathIcc {T t₀ : ℝ} (ht₀ : 0 ≤ t₀) (F : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :
    C(Icc (0 : ℝ) (T - t₀), C(ℝ, ℝ)) :=
  F.comp ⟨fun r : Icc (0 : ℝ) (T - t₀) ↦ ⟨t₀ +
      r.val, by linarith [r.property.1], by linarith [r.property.2]⟩,
    by fun_prop⟩

/-- Pointwise evaluation of `shiftPathIcc`. -/
@[simp, grind =] lemma shiftPathIcc_apply {T t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (F : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (r : Icc (0 : ℝ) (T - t₀)) :
    shiftPathIcc ht₀ F r =
        F ⟨t₀ + r.val, by linarith [r.property.1], by linarith [r.property.2]⟩ := rfl

/-- Borel measurability of `shiftPathIcc`. -/
lemma measurable_shiftPathIcc {T t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Measurable (shiftPathIcc (T := T) ht₀) :=
  ContinuousMap.measurable_iff_eval.mpr fun r ↦
    (continuous_eval_const (⟨t₀ + r.val, by linarith [r.property.1], by linarith [r.property.2]⟩ :
      Icc (0 : ℝ) T)).measurable

/-- Time-shift map $C((0, T], C(\mathbb{R})) \to C([0, T - t_0], C(\mathbb{R}))$ for $t_0 > 0$,
$F \mapsto (r \mapsto F(t_0 + r))$. -/
def shiftPathIoc {T t₀ : ℝ} (ht₀ : 0 < t₀) (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    C(Icc (0 : ℝ) (T - t₀), C(ℝ, ℝ)) :=
  F.comp ⟨fun r : Icc (0 : ℝ) (T - t₀) ↦ ⟨t₀ +
      r.val, by linarith [r.property.1], by linarith [r.property.2]⟩,
    by fun_prop⟩

/-- Pointwise evaluation of `shiftPathIoc`. -/
@[simp, grind =] lemma shiftPathIoc_apply {T t₀ : ℝ} (ht₀ : 0 < t₀)
    (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (r : Icc (0 : ℝ) (T - t₀)) :
    shiftPathIoc ht₀ F r =
        F ⟨t₀ + r.val, by linarith [r.property.1], by linarith [r.property.2]⟩ := rfl

/-- Borel measurability of `shiftPathIoc`. -/
lemma measurable_shiftPathIoc {T t₀ : ℝ} (ht₀ : 0 < t₀) :
    Measurable (shiftPathIoc (T := T) ht₀) :=
  ContinuousMap.measurable_iff_eval.mpr fun r ↦
    (continuous_eval_const (⟨t₀ + r.val, by linarith [r.property.1], by linarith [r.property.2]⟩ :
      Ioc (0 : ℝ) T)).measurable

/-- **Random-initial mild SHE solution predicate**: mild Itô–Walsh solution on $[0, T]$ with
possibly random $\mathcal{F}_0$-measurable initial profile $Z(0, \cdot)$ and `HasExpGrowthBound`. -/
structure IsRandomInitMildSheSolution (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (α lam : ℝ) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) : Prop where
  /-- Borel measurability of `Z`. -/
  measurable : Measurable Z
  /-- Almost-sure $\mathcal{F}_t$-adaptedness of point evaluations $Z(t, x)$. -/
  adapted : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y
  /-- Sub-exponential second-moment spatial growth bound. -/
  growth : HasExpGrowthBound μ T Z
  /-- Mild Duhamel equation on $(0, T] \times \mathbb{R}$ starting from $Z(0, \cdot)$. -/
  mild_eq : ∀ (t : Icc (0 : ℝ) T), 0 < t.val → ∀ x : ℝ,
    IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
      (fun om ↦ Z om t x) =ᵐ[μ]
        fun om ↦ lineHeatPropagator α t.val
            (Z om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x +
          J (lineSheMildIntegrand α lam Z t x) om

/-- Every deterministic-initial `IsWholeLineMildSheSolution` is an `IsRandomInitMildSheSolution`. -/
theorem IsWholeLineMildSheSolution.toRandomInit {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} {z₀ : C(ℝ, ℝ)}
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    IsRandomInitMildSheSolution μ ℱ T J α lam Z :=
  { measurable := hZ.measurable
    adapted := hZ.adapted
    growth := hZ.growth
    mild_eq := fun t ht x ↦ by
      obtain ⟨hp, heq⟩ := hZ.mild_eq t ht x
      refine ⟨hp, heq.mono fun om hom ↦ ?_⟩
      dsimp only at hom ⊢
      have h0 : Z om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩ = z₀ := by
        ext y; exact hZ.init ⟨le_rfl, t.property.1.trans t.property.2⟩ om y
      rw [h0]; exact hom }

/-- **Semiflow / cocycle theorem for whole-line mild SHE**: shifting any
`IsRandomInitMildSheSolution` on $[0, T]$ forward by $t_0 \in (0, T)$ produces an
`IsRandomInitMildSheSolution` on $[0, T - t_0]$ driven by `shiftWalshIntegral t₀ J`. -/
theorem IsRandomInitMildSheSolution.shift {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) (hT : 0 < T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ T J α lam Z) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) T) :
    IsRandomInitMildSheSolution μ (shiftFiltration ℱ t₀) (T - t₀) (shiftWalshIntegral t₀ J) α lam
      (fun om ↦ shiftPathIcc ht₀.1.le (Z om)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Z' : Ω → C(Icc (0 : ℝ) (T - t₀), C(ℝ, ℝ)) := fun om ↦ shiftPathIcc ht₀.1.le (Z om)
  have hZ'_meas : Measurable Z' := (measurable_shiftPathIcc ht₀.1.le).comp hZ.measurable
  have hZ'_ad : ∀ (r : Icc (0 : ℝ) (T - t₀)) (x : ℝ),
      ∃ Y, Measurable[(shiftFiltration ℱ t₀) r.val] Y ∧ (fun om ↦ Z' om r x) =ᵐ[μ] Y :=
    fun r x ↦ by
      have hfil : (shiftFiltration ℱ t₀) r.val = ℱ (t₀ + r.val) := by
        rw [shiftFiltration_apply, add_comm]
      rw [hfil]
      exact hZ.adapted ⟨t₀ + r.val, by linarith [ht₀.1, r.property.1], by linarith [r.property.2]⟩ x
  rcases hZ.growth with ⟨C, hC, a, ha, hbd⟩
  have hZ'_growth : HasExpGrowthBound μ (T - t₀) Z' :=
    ⟨C, hC, a, ha, fun r x ↦ hbd ⟨t₀ +
        r.val, by linarith [ht₀.1, r.property.1], by linarith [r.property.2]⟩ x⟩
  refine ⟨hZ'_meas, hZ'_ad, hZ'_growth, fun r hr x ↦ ?_⟩
  let t : Icc (0 : ℝ) T :=
      ⟨t₀ + r.val, by linarith [ht₀.1, r.property.1], by linarith [r.property.2]⟩
  let tt₀ : Icc (0 : ℝ) T := ⟨t₀, ht₀.1.le, ht₀.2.le⟩
  let t0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have ht_pos : 0 < t.val := by dsimp only [t]; linarith [ht₀.1]
  have hZ'_pred : IsLinePredictableWalshIntegrand μ (shiftFiltration ℱ t₀) (T - t₀)
      (lineSheMildIntegrand α lam Z' r x) :=
    isLinePredictableWalshIntegrand_lineSheMildIntegrand hZ'_ad
      (memLp_lineSheMildIntegrand hα hZ'_meas hC ha (fun s y ↦ hbd _ y) r x).1
  refine ⟨hZ'_pred, ?_⟩
  obtain ⟨hpred_t, hmild_t⟩ := hZ.mild_eq t ht_pos x
  -- Split lineSheMildIntegrand Z t x into past (0, t₀] + future (t₀, t]
  have hshift_eq : shiftWalshIntegrand t₀ (lineSheMildIntegrand α lam Z' r x) =
      fun z om ↦ if t₀ < z.1 then lineSheMildIntegrand α lam Z t x z om else 0 := by
    ext z om
    rw [shiftWalshIntegrand_apply, lineSheMildIntegrand_def, lineSheMildIntegrand_def]
    by_cases hz : t₀ < z.1
    · rw [ite_eq_left hz, ite_eq_left hz]
      have hiff : (0 < z.1 - t₀ ∧ z.1 - t₀ ≤ r.val) ↔ (0 < z.1 ∧ z.1 ≤ t.val) :=
        ⟨fun h ↦ ⟨by linarith [ht₀.1], by dsimp only [t]; linarith⟩,
          fun h ↦ ⟨by linarith, by dsimp only [t] at h; linarith⟩⟩
      by_cases h1 : 0 < z.1 - t₀ ∧ z.1 - t₀ ≤ r.val
      · rw [dite_eq_left h1, dite_eq_left (hiff.mp h1)]
        have hsub : r.val - (z.1 - t₀) = t.val - z.1 := by dsimp only [t]; ring
        have harg : (⟨t₀ +
            (z.1 - t₀), by linarith [ht₀.1, h1.1], by linarith [h1.2, r.property.2]⟩ :
            Icc (0 : ℝ) T) =
                ⟨z.1, by linarith [ht₀.1, h1.1], by linarith [h1.2, r.property.2]⟩ := by
          ext; ring
        dsimp only [Z']; rw [shiftPathIcc_apply, hsub, harg]
      · rw [dite_eq_right h1, dite_eq_right (fun h ↦ h1 (hiff.mpr h))]
    · rw [ite_eq_right hz, ite_eq_right hz]
  have hpast_pred := isLinePredictableWalshIntegrand_restrict_Iic t₀ hpred_t
  have hfut_pred := isLinePredictableWalshIntegrand_restrict_Ioi t₀ hpred_t
  have hsplit_int : lineSheMildIntegrand α lam Z t x =
      (fun z om ↦ if z.1 ≤ t₀ then lineSheMildIntegrand α lam Z t x z om else 0) +
        (fun z om ↦ if t₀ < z.1 then lineSheMildIntegrand α lam Z t x z om else 0) := by
    ext z om; simp only [Pi.add_apply]
    by_cases h : z.1 ≤ t₀
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add]
  have hJ_split : J (lineSheMildIntegrand α lam Z t x) =ᵐ[μ]
      fun om ↦ J (fun z om' ↦ if z.1 ≤ t₀ then lineSheMildIntegrand α lam Z t x z om' else 0) om +
        shiftWalshIntegral t₀ J (lineSheMildIntegrand α lam Z' r x) om := by
    simp_rw [shiftWalshIntegral_apply, hshift_eq]
    conv_lhs => rw [hsplit_int]
    exact hJ.map_add _ _ hpast_pred hfut_pred
  -- Stochastic Fubini on the past part (0, t₀] weighted by G_α(r, x - u)
  obtain ⟨hpred_u, hcont_u⟩ := continuous_lineSheMildIntegrand_toLp hα hZ.measurable hZ.adapted
    ⟨C, hC, a, ha, hbd⟩ tt₀
  let H_u : ℝ → ℝ × ℝ → Ω → ℝ := fun u z om ↦
    lineHeatKernel α r.val (x - u) * lineSheMildIntegrand α lam Z tt₀ u z om
  have hHu_pred : ∀ u : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H_u u) := fun u ↦
    (hpred_u u).smul (lineHeatKernel α r.val (x - u))
  let G_u : ℝ → Ω → ℝ := fun u om ↦
    lineHeatKernel α r.val (x - u) * (Z om tt₀ u - lineHeatPropagator α t₀ (Z om t0) u)
  have hGu_eq : ∀ u : ℝ, G_u u =ᵐ[μ] J (H_u u) := fun u ↦ by
    obtain ⟨_, hm_u⟩ := hZ.mild_eq tt₀ ht₀.1 u
    have hsm := hJ.map_smul (lineHeatKernel α r.val (x - u)) _ (hpred_u u)
    filter_upwards [hm_u, hsm] with om hom hs
    dsimp only [G_u, H_u] at hom ⊢
    have hsm' : J (fun z om' ↦ lineHeatKernel α r.val (x - u) *
        lineSheMildIntegrand α lam Z tt₀ u z om') om =
        lineHeatKernel α r.val (x - u) * J (lineSheMildIntegrand α lam Z tt₀ u) om := hs
    rw [hsm', hom]; ring
  have hHu_meas : AEStronglyMeasurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H_u p.1 p.2.1 p.2.2)
      (volume.prod (posHalfLineSpaceTimeMeasure.prod μ)) := by
    have hset : MeasurableSet {p : ℝ × ((ℝ × ℝ) × Ω) | 0 < p.2.1.1 ∧ p.2.1.1 ≤ t₀} :=
      (measurableSet_lt measurable_const (measurable_fst.comp (measurable_fst.comp measurable_snd)))
        |>.inter (measurableSet_le (measurable_fst.comp (measurable_fst.comp measurable_snd))
          measurable_const)
    let clampT : ℝ → Icc (0 : ℝ) T := fun s ↦
      ⟨max 0 (min T s), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have hclamp : Measurable clampT := by fun_prop
    have hK1 : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ lineHeatKernel α r.val (x - p.1)) :=
      (measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_fst))
    have hK2 : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦
        lineHeatKernel α (t₀ - p.2.1.1) (p.1 - p.2.1.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_fst.sub (measurable_snd.comp (measurable_fst.comp measurable_snd))))
    have hZm : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ Z p.2.2 (clampT p.2.1.1) p.2.1.2) :=
      (measurable_eval_Icc_path hZ.measurable).comp
        (((hclamp.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
    have hbody : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦
        lineHeatKernel α r.val (x - p.1) * (lam * lineHeatKernel α (t₀ - p.2.1.1) (p.1 - p.2.1.2) *
          Z p.2.2 (clampT p.2.1.1) p.2.1.2)) :=
      hK1.mul ((measurable_const.mul hK2).mul hZm)
    have heq : (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H_u p.1 p.2.1 p.2.2) =
        fun p ↦ if 0 < p.2.1.1 ∧ p.2.1.1 ≤ t₀ then
          lineHeatKernel α r.val (x - p.1) * (lam * lineHeatKernel α (t₀ - p.2.1.1) (p.1 -
              p.2.1.2) *
            Z p.2.2 (clampT p.2.1.1) p.2.1.2) else 0 := by
      ext p; dsimp only [H_u]; rw [lineSheMildIntegrand_def]
      by_cases h : 0 < p.2.1.1 ∧ p.2.1.1 ≤ t₀
      · rw [dite_eq_left h, ite_eq_left h]
        have hcl : clampT p.2.1.1 = ⟨p.2.1.1, ⟨h.1.le, h.2.trans ht₀.2.le⟩⟩ := by
          ext; dsimp only [clampT]; rw [min_eq_right (h.2.trans ht₀.2.le), max_eq_right h.1.le]
        rw [hcl]
      · rw [dite_eq_right h, ite_eq_right h, mul_zero]
    rw [heq]; exact (hbody.ite hset measurable_const).aestronglyMeasurable
  have hGu_meas : AEStronglyMeasurable (Function.uncurry G_u) (volume.prod μ) := by
    have hK1 : Measurable (fun p : ℝ × Ω ↦ lineHeatKernel α r.val (x - p.1)) :=
      (measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_fst))
    have hZ1 : Measurable (fun p : ℝ × Ω ↦ Z p.2 tt₀ p.1) :=
      (measurable_eval_Icc_path hZ.measurable).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hP0 : Measurable (fun p : ℝ × Ω ↦ lineHeatPropagator α t₀ (Z p.2 t0) p.1) := by
      have harg : Measurable (fun q : (ℝ × Ω) × ℝ ↦
          lineHeatKernel α t₀ (q.1.1 - q.2) * Z q.1.2 t0 q.2) :=
        ((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk ((measurable_fst.comp measurable_fst).sub measurable_snd))).mul
          ((measurable_eval_Icc_path hZ.measurable).comp
            ((measurable_const.prodMk measurable_snd).prodMk
              (measurable_snd.comp measurable_fst)))
      exact harg.stronglyMeasurable.integral_prod_right.measurable
    exact (hK1.mul (hZ1.sub hP0)).aestronglyMeasurable
  let φ_u : ℝ → lineWalshPredictableSubspace μ ℱ T := fun u ↦
    ⟨(hHu_pred u).memLp.toLp (Function.uncurry (H_u u)), (hHu_pred u).choose_spec⟩
  have hφu_eq : φ_u = fun u ↦ lineHeatKernel α r.val (x - u) •
      (⟨(hpred_u u).memLp.toLp (Function.uncurry (lineSheMildIntegrand α lam Z tt₀ u)),
        (hpred_u u).choose_spec⟩ : lineWalshPredictableSubspace μ ℱ T) := by
    ext1 u; apply Subtype.ext; refine Lp.ext ?_
    filter_upwards [(hHu_pred u).memLp.coeFn_toLp,
      Lp.coeFn_smul (lineHeatKernel α r.val (x - u))
        ((hpred_u u).memLp.toLp (Function.uncurry (lineSheMildIntegrand α lam Z tt₀ u))),
      (hpred_u u).memLp.coeFn_toLp] with p h1 h2 h3
    change ((hHu_pred u).memLp.toLp (Function.uncurry (H_u u)) : (ℝ × ℝ) × Ω → ℝ) p =
      ((lineHeatKernel α r.val (x - u) • (hpred_u u).memLp.toLp
        (Function.uncurry (lineSheMildIntegrand α lam Z tt₀ u)) :
        Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) : (ℝ × ℝ) × Ω → ℝ) p
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; rfl
  have hK_cont : Continuous (fun u : ℝ ↦ lineHeatKernel α r.val (x - u)) :=
    ((by fun_prop : Continuous fun u : ℝ ↦ (2 * Real.pi * α * r.val) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((x - u) ^ 2) / (2 * α * r.val))).congr fun u ↦
        (lineHeatKernel_of_pos hα hr (x - u)).symm)
  have hφu_int : Integrable φ_u volume := by
    let B₀ : ℝ := √(lam ^ 2 * C * Real.exp (a ^ 2 * α * t₀ / 4) * (2 * √t₀) / √(Real.pi * α))
    have hdom : Integrable (fun u : ℝ ↦ B₀ * (lineHeatKernel α r.val (x - u) *
        Real.exp ((a / 2) * |u|))) volume :=
      (integrable_lineHeatKernel_mul_exp_abs hα hr (a / 2) x).const_mul B₀
    refine hdom.mono' (by rw [hφu_eq]; exact (hK_cont.smul hcont_u).stronglyMeasurable
      |>.aestronglyMeasurable) (.of_forall fun u ↦ ?_)
    rw [hφu_eq, norm_smul, Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _)]
    have hnsq : ‖(⟨(hpred_u u).memLp.toLp (Function.uncurry (lineSheMildIntegrand α lam Z tt₀ u)),
        (hpred_u u).choose_spec⟩ : lineWalshPredictableSubspace μ ℱ T)‖ ≤
        B₀ * Real.exp ((a / 2) * |u|) := by
      have hsq := (memLp_lineSheMildIntegrand (lam := lam) hα hZ.measurable hC ha hbd tt₀ u).2
      have heq_sq : ‖(hpred_u u).memLp.toLp (Function.uncurry
          (lineSheMildIntegrand α lam Z tt₀ u))‖ ^ 2 =
          ∫ p, (lineSheMildIntegrand α lam Z tt₀ u p.1 p.2) ^ 2 ∂
            (posHalfLineSpaceTimeMeasure.prod μ) := by
        rw [lp_norm_sq_eq_integral_sq]
        refine integral_congr_ae ?_
        filter_upwards [(hpred_u u).memLp.coeFn_toLp] with p hp; rw [hp]; rfl
      have hB_sq : (B₀ * Real.exp ((a / 2) * |u|)) ^ 2 =
          (lam ^ 2 * C * Real.exp (a ^ 2 * α * t₀ / 4) * (2 * √t₀) / √(Real.pi * α)) *
            Real.exp (a * |u|) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← exp_natCast_mul]; congr 2; ring
      change ‖(hpred_u u).memLp.toLp _‖ ≤ _
      nlinarith [norm_nonneg ((hpred_u u).memLp.toLp (Function.uncurry
        (lineSheMildIntegrand α lam Z tt₀ u))), hsq, heq_sq, hB_sq,
        show (0 : ℝ) ≤ B₀ * Real.exp ((a / 2) * |u|) by positivity]
    calc lineHeatKernel α r.val (x - u) * ‖(⟨(hpred_u u).memLp.toLp _, (hpred_u u).choose_spec⟩ :
          lineWalshPredictableSubspace μ ℱ T)‖
        ≤ lineHeatKernel α r.val (x - u) * (B₀ * Real.exp ((a / 2) * |u|)) :=
          mul_le_mul_of_nonneg_left hnsq (lineHeatKernel_nonneg _ _ _)
      _ = B₀ * (lineHeatKernel α r.val (x - u) * Real.exp ((a / 2) * |u|)) := by ring
  obtain ⟨hfub_pred, hfub_ae⟩ := walsh_fubini_ae hJ hHu_pred hHu_meas hGu_meas hGu_eq hφu_int
  -- Identify ∫ u, H_u u z om = 1_{z.1 ≤ t₀} lineSheMildIntegrand Z t x z om via Chapman-Kolmogorov
  have hHu_ck : Function.uncurry (fun z om ↦ ∫ u : ℝ, H_u u z om) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod μ]
      Function.uncurry (fun z om ↦ if z.1 ≤ t₀ then lineSheMildIntegrand α lam Z t x z om else 0) :=
    by
    have hne : ∀ᵐ p : (ℝ × ℝ) × Ω ∂(posHalfLineSpaceTimeMeasure.prod μ), p.1.1 ≠ t₀ := by
      have h1 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ t₀ :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      have h2 : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, z.1 ≠ t₀ := by
        rw [posHalfLineSpaceTimeMeasure_def]; exact Measure.quasiMeasurePreserving_fst.ae h1
      exact Measure.quasiMeasurePreserving_fst.ae h2
    filter_upwards [hne] with ⟨⟨s, y⟩, om⟩ hs_ne
    dsimp only [Function.uncurry, H_u]
    by_cases hs : 0 < s ∧ s ≤ t₀
    · have hs_lt : s < t₀ := lt_of_le_of_ne hs.2 hs_ne
      have hts : 0 < t₀ - s := sub_pos.mpr hs_lt
      rw [ite_eq_left hs.2, lineSheMildIntegrand_def,
        dite_eq_left ⟨hs.1, hs.2.trans (by dsimp only [t]; linarith)⟩]
      have hcongr : (fun u : ℝ ↦ lineHeatKernel α r.val (x - u) *
          lineSheMildIntegrand α lam Z tt₀ u (s, y) om) =
          fun u ↦ (lam * Z om ⟨s, ⟨hs.1.le, hs.2.trans ht₀.2.le⟩⟩ y) *
            (lineHeatKernel α r.val (x - u) * lineHeatKernel α (t₀ - s) (u - y)) := by
        ext u; rw [lineSheMildIntegrand_def, dite_eq_left hs]; ring
      rw [hcongr, MeasureTheory.integral_const_mul,
        integral_lineHeatKernel_mul_lineHeatKernel hα hr hts x y,
        show r.val + (t₀ - s) = t.val - s by dsimp only [t]; ring]; ring
    · by_cases hle : s ≤ t₀
      · have h0 : ∀ u, lineSheMildIntegrand α lam Z tt₀ u (s, y) om = 0 := fun u ↦ by
          rw [lineSheMildIntegrand_def, dite_eq_right hs]
        have hnot_t : ¬ (0 < s ∧ s ≤ t.val) := fun h ↦ hs ⟨h.1, hle⟩
        rw [ite_eq_left hle, lineSheMildIntegrand_def, dite_eq_right hnot_t]
        simp [h0]
      · have h0 : ∀ u, lineSheMildIntegrand α lam Z tt₀ u (s, y) om = 0 := fun u ↦ by
          rw [lineSheMildIntegrand_def, dite_eq_right hs]
        rw [ite_eq_right hle]; simp [h0]
  have hJ_past_eq : J (fun z om ↦ ∫ u : ℝ, H_u u z om) =ᵐ[μ]
      J (fun z om ↦ if z.1 ≤ t₀ then lineSheMildIntegrand α lam Z t x z om else 0) :=
    hJ.ae_eq_of_ae_eq hfub_pred hpast_pred hHu_ck
  -- Chapman–Kolmogorov on the initial term P_r (P_{t₀} (Z(0, ·))) x = P_t (Z(0, ·)) x for a.e. om
  have hinit_fub : ∀ᵐ om ∂μ,
      Integrable (fun u : ℝ ↦ lineHeatKernel α r.val (x - u) * Z om tt₀ u) ∧
      Integrable (fun u : ℝ ↦ lineHeatKernel α r.val (x - u) *
        lineHeatPropagator α t₀ (Z om t0) u) ∧
      lineHeatPropagator α r.val (fun u ↦ lineHeatPropagator α t₀ (Z om t0) u) x =
        lineHeatPropagator α t.val (Z om t0) x := by
    have hZ_abs_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
        ∫ om, |Z om s y| ∂μ ≤ √(C + 1) * Real.exp ((a / 2) * |y|) := fun s y ↦ by
      have hsq : (∫ om, |Z om s y| ∂μ) ^ 2 ≤ ∫ om, (Z om s y) ^ 2 ∂μ :=
        integral_abs_sq_le_integral_sq (hbd s y).1
      have hbd2 : ∫ om, (Z om s y) ^ 2 ∂μ ≤ (√(C + 1) * Real.exp ((a / 2) * |y|)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← exp_natCast_mul,
          show (2 : ℕ) * (a / 2 * |y|) = a * |y| by ring]
        exact (hbd s y).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      nlinarith [integral_nonneg (μ := μ) fun om ↦ abs_nonneg (Z om s y),
        show (0 : ℝ) ≤ √(C + 1) * Real.exp ((a / 2) * |y|) by positivity]
    have hint_t₀ : Integrable (fun p : ℝ × Ω ↦ lineHeatKernel α r.val (x - p.1) * Z p.2 tt₀ p.1)
        (volume.prod μ) := by
      have hm : Measurable (fun p : ℝ × Ω ↦ lineHeatKernel α r.val (x - p.1) * Z p.2 tt₀ p.1) :=
        ((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
          ((measurable_eval_Icc_path hZ.measurable).comp
            ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hm.aemeasurable.eNorm]
      have hle : ∀ u : ℝ, ∫⁻ om, ‖lineHeatKernel α r.val (x - u) * Z om tt₀ u‖ₑ ∂μ ≤
          ENNReal.ofReal (√(C + 1) * (lineHeatKernel α r.val (x - u) *
            Real.exp ((a / 2) * |u|))) := fun u ↦ by
        have hi : Integrable (fun om ↦ lineHeatKernel α r.val (x - u) * |Z om tt₀ u|) μ :=
          ((hbd tt₀ u).1.integrable one_le_two).norm.const_mul _
        have heq : ∫⁻ om, ‖lineHeatKernel α r.val (x - u) * Z om tt₀ u‖ₑ ∂μ =
            ENNReal.ofReal (∫ om, lineHeatKernel α r.val (x - u) * |Z om tt₀ u| ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi
            (.of_forall fun _ ↦ mul_nonneg (lineHeatKernel_nonneg _ _ _) (abs_nonneg _))]
          refine lintegral_congr fun om ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
        rw [heq, integral_const_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        calc lineHeatKernel α r.val (x - u) * ∫ om, |Z om tt₀ u| ∂μ
            ≤ lineHeatKernel α r.val (x - u) * (√(C + 1) * Real.exp ((a / 2) * |u|)) :=
              mul_le_mul_of_nonneg_left (hZ_abs_bd tt₀ u) (lineHeatKernel_nonneg _ _ _)
          _ = _ := by ring
      refine (lintegral_mono hle).trans_lt ?_
      have hi := (integrable_lineHeatKernel_mul_exp_abs hα hr (a / 2) x).const_mul (√(C + 1))
      rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (lineHeatKernel_nonneg _ _ _)
          (Real.exp_pos _).le))]
      exact ENNReal.ofReal_lt_top
    have hint_0 : Integrable (fun p : (ℝ × ℝ) × Ω ↦
        lineHeatKernel α r.val (x - p.1.1) * (lineHeatKernel α t₀ (p.1.1 - p.1.2) * Z p.2 t0 p.1.2))
        ((volume.prod volume).prod μ) := by
      have hm : Measurable (fun p : (ℝ × ℝ) × Ω ↦
          lineHeatKernel α r.val (x - p.1.1) *
            (lineHeatKernel α t₀ (p.1.1 - p.1.2) * Z p.2 t0 p.1.2)) :=
        ((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub (measurable_fst.comp measurable_fst))))
          |>.mul (((measurable_lineHeatKernel α).comp
            (measurable_const.prodMk ((measurable_fst.comp measurable_fst).sub
              (measurable_snd.comp measurable_fst)))).mul
            ((measurable_eval_Icc_path hZ.measurable).comp
              ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
                measurable_snd)))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hm.aemeasurable.eNorm]
      have hle : ∀ z : ℝ × ℝ, ∫⁻ om, ‖lineHeatKernel α r.val (x - z.1) *
          (lineHeatKernel α t₀ (z.1 - z.2) * Z om t0 z.2)‖ₑ ∂μ ≤
          ENNReal.ofReal (√(C + 1) * (lineHeatKernel α r.val (x - z.1) *
            (lineHeatKernel α t₀ (z.1 - z.2) * Real.exp ((a / 2) * |z.2|)))) := fun z ↦ by
        have hi : Integrable (fun om ↦ lineHeatKernel α r.val (x - z.1) *
            (lineHeatKernel α t₀ (z.1 - z.2) * |Z om t0 z.2|)) μ :=
          (((hbd t0 z.2).1.integrable one_le_two).norm.const_mul _).const_mul _
        have heq : ∫⁻ om, ‖lineHeatKernel α r.val (x - z.1) *
            (lineHeatKernel α t₀ (z.1 - z.2) * Z om t0 z.2)‖ₑ ∂μ =
            ENNReal.ofReal (∫ om, lineHeatKernel α r.val (x - z.1) *
              (lineHeatKernel α t₀ (z.1 - z.2) * |Z om t0 z.2|) ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi
            (.of_forall fun _ ↦ mul_nonneg (lineHeatKernel_nonneg _ _ _)
              (mul_nonneg (lineHeatKernel_nonneg _ _ _) (abs_nonneg _)))]
          refine lintegral_congr fun om ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul,
            abs_of_nonneg (lineHeatKernel_nonneg _ _ _),
            abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
        rw [heq, integral_const_mul, integral_const_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        calc lineHeatKernel α r.val (x - z.1) * (lineHeatKernel α t₀ (z.1 - z.2) *
              ∫ om, |Z om t0 z.2| ∂μ)
            ≤ lineHeatKernel α r.val (x - z.1) * (lineHeatKernel α t₀ (z.1 - z.2) *
                (√(C + 1) * Real.exp ((a / 2) * |z.2|))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hZ_abs_bd t0 z.2)
                (lineHeatKernel_nonneg _ _ _)) (lineHeatKernel_nonneg _ _ _)
          _ = _ := by ring
      refine (lintegral_mono hle).trans_lt ?_
      have hdom_m : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (√(C + 1) *
          (lineHeatKernel α r.val (x - z.1) *
            (lineHeatKernel α t₀ (z.1 - z.2) * Real.exp ((a / 2) * |z.2|))))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (((measurable_lineHeatKernel α).comp
            (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
            (((measurable_lineHeatKernel α).comp
              (measurable_const.prodMk (measurable_fst.sub measurable_snd))).mul
              (Real.continuous_exp.measurable.comp (measurable_const.mul
                (continuous_abs.measurable.comp measurable_snd))))))
      rw [lintegral_prod _ hdom_m.aemeasurable]
      have hinner : ∀ u : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (√(C + 1) *
          (lineHeatKernel α r.val (x - u) *
            (lineHeatKernel α t₀ (u - y) * Real.exp ((a / 2) * |y|)))) ≤
          ENNReal.ofReal ((2 * √(C + 1) * Real.exp ((a / 2) ^ 2 * α * t₀ / 2)) *
            (lineHeatKernel α r.val (x - u) * Real.exp ((a / 2) * |u|))) := fun u ↦ by
        have hi := ((integrable_lineHeatKernel_mul_exp_abs hα ht₀.1 (a / 2) u).const_mul
          (lineHeatKernel α r.val (x - u))).const_mul (√(C + 1))
        rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (lineHeatKernel_nonneg _ _ _)
            (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le))),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have hku := integral_lineHeatKernel_mul_exp_abs_le hα ht₀.1 (by positivity : 0 ≤ a / 2) u
        calc √(C + 1) * (lineHeatKernel α r.val (x - u) *
              ∫ y : ℝ, lineHeatKernel α t₀ (u - y) * Real.exp ((a / 2) * |y|))
            ≤ √(C + 1) * (lineHeatKernel α r.val (x - u) *
                (2 * Real.exp ((a / 2) ^ 2 * α * t₀ / 2) * Real.exp ((a / 2) * |u|))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hku (lineHeatKernel_nonneg _ _ _)) (by positivity)
          _ = _ := by ring
      refine (lintegral_mono hinner).trans_lt ?_
      have hi_u := (integrable_lineHeatKernel_mul_exp_abs hα hr (a / 2) x).const_mul
        (2 * √(C + 1) * Real.exp ((a / 2) ^ 2 * α * t₀ / 2))
      rw [← ofReal_integral_eq_lintegral_ofReal hi_u (.of_forall fun _ ↦
        mul_nonneg (by positivity) (mul_nonneg (lineHeatKernel_nonneg _ _ _)
          (Real.exp_pos _).le))]
      exact ENNReal.ofReal_lt_top
    filter_upwards [hint_t₀.prod_left_ae, hint_0.prod_left_ae] with om h1 h2
    have h2_int : Integrable (fun u : ℝ ↦ lineHeatKernel α r.val (x - u) *
        lineHeatPropagator α t₀ (Z om t0) u) := by
      refine h2.integral_prod_left.congr (.of_forall fun u ↦ ?_)
      dsimp only
      rw [lineHeatPropagator_def, MeasureTheory.integral_const_mul]
    refine ⟨h1, h2_int, ?_⟩
    rw [lineHeatPropagator_def, lineHeatPropagator_def]
    have hpull : (∫ u : ℝ, lineHeatKernel α r.val (x - u) *
        lineHeatPropagator α t₀ (Z om t0) u) =
        ∫ u : ℝ, ∫ y : ℝ, lineHeatKernel α r.val (x - u) *
          (lineHeatKernel α t₀ (u - y) * Z om t0 y) := by
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [lineHeatPropagator_def, MeasureTheory.integral_const_mul]
    rw [hpull, integral_integral_swap h2]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hcongr_u : (fun u : ℝ ↦ lineHeatKernel α r.val (x - u) *
        (lineHeatKernel α t₀ (u - y) * Z om t0 y)) =
        fun u ↦ (lineHeatKernel α r.val (x - u) * lineHeatKernel α t₀ (u - y)) * Z om t0 y := by
      ext u; ring
    rw [hcongr_u, MeasureTheory.integral_mul_const,
      integral_lineHeatKernel_mul_lineHeatKernel hα hr ht₀.1 x y,
      show r.val + t₀ = t.val by dsimp only [t]; ring]
  -- Combine all pieces!
  filter_upwards [hmild_t, hJ_split, hfub_ae, hJ_past_eq, hinit_fub]
    with om hm_t hsp hfub hpast ⟨hi1, hi2, hck⟩
  have hGu_eval : ∫ u : ℝ, G_u u om =
      lineHeatPropagator α r.val (Z' om ⟨0, ⟨le_rfl, sub_nonneg.mpr ht₀.2.le⟩⟩) x -
        lineHeatPropagator α t.val (Z om t0) x := by
    have hsub : (fun u : ℝ ↦ G_u u om) =
        fun u ↦ lineHeatKernel α r.val (x - u) * Z om tt₀ u -
          lineHeatKernel α r.val (x - u) * lineHeatPropagator α t₀ (Z om t0) u := by
      ext u; dsimp only [G_u]; ring
    rw [hsub, integral_sub hi1 hi2]
    have harg0 : Z' om ⟨0, ⟨le_rfl, sub_nonneg.mpr ht₀.2.le⟩⟩ = Z om tt₀ := by
      ext y; dsimp only [Z', tt₀]; rw [shiftPathIcc_apply]; congr 1; ext; simp
    rw [harg0, ← lineHeatPropagator_def, ← lineHeatPropagator_def, hck]
  have h1 : Z' om r x = Z om t x := rfl
  rw [h1, hm_t, hsp, ← hpast, ← hfub, hGu_eval]
  have h0eq : (⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩ : Icc (0 : ℝ) T) = t0 :=
      Subtype.ext rfl
  rw [h0eq]; ring

/-- **Semiflow / cocycle theorem for narrow-wedge mild SHE**: shifting any
`IsNarrowWedgeMildSheSolution` on $(0, T]$ forward by $t_0 \in (0, T)$ produces an
`IsRandomInitMildSheSolution` on $[0, T - t_0]$ driven by `shiftWalshIntegral t₀ J` (with
bounded second moments, i.e., `HasExpGrowthBound` with spatial growth rate $a = 0$). -/
theorem IsNarrowWedgeMildSheSolution.shift {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) (_hT : 0 < T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) T) :
    IsRandomInitMildSheSolution μ (shiftFiltration ℱ t₀) (T - t₀) (shiftWalshIntegral t₀ J) α lam
      (fun om ↦ shiftPathIoc ht₀.1 (Z om)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Z' : Ω → C(Icc (0 : ℝ) (T - t₀), C(ℝ, ℝ)) := fun om ↦ shiftPathIoc ht₀.1 (Z om)
  have hZ'_meas : Measurable Z' := (measurable_shiftPathIoc ht₀.1).comp hZ.measurable
  have hZ'_ad : ∀ (r : Icc (0 : ℝ) (T - t₀)) (x : ℝ),
      ∃ Y, Measurable[(shiftFiltration ℱ t₀) r.val] Y ∧ (fun om ↦ Z' om r x) =ᵐ[μ] Y :=
    fun r x ↦ by
      have hfil : (shiftFiltration ℱ t₀) r.val = ℱ (t₀ + r.val) := by
        rw [shiftFiltration_apply, add_comm]
      rw [hfil]
      exact hZ.adapted ⟨t₀ + r.val, by linarith [ht₀.1, r.property.1], by linarith [r.property.2]⟩ x
  rcases hZ.growth with ⟨M, hM, hbd⟩
  have ht₀_pos : 0 < t₀ := ht₀.1
  let C₀ : ℝ := M * ((2 * Real.pi * α * t₀) ^ (-(1 / 2 : ℝ))) ^ 2
  have hC₀ : 0 ≤ C₀ := by positivity
  have hZ'_bd : ∀ (r : Icc (0 : ℝ) (T - t₀)) (x : ℝ),
      MemLp (fun om ↦ Z' om r x) 2 μ ∧ ∫ om, (Z' om r x) ^ 2 ∂μ ≤ C₀ * Real.exp (0 * |x|) := by
    intro r x
    have htr_pos : 0 < t₀ + r.val := by linarith [ht₀.1, r.property.1]
    have h1 := hbd ⟨t₀ + r.val, htr_pos, by linarith [r.property.2]⟩ x
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [zero_mul, Real.exp_zero, mul_one]
    dsimp only [C₀]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _)
      ((lineHeatKernel_le hα htr_pos x).trans ?_) 2) hM
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith [r.property.1]) (by positivity)) (by norm_num))
  have hZ'_growth : HasExpGrowthBound μ (T - t₀) Z' := ⟨C₀, hC₀, 0, le_rfl, hZ'_bd⟩
  refine ⟨hZ'_meas, hZ'_ad, hZ'_growth, fun r hr x ↦ ?_⟩
  let t : Ioc (0 : ℝ) T :=
      ⟨t₀ + r.val, by linarith [ht₀.1, r.property.1], by linarith [r.property.2]⟩
  let tt₀ : Ioc (0 : ℝ) T := ⟨t₀, ht₀.1, ht₀.2.le⟩
  have hZ'_pred : IsLinePredictableWalshIntegrand μ (shiftFiltration ℱ t₀) (T - t₀)
      (lineSheMildIntegrand α lam Z' r x) :=
    isLinePredictableWalshIntegrand_lineSheMildIntegrand hZ'_ad
      (memLp_lineSheMildIntegrand hα hZ'_meas hC₀ le_rfl hZ'_bd r x).1
  refine ⟨hZ'_pred, ?_⟩
  obtain ⟨hpred_t, hmild_t⟩ := hZ.mild_eq t x
  -- Split lineNarrowWedgeMildIntegrand Z t x into (0, t₀] + (t₀, t)
  have hshift_eq : Function.uncurry (shiftWalshIntegrand t₀ (lineSheMildIntegrand α lam Z' r x)) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod μ]
      Function.uncurry (fun z om ↦
        if t₀ < z.1 then lineNarrowWedgeMildIntegrand α lam Z t x z om else 0) := by
    have hne : ∀ᵐ p : (ℝ × ℝ) × Ω ∂(posHalfLineSpaceTimeMeasure.prod μ), p.1.1 ≠ t.val := by
      have h1 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ t.val :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      have h2 : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, z.1 ≠ t.val := by
        rw [posHalfLineSpaceTimeMeasure_def]; exact Measure.quasiMeasurePreserving_fst.ae h1
      exact Measure.quasiMeasurePreserving_fst.ae h2
    filter_upwards [hne] with ⟨⟨s, y⟩, om⟩ hs_ne
    dsimp only [Function.uncurry]
    rw [shiftWalshIntegrand_apply, lineSheMildIntegrand_def, lineNarrowWedgeMildIntegrand_def]
    by_cases hz : t₀ < s
    · rw [ite_eq_left hz, ite_eq_left hz]
      have hiff : (0 < s - t₀ ∧ s - t₀ ≤ r.val) ↔ (0 < s ∧ s < t.val) :=
        ⟨fun h ↦ ⟨by linarith [ht₀.1], lt_of_le_of_ne (by dsimp only [t]; linarith) hs_ne⟩,
          fun h ↦ ⟨by linarith, by dsimp only [t] at h; linarith⟩⟩
      by_cases h1 : 0 < s - t₀ ∧ s - t₀ ≤ r.val
      · rw [dite_eq_left h1, dite_eq_left (hiff.mp h1)]
        have hsub : r.val - (s - t₀) = t.val - s := by dsimp only [t]; ring
        have harg : (⟨t₀ + (s - t₀), by linarith [ht₀.1, h1.1], by linarith [h1.2, r.property.2]⟩ :
            Ioc (0 : ℝ) T) = ⟨s, by linarith [ht₀.1, h1.1], by linarith [h1.2, r.property.2]⟩ := by
          ext; ring
        dsimp only [Z']; rw [shiftPathIoc_apply, hsub, harg]
      · rw [dite_eq_right h1, dite_eq_right (fun h ↦ h1 (hiff.mpr h))]
    · rw [ite_eq_right hz, ite_eq_right hz]
  have hpast_pred := isLinePredictableWalshIntegrand_restrict_Iic t₀ hpred_t
  have hfut_pred := isLinePredictableWalshIntegrand_restrict_Ioi t₀ hpred_t
  have hsplit_int : lineNarrowWedgeMildIntegrand α lam Z t x =
      (fun z om ↦ if z.1 ≤ t₀ then lineNarrowWedgeMildIntegrand α lam Z t x z om else 0) +
        (fun z om ↦ if t₀ < z.1 then lineNarrowWedgeMildIntegrand α lam Z t x z om else 0) := by
    ext z om; simp only [Pi.add_apply]
    by_cases h : z.1 ≤ t₀
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add]
  have hJ_fut_eq : shiftWalshIntegral t₀ J (lineSheMildIntegrand α lam Z' r x) =ᵐ[μ]
      J (fun z om ↦ if t₀ < z.1 then lineNarrowWedgeMildIntegrand α lam Z t x z om else 0) :=
    hJ.ae_eq_of_ae_eq (isLinePredictableWalshIntegrand_shift ht₀.1.le (by linarith) hZ'_pred)
      hfut_pred hshift_eq
  have hJ_split : J (lineNarrowWedgeMildIntegrand α lam Z t x) =ᵐ[μ]
      fun om ↦ J (fun z om' ↦ if z.1 ≤ t₀ then
          lineNarrowWedgeMildIntegrand α lam Z t x z om' else 0) om +
        shiftWalshIntegral t₀ J (lineSheMildIntegrand α lam Z' r x) om := by
    have hadd : J (lineNarrowWedgeMildIntegrand α lam Z t x) =ᵐ[μ]
        fun om ↦ J (fun z om' ↦ if z.1 ≤ t₀ then
            lineNarrowWedgeMildIntegrand α lam Z t x z om' else 0) om +
          J (fun z om' ↦ if t₀ < z.1 then
            lineNarrowWedgeMildIntegrand α lam Z t x z om' else 0) om := by
      conv_lhs => rw [hsplit_int]
      exact hJ.map_add _ _ hpast_pred hfut_pred
    filter_upwards [hadd, hJ_fut_eq] with om h1 h2; rw [h1, h2]
  -- Stochastic Fubini on the past part (0, t₀) weighted by G_α(r, x - u)
  have hpred_u : ∀ u : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z tt₀ u) :=
    fun u ↦ (hZ.mild_eq tt₀ u).1
  have hcont_u :=
    continuous_lineNarrowWedgeMildIntegrand_toLp hα hZ.measurable ⟨M, hM, hbd⟩ tt₀ hpred_u
  let H_u : ℝ → ℝ × ℝ → Ω → ℝ := fun u z om ↦
    lineHeatKernel α r.val (x - u) * lineNarrowWedgeMildIntegrand α lam Z tt₀ u z om
  have hHu_pred : ∀ u : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H_u u) := fun u ↦
    (hpred_u u).smul (lineHeatKernel α r.val (x - u))
  let G_u : ℝ → Ω → ℝ := fun u om ↦
    lineHeatKernel α r.val (x - u) * (Z om tt₀ u - lineHeatKernel α t₀ u)
  have hGu_eq : ∀ u : ℝ, G_u u =ᵐ[μ] J (H_u u) := fun u ↦ by
    obtain ⟨_, hm_u⟩ := hZ.mild_eq tt₀ u
    have hsm := hJ.map_smul (lineHeatKernel α r.val (x - u)) _ (hpred_u u)
    filter_upwards [hm_u, hsm] with om hom hs
    dsimp only [G_u, H_u] at hom ⊢
    have hsm' : J (fun z om' ↦ lineHeatKernel α r.val (x - u) *
        lineNarrowWedgeMildIntegrand α lam Z tt₀ u z om') om =
        lineHeatKernel α r.val (x - u) * J (lineNarrowWedgeMildIntegrand α lam Z tt₀ u) om := hs
    rw [hsm', hom]; ring
  have hHu_meas : AEStronglyMeasurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H_u p.1 p.2.1 p.2.2)
      (volume.prod (posHalfLineSpaceTimeMeasure.prod μ)) := by
    have hset : MeasurableSet {p : ℝ × ((ℝ × ℝ) × Ω) | 0 < p.2.1.1 ∧ p.2.1.1 < t₀} :=
      (measurableSet_lt measurable_const (measurable_fst.comp (measurable_fst.comp measurable_snd)))
        |>.inter (measurableSet_lt (measurable_fst.comp (measurable_fst.comp measurable_snd))
          measurable_const)
    have hK1 : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ lineHeatKernel α r.val (x - p.1)) :=
      (measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_fst))
    have hK2 : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦
        lineHeatKernel α (t₀ - p.2.1.1) (p.1 - p.2.1.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_fst.sub (measurable_snd.comp (measurable_fst.comp measurable_snd))))
    let clampIoc : ℝ → Ioc (0 : ℝ) T := fun s ↦
      if hs : s ∈ Ioc (0 : ℝ) T then ⟨s, hs⟩ else tt₀
    have hclamp : Measurable clampIoc :=
      Measurable.dite measurable_id
        (measurable_const : Measurable fun _ : {s : ℝ // s ∉ Ioc (0 : ℝ) T} ↦ tt₀)
        measurableSet_Ioc
    have hZm : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ Z p.2.2 (clampIoc p.2.1.1) p.2.1.2) :=
      (measurable_eval_Ioc_path hZ.measurable).comp
        (((hclamp.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
    have hbody : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦
        lineHeatKernel α r.val (x - p.1) * (lam * lineHeatKernel α (t₀ - p.2.1.1) (p.1 - p.2.1.2) *
          Z p.2.2 (clampIoc p.2.1.1) p.2.1.2)) :=
      hK1.mul ((measurable_const.mul hK2).mul hZm)
    have heq : (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H_u p.1 p.2.1 p.2.2) =
        fun p ↦ if 0 < p.2.1.1 ∧ p.2.1.1 < t₀ then
          lineHeatKernel α r.val (x - p.1) * (lam * lineHeatKernel α (t₀ - p.2.1.1) (p.1 -
              p.2.1.2) *
            Z p.2.2 (clampIoc p.2.1.1) p.2.1.2) else 0 := by
      ext p; dsimp only [H_u]; rw [lineNarrowWedgeMildIntegrand_def]
      by_cases h : 0 < p.2.1.1 ∧ p.2.1.1 < t₀
      · rw [dite_eq_left h, ite_eq_left h]
        have hmem : p.2.1.1 ∈ Ioc (0 : ℝ) T := ⟨h.1, h.2.le.trans ht₀.2.le⟩
        have hcl : clampIoc p.2.1.1 = ⟨p.2.1.1, hmem⟩ := dite_eq_left hmem
        rw [hcl]
      · rw [dite_eq_right h, ite_eq_right h, mul_zero]
    rw [heq]; exact (hbody.ite hset measurable_const).aestronglyMeasurable
  have hGu_meas : AEStronglyMeasurable (Function.uncurry G_u) (volume.prod μ) := by
    have hK1 : Measurable (fun p : ℝ × Ω ↦ lineHeatKernel α r.val (x - p.1)) :=
      (measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_fst))
    have hZ1 : Measurable (fun p : ℝ × Ω ↦ Z p.2 tt₀ p.1) :=
      (measurable_eval_Ioc_path hZ.measurable).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hK0 : Measurable (fun p : ℝ × Ω ↦ lineHeatKernel α t₀ p.1) :=
      (measurable_lineHeatKernel α).comp (measurable_const.prodMk measurable_fst)
    exact (hK1.mul (hZ1.sub hK0)).aestronglyMeasurable
  let φ_u : ℝ → lineWalshPredictableSubspace μ ℱ T := fun u ↦
    ⟨(hHu_pred u).memLp.toLp (Function.uncurry (H_u u)), (hHu_pred u).choose_spec⟩
  have hφu_eq : φ_u = fun u ↦ lineHeatKernel α r.val (x - u) •
      (⟨(hpred_u u).memLp.toLp (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z tt₀ u)),
        (hpred_u u).choose_spec⟩ : lineWalshPredictableSubspace μ ℱ T) := by
    ext1 u; apply Subtype.ext; refine Lp.ext ?_
    filter_upwards [(hHu_pred u).memLp.coeFn_toLp,
      Lp.coeFn_smul (lineHeatKernel α r.val (x - u))
        ((hpred_u u).memLp.toLp (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z tt₀ u))),
      (hpred_u u).memLp.coeFn_toLp] with p h1 h2 h3
    change ((hHu_pred u).memLp.toLp (Function.uncurry (H_u u)) : (ℝ × ℝ) × Ω → ℝ) p =
      ((lineHeatKernel α r.val (x - u) • (hpred_u u).memLp.toLp
        (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z tt₀ u)) :
        Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) : (ℝ × ℝ) × Ω → ℝ) p
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; rfl
  have hK_cont : Continuous (fun u : ℝ ↦ lineHeatKernel α r.val (x - u)) :=
    ((by fun_prop : Continuous fun u : ℝ ↦ (2 * Real.pi * α * r.val) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((x - u) ^ 2) / (2 * α * r.val))).congr fun u ↦
        (lineHeatKernel_of_pos hα hr (x - u)).symm)
  have hφu_int : Integrable φ_u volume := by
    let B₀ : ℝ := √(2 * C₀ + 2 * ((2 * Real.pi * α * t₀) ^ (-(1 / 2 : ℝ))) ^ 2)
    have hdom : Integrable (fun u : ℝ ↦ B₀ * lineHeatKernel α r.val (x - u)) volume := by
      have h1 := ((integrable_lineHeatKernel hα hr).comp_sub_right x).const_mul B₀
      refine h1.congr (.of_forall fun u ↦ ?_)
      dsimp only; rw [← lineHeatKernel_neg, neg_sub]
    refine hdom.mono' (by rw [hφu_eq]; exact (hK_cont.smul hcont_u).stronglyMeasurable
      |>.aestronglyMeasurable) (.of_forall fun u ↦ ?_)
    rw [hφu_eq, norm_smul, Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _)]
    have hnsq : ‖(⟨(hpred_u u).memLp.toLp
        (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z tt₀ u)),
        (hpred_u u).choose_spec⟩ : lineWalshPredictableSubspace μ ℱ T)‖ ≤ B₀ := by
      have heq_sq : ‖(hpred_u u).memLp.toLp (Function.uncurry
          (lineNarrowWedgeMildIntegrand α lam Z tt₀ u))‖ ^ 2 =
          ∫ om, (Z om tt₀ u - lineHeatKernel α t₀ u) ^ 2 ∂μ := by
        rw [lp_norm_sq_eq_integral_sq]
        have h1 : ∫ p, ((hpred_u u).memLp.toLp (Function.uncurry
            (lineNarrowWedgeMildIntegrand α lam Z tt₀ u)) p) ^ 2 ∂
              (posHalfLineSpaceTimeMeasure.prod μ) =
            ∫ p, (lineNarrowWedgeMildIntegrand α lam Z tt₀ u p.1 p.2) ^ 2 ∂
              (posHalfLineSpaceTimeMeasure.prod μ) := by
          refine integral_congr_ae ?_
          filter_upwards [(hpred_u u).memLp.coeFn_toLp] with p hp; rw [hp]; rfl
        rw [h1, ← (hJ.isometry _ (hpred_u u)).2.2]
        refine integral_congr_ae ?_
        filter_upwards [(hZ.mild_eq tt₀ u).2] with om hom
        rw [hom]; ring
      have hbd_u : ∫ om, (Z om tt₀ u - lineHeatKernel α t₀ u) ^ 2 ∂μ ≤ B₀ ^ 2 := by
        have hpt : ∀ om, (Z om tt₀ u - lineHeatKernel α t₀ u) ^ 2 ≤
            2 * (Z om tt₀ u) ^ 2 + 2 * lineHeatKernel α t₀ u ^ 2 := fun om ↦ by
          nlinarith [sq_nonneg (Z om tt₀ u + lineHeatKernel α t₀ u)]
        have hi := integral_mono ((hbd tt₀ u).1.sub (memLp_const _)).integrable_sq
          (((hbd tt₀ u).1.integrable_sq.const_mul 2).add (integrable_const _)) hpt
        dsimp only [Pi.add_apply, Pi.sub_apply] at hi
        rw [integral_add ((hbd tt₀ u).1.integrable_sq.const_mul 2) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
        have hG_le : lineHeatKernel α t₀ u ^ 2 ≤ ((2 * Real.pi * α * t₀) ^ (-(1 / 2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_le hα ht₀.1 u) 2
        have hZ_le : ∫ om, (Z om tt₀ u) ^ 2 ∂μ ≤ C₀ :=
          (hbd tt₀ u).2.trans (mul_le_mul_of_nonneg_left hG_le hM)
        have hB_sq : B₀ ^ 2 = 2 * C₀ + 2 * ((2 * Real.pi * α * t₀) ^ (-(1 / 2 : ℝ))) ^ 2 :=
          Real.sq_sqrt (by positivity)
        linarith
      change ‖(hpred_u u).memLp.toLp _‖ ≤ B₀
      nlinarith [norm_nonneg ((hpred_u u).memLp.toLp (Function.uncurry
        (lineNarrowWedgeMildIntegrand α lam Z tt₀ u))), heq_sq, hbd_u, Real.sqrt_nonneg
        (2 * C₀ + 2 * ((2 * Real.pi * α * t₀) ^ (-(1 / 2 : ℝ))) ^ 2)]
    calc lineHeatKernel α r.val (x - u) * ‖(⟨(hpred_u u).memLp.toLp _, (hpred_u u).choose_spec⟩ :
          lineWalshPredictableSubspace μ ℱ T)‖
        ≤ lineHeatKernel α r.val (x - u) * B₀ :=
          mul_le_mul_of_nonneg_left hnsq (lineHeatKernel_nonneg _ _ _)
      _ = B₀ * lineHeatKernel α r.val (x - u) := mul_comm _ _
  obtain ⟨hfub_pred, hfub_ae⟩ := walsh_fubini_ae hJ hHu_pred hHu_meas hGu_meas hGu_eq hφu_int
  have hHu_ck : Function.uncurry (fun z om ↦ ∫ u : ℝ, H_u u z om) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod μ]
      Function.uncurry (fun z om ↦ if z.1 ≤ t₀ then
        lineNarrowWedgeMildIntegrand α lam Z t x z om else 0) := by
    have hne : ∀ᵐ p : (ℝ × ℝ) × Ω ∂(posHalfLineSpaceTimeMeasure.prod μ), p.1.1 ≠ t₀ := by
      have h1 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ t₀ :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      have h2 : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, z.1 ≠ t₀ := by
        rw [posHalfLineSpaceTimeMeasure_def]; exact Measure.quasiMeasurePreserving_fst.ae h1
      exact Measure.quasiMeasurePreserving_fst.ae h2
    filter_upwards [hne] with ⟨⟨s, y⟩, om⟩ hs_ne
    dsimp only [Function.uncurry, H_u]
    by_cases hs : 0 < s ∧ s < t₀
    · have hts : 0 < t₀ - s := sub_pos.mpr hs.2
      rw [ite_eq_left hs.2.le, lineNarrowWedgeMildIntegrand_def,
        dite_eq_left ⟨hs.1, hs.2.trans (by dsimp only [t]; linarith)⟩]
      have hcongr : (fun u : ℝ ↦ lineHeatKernel α r.val (x - u) *
          lineNarrowWedgeMildIntegrand α lam Z tt₀ u (s, y) om) =
          fun u ↦ (lam * Z om ⟨s, ⟨hs.1, hs.2.le.trans ht₀.2.le⟩⟩ y) *
            (lineHeatKernel α r.val (x - u) * lineHeatKernel α (t₀ - s) (u - y)) := by
        ext u; rw [lineNarrowWedgeMildIntegrand_def, dite_eq_left hs]; ring
      rw [hcongr, MeasureTheory.integral_const_mul,
        integral_lineHeatKernel_mul_lineHeatKernel hα hr hts x y,
        show r.val + (t₀ - s) = t.val - s by dsimp only [t]; ring]; ring
    · by_cases hle : s ≤ t₀
      · have h0 : ∀ u, lineNarrowWedgeMildIntegrand α lam Z tt₀ u (s, y) om = 0 := fun u ↦ by
          rw [lineNarrowWedgeMildIntegrand_def, dite_eq_right hs]
        have hnot_t : ¬ (0 < s ∧ s < t.val) := fun h ↦ hs ⟨h.1, lt_of_le_of_ne hle hs_ne⟩
        rw [ite_eq_left hle, lineNarrowWedgeMildIntegrand_def, dite_eq_right hnot_t]
        simp [h0]
      · have h0 : ∀ u, lineNarrowWedgeMildIntegrand α lam Z tt₀ u (s, y) om = 0 := fun u ↦ by
          rw [lineNarrowWedgeMildIntegrand_def, dite_eq_right hs]
        rw [ite_eq_right hle]; simp [h0]
  have hJ_past_eq : J (fun z om ↦ ∫ u : ℝ, H_u u z om) =ᵐ[μ]
      J (fun z om ↦ if z.1 ≤ t₀ then lineNarrowWedgeMildIntegrand α lam Z t x z om else 0) :=
    hJ.ae_eq_of_ae_eq hfub_pred hpast_pred hHu_ck
  -- Integrability of u ↦ G_r(x - u) * Z(t₀, u) for a.e. om
  have hint_t₀_ae : ∀ᵐ om ∂μ, Integrable (fun u : ℝ ↦ lineHeatKernel α r.val (x -
      u) * Z om tt₀ u) :=
    by
    have hm : Measurable (fun p : ℝ × Ω ↦ lineHeatKernel α r.val (x - p.1) * Z p.2 tt₀ p.1) :=
      ((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
        ((measurable_eval_Ioc_path hZ.measurable).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    have hint_p : Integrable (fun p : ℝ × Ω ↦ lineHeatKernel α r.val (x - p.1) * Z p.2 tt₀ p.1)
        (volume.prod μ) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hm.aemeasurable.eNorm]
      have hle : ∀ u : ℝ, ∫⁻ om, ‖lineHeatKernel α r.val (x - u) * Z om tt₀ u‖ₑ ∂μ ≤
          ENNReal.ofReal (√(C₀ + 1) * lineHeatKernel α r.val (x - u)) := fun u ↦ by
        have hi : Integrable (fun om ↦ lineHeatKernel α r.val (x - u) * |Z om tt₀ u|) μ :=
          ((hbd tt₀ u).1.integrable one_le_two).norm.const_mul _
        have heq : ∫⁻ om, ‖lineHeatKernel α r.val (x - u) * Z om tt₀ u‖ₑ ∂μ =
            ENNReal.ofReal (∫ om, lineHeatKernel α r.val (x - u) * |Z om tt₀ u| ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi
            (.of_forall fun _ ↦ mul_nonneg (lineHeatKernel_nonneg _ _ _) (abs_nonneg _))]
          refine lintegral_congr fun om ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
        rw [heq, integral_const_mul]
        have hcs : (∫ om, |Z om tt₀ u| ∂μ) ^ 2 ≤ C₀ := by
          have h1 := integral_abs_sq_le_integral_sq (hbd tt₀ u).1
          have hG_le : lineHeatKernel α t₀ u ^ 2 ≤ ((2 * Real.pi * α * t₀) ^ (-(1 / 2 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_le hα ht₀.1 u) 2
          exact h1.trans ((hbd tt₀ u).2.trans (mul_le_mul_of_nonneg_left hG_le hM))
        have habs_le : ∫ om, |Z om tt₀ u| ∂μ ≤ √(C₀ + 1) := by
          nlinarith [integral_nonneg (μ := μ) fun om ↦ abs_nonneg (Z om tt₀ u),
            Real.sq_sqrt (by positivity : 0 ≤ C₀ + 1), Real.sqrt_nonneg (C₀ + 1)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc lineHeatKernel α r.val (x - u) * ∫ om, |Z om tt₀ u| ∂μ
            ≤ lineHeatKernel α r.val (x - u) * √(C₀ + 1) :=
              mul_le_mul_of_nonneg_left habs_le (lineHeatKernel_nonneg _ _ _)
          _ = _ := mul_comm _ _
      refine (lintegral_mono hle).trans_lt ?_
      have hi : Integrable (fun u : ℝ ↦ √(C₀ + 1) * lineHeatKernel α r.val (x - u)) := by
        have h1 := ((integrable_lineHeatKernel hα hr).comp_sub_right x).const_mul (√(C₀ + 1))
        refine h1.congr (.of_forall fun u ↦ ?_)
        dsimp only; rw [← lineHeatKernel_neg, neg_sub]
      rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (lineHeatKernel_nonneg _ _ _))]
      exact ENNReal.ofReal_lt_top
    exact hint_p.prod_left_ae
  have hi_G : Integrable (fun u : ℝ ↦ lineHeatKernel α r.val (x - u) * lineHeatKernel α t₀ u) := by
    have h1 := ((integrable_lineHeatKernel hα hr).comp_sub_right x).mul_const
      ((2 * Real.pi * α * t₀) ^ (-(1 / 2 : ℝ)))
    refine h1.mono' ((((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
      ((measurable_lineHeatKernel α).comp (measurable_const.prodMk measurable_id)))
      |>.aestronglyMeasurable) (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg
      (mul_nonneg (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_nonneg _ _ _))]
    have hsym : lineHeatKernel α r.val (x - u) = lineHeatKernel α r.val (u - x) := by
      rw [← lineHeatKernel_neg, neg_sub]
    rw [hsym]
    exact mul_le_mul_of_nonneg_left (lineHeatKernel_le hα ht₀.1 u) (lineHeatKernel_nonneg _ _ _)
  filter_upwards [hmild_t, hJ_split, hfub_ae, hJ_past_eq, hint_t₀_ae]
    with om hm_t hsp hfub hpast hi1
  have hGu_eval : ∫ u : ℝ, G_u u om =
      lineHeatPropagator α r.val (Z' om ⟨0, ⟨le_rfl, sub_nonneg.mpr ht₀.2.le⟩⟩) x -
        lineHeatKernel α t.val x := by
    have hsub : (fun u : ℝ ↦ G_u u om) =
        fun u ↦ lineHeatKernel α r.val (x - u) * Z om tt₀ u -
          lineHeatKernel α r.val (x - u) * lineHeatKernel α t₀ u := by
      ext u; dsimp only [G_u]; ring
    rw [hsub, integral_sub hi1 hi_G]
    have harg0 : Z' om ⟨0, ⟨le_rfl, sub_nonneg.mpr ht₀.2.le⟩⟩ = Z om tt₀ := by
      ext y; dsimp only [Z', tt₀]; rw [shiftPathIoc_apply]; congr 1; ext; simp
    have hck : ∫ u : ℝ, lineHeatKernel α r.val (x - u) * lineHeatKernel α t₀ u =
        lineHeatKernel α t.val x := by
      simpa [sub_zero, show r.val + t₀ = t.val by dsimp only [t]; ring] using
        integral_lineHeatKernel_mul_lineHeatKernel hα hr ht₀.1 x 0
    rw [harg0, ← lineHeatPropagator_def, hck]
  have h1 : Z' om r x = Z om t x := rfl
  rw [h1, hm_t, hsp, ← hpast, ← hfub, hGu_eval]; ring

end MildSemiflow

end ProbabilityTheory
