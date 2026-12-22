module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LimitProcess
public import TauCeti.Probability.Martingale.MaximalInequality.Lp

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Martingale.Basic

/-!
# Convex Compositions of Martingales and `L^p` Martingale Convergence

This module develops convex preservation principles for martingales and submartingales on general
preordered filtrations, `L^p` membership of finite-horizon running maxima `partialSups` for all
`1 ≤ p ≤ ∞` on arbitrary measure spaces, and uniform `L^p` integrability and `L^p` convergence for
`L^p`-bounded discrete-time martingales (`1 < p < ∞`).

1. **Convex and monotone convex compositions**: composing a Banach-valued martingale with a
   continuous convex (resp. concave) scalar functional yields a submartingale (resp.
   supermartingale) via conditional Jensen's inequality; composing a real-valued submartingale
   with a nondecreasing convex function on `ℝ` yields a submartingale (continuity on `ℝ` is
   deduced automatically from convexity). As corollaries, we obtain call-excess, upper-truncation,
   and truncated `L^p` power submartingales (using `Mathlib`'s `Submartingale.pos` and `TauCeti`'s
   `Submartingale.rpow` / `Martingale.norm_rpow`).
2. **`L^p` membership of running maxima and `L^p` martingale convergence**: finite-horizon
   `MemLp (partialSups Y n) p μ` and `MemLp (partialSups (‖X · ·‖) n) p μ` for all `1 ≤ p` without
   finiteness assumptions on `μ` (complementing Doob's `L^p` maximal inequalities re-exported from
   `TauCeti.Probability.Martingale.MaximalInequality.Lp`); combining de la Vallée Poussin uniform
   integrability, `TauCeti`'s conditional `L^p` uniform integrability, and Vitali's convergence
   theorem gives uniform `L^p` integrability, almost-sure and `L^p` convergence, and closure
   `X_n =ᵐ[μ] μ[X_∞ | ℱ_n]` for `L^p`-bounded martingales (`1 < p < ∞`).
3. **Non-vacuity and sharpness witnesses**: explicit Rademacher fair-coin probability witnesses on
   `ℝ` verifying that convex composition strictly turns a non-constant martingale into a
   submartingale that is not a martingale, and witnessing Doob's `L^p` maximal inequality and
   `L^p`-bounded martingale convergence non-vacuously.

## Main declarations

* `MeasureTheory.Martingale.submartingale_convex_comp`,
  `MeasureTheory.Martingale.supermartingale_concave_comp`: continuous convex / concave scalar
  compositions of Banach-valued martingales.
* `MeasureTheory.Submartingale.submartingale_convex_mono_comp`,
  `MeasureTheory.Supermartingale.supermartingale_concave_mono_comp`: nondecreasing convex / concave
  compositions of real-valued submartingales and supermartingales.
* `MeasureTheory.Submartingale.max_sub_const`, `MeasureTheory.Supermartingale.min_const`,
  `MeasureTheory.Submartingale.posPart_rpow`: call-excess, upper-truncation, and truncated `L^p`
  power submartingales.
* `MeasureTheory.Submartingale.memLp_partialSups`,
  `MeasureTheory.Martingale.memLp_partialSups_norm`: `L^p` membership of finite-horizon running
  maxima for all `1 ≤ p` on general measure spaces (complementing Doob's `L^p` maximal
  inequalities re-exported from `TauCeti.Probability.Martingale.MaximalInequality.Lp`).
* `MeasureTheory.Martingale.memLp_limitProcess_of_eLpNorm_bdd`,
  `MeasureTheory.Martingale.ae_tendsto_limitProcess_of_eLpNorm_bdd`,
  `MeasureTheory.Martingale.ae_eq_condExp_limitProcess_of_eLpNorm_bdd`,
  `MeasureTheory.Martingale.uniformIntegrable_of_eLpNorm_bdd`,
  `MeasureTheory.Martingale.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd`: `L^p` martingale
  convergence and closure for `L^p`-bounded real martingales (`1 < p < ∞`).
* `MeasureTheory.exists_martingale_sq_submartingale_not_martingale`,
  `MeasureTheory.exists_nontrivial_martingale_eLpNorm_bdd_and_maximal`: non-vacuity and strict
  submartingale witnesses on a nontrivial probability space.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-! ### Convex and monotone convex compositions of martingales and submartingales -/

section BanachConvexComp

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ]
  {X : ι → Ω → E} {φ ψ : E → ℝ}

/-- Composing a Banach-valued martingale with a continuous convex real-valued functional yields a
real-valued submartingale whenever each composite random variable is integrable. -/
theorem Martingale.submartingale_convex_comp
    (hX : Martingale X ℱ μ) (hφ_cvx : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (hint : ∀ t, Integrable (φ ∘ X t) μ) :
    Submartingale (fun t ↦ φ ∘ X t) ℱ μ where
  stronglyAdapted t := hφ_cont.comp_stronglyMeasurable (hX.stronglyMeasurable t)
  condExp_ae_ge {s t} hst := by
    have hj := _root_.ConvexOn.map_condExp_le_univ (ℱ.le s) hφ_cvx hφ_cont.lowerSemicontinuous
      (hX.integrable t) (hint t)
    filter_upwards [hX.condExp_ae_eq hst, hj] with ω hω hjω
    simpa only [Function.comp_apply, hω] using hjω
  integrable := hint

/-- Composing a Banach-valued martingale with a continuous concave real-valued functional yields a
real-valued supermartingale whenever each composite random variable is integrable. -/
theorem Martingale.supermartingale_concave_comp
    (hX : Martingale X ℱ μ) (hψ_conc : ConcaveOn ℝ Set.univ ψ) (hψ_cont : Continuous ψ)
    (hint : ∀ t, Integrable (ψ ∘ X t) μ) :
    Supermartingale (fun t ↦ ψ ∘ X t) ℱ μ := by
  have hsub : Submartingale (fun t ↦ (-ψ) ∘ X t) ℱ μ :=
    hX.submartingale_convex_comp hψ_conc.neg hψ_cont.neg (fun t ↦ (hint t).neg)
  simpa only [Pi.neg_def, Function.comp_def, neg_neg] using hsub.neg

end BanachConvexComp

section RealConvexMonoComp

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  {ℱ : Filtration ι mΩ}

/-- Composing a real-valued submartingale with a nondecreasing convex function on `ℝ` yields a
submartingale whenever each composite random variable is integrable. Continuity of `φ` is deduced
automatically from convexity on the open real line. -/
theorem Submartingale.submartingale_convex_mono_comp [SigmaFiniteFiltration μ ℱ]
    {Y : ι → Ω → ℝ} {φ : ℝ → ℝ}
    (hY : Submartingale Y ℱ μ) (hφ_cvx : ConvexOn ℝ Set.univ φ) (hφ_mono : Monotone φ)
    (hint : ∀ t, Integrable (φ ∘ Y t) μ) :
    Submartingale (fun t ↦ φ ∘ Y t) ℱ μ := by
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ_cvx.continuousOn isOpen_univ)
  refine ⟨fun t ↦ hφ_cont.comp_stronglyMeasurable (hY.stronglyMeasurable t),
    fun {s t} hst ↦ ?_, hint⟩
  have hj := _root_.ConvexOn.map_condExp_le_univ (ℱ.le s) hφ_cvx hφ_cont.lowerSemicontinuous
    (hY.integrable t) (hint t)
  filter_upwards [hY.ae_le_condExp hst, hj] with ω hle hjω
  exact (hφ_mono hle).trans hjω

/-- Composing a real-valued supermartingale with a nondecreasing concave function on `ℝ` yields a
supermartingale whenever each composite random variable is integrable. -/
theorem Supermartingale.supermartingale_concave_mono_comp [SigmaFiniteFiltration μ ℱ]
    {Z : ι → Ω → ℝ} {ψ : ℝ → ℝ}
    (hZ : Supermartingale Z ℱ μ) (hψ_conc : ConcaveOn ℝ Set.univ ψ) (hψ_mono : Monotone ψ)
    (hint : ∀ t, Integrable (ψ ∘ Z t) μ) :
    Supermartingale (fun t ↦ ψ ∘ Z t) ℱ μ := by
  have hψ_cont : Continuous ψ :=
    continuous_neg_iff.mp (continuousOn_univ.mp (hψ_conc.neg.continuousOn isOpen_univ))
  refine ⟨fun t ↦ hψ_cont.comp_stronglyMeasurable (hZ.stronglyMeasurable t),
    fun {s t} hst ↦ ?_, hint⟩
  have hj := _root_.ConcaveOn.condExp_map_le_univ (ℱ.le s) hψ_conc hψ_cont.upperSemicontinuous
    (hZ.integrable t) (hint t)
  filter_upwards [hZ.condExp_ae_le hst, hj] with ω hle hjω
  exact hjω.trans (hψ_mono hle)

/-- On a finite measure space, the call-excess process `t ↦ ω ↦ max (Y t ω - c) 0` of a
real-valued submartingale above any real threshold `c` is a submartingale. -/
theorem Submartingale.max_sub_const [IsFiniteMeasure μ] {Y : ι → Ω → ℝ}
    (hY : Submartingale Y ℱ μ) (c : ℝ) :
    Submartingale (fun t ω ↦ max (Y t ω - c) 0) ℱ μ :=
  (hY.sub_martingale (martingale_const ℱ μ c)).pos

/-- On a finite measure space, truncating a real-valued supermartingale above at a constant `c`
via `t ↦ ω ↦ min (Z t ω) c` yields a supermartingale. -/
theorem Supermartingale.min_const [IsFiniteMeasure μ] {Z : ι → Ω → ℝ}
    (hZ : Supermartingale Z ℱ μ) (c : ℝ) :
    Supermartingale (fun t ω ↦ min (Z t ω) c) ℱ μ := by
  have hsub : Submartingale (fun t ω ↦ max (-Z t ω) (-c)) ℱ μ :=
    hZ.neg.sup (martingale_const ℱ μ (-c)).submartingale
  have heq : (fun t ω ↦ -max (-Z t ω) (-c)) = fun t ω ↦ min (Z t ω) c := by
    ext t ω
    rcases le_total (Z t ω) c with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  simpa only [Pi.neg_def, heq] using hsub.neg

/-- For every real exponent `p ≥ 1` and real-valued submartingale `Y` whose marginals belong to
`L^p(μ)`, the truncated power process `t ↦ ω ↦ max (Y t ω) 0 ^ p` is a submartingale. -/
theorem Submartingale.posPart_rpow {Y : ι → Ω → ℝ} {p : ℝ}
    (hY : Submartingale Y ℱ μ) (hp : 1 ≤ p)
    (hLp : ∀ t, MemLp (Y t) (ENNReal.ofReal p) μ) :
    Submartingale (fun t ω ↦ max (Y t ω) 0 ^ p) ℱ μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hpos : Submartingale (fun t ω ↦ max (Y t ω) 0) ℱ μ := hY.pos
  refine hpos.rpow (fun _ ↦ .of_forall fun _ ↦ le_max_right _ 0) hp fun t ↦ ?_
  have hposLp : MemLp (fun ω ↦ max (Y t ω) 0) (ENNReal.ofReal p) μ := (hLp t).sup MemLp.zero
  simpa only [Real.norm_of_nonneg (le_max_right _ (0 : ℝ)), ENNReal.toReal_ofReal hp0.le] using
    (integrable_norm_rpow_iff hposLp.aestronglyMeasurable hq0 ENNReal.ofReal_ne_top).mpr hposLp

end RealConvexMonoComp

/-! ### `L^p` membership of running maxima and `L^p` martingale convergence -/

section DoobLpMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- For an a.e.-nonnegative discrete-time submartingale `Y` and `1 ≤ p`, terminal `L^p`
integrability `MemLp (Y n) p μ` implies `MemLp (partialSups Y n) p μ` for the finite-horizon
running maximum. -/
theorem Submartingale.memLp_partialSups {Y : ℕ → Ω → ℝ} {p : ℝ≥0∞}
    (hY : Submartingale Y ℱ μ) (hpos : ∀ k, 0 ≤ᵐ[μ] Y k) (hp : 1 ≤ p)
    {n : ℕ} (hn : MemLp (Y n) p μ) :
    MemLp (partialSups Y n) p μ := by
  rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (p := fun g ↦ MemLp g p μ)
    (fun _ hf _ hg ↦ hf.sup hg)
    (fun j hj ↦ hY.memLp_of_le (Finset.mem_Iic.mp hj) (hpos j) hp hn)

end DoobLpMaximal

section BanachMartingaleMaximal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E}

/-- For a Banach-valued martingale `X` and `1 ≤ p`, terminal `L^p` integrability `MemLp (X n) p μ`
implies `MemLp` of the finite-horizon norm running maximum `partialSups (fun k ω ↦ ‖X k ω‖) n`. -/
theorem Martingale.memLp_partialSups_norm {p : ℝ≥0∞}
    (hX : Martingale X ℱ μ) (hp : 1 ≤ p) {n : ℕ} (hn : MemLp (X n) p μ) :
    MemLp (partialSups (fun k ω ↦ ‖X k ω‖) n) p μ :=
  hX.norm.memLp_partialSups (fun _ ↦ .of_forall fun _ ↦ norm_nonneg _) hp hn.norm

end BanachMartingaleMaximal

section LpMartingaleConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → ℝ} {p : ℝ≥0∞} {C : ℝ≥0}

private lemma exists_eLpNorm_one_bdd [IsFiniteMeasure μ] (hp : 1 ≤ p)
    (hmeas : ∀ n, AEStronglyMeasurable (X n) μ) (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    ∃ R : ℝ≥0, ∀ n, eLpNorm (X n) 1 μ ≤ R := by
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rw [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne p ∞ with rfl | hptop
    · simp
    · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hptop hp) ENNReal.toReal_nonneg
  set K : ℝ≥0∞ := (C : ℝ≥0∞) * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hK_top : K ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _))
  refine ⟨K.toNNReal, fun n ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK_top]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hmeas n)).trans ?_
  dsimp only [K]; gcongr; exact hbdd n

private lemma uniformIntegrable_one_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hmeas : ∀ n, AEStronglyMeasurable (X n) μ)
    (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) : UniformIntegrable X 1 μ := by
  have hp_real : 1 < p.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top]
  have hp0 : 0 < p.toReal := zero_lt_one.trans hp_real
  have hsuper : Tendsto (fun t : ℝ ↦ t ^ p.toReal / t) atTop atTop := by
    refine (tendsto_rpow_atTop (sub_pos.mpr hp_real)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_sub ht, Real.rpow_one]
  have hlint : ∀ n, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p.toReal) ∂μ ≤ (C : ℝ≥0∞) ^ p.toReal := by
    intro n
    have h1 := ENNReal.rpow_le_rpow (hbdd n) hp0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp).ne' hp_top (hmeas n),
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
    refine (lintegral_congr fun ω ↦ ?_).trans_le h1
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  exact TauCeti.uniformIntegrable_of_lintegral_ofReal_le hsuper hmeas
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top) hlint

/-- The almost-sure limit process `ℱ.limitProcess X μ` of an `L^p`-bounded real-valued martingale
on a finite measure space belongs to `L^p(μ)`. -/
theorem Martingale.memLp_limitProcess_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    MemLp (ℱ.limitProcess X μ) p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff.mpr
      ⟨(ℱ.stronglyMeasurable_limitProcess.mono (iSup_le ℱ.le)).aestronglyMeasurable,
        measure_lt_top μ _⟩
  · exact hX.submartingale.memLp_limitProcess ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top) hp0

/-- An `L^p`-bounded real-valued martingale (`1 ≤ p`) on a finite measure space converges
`μ`-almost everywhere to `ℱ.limitProcess X μ`. -/
theorem Martingale.ae_tendsto_limitProcess_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) (hp : 1 ≤ p) (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) := by
  obtain ⟨R, hR⟩ := exists_eLpNorm_one_bdd hp
    (fun n ↦ ((hX.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable) hbdd
  exact hX.submartingale.ae_tendsto_limitProcess ((iSup_le hR).trans_lt ENNReal.coe_lt_top)

/-- Every `L^p`-bounded real-valued martingale (`1 < p < ∞`) on a finite measure space is closed by
its limit process: `X n =ᵐ[μ] μ[ℱ.limitProcess X μ | ℱ n]` for every `n : ℕ`. -/
theorem Martingale.ae_eq_condExp_limitProcess_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) (n : ℕ) :
    X n =ᵐ[μ] μ[ℱ.limitProcess X μ | ℱ n] := by
  have hmeas : ∀ k, AEStronglyMeasurable (X k) μ :=
    fun k ↦ ((hX.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable
  exact hX.ae_eq_condExp_limitProcess
    (uniformIntegrable_one_of_eLpNorm_bdd hp hp_top hmeas hbdd) n

/-- Every `L^p`-bounded real-valued martingale (`1 < p < ∞`) on a finite measure space is
uniformly `L^p`-integrable (`UniformIntegrable X p μ`). -/
theorem Martingale.uniformIntegrable_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    UniformIntegrable X p μ := by
  have hlim : MemLp (ℱ.limitProcess X μ) p μ :=
    hX.memLp_limitProcess_of_eLpNorm_bdd hbdd
  exact (hlim.uniformIntegrable_condExp hp.le hp_top ℱ.le).ae_eq
    fun n ↦ (hX.ae_eq_condExp_limitProcess_of_eLpNorm_bdd hp hp_top hbdd n).symm

/-- Every `L^p`-bounded real-valued martingale (`1 < p < ∞`) on a finite measure space converges in
`L^p(μ)` to `ℱ.limitProcess X μ`. -/
theorem Martingale.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd [IsFiniteMeasure μ]
    (hX : Martingale X ℱ μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hbdd : ∀ n, eLpNorm (X n) p μ ≤ C) :
    Tendsto (fun n ↦ eLpNorm (X n - ℱ.limitProcess X μ) p μ) atTop (𝓝 0) := by
  have hmeas : ∀ n, AEStronglyMeasurable (X n) μ :=
    fun n ↦ ((hX.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable
  exact tendsto_Lp_finite_of_tendsto_ae hp.le hp_top hmeas
    (hX.memLp_limitProcess_of_eLpNorm_bdd hbdd)
    (hX.uniformIntegrable_of_eLpNorm_bdd hp hp_top hbdd).unifIntegrable
    (hX.ae_tendsto_limitProcess_of_eLpNorm_bdd hp.le hbdd)

end LpMartingaleConvergence

/-! ### Non-vacuity and strict submartingale witnesses on a nontrivial probability space -/

section Witnesses

private def rademacherFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq
    | 0 => ⊥
    | _ + 1 => inferInstance
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ => cases j with
      | zero => omega
      | succ _ => exact le_rfl
  le'
    | 0 => bot_le
    | _ + 1 => le_rfl

private def rademacherProcess : ℕ → ℝ → ℝ
  | 0, _ => 0
  | _ + 1, ω => max (min ω 1) (-1)

private lemma norm_rademacherProcess_le_one (n : ℕ) (ω : ℝ) :
    ‖rademacherProcess n ω‖ ≤ 1 := by
  cases n with
  | zero => simp [rademacherProcess]
  | succ _ =>
    simp only [rademacherProcess, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩

private lemma stronglyAdapted_rademacherProcess :
    StronglyAdapted rademacherFiltration rademacherProcess := by
  intro n
  cases n with
  | zero =>
    change StronglyMeasurable[⊥] (fun _ : ℝ ↦ (0 : ℝ))
    exact stronglyMeasurable_const
  | succ _ =>
    change StronglyMeasurable[inferInstance] (fun ω : ℝ ↦ max (min ω 1) (-1))
    exact ((continuous_id'.min continuous_const).max continuous_const).stronglyMeasurable

private lemma memLp_rademacherProcess (n : ℕ) (p : ℝ≥0∞) :
    MemLp (rademacherProcess n) p
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ) ⟨1 / 2, by constructor <;> norm_num⟩) :=
  MemLp.of_bound ((stronglyAdapted_rademacherProcess n).mono
    (rademacherFiltration.le n)).aestronglyMeasurable 1
    (.of_forall (norm_rademacherProcess_le_one n))

private lemma martingale_rademacherProcess :
    Martingale rademacherProcess rademacherFiltration
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
        ⟨1 / 2, by constructor <;> norm_num⟩) := by
  refine martingale_of_setIntegral_eq_succ stronglyAdapted_rademacherProcess
    (fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _) fun i s hs ↦ ?_
  cases i with
  | zero =>
    change MeasurableSet[⊥] s at hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ, rademacherProcess, integral_zero]
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      norm_num
  | succ _ => rfl

/-- On `(ℝ, Borel ℝ)`, there exist a probability measure `μ`, a filtration `ℱ`, and a genuinely
non-constant martingale `X : ℕ → ℝ → ℝ` (`X 1 1 ≠ X 1 (-1)`) whose square `n ↦ ω ↦ X n ω ^ 2`
is a submartingale (by `Martingale.submartingale_convex_comp`) that is strictly not a martingale. -/
theorem exists_martingale_sq_submartingale_not_martingale :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ)) (X : ℕ → ℝ → ℝ),
      Martingale X ℱ μ ∧ X 1 1 ≠ X 1 (-1) ∧
      Submartingale (fun n ω ↦ X n ω ^ 2) ℱ μ ∧
      ¬ Martingale (fun n ω ↦ X n ω ^ 2) ℱ μ := by
  refine ⟨ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
      ⟨1 / 2, by constructor <;> norm_num⟩, inferInstance, rademacherFiltration, rademacherProcess,
    martingale_rademacherProcess, by simp [rademacherProcess]; norm_num, ?_, ?_⟩
  · have hcvx : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) := Even.convexOn_pow (by decide)
    exact martingale_rademacherProcess.submartingale_convex_comp hcvx (continuous_pow 2)
      fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  · intro hM
    have heq := hM.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, rademacherProcess, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero] at heq
    rw [ProbabilityTheory.integral_bernoulliMeasure] at heq
    norm_num at heq

/-- For every real exponent `p > 1`, there exist a probability measure `μ` on `ℝ`, a filtration
`ℱ`, and a non-constant martingale `X : ℕ → ℝ → ℝ` that is uniformly bounded in `L^p(μ)`, has
strictly positive `p`-th moment at time `1`, and satisfies Doob's `L^p` maximal inequality and
`L^p` convergence to `ℱ.limitProcess X μ`. -/
theorem exists_nontrivial_martingale_eLpNorm_bdd_and_maximal {p : ℝ} (hp : 1 < p) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ)) (X : ℕ → ℝ → ℝ),
      Martingale X ℱ μ ∧ X 1 1 ≠ X 1 (-1) ∧
      (∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ (1 : ℝ≥0)) ∧
      0 < ∫ ω, ‖X 1 ω‖ ^ p ∂μ ∧
      ∫ ω, partialSups (fun k ω ↦ ‖X k ω‖) 1 ω ^ p ∂μ ≤
        (p / (p - 1)) ^ p * ∫ ω, ‖X 1 ω‖ ^ p ∂μ ∧
      Tendsto (fun n ↦ eLpNorm (X n - ℱ.limitProcess X μ) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_enn : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
  have hbdd : ∀ n, eLpNorm (rademacherProcess n) (ENNReal.ofReal p)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
        ⟨1 / 2, by constructor <;> norm_num⟩) ≤ (1 : ℝ≥0) := by
    intro n
    have h := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p)
      (μ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
        ⟨1 / 2, by constructor <;> norm_num⟩)
      ((stronglyAdapted_rademacherProcess n).mono
        (rademacherFiltration.le n)).aestronglyMeasurable
      (.of_forall (norm_rademacherProcess_le_one n))
    simpa [measure_univ] using h
  refine ⟨ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
      ⟨1 / 2, by constructor <;> norm_num⟩, inferInstance, rademacherFiltration, rademacherProcess,
    martingale_rademacherProcess, by simp [rademacherProcess]; norm_num, hbdd, ?_,
    martingale_rademacherProcess.integral_rpow_partialSups_norm_le 1 hp
      (memLp_rademacherProcess 1 (ENNReal.ofReal p)),
    martingale_rademacherProcess.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd hp_enn
      ENNReal.ofReal_ne_top hbdd⟩
  change 0 < ∫ ω, ‖max (min ω 1) (-1)‖ ^ p ∂ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ)
    ⟨1 / 2, by constructor <;> norm_num⟩
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num

end Witnesses

end MeasureTheory
