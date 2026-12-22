module

public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Vague Convergence Away from Zero on $\mathbb{R}^d$

Develops vague convergence away from the origin on $\overline{\mathbb{R}^d} \setminus \{0\}$
(`EuclideanSpace ℝ (Fin d)`), matching Kallenberg (2002), *Foundations of Modern Probability*,
Chapter 13 / Appendix A2:

1. **Definition** (`ProbabilityTheory.TendstoVagueAwayFromZero`): convergence of integrals against
   bounded continuous real functions vanishing on a neighborhood of $0$.
2. **Sphere continuity radii** (`ProbabilityTheory.IsLevyMeasure.exists_norm_sphere_eq_zero`): every
   nondegenerate norm interval $(a, b)$ contains a sphere of $\nu$-measure zero for any Lévy
   measure $\nu$.
3. **Portmanteau characterization**
   (`ProbabilityTheory.tendstoVagueAwayFromZero_iff_forall_null_frontier`,
   `ProbabilityTheory.TendstoVagueAwayFromZero.tendsto_setIntegral_complex`,
   `ProbabilityTheory.TendstoVagueAwayFromZero.tendsto_measureReal`): equivalence with convergence
   on Borel continuity sets bounded away from $0$.
4. **Weighted characteristic-function and weak-convergence criteria**
   (`ProbabilityTheory.tendstoVagueAwayFromZero_of_tendsto_weighted_charFun`,
   `ProbabilityTheory.tendstoVagueAwayFromZero_of_tendsto_weighted`): sufficient conditions via
   bounded continuous weights strictly positive away from $0$.

## Main declarations

* `ProbabilityTheory.TendstoVagueAwayFromZero`,
  `ProbabilityTheory.tendstoVagueAwayFromZero_iff`.
* `ProbabilityTheory.IsLevyMeasure.exists_norm_sphere_eq_zero`.
* `ProbabilityTheory.TendstoVagueAwayFromZero.tendsto_setIntegral_complex`,
  `ProbabilityTheory.TendstoVagueAwayFromZero.tendsto_measureReal`,
  `ProbabilityTheory.tendstoVagueAwayFromZero_of_forall_null_frontier`,
  `ProbabilityTheory.tendstoVagueAwayFromZero_iff_forall_null_frontier`.
* `ProbabilityTheory.tendstoVagueAwayFromZero_of_tendsto_weighted_charFun`,
  `ProbabilityTheory.tendstoVagueAwayFromZero_of_tendsto_weighted`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set BoundedContinuousFunction Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def toFin {d : ℕ} (μ : Measure (Euc d)) [h : IsFiniteMeasure μ] :
    FiniteMeasure (Euc d) := ⟨μ, h⟩

@[simp] private lemma coe_toFin {d : ℕ} (μ : Measure (Euc d)) [IsFiniteMeasure μ] :
    (toFin μ : Measure (Euc d)) = μ := rfl

private lemma meas_norm_ge {d : ℕ} (r : ℝ) : MeasurableSet {x : Euc d | r ≤ ‖x‖} :=
  (isClosed_le continuous_const continuous_norm).measurableSet

private lemma frontier_norm_ge_subset {d : ℕ} (r : ℝ) :
    frontier {x : Euc d | r ≤ ‖x‖} ⊆ {x : Euc d | ‖x‖ = r} := fun _ hx ↦
  le_antisymm (not_lt.mp fun hlt ↦ hx.2 (interior_mono (s := {y : Euc d | r < ‖y‖})
    (fun _ (hy : r < ‖_‖) ↦ hy.le)
    (by simpa [(isOpen_lt continuous_const continuous_norm).interior_eq] using hlt)))
    (by simpa [(isClosed_le continuous_const continuous_norm).closure_eq] using hx.1)

private lemma integral_withDensity_ofReal {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : Measure (Euc d)) {w : Euc d → ℝ} (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (g : Euc d → E) :
    ∫ x, g x ∂(ρ.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, w x • g x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hw0 x)])

section VagueAwayFromZero

variable {d : ℕ}

/-- Vague convergence on $\overline{\mathbb{R}^d} \setminus \{0\}$: integrals of every bounded
continuous real function vanishing on a neighborhood of $0$ converge to the integral against
$\nu$. -/
def TendstoVagueAwayFromZero (μs : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∃ ε > 0, ∀ x, ‖x‖ < ε → f x = 0) →
    Tendsto (fun n ↦ ∫ x, f x ∂(μs n)) atTop (𝓝 (∫ x, f x ∂ν))

/-- Defining equivalence for `ProbabilityTheory.TendstoVagueAwayFromZero`. -/
theorem tendstoVagueAwayFromZero_iff (μs : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    TendstoVagueAwayFromZero μs ν ↔
      ∀ f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∃ ε > 0, ∀ x, ‖x‖ < ε → f x = 0) →
        Tendsto (fun n ↦ ∫ x, f x ∂(μs n)) atTop (𝓝 (∫ x, f x ∂ν)) := by rfl

/-- For any Lévy measure `ν` on `ℝ^d` and `a < b`, there exists a radius `r ∈ (a, b)` whose sphere
`{x | ‖x‖ = r}` has `ν`-measure zero. -/
theorem IsLevyMeasure.exists_norm_sphere_eq_zero {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, ν {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r} = 0 := by
  have := hν.sigmaFinite
  have haux := measure_sdiff_null (s := Set.Ioo a b) (Set.Countable.measure_zero
    (Measure.countable_meas_level_set_pos (μ := ν) continuous_norm.measurable) volume)
  have hpos : 0 < ENNReal.ofReal (b - a) := by simp [hab]
  rw [← Real.volume_Ioo, ← haux] at hpos
  obtain ⟨r, hr1, hr2⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact ⟨r, hr1, by simpa [Set.preimage, not_lt] using hr2⟩

private def radialCutoff_bcf (a b : ℝ) (_hab : a < b) : Euc d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (min 1 ((‖x‖ - a) / (b - a))), by fun_prop⟩ 1 fun x y ↦ by
    have hbd : ∀ z : Euc d, 0 ≤ max 0 (min 1 ((‖z‖ - a) / (b - a))) ∧
        max 0 (min 1 ((‖z‖ - a) / (b - a))) ≤ 1 :=
      fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
    constructor <;> linarith [hbd x, hbd y]

private lemma radialCutoff_bcf_eq_zero {a b : ℝ} (hab : a < b) {x : Euc d} (hx : ‖x‖ ≤ a) :
    radialCutoff_bcf a b hab x = 0 := by
  have hle := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le)
  change max 0 (min 1 ((‖x‖ - a) / (b - a))) = 0
  exact max_eq_left (hle.trans zero_le_one |> fun _ ↦ min_le_of_right_le hle)

private lemma radialCutoff_bcf_eq_one {a b : ℝ} (hab : a < b) {x : Euc d} (hx : b ≤ ‖x‖) :
    radialCutoff_bcf a b hab x = 1 := by
  have h1 : 1 ≤ (‖x‖ - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  change max 0 (min 1 ((‖x‖ - a) / (b - a))) = 1; rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma isFiniteMeasure_withDensity_le {μ : Measure (Euc d)} [IsFiniteMeasure μ]
    {w : Euc d → ℝ} {C : ℝ} (hw : ∀ x, w x ≤ C) :
    IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hw x)).trans_lt
    (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

private lemma tendsto_finiteMeasure_of_tendsto_mass_normalize
    {φs : ℕ → Measure (Euc d)} [∀ n, IsFiniteMeasure (φs n)] {ψ : Measure (Euc d)}
    [IsFiniteMeasure ψ]
    (hmass : Tendsto (fun n ↦ (φs n).real Set.univ) atTop (𝓝 (ψ.real Set.univ)))
    (hnorm : ∀ {N : ℕ}, 0 < (toFin ψ).mass → (∀ k, (toFin (φs (k + N))).mass ≠ 0) →
        Tendsto (fun n ↦ (toFin (φs n)).mass) atTop (𝓝 (toFin ψ).mass) →
        Tendsto (fun k ↦ (toFin (φs (k + N))).normalize) atTop (𝓝 (toFin ψ).normalize)) :
    Tendsto (fun n ↦ toFin (φs n)) atTop (𝓝 (toFin ψ)) := by
  rcases eq_or_ne (toFin ψ) 0 with h0 | hne
  · rw [h0, FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hψ : ψ = 0 := by simpa using congrArg FiniteMeasure.toMeasure h0
    simp only [coe_toFin, FiniteMeasure.toMeasure_zero, integral_zero_measure]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_integral_le_integral_norm _).trans ((integral_mono (f.integrable _).norm
        (integrable_const _) fun x ↦ f.norm_coe_le_norm x).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_comm]))) (by simpa [hψ] using hmass.const_mul ‖f‖))
  have hmass_nn := NNReal.tendsto_coe.mp hmass
  have hpos : 0 < (toFin ψ).mass := pos_iff_ne_zero.mpr ((toFin ψ).mass_ne_zero_iff.mpr hne)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmass_nn.eventually (Ioi_mem_nhds hpos))
  refine FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass ?_ hmass_nn
  rw [← tendsto_add_atTop_iff_nat N]
  exact hnorm hpos (fun k ↦ (hN _ (Nat.le_add_left N k)).ne') hmass_nn

private lemma tendsto_finiteMeasure_of_tendsto_charFun
    {μs : ℕ → Measure (Euc d)} [∀ n, IsFiniteMeasure (μs n)] {ν : Measure (Euc d)}
    [IsFiniteMeasure ν]
    (hchar : ∀ u, Tendsto (fun n ↦ charFun (μs n) u) atTop (𝓝 (charFun ν u))) :
    Tendsto (fun n ↦ toFin (μs n)) atTop (𝓝 (toFin ν)) := by
  have hmass : Tendsto (fun n ↦ (μs n).real Set.univ) atTop (𝓝 (ν.real Set.univ)) := by
    simpa [Function.comp_def, charFun_zero] using (Complex.continuous_re.tendsto _).comp (hchar 0)
  refine tendsto_finiteMeasure_of_tendsto_mass_normalize hmass fun {N} hpos hN _ ↦ ?_
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]; intro u
  have hcf : ∀ (ρ : Measure (Euc d)) [IsFiniteMeasure ρ] (hr : toFin ρ ≠ 0),
      charFun ((toFin ρ).normalize : Measure (Euc d)) u =
        ((((toFin ρ).mass : ℝ)⁻¹ : ℝ) : ℂ) * charFun ρ u := fun ρ _ hr ↦ by
    rw [(toFin ρ).toMeasure_normalize_eq_of_ne_zero hr, charFun_apply,
      integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv, Complex.real_smul,
      ← charFun_apply, coe_toFin]
  refine Tendsto.congr (fun k ↦ (hcf (μs (k + N))
    ((toFin (μs (k + N))).mass_ne_zero_iff.mp (hN k))).symm) ?_
  rw [hcf ν ((toFin ν).mass_ne_zero_iff.mp hpos.ne')]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ((hmass.comp
    (tendsto_add_atTop_nat N)).inv₀ (NNReal.coe_ne_zero.mpr hpos.ne'))).mul
    ((hchar u).comp (tendsto_add_atTop_nat N))

private lemma finiteMeasure_tendsto_setIntegral_complex_of_null_frontier
    {μs : ℕ → Measure (Euc d)} [∀ n, IsFiniteMeasure (μs n)] {ν : Measure (Euc d)}
    [IsFiniteMeasure ν] (htend : Tendsto (fun n ↦ toFin (μs n)) atTop (𝓝 (toFin ν)))
    {A : Set (Euc d)} (hAm : MeasurableSet A) (hA : ν (frontier A) = 0) (f : Euc d →ᵇ ℂ) :
    Tendsto (fun n ↦ ∫ x in A, f x ∂(μs n)) atTop (𝓝 (∫ x in A, f x ∂ν)) := by
  have hreal : ∀ φ : Euc d →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ x in A, φ x ∂(μs n)) atTop (𝓝 (∫ x in A, φ x ∂ν)) := fun φ ↦ by
    let g : Euc d →ᵇ ℝ := φ + BoundedContinuousFunction.const (Euc d) ‖φ‖
    have hbd : ∀ x, 0 ≤ g x ∧ g x ≤ 2 * ‖φ‖ := fun x ↦ by
      have := abs_le.mp (Real.norm_eq_abs _ ▸ φ.norm_coe_le_norm x)
      change 0 ≤ φ x + ‖φ‖ ∧ φ x + ‖φ‖ ≤ 2 * ‖φ‖; constructor <;> linarith
    let ρg : Measure (Euc d) → Measure (Euc d) := fun ρ ↦ ρ.withDensity (fun x ↦ .ofReal (g x))
    let _ : ∀ n, IsFiniteMeasure (ρg (μs n)) := fun _ ↦ isFiniteMeasure_withDensity_le (hbd · |>.2)
    let _ : IsFiniteMeasure (ρg ν) := isFiniteMeasure_withDensity_le (hbd · |>.2)
    have ht : Tendsto (fun n ↦ toFin (ρg (μs n))) atTop (𝓝 (toFin (ρg ν))) :=
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun ψ ↦ by
        have hmul : ∀ ρ : Measure (Euc d), ∫ x, ψ x ∂(ρg ρ) = ∫ x, (ψ * g) x ∂ρ := fun ρ ↦ by
          rw [integral_withDensity_ofReal _ g.continuous (hbd · |>.1)]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by
            change g x * ψ x = ψ x * g x; ring)
        simp_rw [coe_toFin, hmul]
        exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp htend _
    have hfr : (ρg ν) (frontier A) = 0 := by
      rw [withDensity_apply _ isClosed_frontier.measurableSet, Measure.restrict_eq_zero.mpr hA,
        lintegral_zero_measure]
    have hsub : ∀ (ρ : Measure (Euc d)) [IsFiniteMeasure ρ],
        ∫ x in A, φ x ∂ρ = (ρg ρ).real A - ‖φ‖ * ρ.real A := fun ρ _ ↦ by
      rw [measureReal_def, withDensity_apply _ hAm, ← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x ↦ (hbd x).1) g.continuous.aestronglyMeasurable, mul_comm ‖φ‖,
        ← smul_eq_mul, ← setIntegral_const,
        ← integral_sub (g.integrable _).restrict (integrable_const ‖φ‖).restrict]
      exact setIntegral_congr_fun hAm fun x _ ↦ by simp [g]
    simpa [measureReal_def, hsub] using
      ((ENNReal.tendsto_toReal (measure_ne_top _ A)).comp
        (FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto ht hfr)).sub
        (((ENNReal.tendsto_toReal (measure_ne_top _ A)).comp
          (FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto htend hA)).const_mul ‖φ‖)
  have hdec : ∀ (ρ : Measure (Euc d)) [IsFiniteMeasure ρ], ∫ x in A, f x ∂ρ =
      ((∫ x in A, (BoundedContinuousFunction.comp _ Complex.reCLM.lipschitzWith f) x ∂ρ : ℝ) : ℂ) +
      ((∫ x in A, (BoundedContinuousFunction.comp _ Complex.imCLM.lipschitzWith f) x ∂ρ : ℝ) : ℂ)
        * Complex.I := fun ρ _ ↦ by simpa using (integral_re_add_im (f.integrable _).restrict).symm
  simp_rw [hdec]; exact (Complex.continuous_ofReal.tendsto _ |>.comp (hreal _)).add
    ((Complex.continuous_ofReal.tendsto _ |>.comp (hreal _)).mul_const Complex.I)

/-- Portmanteau integral convergence on Borel continuity sets bounded away from $0$ for
sequences satisfying `TendstoVagueAwayFromZero`. -/
theorem TendstoVagueAwayFromZero.tendsto_setIntegral_complex
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (htend : TendstoVagueAwayFromZero μs ν) {ε : ℝ} (hε : 0 < ε)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hAsub : ∀ x ∈ A, ε ≤ ‖x‖) (hAfront : ν (frontier A) = 0)
    (f : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    Tendsto (fun n ↦ ∫ x in A, f x ∂(μs n)) atTop (𝓝 (∫ x in A, f x ∂ν)) := by
  have hab : ε / 3 < 2 * ε / 3 := by linarith
  let χ := radialCutoff_bcf (ε / 3) (2 * ε / 3) hab (d := d)
  let w : Euc d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (χ x)
  let _ : ∀ n, IsFiniteMeasure ((μs n).withDensity w) :=
    fun _ ↦ isFiniteMeasure_withDensity_le fun _ ↦ max_le zero_le_one (min_le_left _ _)
  let _ : IsFiniteMeasure (ν.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono fun x ↦ ?_).trans_lt (by
      rw [lintegral_indicator_one (meas_norm_ge (ε / 3))]
      exact hν.measure_norm_ge_lt_top (by positivity))
    by_cases hx : ε / 3 ≤ ‖x‖
    · rw [Set.indicator_of_mem (show x ∈ {y : Euc d | ε / 3 ≤ ‖y‖} from hx), Pi.one_apply]
      exact ENNReal.ofReal_le_one.mpr (max_le zero_le_one (min_le_left _ _))
    · rw [Set.indicator_of_notMem (show x ∉ {y : Euc d | ε / 3 ≤ ‖y‖} from hx)]
      dsimp only [w]; rw [radialCutoff_bcf_eq_zero hab (not_le.mp hx).le, ENNReal.ofReal_zero]⟩
  have hweak : Tendsto (fun n ↦ toFin ((μs n).withDensity w)) atTop
      (𝓝 (toFin (ν.withDensity w))) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ by
      have hmul : ∀ ρ : Measure (Euc d), ∫ x, g x ∂(ρ.withDensity w) = ∫ x, (χ * g) x ∂ρ :=
        fun ρ ↦ by
          rw [integral_withDensity_ofReal _ χ.continuous (fun _ ↦ le_max_left 0 _)]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
      simp_rw [coe_toFin, hmul]
      exact htend (χ * g) ⟨ε / 3, by positivity, fun x hx ↦ by
        change χ x * g x = 0; rw [radialCutoff_bcf_eq_zero hab hx.le, zero_mul]⟩
  have hfront' : (ν.withDensity w) (frontier A) = 0 := by
    rw [withDensity_apply _ isClosed_frontier.measurableSet, Measure.restrict_eq_zero.mpr hAfront,
      lintegral_zero_measure]
  have hid : ∀ ρ : Measure (Euc d), ∫ x in A, f x ∂(ρ.withDensity w) = ∫ x in A, f x ∂ρ :=
    fun ρ ↦ by
      have hae : w =ᵐ[ρ.restrict A] 1 := ae_restrict_of_forall_mem hAm fun x hx ↦ by
        dsimp only [w]; rw [Pi.one_apply, radialCutoff_bcf_eq_one hab (by linarith [hAsub x hx]),
          ENNReal.ofReal_one]
      rw [restrict_withDensity hAm, withDensity_congr_ae hae, withDensity_one]
  simpa [hid] using finiteMeasure_tendsto_setIntegral_complex_of_null_frontier hweak hAm hfront' f

/-- Portmanteau measure convergence on Borel continuity sets bounded away from $0$ for
sequences satisfying `TendstoVagueAwayFromZero`. -/
theorem TendstoVagueAwayFromZero.tendsto_measureReal
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (htend : TendstoVagueAwayFromZero μs ν) {ε : ℝ} (hε : 0 < ε)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hAsub : ∀ x ∈ A, ε ≤ ‖x‖) (hAfront : ν (frontier A) = 0) :
    Tendsto (fun n ↦ (μs n).real A) atTop (𝓝 (ν.real A)) := by
  have hνA : ν A < ⊤ :=
    (measure_mono fun _ hx ↦ hAsub _ hx).trans_lt (hν.measure_norm_ge_lt_top hε)
  simpa [Function.comp_def, measureReal_def, hνA.ne] using (Complex.continuous_re.tendsto _).comp
    (htend.tendsto_setIntegral_complex hν hε hAm hAsub hAfront 1)

/-- Sufficient criterion for `TendstoVagueAwayFromZero` from Portmanteau convergence on Borel
continuity sets bounded away from $0$. -/
theorem tendstoVagueAwayFromZero_of_forall_null_frontier
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hport : ∀ {ε : ℝ}, 0 < ε → ∀ {A : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet A → (∀ x ∈ A, ε ≤ ‖x‖) → ν (frontier A) = 0 →
      Tendsto (fun n ↦ (μs n).real A) atTop (𝓝 (ν.real A))) :
    TendstoVagueAwayFromZero μs ν := by
  intro f ⟨ε, hε, hf⟩
  obtain ⟨r, hr, hr_null⟩ := hν.exists_norm_sphere_eq_zero hε; have hrpos : 0 < r := hr.1
  let S : Set (Euc d) := {x | r ≤ ‖x‖}
  have hSc := isClosed_le (by fun_prop : Continuous fun _ : Euc d ↦ r) continuous_norm
  have hS_tend := hport hrpos hSc.measurableSet (fun _ hx ↦ hx)
    (measure_mono_null (frontier_norm_ge_subset r) hr_null)
  let _ : IsFiniteMeasure (ν.restrict S) := hν.isFiniteMeasure_restrict_norm_ge hrpos
  have hweak_r : Tendsto (fun n ↦ toFin ((μs n).restrict S)) atTop
      (𝓝 (toFin (ν.restrict S))) := by
    let φ : ℕ → Measure (Euc d) := fun n ↦ (μs n).restrict S; let ψ := ν.restrict S
    refine tendsto_finiteMeasure_of_tendsto_mass_normalize
      (by simpa [φ, ψ, Measure.restrict_apply_univ, measureReal_def] using hS_tend)
      fun {N} hpos hN hmass_nn ↦ ?_
    have hne : toFin ψ ≠ 0 := (toFin ψ).mass_ne_zero_iff.mp hpos.ne'
    refine tendsto_of_forall_isClosed_limsup_le' fun F hFc ↦
      limsup_measure_closed_le_of_forall_tendsto_measure (L := atTop)
        (μ := ((toFin ψ).normalize : Measure (Euc d)))
        (μs := fun k ↦ ((toFin (φ (k + N))).normalize : Measure (Euc d)))
        (fun {E} hEm hEfr ↦ ?_) F hFc
    have hEfr' : ψ (frontier E) = 0 := by
      rw [(toFin ψ).toMeasure_normalize_eq_of_ne_zero hne, Measure.coe_nnreal_smul_apply,
        mul_eq_zero] at hEfr
      exact hEfr.resolve_left (ENNReal.coe_ne_zero.mpr (inv_ne_zero hpos.ne'))
    have hfr_ES : frontier (E ∩ S) ⊆ (frontier E ∩ S) ∪ {x | ‖x‖ = r} :=
      (frontier_inter_subset E S).trans (Set.union_subset_union
        (fun _ hx ↦ ⟨hx.1, by simpa [hSc.closure_eq] using hx.2⟩)
        (Set.inter_subset_right.trans (frontier_norm_ge_subset r)))
    have hES_null : ν (frontier (E ∩ S)) = 0 := measure_mono_null hfr_ES
      (measure_union_null (by simpa [ψ, Measure.restrict_apply isClosed_frontier.measurableSet]
        using hEfr') hr_null)
    have hE_tend : Tendsto (fun n ↦ φ n E) atTop (𝓝 (ψ E)) := by
      have hrealE : Tendsto (fun n ↦ (φ n).real E) atTop (𝓝 (ψ.real E)) := by
        simpa [φ, ψ, measureReal_def, Measure.restrict_apply hEm] using
          hport hrpos (hEm.inter hSc.measurableSet) (fun _ hx ↦ hx.2) hES_null
      simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        ENNReal.tendsto_ofReal hrealE
    have hmul := ENNReal.Tendsto.mul ((ENNReal.continuous_coe.tendsto _).comp
      ((hmass_nn.comp (tendsto_add_atTop_nat N)).inv₀ hpos.ne'))
      (Or.inr (measure_ne_top ψ E)) (hE_tend.comp (tendsto_add_atTop_nat N))
      (Or.inr ENNReal.coe_ne_top)
    rw [(toFin ψ).toMeasure_normalize_eq_of_ne_zero hne, Measure.coe_nnreal_smul_apply, coe_toFin]
    refine hmul.congr fun k ↦ ?_
    rw [(toFin (φ (k + N))).toMeasure_normalize_eq_of_ne_zero
      ((toFin (φ (k + N))).mass_ne_zero_iff.mp (hN k)), Measure.coe_nnreal_smul_apply, coe_toFin]
    rfl
  have hfin : ∀ (ρ : Measure (Euc d)), ∫ x, f x ∂(ρ.restrict S) = ∫ x, f x ∂ρ := fun ρ ↦ by
    rw [← integral_indicator hSc.measurableSet]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hf x ((not_le.mp (show ¬ r ≤ ‖x‖ from hx)).trans hr.2)]
  simpa [hfin] using FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak_r f

/-- Portmanteau characterization of `TendstoVagueAwayFromZero` via Borel continuity sets
bounded away from $0$. -/
theorem tendstoVagueAwayFromZero_iff_forall_null_frontier
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν) :
    TendstoVagueAwayFromZero μs ν ↔
      ∀ {ε : ℝ}, 0 < ε → ∀ {A : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet A → (∀ x ∈ A, ε ≤ ‖x‖) → ν (frontier A) = 0 →
        Tendsto (fun n ↦ (μs n).real A) atTop (𝓝 (ν.real A)) :=
  ⟨fun h _ hε _ hAm hAsub hAfront ↦ h.tendsto_measureReal hν hε hAm hAsub hAfront,
    fun h ↦ tendstoVagueAwayFromZero_of_forall_null_frontier hν h⟩

/-- Sufficient criterion for `TendstoVagueAwayFromZero` from pointwise characteristic-function
convergence of weighted finite measures (possibly allowing an atom of mass `a` at `0` in the
limit). -/
theorem tendstoVagueAwayFromZero_of_tendsto_weighted_charFun
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hwc : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hwC : ∃ C, ∀ x, w x ≤ C)
    (hwpos : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ x, ε ≤ ‖x‖ → δ ≤ w x) (a : ℝ)
    [IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (w x))]
    (hchar : ∀ u, Tendsto (fun n ↦ charFun ((μs n).withDensity fun x ↦ ENNReal.ofReal (w x)) u)
      atTop (𝓝 (charFun (ENNReal.ofReal a • Measure.dirac 0 +
        ν.withDensity fun x ↦ ENNReal.ofReal (w x)) u))) :
    TendstoVagueAwayFromZero μs ν := by
  let _ : ∀ n, IsFiniteMeasure ((μs n).withDensity fun x ↦ ENNReal.ofReal (w x)) :=
    fun _ ↦ isFiniteMeasure_withDensity_le hwC.choose_spec
  let _ : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (0 : Euc d)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hweak := tendsto_finiteMeasure_of_tendsto_charFun hchar
  intro f ⟨ε, hε, hf⟩; obtain ⟨δ, hδ, hδw⟩ := hwpos (ε := ε / 2) (by positivity)
  let gFun : Euc d → ℝ := fun x ↦ if ‖x‖ ≤ ε / 2 then 0 else f x / w x
  have hg_cont : Continuous gFun := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : ‖x‖ < ε
    · exact (continuousOn_const.congr fun y hy ↦ by
        dsimp only [gFun]; split_ifs
        · rfl
        · simp [hf y (Set.mem_ofPred_eq.mp hy)]).continuousAt
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)
    · exact (((f.continuous.continuousOn (s := {y : Euc d | ε / 2 < ‖y‖})).div hwc.continuousOn
        fun y hy ↦ (hδ.trans_le (hδw y (Set.mem_ofPred_eq.mp hy).le)).ne').congr fun y hy ↦ by
        dsimp only [gFun]; rw [ite_eq_right_iff.mpr fun h ↦
          (not_le.mpr (Set.mem_ofPred_eq.mp hy) h).elim]; rfl).continuousAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (lt_of_lt_of_le (half_lt_self hε) (not_lt.mp hx)))
  let g : Euc d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨gFun, hg_cont⟩ (2 * (‖f‖ / δ))
    fun x y ↦ by
      have hbd : ∀ z, |gFun z| ≤ ‖f‖ / δ := fun z ↦ by
        dsimp only [gFun]; split_ifs with hz
        · rw [abs_zero]; positivity
        · rw [abs_div, abs_of_pos (hδ.trans_le (hδw z (not_le.mp hz).le))]
          exact div_le_div₀ (norm_nonneg _) (f.norm_coe_le_norm z) hδ (hδw z (not_le.mp hz).le)
      rw [Real.dist_eq]; dsimp only [ContinuousMap.coe_mk]
      exact (abs_sub _ _).trans (by linarith [hbd x, hbd y])
  have hm_w : ∀ ρ : Measure (Euc d),
      ∫ x, g x ∂(ρ.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, f x ∂ρ := fun ρ ↦ by
    rw [integral_withDensity_ofReal _ hwc hw0]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change w x * gFun x = f x; dsimp only [gFun]; split_ifs with hx
    · rw [mul_zero, hf x (by linarith)]
    · exact mul_div_cancel₀ _ (hδ.trans_le (hδw x (not_le.mp hx).le)).ne'
  have hm_0 : ∫ x, g x ∂(ENNReal.ofReal a • Measure.dirac (0 : Euc d) +
      ν.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, f x ∂ν := by
    have := hν.sigmaFinite
    have hg0 : g 0 = 0 := by change gFun 0 = 0; simp [gFun, (by positivity : (0 : ℝ) ≤ ε / 2)]
    rw [integral_add_measure (g.integrable _) (g.integrable _), integral_smul_measure,
      integral_dirac, hg0, smul_zero, zero_add, hm_w ν]
  simpa [coe_toFin, hm_w (μs _), hm_0] using
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak g

/-- Sufficient criterion for `TendstoVagueAwayFromZero` from weak convergence of finite measures
weighted by a bounded continuous function positive away from $0$. -/
theorem tendstoVagueAwayFromZero_of_tendsto_weighted
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μs n)]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hwc : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hwC : ∃ C, ∀ x, w x ≤ C)
    (hwpos : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ x, ε ≤ ‖x‖ → δ ≤ w x)
    [IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (w x))]
    (htend : ∀ f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂((μs n).withDensity fun x ↦ ENNReal.ofReal (w x))) atTop
        (𝓝 (∫ x, f x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (w x))))) :
    TendstoVagueAwayFromZero μs ν := by
  let _ : ∀ n, IsFiniteMeasure ((μs n).withDensity fun x ↦ ENNReal.ofReal (w x)) :=
    fun _ ↦ isFiniteMeasure_withDensity_le hwC.choose_spec
  have hweak : Tendsto (fun n ↦ toFin ((μs n).withDensity fun x ↦ ENNReal.ofReal (w x))) atTop
      (𝓝 (toFin (ν.withDensity fun x ↦ ENNReal.ofReal (w x)))) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr htend
  refine tendstoVagueAwayFromZero_of_tendsto_weighted_charFun hν hwc hw0 hwC hwpos 0 fun u ↦ ?_
  have h0 : ENNReal.ofReal (0 : ℝ) • Measure.dirac (0 : Euc d) +
      ν.withDensity (fun x ↦ ENNReal.ofReal (w x)) =
      ν.withDensity fun x ↦ ENNReal.ofReal (w x) := by simp
  rw [h0]; simpa [← charFun_eq_integral_innerProbChar] using
    (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hweak (innerProbChar u)

end VagueAwayFromZero

end ProbabilityTheory
