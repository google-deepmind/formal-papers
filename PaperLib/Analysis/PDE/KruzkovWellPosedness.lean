module

public import PaperLib.Analysis.PDE.KruzkovApproximation
public import PaperLib.Analysis.PDE.KruzkovUniqueness

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Kružkov Global Existence and Well-Posedness for One-Dimensional Scalar Conservation Laws

Establishes global existence and almost-everywhere uniqueness of boundary Kružkov entropy
solutions (`ScalarConservation.IsBoundaryEntropySolution`) for one-dimensional scalar conservation
laws $\partial_t u + \partial_x (f(u)) = 0$ on $(0, \infty) \times \mathbb{R}$ with locally
Lipschitz flux $f : \mathbb{R} \to \mathbb{R}$ and bounded initial datum
$u_0 \in L^\infty(\mathbb{R})$, together with the equivalence between weak Cauchy solutions and
boundary entropy solutions for constant fluxes, proved entirely under standard Lean axioms.

## Main declarations

* `ScalarConservation.exists_isBoundaryEntropySolution_of_locallyLipschitz`: global existence of a
  Borel-measurable boundary Kružkov entropy solution bounded by $\|u_0\|_{L^\infty(\mathbb{R})}$.
* `ScalarConservation.existsUnique_isBoundaryEntropySolution_of_locallyLipschitz`: global existence
  and almost-everywhere uniqueness of boundary Kružkov entropy solutions.
* `ScalarConservation.isBoundaryEntropySolution_of_isWeakCauchySolution_zeroFlux`: every weak
  Cauchy solution for a constant flux $f \equiv c$ is a boundary Kružkov entropy solution.

## References

* Fabio Ancona, Mohamed Bentaibi, Francesco Rossi, *On the continuum limit of the
  Follow-the-Leader model and its stability*, arXiv:2403.11526 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ScalarConservation

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: Analytic and Measure-Theoretic Preliminaries -/

section SharedHelpers

private lemma contDiff_one_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ 1 g := hg.of_le (by simp)

private lemma deriv_snd_eq_fderiv_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := by
  have harg : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 := by
    simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk (hasFDerivAt_id p.2)).hasDerivAt
  exact ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 harg).deriv

private lemma continuous_deriv_t_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
    fun p ↦ fderiv ℝ φ p (1, 0) from funext (deriv_fst_eq_fderiv h1)]; fun_prop

private lemma continuous_deriv_x_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) =
    fun p ↦ fderiv ℝ φ p (0, 1) from funext (deriv_snd_eq_fderiv_real h1)]; fun_prop

private lemma hasCompactSupport_deriv_t_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun p hp ↦
    Classical.byContradiction fun hnt ↦ hp (by
      change deriv (fun s ↦ φ (s, p.2)) p.1 = 0
      rw [deriv_fst_eq_fderiv h1 p, fderiv_eq_zero_of_notMem_tsupport hnt]; simp)

private lemma hasCompactSupport_deriv_x_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun p hp ↦
    Classical.byContradiction fun hnt ↦ hp (by
      change deriv (fun y ↦ φ (p.1, y)) p.2 = 0
      rw [deriv_snd_eq_fderiv_real h1 p, fderiv_eq_zero_of_notMem_tsupport hnt]; simp)

private lemma ae_abs_le_toReal_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g ∞ μ) : ∀ᵐ x ∂μ, |g x| ≤ (eLpNorm g ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  have h1 : ‖g x‖ₑ ≤ eLpNorm g ∞ μ := by rwa [eLpNorm_exponent_top hg.aestronglyMeasurable]
  simpa [Real.norm_eq_abs, toReal_eNorm] using ENNReal.toReal_mono hg.eLpNorm_lt_top.ne h1

private lemma clampIcc_lipschitzWith {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc (-B) B)) :
    LipschitzWith L (fun r : ℝ ↦ f (max (-B) (min B r))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hcl : ∀ r, max (-B) (min B r) ∈ Icc (-B) B :=
    fun r ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hlip : dist (max (-B) (min B x)) (max (-B) (min B y)) ≤ dist x y := by
    simpa using ((LipschitzWith.id.const_min B).const_max (-B)).dist_le_mul x y
  exact (hf.dist_le_mul _ (hcl x) _ (hcl y)).trans
    (mul_le_mul_of_nonneg_left hlip (NNReal.coe_nonneg L))

private lemma measurePreserving_sub_left_prod (p : ℝ × ℝ) :
    MeasurePreserving (fun q : ℝ × ℝ ↦ p - q) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (volume.measurePreserving_sub_left p.1).prod (volume.measurePreserving_sub_left p.2)

private lemma integrable_comp_sub_left_prod {g : ℝ × ℝ → ℝ} (hg : Integrable g volume)
    (p : ℝ × ℝ) : Integrable (fun q : ℝ × ℝ ↦ g (p - q)) volume :=
  ((measurePreserving_sub_left_prod p).integrable_comp_emb
    (MeasurableEquiv.subLeft p).measurableEmbedding).mpr hg

private lemma quasiMeasurePreserving_sub_prod {s : Set (ℝ × ℝ)} :
    QuasiMeasurePreserving (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ pr.1 - pr.2)
      ((volume.restrict s).prod volume) volume := by
  have hmp : MeasurePreserving (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ (pr.1, pr.1 - pr.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product continuous_sub.measurable
      (Filter.Eventually.of_forall fun p ↦ (measurePreserving_sub_left_prod p).map_eq)
  exact (Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving).mono_left
    (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous

private lemma ae_abs_indicator_le {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    {v : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hvb : ∀ᵐ p ∂volume.restrict D, |v p| ≤ B) :
    ∀ᵐ p ∂volume, |D.indicator v p| ≤ B := by
  rw [ae_iff]
  have hsub : {p | ¬ |D.indicator v p| ≤ B} ⊆ {p | ¬ |v p| ≤ B} ∩ D := fun p hp ↦ by
    by_cases hpD : p ∈ D
    · exact ⟨by simpa [indicator_of_mem hpD] using hp, hpD⟩
    · exfalso; apply hp; simp [indicator_of_notMem hpD, hB]
  exact measure_mono_null hsub (by rw [← Measure.restrict_apply' hD]; exact ae_iff.mp hvb)

private lemma integrableOn_mul_bdd_cs {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {s : Set X} {C : ℝ} (hC : 0 ≤ C) {g φ : X → ℝ}
    (hg : AEStronglyMeasurable g (μ.restrict s)) (hgb : ∀ᵐ x ∂μ.restrict s, |g x| ≤ C)
    (hφ : Continuous φ) (hcs : HasCompactSupport φ) :
    IntegrableOn (fun x ↦ g x * φ x) s μ := by
  obtain ⟨M, hM⟩ := hcs.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.mono' (((integrableOn_const (C := C * max M 0)
      hcs.isCompact.measure_lt_top.ne).integrable_indicator
    (isClosed_tsupport φ).measurableSet).integrableOn) (hg.mul hφ.aestronglyMeasurable) ?_
  filter_upwards [hgb] with x hx
  by_cases hxt : x ∈ tsupport φ
  · rw [indicator_of_mem hxt, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hx ((by simpa [Real.norm_eq_abs] using hM x hxt : |φ x| ≤ M).trans
      (le_max_left _ _)) (abs_nonneg _) hC
  · rw [indicator_of_notMem hxt, eq_zero_of_notMem_tsupport hxt, mul_zero, norm_zero]

private lemma prod_mollifier_integrable_and_integral {ρ κ : ℝ → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ) (hρ_one : ∫ t : ℝ, ρ t = 1)
    (hκ_cd : ContDiff ℝ ∞ κ) (hκ_cs : HasCompactSupport κ) (hκ_one : ∫ x : ℝ, κ x = 1) :
    Integrable (fun r : ℝ × ℝ ↦ ρ r.1 * κ r.2) volume ∧ ∫ r : ℝ × ℝ, ρ r.1 * κ r.2 = 1 :=
  ⟨by rw [Measure.volume_eq_prod]; exact (hρ_cd.continuous.integrable_of_hasCompactSupport
        hρ_cs).mul_prod (hκ_cd.continuous.integrable_of_hasCompactSupport hκ_cs),
   by rw [Measure.volume_eq_prod, integral_prod_mul, hρ_one, hκ_one, mul_one]⟩

private lemma ae_eq_of_eqOn_boxes {u v : ℝ → ℝ → ℝ}
    (hu_m : AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)))
    (hv_m : AEStronglyMeasurable (Function.uncurry v) (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)))
    {B : ℝ} (hub : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |u p.1 p.2| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |v p.1 p.2| ≤ B)
    (hbox : ∀ a b R : ℝ, 0 < a → a < b → 0 < R →
      ∫ p in Icc a b ×ˢ Icc (-R) R, |u p.1 p.2 - v p.1 p.2| = 0) :
    Function.uncurry u =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry v := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  let Q : ℕ → Set (ℝ × ℝ) := fun n ↦
    Icc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 1) ×ˢ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hQ_ae : ∀ n, Function.uncurry u =ᵐ[volume.restrict (Q n)] Function.uncurry v := fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsub : Q n ⊆ D := fun p hp ↦ ⟨lt_of_lt_of_le (by positivity) hp.1.1, trivial⟩
    have hint : IntegrableOn (fun p ↦ |u p.1 p.2 - v p.1 p.2|) (Q n) volume :=
      Integrable.mono' (integrableOn_const (C := 2 * B)
          (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
        ((hu_m.sub hv_m).norm.mono_set hsub) (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hub,
            ae_restrict_of_ae_restrict_of_subset hsub hvb] with p hp hq
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          have h := abs_sub_le (u p.1 p.2) 0 (v p.1 p.2)
          rw [sub_zero, zero_sub, abs_neg] at h; linarith)
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
      abs_nonneg _) hint).mp (hbox _ _ _ (by positivity)
      (by
        have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        linarith)
      (by positivity))
    filter_upwards [hz] with p hp; exact sub_eq_zero.mp (abs_eq_zero.mp hp)
  have hcov : D = ⋃ n : ℕ, Q n := by
    ext ⟨t, x⟩; simp only [D, Q, mem_prod, mem_Ioi, mem_univ, and_true, mem_iUnion, mem_Icc]
    refine ⟨fun ht ↦ ?_, fun ⟨n, h1, _⟩ ↦ lt_of_lt_of_le (by positivity) h1.1⟩
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / t); obtain ⟨n₂, hn₂⟩ := exists_nat_ge (max t |x|)
    refine ⟨max n₁ n₂, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < (n₁ : ℝ) * t := (div_lt_iff₀ ht).mp hn₁
      have h2 : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
      nlinarith
    · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith [(le_max_left t |x|).trans hn₂]
    · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith [(neg_abs_le x), (le_max_right t |x|).trans hn₂]
    · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith [(le_abs_self x), (le_max_right t |x|).trans hn₂]
  change ∀ᵐ p ∂volume.restrict D, u p.1 p.2 = v p.1 p.2
  rw [hcov, ae_restrict_iUnion_iff]; exact hQ_ae

end SharedHelpers

/-! ### Section 2: Global Existence and Well-Posedness for Locally Lipschitz Fluxes -/

section GlobalExistence

private lemma tendsto_zpow_two_neg_nat :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ ↦ ((1 : ℝ) / 2) ^ m :=
    funext fun m ↦ by simp [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

private lemma toReal_iInf_iSup_ofReal_eq_of_tendsto_nat {a : ℕ → ℝ} {y : ℝ}
    (hy : 0 ≤ y) (hlim : Tendsto a atTop (𝓝 y)) :
    (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n))).toReal = y := by
  have hle : ∀ ε > 0, (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n))).toReal ≤ y + ε := by
    intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    have hsup : ⨆ i : ℕ, ENNReal.ofReal (a (i + N)) ≤ ENNReal.ofReal (y + ε) :=
      iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (by
        have h := hN (i + N) (Nat.le_add_left N i); rw [Real.dist_eq, abs_lt] at h; linarith)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((iInf_le (fun n : ℕ ↦ ⨆ i : ℕ, ENNReal.ofReal (a (i + n))) N).trans hsup)).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  have hlt_top : (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n))) ≠ (∞ : ℝ≥0∞) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    have hsup : ⨆ i : ℕ, ENNReal.ofReal (a (i + N)) ≤ ENNReal.ofReal (y + 1) :=
      iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (by
        have h := hN (i + N) (Nat.le_add_left N i); rw [Real.dist_eq, abs_lt] at h; linarith)
    exact (((iInf_le (fun n : ℕ ↦ ⨆ i : ℕ, ENNReal.ofReal (a (i + n))) N).trans hsup).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hge : ∀ ε > 0, y - ε ≤ (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n))).toReal := by
    intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    have hinf : ENNReal.ofReal (y - ε) ≤ ⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n)) :=
      le_iInf fun n ↦ (ENNReal.ofReal_le_ofReal (by
        have h := hN (N + n) (Nat.le_add_right N n)
        rw [Real.dist_eq, abs_lt] at h; linarith)).trans
        (le_iSup (fun i : ℕ ↦ ENNReal.ofReal (a (i + n))) N)
    by_cases hye : 0 ≤ y - ε
    · exact (ENNReal.toReal_ofReal hye).symm.trans_le (ENNReal.toReal_mono hlt_top hinf)
    · linarith [ENNReal.toReal_nonneg (a := ⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n)))]
  exact le_antisymm (le_of_forall_pos_le_add hle)
    (le_of_forall_pos_le_add fun ε hε ↦ by linarith [hge ε hε])

/-- Mollified Lipschitz compactly supported approximation on $[-R, R]$ of an $L^\infty(\mathbb{R})$
initial datum. -/
private lemma exists_mollified_approx_1d {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let B := (eLpNorm u₀ ∞ volume).toReal
    ∃ (g₀ : ℝ → ℝ) (Lg : ℝ≥0),
      LipschitzWith Lg g₀ ∧ HasCompactSupport g₀ ∧ (∀ x, |g₀ x| ≤ B) ∧
        ∫ x in Icc (-R) R, |g₀ x - u₀ x| ≤ ε := by
  intro B
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let R₁ : ℝ := max R 0 + 1
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; positivity
  let g_raw : ℝ → ℝ := fun x ↦ max (-B) (min B (hu₀.aestronglyMeasurable.mk u₀ x))
  have hg_raw_meas : Measurable g_raw :=
    measurable_const.max
      (measurable_const.min hu₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
  have hg_raw_bdd : ∀ x, |g_raw x| ≤ B :=
    fun _ ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg_raw_ae : g_raw =ᵐ[volume] u₀ := by
    filter_upwards [ae_abs_le_toReal_eLpNorm hu₀, hu₀.aestronglyMeasurable.ae_eq_mk] with x hxb hxeq
    have hmk : |hu₀.aestronglyMeasurable.mk u₀ x| ≤ B := hxeq ▸ hxb
    dsimp only [g_raw]
    rw [min_eq_right (abs_le.mp hmk).2, max_eq_right (abs_le.mp hmk).1, ← hxeq]
  let g : ℝ → ℝ := (Icc (-R₁) R₁).indicator g_raw
  have hg_meas : Measurable g := hg_raw_meas.indicator measurableSet_Icc
  have hg_bdd : ∀ x, |g x| ≤ B := fun x ↦ by
    dsimp only [g]; by_cases hx : x ∈ Icc (-R₁) R₁
    · rw [indicator_of_mem hx]; exact hg_raw_bdd x
    · rw [indicator_of_notMem hx, abs_zero]; exact hB
  have hg_int : Integrable g volume :=
    (show IntegrableOn g_raw (Icc (-R₁) R₁) volume from
      Integrable.mono' (integrableOn_const (C := B) isCompact_Icc.measure_lt_top.ne)
        hg_raw_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using hg_raw_bdd x)).integrable_indicator measurableSet_Icc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_integral_norm_comp_sub hg_int) ε hε
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
  have hr_ltδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hr_le1 : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_ts, hρ_one⟩ := exists_unit_mollifier (E := ℝ) hr_pos
  have hρ1 := contDiff_one_of_infty hρ_cd
  have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
  obtain ⟨M_ρ0, hM_ρ0⟩ := hρ_cs.isCompact.exists_bound_of_continuousOn hρ_cd.continuous.continuousOn
  let M_ρ : ℝ := max M_ρ0 0
  have hM_ρ_nn : 0 ≤ M_ρ := le_max_right _ _
  have hρ_bdd : ∀ y, |ρ y| ≤ M_ρ := fun y ↦ by
    by_cases hy : y ∈ tsupport ρ
    · exact (show |ρ y| ≤ M_ρ0 by simpa [Real.norm_eq_abs] using hM_ρ0 y hy).trans (le_max_left _ _)
    · rw [eq_zero_of_notMem_tsupport hy, abs_zero]; exact hM_ρ_nn
  obtain ⟨C_ρ0, hC_ρ0⟩ := hρ_cs.deriv.isCompact.exists_bound_of_continuousOn
    (hρ1.continuous_deriv le_rfl).continuousOn
  let C_ρ : ℝ := max C_ρ0 0
  have hC_ρ_nn : 0 ≤ C_ρ := le_max_right _ _
  have hρ_lip : ∀ a b, |ρ a - ρ b| ≤ C_ρ * |a - b| := fun a b ↦ by
    have hd_le : ∀ z : ℝ, ‖deriv ρ z‖ ≤ C_ρ := fun z ↦ by
      by_cases hz : z ∈ tsupport (deriv ρ)
      · exact (hC_ρ0 z hz).trans (le_max_left _ _)
      · rw [eq_zero_of_notMem_tsupport hz, norm_zero]; exact hC_ρ_nn
    simpa [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ (hρ1.differentiable one_ne_zero).differentiableAt) (fun z _ ↦ hd_le z)
        trivial trivial
  let g₀ : ℝ → ℝ := fun x ↦ ∫ y, ρ y * g (x - y)
  have hg₀_eq_z : ∀ x, g₀ x = ∫ z, ρ (x - z) * g z := fun x ↦ by
    simpa [g₀, sub_sub_cancel] using
      integral_sub_left_eq_self (μ := volume) (fun z ↦ ρ (x - z) * g z) x
  have hint_z : ∀ x, Integrable (fun z ↦ ρ (x - z) * g z) volume := fun x ↦
    Integrable.mono' (hg_int.norm.const_mul M_ρ)
      (((hρ_cd.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
        hg_meas).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hρ_bdd (x - z)) (norm_nonneg _))
  let L_real : ℝ := C_ρ * ∫ z, |g z|
  have hL_nn : 0 ≤ L_real := mul_nonneg hC_ρ_nn (integral_nonneg fun _ ↦ abs_nonneg _)
  let Lg : ℝ≥0 := Real.toNNReal L_real
  have hg₀_lip : LipschitzWith Lg g₀ := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, hg₀_eq_z x₁, hg₀_eq_z x₂,
      ← integral_sub (hint_z x₁) (hint_z x₂)]
    have hsub : (fun z ↦ ρ (x₁ - z) * g z - ρ (x₂ - z) * g z) =
        fun z ↦ (ρ (x₁ - z) - ρ (x₂ - z)) * g z := funext fun _ ↦ by ring
    rw [hsub]
    calc |∫ z, (ρ (x₁ - z) - ρ (x₂ - z)) * g z|
        ≤ ∫ z, |(ρ (x₁ - z) - ρ (x₂ - z)) * g z| := abs_integral_le_integral_abs
      _ ≤ ∫ z, (C_ρ * |x₁ - x₂|) * |g z| := by
          refine integral_mono (((hint_z x₁).sub (hint_z x₂)).congr
            (Filter.Eventually.of_forall fun z ↦ by dsimp only [Pi.sub_apply]; ring)).abs
            (hg_int.abs.const_mul _) fun z ↦ ?_
          rw [abs_mul]; have h1 := hρ_lip (x₁ - z) (x₂ - z); rw [sub_sub_sub_cancel_right] at h1
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (Lg : ℝ) * |x₁ - x₂| := by
          rw [integral_const_mul, Real.coe_toNNReal L_real hL_nn]; dsimp only [L_real]; ring
  have hg₀_cs : HasCompactSupport g₀ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -R₁ - 1) (b := R₁ + 1)) fun x hx ↦ ?_
    by_contra hnot; apply hx
    have hz : ∀ y, ρ y * g (x - y) = 0 := fun y ↦ by
      by_cases hy : y ∈ tsupport ρ
      · have hyb := hρ_ts hy; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hyb
        have hxy : x - y ∉ Icc (-R₁) R₁ := fun hm ↦ hnot ⟨by linarith [(abs_le.mp hyb).1, hm.1],
          by linarith [(abs_le.mp hyb).2, hm.2]⟩
        simp [g, indicator_of_notMem hxy]
      · simp [eq_zero_of_notMem_tsupport hy]
    dsimp only [g₀]; simp [hz]
  have hg₀_bdd : ∀ x, |g₀ x| ≤ B := fun x ↦ by
    have hint_y : Integrable (fun y ↦ ρ y * g (x - y)) volume :=
      Integrable.mono' (hρ_int.mul_const B)
        ((hρ_cd.continuous.measurable.mul
          (hg_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
          exact mul_le_mul_of_nonneg_left (hg_bdd (x - y)) (hρ_nn y))
    calc |∫ y, ρ y * g (x - y)| ≤ ∫ y, |ρ y * g (x - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, ρ y * B := integral_mono hint_y.abs (hρ_int.mul_const B) fun y ↦ by
          rw [abs_mul, abs_of_nonneg (hρ_nn y)]
          exact mul_le_mul_of_nonneg_left (hg_bdd (x - y)) (hρ_nn y)
      _ = B := by rw [integral_mul_const, hρ_one, one_mul]
  have hg₀_l1 : ∫ x in Icc (-R) R, |g₀ x - u₀ x| ≤ ε := by
    by_cases hR_nn : 0 ≤ R
    · let S : Set ℝ := Icc (-R) R
      let Q : Set ℝ := Metric.closedBall 0 r
      have hS_lt : volume S < (∞ : ℝ≥0∞) := isCompact_Icc.measure_lt_top
      have hQ_lt : volume Q < (∞ : ℝ≥0∞) :=
        (ProperSpace.isCompact_closedBall (0 : ℝ) r).measure_lt_top
      have hgu_ae : (fun x ↦ |g₀ x - u₀ x|) =ᵐ[volume.restrict S] fun x ↦ |g₀ x - g x| := by
        filter_upwards [ae_restrict_of_ae hg_raw_ae,
          ae_restrict_mem measurableSet_Icc] with x hxg hxs
        have hxs1 : x ∈ Icc (-R₁) R₁ :=
          ⟨by dsimp only [R₁]; linarith [hxs.1, le_max_left R 0],
            by dsimp only [R₁]; linarith [hxs.2, le_max_left R 0]⟩
        rw [show g x = g_raw x from indicator_of_mem hxs1 g_raw, hxg]
      rw [integral_congr_ae hgu_ae]
      have hρ_Q : ∫ y in Q, ρ y = 1 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy ↦ eq_zero_of_notMem_tsupport fun hm ↦ hy (hρ_ts hm)), hρ_one]
      have hpt : ∀ x, |g₀ x - g x| ≤ ∫ y in Q, ρ y * |g (x - y) - g x| := fun x ↦ by
        have hg₀_Q : g₀ x = ∫ y in Q, ρ y * g (x - y) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            rw [eq_zero_of_notMem_tsupport fun hm ↦ hy (hρ_ts hm), zero_mul]]
        have h1_int : IntegrableOn (fun y ↦ ρ y * g (x - y)) Q volume :=
          Integrable.mono' (integrableOn_const (C := M_ρ * B) hQ_lt.ne)
            ((hρ_cd.continuous.measurable.mul
              (hg_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hρ_bdd y) (hg_bdd (x - y)) (abs_nonneg _) hM_ρ_nn)
        have hgx : g x = ∫ y in Q, ρ y * g x := by rw [integral_mul_const, hρ_Q, one_mul]
        have hsub : g₀ x - g x = ∫ y in Q, ρ y * (g (x - y) - g x) := by
          conv_lhs => rw [hg₀_Q, hgx]
          rw [← integral_sub h1_int (hρ_int.mul_const (g x)).integrableOn]
          exact setIntegral_congr_fun measurableSet_closedBall fun _ _ ↦ by ring
        rw [hsub]
        exact abs_integral_le_integral_abs.trans_eq
          (setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg (hρ_nn y)])
      have hprod_int : Integrable (Function.uncurry fun x y ↦ ρ y * |g (x - y) - g x|)
          ((volume.restrict S).prod (volume.restrict Q)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        have hSQ_lt : volume (S ×ˢ Q) < (∞ : ℝ≥0∞) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top hS_lt hQ_lt
        refine Integrable.mono' (integrableOn_const (C := M_ρ * (2 * B)) hSQ_lt.ne)
          ((hρ_cd.continuous.measurable.comp measurable_snd).mul
            (continuous_abs.measurable.comp
              ((hg_meas.comp (measurable_fst.sub measurable_snd)).sub
                (hg_meas.comp measurable_fst)))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul, abs_abs]
        have h := abs_sub_le (g (p.1 - p.2)) 0 (g p.1); rw [sub_zero, zero_sub, abs_neg] at h
        exact mul_le_mul (hρ_bdd p.2) (by linarith [hg_bdd (p.1 - p.2), hg_bdd p.1])
          (abs_nonneg _) hM_ρ_nn
      have hS_int : IntegrableOn (fun x ↦ |g₀ x - g x|) S volume :=
        Integrable.mono' (integrableOn_const (C := 2 * B) hS_lt.ne)
          (continuous_abs.measurable.comp
            (hg₀_lip.continuous.measurable.sub hg_meas)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            have h := abs_sub_le (g₀ x) 0 (g x); rw [sub_zero, zero_sub, abs_neg] at h
            linarith [hg₀_bdd x, hg_bdd x])
      calc ∫ x in S, |g₀ x - g x|
          ≤ ∫ x in S, ∫ y in Q, ρ y * |g (x - y) - g x| :=
            setIntegral_mono hS_int hprod_int.integral_prod_left hpt
        _ = ∫ y in Q, ∫ x in S, ρ y * |g (x - y) - g x| := integral_integral_swap hprod_int
        _ ≤ ∫ y in Q, ρ y * ε := by
            refine setIntegral_mono_on hprod_int.integral_prod_right
              (hρ_int.mul_const ε).integrableOn measurableSet_closedBall fun y hy ↦ ?_
            rw [integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
            have hint_y : Integrable (fun a ↦ |g (a - y) - g a|) volume := by
              simpa only [Pi.sub_apply] using ((hg_int.comp_sub_right y).sub hg_int).abs
            have h1 := setIntegral_le_integral (s := S) hint_y
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            have h2 := hδ (by rw [Metric.mem_closedBall] at hy; exact hy.trans_lt hr_ltδ)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h2
            exact h1.trans (by simpa only [Real.norm_eq_abs] using h2.le)
        _ = ε := by rw [integral_mul_const, hρ_Q, one_mul]
    · rw [Icc_eq_empty (by linarith), setIntegral_empty]; exact hε.le
  exact ⟨g₀, Lg, hg₀_lip, hg₀_cs, hg₀_bdd, hg₀_l1⟩

/-- **Global existence of boundary Kružkov entropy solutions**: for any locally Lipschitz scalar
flux $f : \mathbb{R} \to \mathbb{R}$ and bounded initial datum $u_0 \in L^\infty(\mathbb{R})$,
there exists a Borel-measurable boundary Kružkov entropy solution $u$ bounded by
$\|u_0\|_{L^\infty(\mathbb{R})}$ on $[0, \infty) \times \mathbb{R}$. -/
theorem exists_isBoundaryEntropySolution_of_locallyLipschitz {f : ℝ → ℝ}
    (hf : LocallyLipschitz f) {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) :
    ∃ u : ℝ → ℝ → ℝ,
      IsBoundaryEntropySolution f u₀ u ∧
      Measurable (Function.uncurry u) ∧
      ∀ t ≥ 0, ∀ x : ℝ, |u t x| ≤ (eLpNorm u₀ ∞ volume).toReal := by
  let B : ℝ := (eLpNorm u₀ ∞ volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  obtain ⟨L, hLip_on⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := -(B + 1)) (b := B + 1))
  let fc : ℝ → ℝ := fun r ↦ f (max (-(B + 1)) (min (B + 1) r))
  have hfc_lip : LipschitzWith L fc := clampIcc_lipschitzWith (by linarith) hLip_on
  have hfc_eq : EqOn fc f (Icc (-B) B) := fun r hr ↦ by
    dsimp only [fc]
    rw [min_eq_right (by linarith [hr.2]), max_eq_right (by linarith [hr.1])]
  obtain ⟨M_fc0, hM_fc0⟩ :=
    (isCompact_Icc (a := -(B + 1)) (b := B + 1)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
  let M_fc : ℝ := max M_fc0 0
  have hM_fc : 0 ≤ M_fc := le_max_right _ _
  have hfc_bdd : ∀ r, |fc r| ≤ M_fc := fun r ↦ by
    have hm : max (-(B + 1)) (min (B + 1) r) ∈ Icc (-(B + 1)) (B + 1) :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    exact (show |fc r| ≤ M_fc0 by simpa [fc, Real.norm_eq_abs] using hM_fc0 _ hm).trans
      (le_max_left _ _)
  let Rm : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2) + (L : ℝ) * ((m : ℝ) + 2)
  let εm : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2)⁻¹ * (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ))
  have hεm_pos : ∀ m, 0 < εm m := fun m ↦ by dsimp only [εm]; positivity
  have happrox : ∀ m : ℕ, ∃ (g₀ : ℝ → ℝ) (Lg : ℝ≥0),
      LipschitzWith Lg g₀ ∧ HasCompactSupport g₀ ∧ (∀ x, |g₀ x| ≤ B) ∧
        ∫ x in Icc (-Rm m) (Rm m), |g₀ x - u₀ x| ≤ εm m :=
    fun m ↦ exists_mollified_approx_1d hu₀ (Rm m) (hεm_pos m)
  let g₀m : ℕ → ℝ → ℝ := fun m ↦ Classical.choose (happrox m)
  have hg₀m_spec : ∀ m, ∃ Lg : ℝ≥0, LipschitzWith Lg (g₀m m) ∧ HasCompactSupport (g₀m m) ∧
      (∀ x, |g₀m m x| ≤ B) ∧ ∫ x in Icc (-Rm m) (Rm m), |g₀m m x - u₀ x| ≤ εm m :=
    fun m ↦ Classical.choose_spec (happrox m)
  have hg₀m_cont : ∀ m, Continuous (g₀m m) := fun m ↦ (hg₀m_spec m).choose_spec.1.continuous
  have hg₀m_bdd : ∀ m x, |g₀m m x| ≤ B := fun m ↦ (hg₀m_spec m).choose_spec.2.2.1
  have hg₀m_l1 : ∀ m, ∫ x in Icc (-Rm m) (Rm m), |g₀m m x - u₀ x| ≤ εm m :=
    fun m ↦ (hg₀m_spec m).choose_spec.2.2.2
  have hg₀m_mem : ∀ m, MemLp (g₀m m) ∞ volume := fun m ↦
    memLp_top_of_bound (hg₀m_cont m).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg₀m_bdd m x)
  have hsol_m : ∀ m : ℕ, ∃ v : ℝ → ℝ → ℝ,
      IsBoundaryEntropySolution fc (g₀m m) v ∧ Measurable (Function.uncurry v) ∧
        ∀ t ≥ 0, ∀ x : ℝ, |v t x| ≤ B := fun m ↦ by
    obtain ⟨Lg, hLip_g, hcs_g, hbdd_g, _⟩ := hg₀m_spec m
    exact exists_isBoundaryEntropySolution_of_lipschitz_compactSupport hfc_lip hM_fc hfc_bdd hB
      hLip_g hcs_g hbdd_g
  let um : ℕ → ℝ → ℝ → ℝ := fun m ↦ Classical.choose (hsol_m m)
  have hum_bdry : ∀ m, IsBoundaryEntropySolution fc (g₀m m) (um m) :=
    fun m ↦ (Classical.choose_spec (hsol_m m)).1
  have hum_meas : ∀ m, Measurable (Function.uncurry (um m)) :=
    fun m ↦ (Classical.choose_spec (hsol_m m)).2.1
  have hum_bdd : ∀ m, ∀ t ≥ 0, ∀ x : ℝ, |um m t x| ≤ B :=
    fun m ↦ (Classical.choose_spec (hsol_m m)).2.2
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hum_ae_b : ∀ m, ∀ᵐ p ∂volume.restrict D, |um m p.1 p.2| ≤ B := fun m ↦ by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact hum_bdd m p.1 hp.1.le p.2
  have hfc_lipOn : LipschitzOnWith L fc (Icc (-B) B) := hfc_lip.lipschitzOnWith
  have hRm_le : ∀ m, Rm m ≤ Rm (m + 1) := fun m ↦ by
    dsimp only [Rm]; push_cast
    have : (L : ℝ) * ((m : ℝ) + 2) ≤ (L : ℝ) * ((m : ℝ) + 1 + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg L)
    linarith
  have hbox_cauchy : ∀ (m : ℕ) (a : ℝ), 0 < a → a < (m : ℝ) + 1 →
      ∫ p in Icc a ((m : ℝ) + 1) ×ˢ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1),
        |um (m + 1) p.1 p.2 - um m p.1 p.2| ≤ (2 : ℝ) ^ (-(m : ℤ)) := fun m a ha hab ↦ by
    have hcone := boundaryEntropy_cone_integral_le hfc_lip.locallyLipschitz (hg₀m_mem (m + 1))
      (hg₀m_mem m) (hum_bdry (m + 1)) (hum_bdry m) hB hfc_lipOn (hum_ae_b (m + 1)) (hum_ae_b m)
      ha hab (by positivity : 0 < (m : ℝ) + 1) 0
    simp only [zero_sub, zero_add] at hcone
    let J₀ : Set ℝ := Icc (-((m : ℝ) + 1) - (L : ℝ) * ((m : ℝ) + 1))
      (((m : ℝ) + 1) + (L : ℝ) * ((m : ℝ) + 1))
    have hJ_sub : J₀ ⊆ Icc (-Rm m) (Rm m) := Icc_subset_Icc
      (by dsimp only [Rm]; have := NNReal.coe_nonneg L; nlinarith)
      (by dsimp only [Rm]; have := NNReal.coe_nonneg L; nlinarith)
    have hi_u₀ : ∀ rad, IntegrableOn u₀ (Icc (-rad) rad) volume :=
      fun _ ↦ (hu₀.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc
    have hi_gm : ∀ k rad, IntegrableOn (g₀m k) (Icc (-rad) rad) volume :=
      fun k _ ↦ (hg₀m_cont k).continuousOn.integrableOn_Icc
    have h1 : IntegrableOn (fun x ↦ |g₀m (m + 1) x - u₀ x|) (Icc (-Rm m) (Rm m)) volume :=
      (((hi_gm (m + 1) (Rm m)).sub (hi_u₀ (Rm m))).abs).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h2 : IntegrableOn (fun x ↦ |g₀m m x - u₀ x|) (Icc (-Rm m) (Rm m)) volume :=
      (((hi_gm m (Rm m)).sub (hi_u₀ (Rm m))).abs).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h12 : IntegrableOn (fun x ↦ |g₀m (m + 1) x - g₀m m x|) (Icc (-Rm m) (Rm m)) volume :=
      (((hi_gm (m + 1) (Rm m)).sub (hi_gm m (Rm m))).abs).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hJ_le : ∫ x in J₀, |g₀m (m + 1) x - g₀m m x| ≤ εm (m + 1) + εm m := by
      have hsub1 : ∫ x in J₀, |g₀m (m + 1) x - g₀m m x| ≤
          ∫ x in Icc (-Rm m) (Rm m), |g₀m (m + 1) x - g₀m m x| :=
        setIntegral_mono_set h12
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (Filter.Eventually.of_forall hJ_sub)
      have htri : ∫ x in Icc (-Rm m) (Rm m), |g₀m (m + 1) x - g₀m m x| ≤
          (∫ x in Icc (-Rm m) (Rm m), |g₀m (m + 1) x - u₀ x|) +
            ∫ x in Icc (-Rm m) (Rm m), |g₀m m x - u₀ x| := by
        rw [← integral_add h1 h2]
        refine setIntegral_mono h12 (h1.add h2) fun x ↦ ?_
        dsimp only [Pi.add_apply]
        have h := abs_sub_le (g₀m (m + 1) x) (u₀ x) (g₀m m x)
        rwa [abs_sub_comm (u₀ x) (g₀m m x)] at h
      have hmon : ∫ x in Icc (-Rm m) (Rm m), |g₀m (m + 1) x - u₀ x| ≤
          ∫ x in Icc (-Rm (m + 1)) (Rm (m + 1)), |g₀m (m + 1) x - u₀ x| :=
        setIntegral_mono_set (((hi_gm (m + 1) (Rm (m + 1))).sub (hi_u₀ (Rm (m + 1)))).abs)
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall (Icc_subset_Icc (by linarith [hRm_le m]) (hRm_le m)))
      linarith [hg₀m_l1 (m + 1), hg₀m_l1 m]
    have hprod_le : ((m : ℝ) + 1 - a) * (εm (m + 1) + εm m) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      have hm2_pos : 0 < (m : ℝ) + 2 := by positivity
      have hm3_pos : 0 < ((m + 1 : ℕ) : ℝ) + 2 := by positivity
      have hinv_le : (((m + 1 : ℕ) : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ :=
        inv_anti₀ hm2_pos (by push_cast; linarith)
      have he1 : εm (m + 1) ≤ ((m : ℝ) + 2)⁻¹ * ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) := by
        dsimp only [εm]
        have hcast : (-((m + 1 + 3 : ℕ) : ℤ)) = -(4 : ℤ) + -(m : ℤ) := by omega
        rw [hcast, zpow_add₀ (two_ne_zero (α := ℝ))]
        exact (mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans_eq
          (by rw [show (2 : ℝ) ^ (-(4 : ℤ)) = 1 / 16 by norm_num])
      have he2 : εm m = ((m : ℝ) + 2)⁻¹ * ((1 / 8 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) := by
        dsimp only [εm]
        have hcast : (-((m + 3 : ℕ) : ℤ)) = -(3 : ℤ) + -(m : ℤ) := by omega
        rw [hcast, zpow_add₀ (two_ne_zero (α := ℝ)),
          show (2 : ℝ) ^ (-(3 : ℤ)) = 1 / 8 by norm_num]
      have hlen : (m : ℝ) + 1 - a ≤ (m : ℝ) + 2 := by linarith
      calc ((m : ℝ) + 1 - a) * (εm (m + 1) + εm m)
          ≤ ((m : ℝ) + 2) * (εm (m + 1) + εm m) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
        _ ≤ ((m : ℝ) + 2) * (((m : ℝ) + 2)⁻¹ * ((3 / 16 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))) :=
            mul_le_mul_of_nonneg_left (by linarith [he1, he2]) hm2_pos.le
        _ = (3 / 16 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hm2_pos.ne', one_mul]
        _ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
            have : 0 ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
            linarith
    exact hcone.trans ((mul_le_mul_of_nonneg_left hJ_le (by linarith)).trans hprod_le)
  let u : ℝ → ℝ → ℝ := fun t x ↦
    if 0 ≤ t then (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (um (i + n) t x + B)).toReal - B else 0
  have hu_meas : Measurable (Function.uncurry u) := by
    refine Measurable.ite (measurableSet_Ici.preimage measurable_fst) ?_ measurable_const
    exact (ENNReal.measurable_toReal.comp (Measurable.iInf fun n ↦ Measurable.iSup fun i ↦
      ENNReal.measurable_ofReal.comp
        ((hum_meas (i + n)).add measurable_const))).sub measurable_const
  have hu_bdd : ∀ t ≥ 0, ∀ x : ℝ, |u t x| ≤ B := fun t ht x ↦ by
    simp only [u, ite_eq_left_iff.mpr fun hc ↦ absurd ht hc]
    have hle : (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (um (i + n) t x + B)) ≤ ENNReal.ofReal (2 * B) :=
      (iInf_le _ 0).trans (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal
        (by linarith [(abs_le.mp (hum_bdd (i + 0) t ht x)).2]))
    have htr : (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (um (i + n) t x + B)).toReal ≤ 2 * B :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (by linarith))
    have hnn := ENNReal.toReal_nonneg (a := ⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (um (i + n) t x + B))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hu_bdd_all : ∀ p : ℝ × ℝ, |u p.1 p.2| ≤ B := fun p ↦ by
    by_cases hp : 0 ≤ p.1
    · exact hu_bdd p.1 hp p.2
    · dsimp only [u]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hp, abs_zero]; exact hB
  let Qbox : ℕ → Set (ℝ × ℝ) := fun K ↦
    Icc (1 / ((K : ℝ) + 2)) ((K : ℝ) + 1) ×ˢ Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1)
  have hae_Qbox : ∀ K : ℕ, ∀ᵐ p ∂volume.restrict (Qbox K),
      Tendsto (fun m ↦ um m p.1 p.2) atTop (𝓝 (u p.1 p.2)) := fun K ↦ by
    have hQ_meas : MeasurableSet (Qbox K) := measurableSet_Icc.prod measurableSet_Icc
    have hQ_lt : volume (Qbox K) < (∞ : ℝ≥0∞) := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hsum_fin : ∫⁻ p in Qbox K, ∑' r : ℕ,
        ENNReal.ofReal |um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2| < (∞ : ℝ≥0∞) := by
      rw [lintegral_tsum (f := fun r (p : ℝ × ℝ) ↦
        ENNReal.ofReal |um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2|) fun r ↦
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          ((hum_meas (K + r + 1)).sub (hum_meas (K + r))))).aemeasurable]
      have hterm : ∀ r : ℕ, ∫⁻ p in Qbox K,
          ENNReal.ofReal |um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2| ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-((K + r) : ℤ))) := fun r ↦ by
        let a_K : ℝ := 1 / ((K : ℝ) + 2)
        have ha_pos : 0 < a_K := by dsimp only [a_K]; positivity
        have ha_lt : a_K < ((K + r : ℕ) : ℝ) + 1 := by
          have : a_K < 1 := (div_lt_one (by positivity)).mpr
            (by linarith [Nat.cast_nonneg (α := ℝ) K])
          linarith [Nat.cast_nonneg (α := ℝ) (K + r)]
        let Qbig : Set (ℝ × ℝ) := Icc a_K (((K + r : ℕ) : ℝ) + 1) ×ˢ
          Icc (-(((K + r : ℕ) : ℝ) + 1)) (((K + r : ℕ) : ℝ) + 1)
        have hsub : Qbox K ⊆ Qbig := prod_mono
          (Icc_subset_Icc le_rfl (by push_cast; linarith))
          (Icc_subset_Icc (by push_cast; linarith) (by push_cast; linarith))
        have hint_Q : IntegrableOn (fun p : ℝ × ℝ ↦
            um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2) (Qbox K) volume :=
          Integrable.mono' (integrableOn_const (C := 2 * B) hQ_lt.ne)
            ((hum_meas (K + r + 1)).sub (hum_meas (K + r))).aestronglyMeasurable
            (by filter_upwards [ae_restrict_mem hQ_meas] with p hp
                rw [Real.norm_eq_abs]
                have hp0 : 0 ≤ p.1 := ha_pos.le.trans hp.1.1
                have h := abs_sub_le (um (K + r + 1) p.1 p.2) 0 (um (K + r) p.1 p.2)
                rw [sub_zero, zero_sub, abs_neg] at h
                linarith [hum_bdd (K + r + 1) p.1 hp0 p.2, hum_bdd (K + r) p.1 hp0 p.2])
        have hQbig_meas : MeasurableSet Qbig := measurableSet_Icc.prod measurableSet_Icc
        have hint_big : IntegrableOn (fun p : ℝ × ℝ ↦
            |um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2|) Qbig volume :=
          Integrable.mono' (integrableOn_const (C := 2 * B)
              (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
            (continuous_abs.measurable.comp
              ((hum_meas (K + r + 1)).sub (hum_meas (K + r)))).aestronglyMeasurable
            (by filter_upwards [ae_restrict_mem hQbig_meas] with p hp
                rw [Real.norm_of_nonneg (abs_nonneg _)]
                have hp0 : 0 ≤ p.1 := ha_pos.le.trans hp.1.1
                have h := abs_sub_le (um (K + r + 1) p.1 p.2) 0 (um (K + r) p.1 p.2)
                rw [sub_zero, zero_sub, abs_neg] at h
                linarith [hum_bdd (K + r + 1) p.1 hp0 p.2, hum_bdd (K + r) p.1 hp0 p.2])
        have heq : ∫⁻ p in Qbox K, ENNReal.ofReal |um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2| =
            ENNReal.ofReal (∫ p in Qbox K, |um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2|) := by
          simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using
            (ofReal_integral_norm_eq_lintegral_eNorm hint_Q).symm
        rw [heq]
        exact ENNReal.ofReal_le_ofReal ((setIntegral_mono_set hint_big
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hsub)).trans (hbox_cauchy (K + r) a_K ha_pos ha_lt))
      have hgeom : Summable fun r : ℕ ↦ (2 : ℝ) ^ (-((K + r) : ℤ)) := by
        have heq : (fun r : ℕ ↦ (2 : ℝ) ^ (-((K + r) : ℤ))) =
            fun r : ℕ ↦ (2 : ℝ) ^ (-(K : ℤ)) * ((1 : ℝ) / 2) ^ r := funext fun r ↦ by
          simp only [neg_add, zpow_add₀ (two_ne_zero (α := ℝ)), zpow_neg, zpow_natCast, one_div,
            inv_pow]
        rw [heq]; exact summable_geometric_two.mul_left _
      calc ∑' r : ℕ, ∫⁻ p in Qbox K, ENNReal.ofReal |um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2|
          ≤ ∑' r : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((K + r) : ℤ))) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' r : ℕ, (2 : ℝ) ^ (-((K + r) : ℤ))) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom).symm
        _ < (∞ : ℝ≥0∞) := ENNReal.ofReal_lt_top
    have hae_fin := ae_lt_top (Measurable.tsum fun r ↦ ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hum_meas (K + r + 1)).sub (hum_meas (K + r))))) hsum_fin.ne
    filter_upwards [hae_fin, ae_restrict_mem hQ_meas] with p hp hpQ
    have hp0 : 0 ≤ p.1 := (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 2)).le.trans hpQ.1.1
    have hsumm : Summable fun r : ℕ ↦ ‖um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2‖ := by
      have hne : ∑' r : ℕ,
          ENNReal.ofReal ‖um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2‖ ≠ (∞ : ℝ≥0∞) := by
        simpa only [Real.norm_eq_abs, Function.comp_apply, Function.uncurry, Pi.sub_apply]
          using hp.ne
      refine summable_of_sum_le (c := (∑' r : ℕ,
        ENNReal.ofReal ‖um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2‖).toReal)
        (fun _ ↦ norm_nonneg _) fun s ↦ ?_
      rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      exact ENNReal.toReal_mono hne (sum_le_tsum s)
    have hdist_eq : (fun r : ℕ ↦ dist (um (K + r) p.1 p.2) (um (K + (r + 1)) p.1 p.2)) =
        fun r : ℕ ↦ ‖um (K + r + 1) p.1 p.2 - um (K + r) p.1 p.2‖ :=
      funext fun r ↦ by rw [dist_eq_norm, norm_sub_rev, Nat.add_assoc]
    obtain ⟨L_lim, hL_shift⟩ :=
      cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (hdist_eq.symm ▸ hsumm))
    have hL : Tendsto (fun m ↦ um m p.1 p.2) atTop (𝓝 L_lim) := by
      rw [← tendsto_add_atTop_iff_nat K]
      exact hL_shift.congr fun r ↦ congrArg (fun k ↦ um k p.1 p.2) (Nat.add_comm K r)
    have hL_ge : 0 ≤ L_lim + B := ge_of_tendsto (hL.add tendsto_const_nhds)
      (Filter.Eventually.of_forall fun m ↦ by linarith [(abs_le.mp (hum_bdd m p.1 hp0 p.2)).1])
    have hu_eq : u p.1 p.2 = L_lim := by
      simp only [u, ite_eq_left_iff.mpr fun hc ↦ absurd hp0 hc]
      rw [toReal_iInf_iSup_ofReal_eq_of_tendsto_nat hL_ge (hL.add tendsto_const_nhds)]; ring
    rwa [hu_eq]
  have hae_D : ∀ᵐ p ∂volume.restrict D, Tendsto (fun m ↦ um m p.1 p.2) atTop (𝓝 (u p.1 p.2)) := by
    have hcov : D = ⋃ K : ℕ, Qbox K := by
      ext ⟨t, x⟩; simp only [D, Qbox, mem_prod, mem_Ioi, mem_univ, and_true, mem_iUnion, mem_Icc]
      refine ⟨fun ht ↦ ?_, fun ⟨K, h1, _⟩ ↦ lt_of_lt_of_le (by positivity) h1.1⟩
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / t); obtain ⟨n₂, hn₂⟩ := exists_nat_ge (max t |x|)
      refine ⟨max n₁ n₂, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        have h1 : 1 < (n₁ : ℝ) * t := (div_lt_iff₀ ht).mp hn₁
        have h2 : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
        nlinarith
      · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
        linarith [(le_max_left t |x|).trans hn₂]
      · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
        linarith [neg_abs_le x, (le_max_right t |x|).trans hn₂]
      · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
        linarith [le_abs_self x, (le_max_right t |x|).trans hn₂]
    rw [hcov]
    change ∀ᵐ p ∂volume.restrict (⋃ K : ℕ, Qbox K),
      p ∈ {p : ℝ × ℝ | Tendsto (fun m ↦ um m p.1 p.2) atTop (𝓝 (u p.1 p.2))}
    rw [ae_restrict_iUnion_iff]; exact hae_Qbox
  have hu_top : MemLp (Function.uncurry u) ∞ (volume.restrict D) :=
    memLp_top_of_bound hu_meas.aestronglyMeasurable.restrict B
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using hu_bdd_all p)
  have hu_bdry_fc : IsBoundaryEntropySolution fc u₀ u := by
    rw [isBoundaryEntropySolution_iff]
    refine ⟨hu_top, hu₀.locallyIntegrable le_top,
      locallyIntegrableOn_flux_of_locallyLipschitz hfc_lip.locallyLipschitz hu_top, fun k φ hφ ↦ ?_⟩
    have hφs := hφ.isSpacetimeTest
    have hφ1 := contDiff_one_of_infty hφs.contDiff
    let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
    let dxφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (p.1, y)) p.2
    have hdt_int : IntegrableOn (fun p ↦ |dtφ p|) D volume :=
      ((continuous_deriv_t_real hφ1).integrable_of_hasCompactSupport
        (hasCompactSupport_deriv_t_real hφ1 hφs.hasCompactSupport)).abs.integrableOn
    have hdx_int : IntegrableOn (fun p ↦ |dxφ p|) D volume :=
      ((continuous_deriv_x_real hφ1).integrable_of_hasCompactSupport
        (hasCompactSupport_deriv_x_real hφ1 hφs.hasCompactSupport)).abs.integrableOn
    let bound : ℝ × ℝ → ℝ := fun p ↦ (B + |k|) * |dtφ p| + ((L : ℝ) * (B + |k|)) * |dxφ p|
    have hbound_int : Integrable bound (volume.restrict D) :=
      (hdt_int.const_mul (B + |k|)).add (hdx_int.const_mul ((L : ℝ) * (B + |k|)))
    have hkflux_eq : ∀ u_val : ℝ,
        Real.sign (u_val - k) * (fc u_val - fc k) = TauCeti.PDE.kruzkovFlux fc k u_val :=
      fun u_val ↦ TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux fc k u_val
    have hk_lip : LipschitzWith L (TauCeti.PDE.kruzkovFlux fc k) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [Real.dist_eq] using TauCeti.PDE.abs_kruzkovFlux_sub_le
          (fun x z ↦ by simpa [Real.dist_eq] using hfc_lip.dist_le_mul x z) k a b
    let Gm : ℕ → ℝ × ℝ → ℝ := fun m p ↦
      |um m p.1 p.2 - k| * dtφ p +
        Real.sign (um m p.1 p.2 - k) * (fc (um m p.1 p.2) - fc k) * dxφ p
    let G : ℝ × ℝ → ℝ := fun p ↦
      |u p.1 p.2 - k| * dtφ p + Real.sign (u p.1 p.2 - k) * (fc (u p.1 p.2) - fc k) * dxφ p
    have hGm_meas : ∀ m, AEStronglyMeasurable (Gm m) (volume.restrict D) := fun m ↦ by
      simp_rw [Gm, hkflux_eq]
      exact (((continuous_abs.measurable.comp ((hum_meas m).sub measurable_const)).mul
        (continuous_deriv_t_real hφ1).measurable).add
        ((hk_lip.continuous.measurable.comp (hum_meas m)).mul
          (continuous_deriv_x_real hφ1).measurable)).aestronglyMeasurable.restrict
    have hGm_dom : ∀ m, ∀ᵐ p ∂volume.restrict D, ‖Gm m p‖ ≤ bound p := fun m ↦
      (hum_ae_b m).mono fun p hp ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Gm, bound]; rw [hkflux_eq]
        have hu_k : |um m p.1 p.2 - k| ≤ B + |k| := by
          have h := abs_sub_le (um m p.1 p.2) 0 k; rw [sub_zero, zero_sub, abs_neg] at h
          linarith
        have hkf : |TauCeti.PDE.kruzkovFlux fc k (um m p.1 p.2)| ≤ (L : ℝ) * (B + |k|) := by
          have h1 := TauCeti.PDE.abs_kruzkovFlux_sub_le
            (fun x z ↦ by simpa [Real.dist_eq] using hfc_lip.dist_le_mul x z) k (um m p.1 p.2) k
          rw [TauCeti.PDE.kruzkovFlux_self, sub_zero] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hu_k (NNReal.coe_nonneg L))
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_abs]
        exact add_le_add (mul_le_mul_of_nonneg_right hu_k (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hkf (abs_nonneg _))
    have hGm_lim : ∀ᵐ p ∂volume.restrict D, Tendsto (fun m ↦ Gm m p) atTop (𝓝 (G p)) := by
      filter_upwards [hae_D] with p hp
      dsimp only [Gm, G]; simp_rw [hkflux_eq]
      exact (((hp.sub_const k).abs).mul_const _).add
        ((hk_lip.continuous.tendsto _ |>.comp hp).mul_const _)
    have hD_lim := tendsto_integral_of_dominated_convergence bound hGm_meas hbound_int
      hGm_dom hGm_lim
    have hinit_lim : Tendsto (fun m ↦ ∫ x : ℝ, |g₀m m x - k| * φ (0, x)) atTop
        (𝓝 (∫ x : ℝ, |u₀ x - k| * φ (0, x))) := by
      let φ0 : ℝ → ℝ := fun x ↦ φ (0, x)
      have hφ0_cont : Continuous φ0 :=
        hφs.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
      have hφ0_cs : HasCompactSupport φ0 :=
        HasCompactSupport.of_support_subset_isCompact
          (hφs.hasCompactSupport.isCompact.image continuous_snd)
          fun x hx ↦ ⟨(0, x), subset_tsupport φ hx, rfl⟩
      obtain ⟨Rφ, hRφ⟩ := hφ0_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
      obtain ⟨Mφ0, hMφ0⟩ := hφ0_cs.isCompact.exists_bound_of_continuousOn hφ0_cont.continuousOn
      let Mφ : ℝ := max Mφ0 0
      have hMφ : 0 ≤ Mφ := le_max_right _ _
      have hφ0_b : ∀ x, |φ0 x| ≤ Mφ := fun x ↦ by
        by_cases hx : x ∈ tsupport φ0
        · exact (show |φ0 x| ≤ Mφ0 by simpa [Real.norm_eq_abs] using hMφ0 x hx).trans
            (le_max_left _ _)
        · rw [eq_zero_of_notMem_tsupport hx, abs_zero]; exact hMφ
      let R₀ : ℝ := max Rφ 0
      have hφ0_out : ∀ x ∉ Icc (-R₀) R₀, φ0 x = 0 := fun x hx ↦
        eq_zero_of_notMem_tsupport fun hm ↦ by
          have hb := hRφ hm; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
          exact hx ⟨by linarith [(abs_le.mp hb).1, le_max_left Rφ 0],
            by linarith [(abs_le.mp hb).2, le_max_left Rφ 0]⟩
      have hεm_lim : Tendsto εm atTop (𝓝 0) := by
        have hle : ∀ m, εm m ≤ (2 : ℝ) ^ (-(m : ℤ)) := fun m ↦ by
          dsimp only [εm]
          have h1 : ((m : ℝ) + 2)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
          have h2 : (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          exact (mul_le_of_le_one_left (by positivity) h1).trans h2
        exact squeeze_zero (fun m ↦ (hεm_pos m).le) hle tendsto_zpow_two_neg_nat
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hMε_lim : Tendsto (fun m ↦ Mφ * εm m) atTop (𝓝 0) := by
        simpa only [mul_zero] using hεm_lim.const_mul Mφ
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hMε_lim) ε hε)
      refine eventually_atTop.mpr ⟨max N₁ ⌈R₀⌉₊, fun m hm ↦ ?_⟩
      have hm1 : N₁ ≤ m := (le_max_left _ _).trans hm
      have hmR : R₀ ≤ Rm m := (Nat.le_ceil R₀).trans
        ((Nat.cast_le.mpr ((le_max_right _ _).trans hm)).trans
          (by dsimp only [Rm]; have := NNReal.coe_nonneg L; nlinarith [Nat.cast_nonneg (α := ℝ) m]))
      have hi_g : Integrable (fun x ↦ |g₀m m x - k| * φ0 x) volume :=
        (((hg₀m_cont m).sub continuous_const).abs.mul hφ0_cont).integrable_of_hasCompactSupport
          (hφ0_cs.mul_left)
      have hi_u : Integrable (fun x ↦ |u₀ x - k| * φ0 x) volume := by
        have h1 : IntegrableOn (fun x ↦ |u₀ x - k| * φ0 x) univ volume :=
          integrableOn_mul_bdd_cs (C := B + |k|) (by positivity)
            (hu₀.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.restrict
            ((ae_restrict_of_ae (ae_abs_le_toReal_eLpNorm hu₀)).mono fun x hx ↦ by
              rw [abs_abs]; have h := abs_sub_le (u₀ x) 0 k
              rw [sub_zero, zero_sub, abs_neg] at h; linarith) hφ0_cont hφ0_cs
        rwa [integrableOn_univ] at h1
      rw [Real.dist_eq, ← integral_sub hi_g hi_u,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-Rm m) (Rm m)) fun x hx ↦ by
          have hx0 : x ∉ Icc (-R₀) R₀ := fun hm0 ↦ hx ⟨by linarith [hm0.1], by linarith [hm0.2]⟩
          simp [hφ0_out x hx0]]
      have hdiff_int : IntegrableOn (fun x ↦ |g₀m m x - u₀ x|) (Icc (-Rm m) (Rm m)) volume :=
        (((hg₀m_cont m).continuousOn.integrableOn_Icc).sub
          ((hu₀.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc)).abs
      have hle_int : |∫ x in Icc (-Rm m) (Rm m),
          (|g₀m m x - k| * φ0 x - |u₀ x - k| * φ0 x)| ≤ Mφ * εm m := by
        calc |∫ x in Icc (-Rm m) (Rm m), (|g₀m m x - k| * φ0 x - |u₀ x - k| * φ0 x)|
            ≤ ∫ x in Icc (-Rm m) (Rm m), |(|g₀m m x - k| * φ0 x - |u₀ x - k| * φ0 x)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x in Icc (-Rm m) (Rm m), Mφ * |g₀m m x - u₀ x| := by
              refine setIntegral_mono (hi_g.sub hi_u).abs.integrableOn (hdiff_int.const_mul Mφ)
                fun x ↦ ?_
              dsimp only [Pi.sub_apply]
              rw [← sub_mul, abs_mul, mul_comm]
              have h1 : |(|g₀m m x - k| - |u₀ x - k|)| ≤ |g₀m m x - u₀ x| := by
                simpa only [sub_sub_sub_cancel_right] using
                  abs_abs_sub_abs_le_abs_sub (g₀m m x - k) (u₀ x - k)
              exact mul_le_mul (hφ0_b x) h1 (abs_nonneg _) hMφ
          _ = Mφ * ∫ x in Icc (-Rm m) (Rm m), |g₀m m x - u₀ x| := integral_const_mul _ _
          _ ≤ Mφ * εm m := mul_le_mul_of_nonneg_left (hg₀m_l1 m) hMφ
      have hlt_ε := hN₁ m hm1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hMφ (hεm_pos m).le)] at hlt_ε
      exact hle_int.trans_lt hlt_ε
    exact ge_of_tendsto (hD_lim.add hinit_lim)
      (Filter.Eventually.of_forall fun m ↦ (hum_bdry m).entropy_ineq k hφ)
  have hu₀_mem_Icc : ∀ᵐ x ∂volume, u₀ x ∈ Icc (-B) B :=
    (ae_abs_le_toReal_eLpNorm hu₀).mono fun _ h ↦ abs_le.mp h
  have hu_mem_Icc : ∀ᵐ p ∂volume.restrict D, u p.1 p.2 ∈ Icc (-B) B :=
    Filter.Eventually.of_forall fun p ↦ abs_le.mp (hu_bdd_all p)
  exact ⟨u, (isBoundaryEntropySolution_congr_flux_of_ae_mem_Icc (by linarith : -B ≤ B)
    hfc_lip.continuous.continuousOn hfc_eq hu_mem_Icc hu₀_mem_Icc).mp hu_bdry_fc, hu_meas, hu_bdd⟩

/-- **Global existence and uniqueness** of boundary Kružkov entropy solutions for a locally
Lipschitz scalar flux $f : \mathbb{R} \to \mathbb{R}$ and bounded initial datum
$u_0 \in L^\infty(\mathbb{R})$. -/
theorem existsUnique_isBoundaryEntropySolution_of_locallyLipschitz {f : ℝ → ℝ}
    (hf : LocallyLipschitz f) {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) :
    ∃ u : ℝ → ℝ → ℝ,
      IsBoundaryEntropySolution f u₀ u ∧
      (∀ t ≥ 0, ∀ x : ℝ, |u t x| ≤ (eLpNorm u₀ ∞ volume).toReal) ∧
      ∀ v : ℝ → ℝ → ℝ, IsBoundaryEntropySolution f u₀ v →
        Function.uncurry v =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry u := by
  obtain ⟨u, hu, _, hbdd⟩ := exists_isBoundaryEntropySolution_of_locallyLipschitz hf hu₀
  exact ⟨u, hu, hbdd, fun v hv ↦ boundaryEntropy_uniqueness_ae hf hu₀ hv hu⟩

end GlobalExistence

/-! ### Section 3: Weak-to-Entropy Equivalence for Constant Fluxes -/

section ZeroFlux

/-- Any weak Cauchy solution $u$ for a constant (in particular zero) scalar flux $f \equiv c$
with initial datum $u_0 \in L^\infty(\mathbb{R})$ satisfies $u(t, x) = u_0(x)$ almost everywhere on
$(0, \infty) \times \mathbb{R}$, and hence is a global boundary Kružkov entropy solution. -/
theorem isBoundaryEntropySolution_of_isWeakCauchySolution_zeroFlux {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ r, f r = c) {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ}
    (hu : IsWeakCauchySolution f u₀ u) :
    IsBoundaryEntropySolution f u₀ u := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  let u_c : ℝ → ℝ → ℝ := fun _ x ↦ u₀ x
  let B₀ : ℝ := (eLpNorm u₀ ∞ volume).toReal; have hB₀ : 0 ≤ B₀ := ENNReal.toReal_nonneg
  have hu_c_m : AEStronglyMeasurable (Function.uncurry u_c) (volume.restrict D) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u₀ p.2) (volume.prod volume) :=
      hu₀.aestronglyMeasurable.comp_snd (μ := volume)
    rw [← Measure.volume_eq_prod] at h1; exact h1.mono_measure Measure.restrict_le_self
  have hu_c_b : ∀ᵐ p ∂volume.restrict D, |u₀ p.2| ≤ B₀ := ae_restrict_of_ae (by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (ae_abs_le_toReal_eLpNorm hu₀))
  have hu_c_top : MemLp (Function.uncurry u_c) ∞ (volume.restrict D) :=
    memLp_top_of_bound hu_c_m B₀ (hu_c_b.mono fun _ h ↦ by
      simpa only [Real.norm_eq_abs, Function.uncurry] using h)
  have hu_c_ent : IsBoundaryEntropySolution f u₀ u_c := by
    rw [isBoundaryEntropySolution_iff]
    refine ⟨hu_c_top, hu₀.locallyIntegrable le_top,
      by simp only [Function.comp_def, hf]; exact (locallyIntegrable_const c).locallyIntegrableOn D,
      fun k φ hφ ↦ ?_⟩
    have hφ1 := contDiff_one_of_infty hφ.isSpacetimeTest.contDiff
    have hH_int : IntegrableOn (fun p : ℝ × ℝ ↦ |u₀ p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1)
        D volume := integrableOn_mul_bdd_cs (C := B₀ + |k|) (by positivity)
      (hu_c_m.sub aestronglyMeasurable_const).norm
      (hu_c_b.mono fun p hp ↦ by
        rw [abs_abs]; have h := abs_sub_le (u₀ p.2) 0 k
        rw [sub_zero, zero_sub, abs_neg] at h; linarith)
      (continuous_deriv_t_real hφ1)
      (hasCompactSupport_deriv_t_real hφ1 hφ.isSpacetimeTest.hasCompactSupport)
    have hcongr : ∫ p in D, (|u_c p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (u_c p.1 p.2 - k) * (f (u_c p.1 p.2) - f k) *
            deriv (fun y ↦ φ (p.1, y)) p.2) =
        ∫ p in D, |u₀ p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 :=
      setIntegral_congr_fun hD_meas fun p _ ↦ by simp [u_c, hf]
    rw [hcongr, setIntegral_Ioi_prod_univ_eq_iterated_xt hH_int]
    simp_rw [integral_const_mul, hφ.isSpacetimeTest.integral_Ioi_deriv_t, mul_neg, integral_neg]
    linarith
  let Bu : ℝ := (eLpNorm (Function.uncurry u) ∞ (volume.restrict D)).toReal
  have hBu : 0 ≤ Bu := ENNReal.toReal_nonneg
  have hu_b : ∀ᵐ p ∂volume.restrict D, |u p.1 p.2| ≤ Bu := ae_abs_le_toReal_eLpNorm hu.memLp_top
  have hweak_diff : ∀ φ : ℝ × ℝ → ℝ, IsSpacetimeTest φ →
      ∫ p in D, (u p.1 p.2 - u₀ p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := fun φ hφ ↦ by
    have hφ1 := contDiff_one_of_infty hφ.contDiff
    have hdx := (integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn
      (s := D)
    have hi_u : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1)
        D volume := integrableOn_mul_bdd_cs hBu hu.memLp_top.aestronglyMeasurable hu_b
      (continuous_deriv_t_real hφ1) (hasCompactSupport_deriv_t_real hφ1 hφ.hasCompactSupport)
    have hi_u0 : IntegrableOn (fun p : ℝ × ℝ ↦ u₀ p.2 * deriv (fun s ↦ φ (s, p.2)) p.1)
        D volume := integrableOn_mul_bdd_cs hB₀ hu_c_m hu_c_b
      (continuous_deriv_t_real hφ1) (hasCompactSupport_deriv_t_real hφ1 hφ.hasCompactSupport)
    have hw1 := hu.weak_eq hφ
    have hw2 := (hu_c_ent.isWeakCauchySolution
      (continuous_const.congr fun r ↦ (hf r).symm) hu₀).weak_eq hφ
    have hc0 : ∫ p in D, c * deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
      rw [integral_const_mul, hφ.setIntegral_deriv_x, mul_zero]
    have hfx1 : ∫ p in D, (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
          f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) =
        ∫ p in D, u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 :=
      (setIntegral_congr_fun hD_meas fun p _ ↦ by rw [hf]).trans
        (by rw [integral_add hi_u (hdx.const_mul c), hc0, add_zero])
    have hfx2 : ∫ p in D, (u_c p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
          f (u_c p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) =
        ∫ p in D, u₀ p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 := by
      have hcongr : ∫ p in D, (u_c p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
            f (u_c p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) =
          ∫ p in D, (u₀ p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
            c * deriv (fun y ↦ φ (p.1, y)) p.2) :=
        setIntegral_congr_fun hD_meas fun p _ ↦ by rw [hf]
      rw [hcongr, integral_add hi_u0 (hdx.const_mul c), hc0, add_zero]
    rw [hfx1] at hw1; rw [hfx2] at hw2
    have hsub : (∫ p in D, u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1) -
        (∫ p in D, u₀ p.2 * deriv (fun s ↦ φ (s, p.2)) p.1) = 0 := by linarith
    rw [← integral_sub hi_u hi_u0] at hsub
    exact (setIntegral_congr_fun hD_meas fun _ _ ↦ by ring).trans hsub
  have hu_b_max : ∀ᵐ p ∂volume.restrict D, |u p.1 p.2| ≤ max Bu B₀ :=
    hu_b.mono fun _ h ↦ h.trans (le_max_left _ _)
  have huc_b_max : ∀ᵐ p ∂volume.restrict D, |u_c p.1 p.2| ≤ max Bu B₀ :=
    hu_c_b.mono fun _ h ↦ h.trans (le_max_right _ _)
  have hbox_zero : ∀ a b R : ℝ, 0 < a → a < b → 0 < R →
      ∫ p in Icc a b ×ˢ Icc (-R) R, |u p.1 p.2 - u_c p.1 p.2| = 0 := fun a b R ha hab hR ↦ by
    let Q : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-R) R
    let K : Set (ℝ × ℝ) := Icc (a / 2) (b + 1) ×ˢ Icc (-R - 1) (R + 1)
    have hK_sub : K ⊆ D := fun p hp ↦ ⟨lt_of_lt_of_le (half_pos ha) hp.1.1, trivial⟩
    have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
    let w : ℝ × ℝ → ℝ := K.indicator (fun p ↦ u p.1 p.2 - u₀ p.2)
    have hw_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2 - u₀ p.2) (volume.restrict K) :=
      (hu.memLp_top.aestronglyMeasurable.sub hu_c_m).mono_set hK_sub
    have hw_b : ∀ᵐ p ∂volume.restrict K, |u p.1 p.2 - u₀ p.2| ≤ Bu + B₀ :=
      ((ae_restrict_of_ae_restrict_of_subset hK_sub hu_b).and
        (ae_restrict_of_ae_restrict_of_subset hK_sub hu_c_b)).mono fun p ⟨h1, h2⟩ ↦ by
          have h := abs_sub_le (u p.1 p.2) 0 (u₀ p.2)
          rw [sub_zero, zero_sub, abs_neg] at h; linarith
    have hw_int : Integrable w volume :=
      (show IntegrableOn (fun p ↦ u p.1 p.2 - u₀ p.2) K volume from
        Integrable.mono' (integrableOn_const (C := Bu + B₀)
          (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) hw_m
          (hw_b.mono fun _ h ↦ by rwa [Real.norm_eq_abs])).integrable_indicator hK_meas
    have hw_Q : ∫ p in Q, |u p.1 p.2 - u_c p.1 p.2| = ∫ p in Q, |w p| :=
      setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ by
        have hpK : p ∈ K := ⟨⟨by linarith [hp.1.1, ha], by linarith [hp.1.2]⟩,
          ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
        simp [w, u_c, indicator_of_mem hpK]
    rw [hw_Q]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (integral_nonneg fun _ ↦ abs_nonneg _)
    have htend : Tendsto (fun h : ℝ × ℝ ↦ ∫ p, ‖w (p - h) - w p‖) (𝓝 0) (𝓝 0) := by
      simp_rw [Measure.volume_eq_prod]
      exact tendsto_integral_norm_comp_sub (Measure.volume_eq_prod ℝ ℝ ▸ hw_int)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
    let δ : ℝ := min (a / 3) (min (δ₁ / 2) (1 / 2 : ℝ))
    have hδ_pos : 0 < δ :=
      lt_min (by positivity) (lt_min (by positivity) (by norm_num : (0 : ℝ) < 1 / 2))
    have hδ_1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_ts, hρ_one⟩ := exists_unit_mollifier (E := ℝ) hδ_pos
    obtain ⟨κ, hκ_cd, hκ_cs, hκ_nn, hκ_ts, hκ_one⟩ := exists_unit_mollifier (E := ℝ) hδ_pos
    have hconv_zero : ∀ p ∈ Q, ∫ r : ℝ × ℝ, w (p - r) * (ρ r.1 * κ r.2) = 0 := fun p hp ↦ by
      let b_cut : ContDiffBump (0 : ℝ) := ⟨b + 1, b + 2, by linarith [ha, hab], by linarith⟩
      let β : ℝ → ℝ := fun t ↦ ρ (p.1 - t); let θ : ℝ → ℝ := fun x ↦ κ (p.2 - x)
      let η : ℝ → ℝ := fun t ↦ b_cut t * ∫ s in t..(b + 2), β s
      have hβ_cd : ContDiff ℝ ∞ β :=
        hρ_cd.comp ((contDiff_const (𝕜 := ℝ) (E := ℝ)).sub (contDiff_id (𝕜 := ℝ) (E := ℝ)))
      have hI_hd : ∀ t, HasDerivAt (fun t ↦ ∫ s in t..(b + 2), β s) (-β t) t := fun t ↦
        intervalIntegral.integral_hasDerivAt_left (hβ_cd.continuous.intervalIntegrable t (b + 2))
          hβ_cd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
          hβ_cd.continuous.continuousAt
      have hI_cd : ContDiff ℝ ∞ (fun t ↦ ∫ s in t..(b + 2), β s) :=
        contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hI_hd t).differentiableAt,
          (funext fun t ↦ (hI_hd t).deriv) ▸ hβ_cd.neg⟩
      have hη_cs : HasCompactSupport η :=
        HasCompactSupport.of_support_subset_isCompact b_cut.hasCompactSupport.isCompact
          fun t ht ↦ subset_tsupport (b_cut : ℝ → ℝ) fun h0 ↦ ht (by simp [η, h0])
      have hθ_cs : HasCompactSupport θ :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := p.2 - δ) (b := p.2 + δ))
          fun x hx ↦ Classical.byContradiction fun hni ↦ hx (eq_zero_of_notMem_tsupport
            (x := p.2 - x) fun hm ↦ by
            have hb := hκ_ts hm
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
            exact hni ⟨by linarith [(abs_le.mp hb).2], by linarith [(abs_le.mp hb).1]⟩)
      let φ : ℝ × ℝ → ℝ := fun q ↦ η q.1 * θ q.2
      have hφ : IsSpacetimeTest φ := isSpacetimeTest_iff.mpr
        ⟨((b_cut.contDiff.mul hI_cd).comp contDiff_fst).mul
          ((hκ_cd.comp ((contDiff_const (𝕜 := ℝ) (E := ℝ)).sub
            (contDiff_id (𝕜 := ℝ) (E := ℝ)))).comp contDiff_snd),
          HasCompactSupport.of_support_subset_isCompact (hη_cs.isCompact.prod hθ_cs.isCompact)
            fun q hq ↦ ⟨subset_tsupport η fun h0 ↦ hq (by simp [φ, h0]),
              subset_tsupport θ fun h0 ↦ hq (by simp [φ, h0])⟩⟩
      have hη_deriv : ∀ t > 0, deriv η t = -β t := fun t _ ↦ by
        by_cases htb : t < b + 1
        · have hev : η =ᶠ[𝓝 t] fun s ↦ ∫ r in s..(b + 2), β r := by
            filter_upwards [Ioo_mem_nhds (by linarith : -(b + 1) < t) htb] with s hs
            dsimp only [η]; rw [b_cut.one_of_mem_closedBall (by
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
              exact abs_le.mpr ⟨hs.1.le, hs.2.le⟩), one_mul]
          rw [hev.deriv_eq, (hI_hd t).deriv]
        · have hβ0 : ∀ s : ℝ, b + δ < s → β s = 0 := fun s hs ↦
            eq_zero_of_notMem_tsupport (x := p.1 - s) fun hm ↦ by
              have hb := hρ_ts hm
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
              linarith [hs, hp.1.2, (abs_le.mp hb).1]
          have hev : η =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds (by linarith [not_lt.mp htb] : b + δ < t)] with s hs
            have hs' : b + δ < s := hs
            have hi0 : ∫ r in s..(b + 2), β r = 0 := by
              rcases le_total s (b + 2) with hle | hge
              · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ by
                  rw [Set.uIcc_of_le hle] at hr; exact hβ0 r (lt_of_lt_of_le hs' hr.1),
                  intervalIntegral.integral_zero]
              · rw [intervalIntegral.integral_symm,
                  intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ by
                    rw [Set.uIcc_of_le hge] at hr; exact hβ0 r (by linarith [hr.1, hδ_1]),
                  intervalIntegral.integral_zero, neg_zero]
            dsimp only [η]; rw [hi0, mul_zero]
          rw [hev.deriv_eq, deriv_const, hβ0 t (by linarith [not_lt.mp htb]), neg_zero]
      have hout_K : ∀ q : ℝ × ℝ, q ∉ K → ρ (p.1 - q.1) * κ (p.2 - q.2) = 0 := fun q hq ↦ by
        have hδ_a : δ ≤ a / 3 := min_le_left _ _
        by_cases h1 : q.1 ∈ Icc (a / 2) (b + 1)
        · have hκ0 : p.2 - q.2 ∉ tsupport κ := fun hm ↦ by
            have hb := hκ_ts hm
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
            exact hq ⟨h1, ⟨by linarith [hp.2.1, (abs_le.mp hb).2],
              by linarith [hp.2.2, (abs_le.mp hb).1]⟩⟩
          simp [eq_zero_of_notMem_tsupport hκ0]
        · have hρ0 : p.1 - q.1 ∉ tsupport ρ := fun hm ↦ by
            have hb := hρ_ts hm
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
            exact h1 ⟨by linarith [hp.1.1, (abs_le.mp hb).2, ha],
              by linarith [hp.1.2, (abs_le.mp hb).1]⟩
          simp [eq_zero_of_notMem_tsupport hρ0]
      have hweak_p := hweak_diff φ hφ
      have hsub : (∫ q : ℝ × ℝ, w (p - q) * (ρ q.1 * κ q.2)) =
          ∫ q : ℝ × ℝ, w q * (ρ (p.1 - q.1) * κ (p.2 - q.2)) := by
        rw [Measure.volume_eq_prod]
        simpa only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel] using
          integral_sub_left_eq_self (fun q : ℝ × ℝ ↦ w q * (ρ (p.1 - q.1) * κ (p.2 - q.2))) _ p
      rw [hsub, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun q hq ↦ by
        simp [w, indicator_of_notMem (fun hqK ↦ hq (hK_sub hqK))]]
      have hcongr : ∫ q in D, w q * (ρ (p.1 - q.1) * κ (p.2 - q.2)) =
          - ∫ q in D, (u q.1 q.2 - u₀ q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 := by
        rw [← integral_neg]; refine setIntegral_congr_fun hD_meas fun q hqD ↦ ?_
        have hdt_q : deriv (fun s ↦ φ (s, q.2)) q.1 = -(ρ (p.1 - q.1) * κ (p.2 - q.2)) := by
          have hd := ((contDiff_one_of_infty (b_cut.contDiff.mul hI_cd)).differentiable
            one_ne_zero q.1).hasDerivAt.mul_const (θ q.2)
          rw [hd.deriv, hη_deriv q.1 hqD.1]; dsimp only [β, θ]; ring
        rw [hdt_q]; by_cases hqK : q ∈ K
        · simp [w, indicator_of_mem hqK]
        · simp [w, indicator_of_notMem hqK, hout_K q hqK]
      rw [hcongr, hweak_p, neg_zero]
    obtain ⟨hprod_int, hprod_one⟩ := prod_mollifier_integrable_and_integral
      hρ_cd hρ_cs hρ_one hκ_cd hκ_cs hκ_one
    have hpt_Q : ∀ p ∈ Q, |w p| ≤ ∫ r : ℝ × ℝ, (ρ r.1 * κ r.2) * |w (p - r) - w p| := fun p hp ↦ by
      have hint_w : Integrable (fun r : ℝ × ℝ ↦ (ρ r.1 * κ r.2) * w (p - r)) volume := by
        obtain ⟨Cρ, hCρ⟩ := hρ_cs.exists_bound_of_continuous hρ_cd.continuous
        obtain ⟨Cκ, hCκ⟩ := hκ_cs.exists_bound_of_continuous hκ_cd.continuous
        refine (integrable_comp_sub_left_prod hw_int p).norm.const_mul
          (max Cρ 0 * max Cκ 0) |>.mono'
          (((hρ_cd.continuous.comp continuous_fst).mul
            (hκ_cd.continuous.comp continuous_snd)).aestronglyMeasurable.mul
            (hw_int.aestronglyMeasurable.comp_quasiMeasurePreserving
              (measurePreserving_sub_left_prod p).quasiMeasurePreserving))
          (Filter.Eventually.of_forall fun r ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul (abs_mul _ _ |>.trans_le (mul_le_mul ((hCρ r.1).trans (le_max_left _ _))
          ((hCκ r.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)))
          le_rfl (abs_nonneg _) (by positivity)
      have hsub_eq : w p = ∫ r : ℝ × ℝ, (ρ r.1 * κ r.2) * (w p - w (p - r)) := by
        have hz : ∫ r : ℝ × ℝ, (ρ r.1 * κ r.2) * w (p - r) = 0 := by
          simpa [mul_comm] using hconv_zero p hp
        have hd : (fun r : ℝ × ℝ ↦ (ρ r.1 * κ r.2) * w p - (ρ r.1 * κ r.2) * w (p - r)) =
            fun r : ℝ × ℝ ↦ (ρ r.1 * κ r.2) * (w p - w (p - r)) := funext fun _ ↦ by ring
        rw [← hd, integral_sub (hprod_int.mul_const (w p)) hint_w, integral_mul_const, hprod_one,
          one_mul, hz, sub_zero]
      calc |w p| = |∫ r, (ρ r.1 * κ r.2) * (w p - w (p - r))| := by conv_lhs => rw [hsub_eq]
        _ ≤ ∫ r, |(ρ r.1 * κ r.2) * (w p - w (p - r))| := abs_integral_le_integral_abs
        _ = ∫ r, (ρ r.1 * κ r.2) * |w (p - r) - w p| :=
            integral_congr_ae (Filter.Eventually.of_forall fun r ↦ by
              dsimp only
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hρ_nn r.1) (hκ_nn r.2)), abs_sub_comm])
    have hprod_rk_w : Integrable (Function.uncurry fun p r : ℝ × ℝ ↦
        (ρ r.1 * κ r.2) * |w (p - r) - w p|) ((volume.restrict Q).prod volume) := by
      let K_r : Set (ℝ × ℝ) := Metric.closedBall 0 δ ×ˢ Metric.closedBall 0 δ
      obtain ⟨Cρ, hCρ⟩ := hρ_cs.exists_bound_of_continuous hρ_cd.continuous
      obtain ⟨Cκ, hCκ⟩ := hκ_cs.exists_bound_of_continuous hκ_cd.continuous
      have hmp_s : QuasiMeasurePreserving (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ pr.1 - pr.2)
          ((volume.restrict Q).prod volume) volume := quasiMeasurePreserving_sub_prod
      have hm : AEStronglyMeasurable (Function.uncurry fun p r : ℝ × ℝ ↦
          (ρ r.1 * κ r.2) * |w (p - r) - w p|) ((volume.restrict Q).prod volume) :=
        ((hρ_cd.continuous.comp (continuous_fst.comp continuous_snd)).mul
          (hκ_cd.continuous.comp (continuous_snd.comp continuous_snd))).aestronglyMeasurable.mul
          ((hw_int.aestronglyMeasurable.comp_quasiMeasurePreserving hmp_s).sub
            ((hw_int.aestronglyMeasurable.comp_fst (ν := (volume : Measure (ℝ × ℝ)))).mono_measure
              (Measure.prod_mono Measure.restrict_le_self le_rfl))).norm
      have hQK_fin : ((volume.restrict Q).prod volume) (Q ×ˢ K_r) ≠ (∞ : ℝ≥0∞) := by
        rw [Measure.prod_prod, Measure.restrict_apply_self]
        exact (ENNReal.mul_lt_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top
          ((ProperSpace.isCompact_closedBall (0 : ℝ) δ).prod
            (ProperSpace.isCompact_closedBall (0 : ℝ) δ)).measure_lt_top).ne
      let M_dom : ℝ := (max Cρ 0 * max Cκ 0) * (2 * (Bu + B₀))
      have hM_dom_nn : 0 ≤ M_dom := by dsimp only [M_dom]; positivity
      refine ((integrableOn_const (C := M_dom) hQK_fin).integrable_indicator
        ((measurableSet_Icc.prod measurableSet_Icc).prod
          (measurableSet_closedBall.prod measurableSet_closedBall))).mono hm ?_
      have hwb_all : ∀ᵐ q ∂volume, |w q| ≤ Bu + B₀ :=
        ae_abs_indicator_le hK_meas (by positivity) hw_b
      filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hwb_all)).and
        (hmp_s.ae hwb_all), Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc))] with pr ⟨hp1, hp2⟩ hprQ
      by_cases hmem : pr ∈ Q ×ˢ K_r
      · rw [indicator_of_mem hmem, Real.norm_of_nonneg hM_dom_nn]
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (hρ_nn pr.2.1) (hκ_nn pr.2.2)) (abs_nonneg _))]
        have h := abs_sub_le (w (pr.1 - pr.2)) 0 (w pr.1); rw [sub_zero, zero_sub, abs_neg] at h
        have hρ_le : ρ pr.2.1 ≤ max Cρ 0 :=
          (le_abs_self _).trans ((Real.norm_eq_abs (ρ pr.2.1) ▸ hCρ pr.2.1).trans (le_max_left _ _))
        have hκ_le : κ pr.2.2 ≤ max Cκ 0 :=
          (le_abs_self _).trans ((Real.norm_eq_abs (κ pr.2.2) ▸ hCκ pr.2.2).trans (le_max_left _ _))
        exact mul_le_mul (mul_le_mul hρ_le hκ_le (hκ_nn pr.2.2) (le_max_right _ _))
          (by linarith) (abs_nonneg _) (by positivity)
      · rw [indicator_of_notMem hmem, norm_zero]
        dsimp only [Function.uncurry]
        have hr_not : pr.2 ∉ K_r := fun hrK ↦ hmem ⟨hprQ, hrK⟩
        rcases not_and_or.mp hr_not with hr1 | hr2
        · rw [eq_zero_of_notMem_tsupport fun hm ↦ hr1 (hρ_ts hm)]; simp
        · rw [eq_zero_of_notMem_tsupport fun hm ↦ hr2 (hκ_ts hm)]; simp
    have hi_Q : IntegrableOn (fun p : ℝ × ℝ ↦ |w p|) Q volume := hw_int.abs.integrableOn
    have hbound_r : ∀ r : ℝ × ℝ,
        (∫ p in Q, (ρ r.1 * κ r.2) * |w (p - r) - w p|) ≤ (ρ r.1 * κ r.2) * ε := fun r ↦ by
      rw [integral_const_mul]
      by_cases hr : r.1 ∈ tsupport ρ ∧ r.2 ∈ tsupport κ
      · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hρ_nn r.1) (hκ_nn r.2))
        have hr1 : ‖r.1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hρ_ts hr.1
        have hr2 : ‖r.2‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hκ_ts hr.2
        have hδ_lt_δ₁ : δ < δ₁ :=
          (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
        have htr := hδ₁ (show dist r 0 < δ₁ by
          rw [dist_zero_right, Prod.norm_def]; exact (max_le hr1 hr2).trans_lt hδ_lt_δ₁)
        rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
        have hint_r : Integrable (fun p ↦ |w (p - r) - w p|) volume :=
          (((Measure.volume_eq_prod ℝ ℝ ▸ hw_int).comp_sub_right r).sub
            (Measure.volume_eq_prod ℝ ℝ ▸ hw_int)).abs
        exact (setIntegral_le_integral hint_r
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).trans
          (by simpa [Real.norm_eq_abs] using htr.le)
      · rcases not_and_or.mp hr with h1 | h2
        · simp [eq_zero_of_notMem_tsupport h1]
        · simp [eq_zero_of_notMem_tsupport h2]
    calc ∫ p in Q, |w p|
        ≤ ∫ p in Q, ∫ r : ℝ × ℝ, (ρ r.1 * κ r.2) * |w (p - r) - w p| :=
          setIntegral_mono_on hi_Q hprod_rk_w.integral_prod_left
            (measurableSet_Icc.prod measurableSet_Icc) hpt_Q
      _ = ∫ r : ℝ × ℝ, ∫ p in Q, (ρ r.1 * κ r.2) * |w (p - r) - w p| :=
          integral_integral_swap hprod_rk_w
      _ ≤ ∫ r : ℝ × ℝ, (ρ r.1 * κ r.2) * ε :=
          integral_mono hprod_rk_w.integral_prod_right (hprod_int.mul_const ε) hbound_r
      _ = 0 + ε := by rw [integral_mul_const, hprod_one, one_mul, zero_add]
  have hu_ae := ae_eq_of_eqOn_boxes hu.memLp_top.aestronglyMeasurable hu_c_m
    hu_b_max huc_b_max hbox_zero
  exact hu_c_ent.congr_ae Filter.EventuallyEq.rfl hu_ae.symm

end ZeroFlux

end ScalarConservation
