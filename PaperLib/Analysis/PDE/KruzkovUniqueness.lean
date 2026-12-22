module

public import PaperLib.Analysis.PDE.KruzkovCauchy

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Kružkov Doubling-of-Variables and Uniqueness for One-Dimensional Scalar Conservation Laws

Establishes the Kružkov doubling-of-variables entropy inequality
(`ScalarConservation.satisfiesKruzkovEntropy1DOn_doubling`), finite-speed cone $L^1$ contraction
(`ScalarConservation.boundaryEntropy_cone_integral_le`), and almost-everywhere uniqueness
(`ScalarConservation.boundaryEntropy_uniqueness_ae`) for global boundary Kružkov entropy solutions
of $\partial_t u + \partial_x (f(u)) = 0$ on $(0, \infty) \times \mathbb{R}$ with locally Lipschitz
flux $f$ and bounded data $u_0 \in L^\infty(\mathbb{R})$ under standard Lean axioms.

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
    have h1 := ((LipschitzWith.id.const_min B).const_max (-B)).dist_le_mul x y
    simpa using h1
  exact (hf.dist_le_mul _ (hcl x) _ (hcl y)).trans
    (mul_le_mul_of_nonneg_left hlip (NNReal.coe_nonneg L))

private lemma lipschitzWith_kruzkovFlux_pair {fc : ℝ → ℝ} {L : ℝ≥0} (hfc : LipschitzWith L fc) :
    LipschitzWith (2 * L) (fun ab : ℝ × ℝ ↦ TauCeti.PDE.kruzkovFlux fc ab.2 ab.1) := by
  have hlip : ∀ x z, |fc x - fc z| ≤ (L : ℝ) * |x - z| :=
    fun x z ↦ by simpa [Real.dist_eq] using hfc.dist_le_mul x z
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_; rw [Real.dist_eq]
  have h1 := TauCeti.PDE.abs_kruzkovFlux_sub_le hlip p.2 p.1 q.1
  have h2 : |TauCeti.PDE.kruzkovFlux fc p.2 q.1 - TauCeti.PDE.kruzkovFlux fc q.2 q.1| ≤
      (L : ℝ) * |p.2 - q.2| := by
    rw [TauCeti.PDE.kruzkovFlux_comm fc p.2 q.1, TauCeti.PDE.kruzkovFlux_comm fc q.2 q.1]
    exact TauCeti.PDE.abs_kruzkovFlux_sub_le hlip q.1 p.2 q.2
  have hd1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  push_cast; linarith [abs_sub_le (TauCeti.PDE.kruzkovFlux fc p.2 p.1)
    (TauCeti.PDE.kruzkovFlux fc p.2 q.1) (TauCeti.PDE.kruzkovFlux fc q.2 q.1),
    mul_le_mul_of_nonneg_left hd1 (NNReal.coe_nonneg L),
    mul_le_mul_of_nonneg_left hd2 (NNReal.coe_nonneg L)]

private lemma abs_kruzkovFlux_le_of_lip {fc : ℝ → ℝ} {L : ℝ≥0} (hfc : LipschitzWith L fc)
    (k u : ℝ) : |TauCeti.PDE.kruzkovFlux fc k u| ≤ (L : ℝ) * |u - k| := by
  have h := TauCeti.PDE.abs_kruzkovFlux_sub_le
    (fun x z ↦ by simpa [Real.dist_eq] using hfc.dist_le_mul x z) k u k
  rwa [TauCeti.PDE.kruzkovFlux_self, sub_zero] at h

private lemma deriv_tx_eq_zero_of_notMem_tsupport {φ : ℝ × ℝ → ℝ} (hφ1 : ContDiff ℝ 1 φ)
    {p : ℝ × ℝ} (hp : p ∉ tsupport φ) :
    deriv (fun s ↦ φ (s, p.2)) p.1 = 0 ∧ deriv (fun y ↦ φ (p.1, y)) p.2 = 0 :=
  have hfd0 := fderiv_eq_zero_of_notMem_tsupport hp
  ⟨by rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp,
   by rw [deriv_snd_eq_fderiv_real hφ1 p, hfd0]; simp⟩

private lemma measurePreserving_sub_left_prod (p : ℝ × ℝ) :
    MeasurePreserving (fun q : ℝ × ℝ ↦ p - q) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (volume.measurePreserving_sub_left p.1).prod (volume.measurePreserving_sub_left p.2)

private lemma measurePreserving_sub_right_prod (r : ℝ × ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ p - r) volume volume := by
  rw [Measure.volume_eq_prod]
  convert (measurePreserving_add_right volume (-r.1)).prod
    (measurePreserving_add_right volume (-r.2)) using 1
  ext ⟨x, y⟩ <;> simp [sub_eq_add_neg]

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

private lemma deriv_scaled_ramp {α : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (a ε t : ℝ) :
    deriv (fun s ↦ α ((s - a) / ε)) t = ε⁻¹ * deriv α ((t - a) / ε) := by
  have h1 : HasDerivAt (fun s ↦ (s - a) / ε) (1 / ε) t :=
    ((hasDerivAt_id t).sub_const a).div_const ε
  simpa only [Function.comp_def, one_div, mul_comm] using
    ((hα.differentiable one_ne_zero ((t - a) / ε)).hasDerivAt.comp t h1).deriv

private lemma integral_deriv_ramp_Ioi {α : ℝ → ℝ} (hα_cd : ContDiff ℝ ∞ α)
    (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1)
    (hα_ts : tsupport (deriv α) ⊆ Ioo (0 : ℝ) 1) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∫ t in Ioi (0 : ℝ), ε⁻¹ * deriv α ((t - a) / ε) = 1 := by
  have hα1_cd := contDiff_one_of_infty hα_cd
  have hind : (Ioi (0 : ℝ)).indicator (fun t ↦ ε⁻¹ * deriv α ((t - a) / ε)) =
      (Ioc a (a + ε)).indicator (fun t ↦ ε⁻¹ * deriv α ((t - a) / ε)) := by
    ext t; by_cases hmem : t ∈ Ioc a (a + ε)
    · rw [indicator_of_mem (lt_of_le_of_lt ha hmem.1), indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]; by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht0]; have hnot : (t - a) / ε ∉ tsupport (deriv α) := fun hm ↦ by
          have hoo := hα_ts hm; rw [mem_Ioo, lt_div_iff₀ hε, div_lt_iff₀ hε] at hoo
          exact hmem ⟨by linarith, by linarith⟩
        simp [eq_zero_of_notMem_tsupport hnot]
      · rw [indicator_of_notMem ht0]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + ε),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      rw [← deriv_scaled_ramp hα1_cd a ε t]
      exact ((hα1_cd.comp ((contDiff_id.sub contDiff_const).div_const ε)).differentiable
        one_ne_zero t).hasDerivAt)
      (Continuous.intervalIntegrable (by have hd := hα1_cd.continuous_deriv le_rfl; fun_prop)
        a (a + ε))]
  simp only [Function.comp_def, id_eq]
  rw [show (a + ε - a) / ε = 1 by field_simp; ring, show (a - a) / ε = 0 by simp,
    hα1 1 le_rfl, hα0 0 le_rfl, sub_zero]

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
    have hdiv : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hz := hbox (1 / ((n : ℝ) + 2)) ((n : ℝ) + 1) ((n : ℝ) + 1) (by positivity)
      (by linarith) (by positivity)
    have hQ_sub : Q n ⊆ D := fun p hp ↦
      ⟨mem_Ioi.mpr (lt_of_lt_of_le (by positivity) hp.1.1), trivial⟩
    have hi : IntegrableOn (fun p : ℝ × ℝ ↦ |u p.1 p.2 - v p.1 p.2|) (Q n) volume :=
      Integrable.mono' (integrableOn_const (C := 2 * B)
          (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
        ((hu_m.sub hv_m).norm.mono_set hQ_sub)
        (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ_sub hub,
              ae_restrict_of_ae_restrict_of_subset hQ_sub hvb] with p hp hq
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            have huv := abs_sub_le (u p.1 p.2) 0 (v p.1 p.2)
            rw [sub_zero, zero_sub, abs_neg] at huv; linarith)
    exact ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hi).mp hz).mono fun p hp ↦ sub_eq_zero.mp (abs_eq_zero.mp hp)
  have hcov : D ⊆ ⋃ n : ℕ, Q n := fun p hp ↦ by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / p.1); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max p.1 |p.2|)
    let n := max N₁ N₂; refine mem_iUnion.mpr ⟨n, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hp.1]
      exact hN₁.le.trans (by exact_mod_cast (le_max_left N₁ N₂).trans (Nat.le_add_right n 2))
    · exact (le_max_left _ _).trans (hN₂.le.trans (by
        exact_mod_cast (le_max_right N₁ N₂).trans (Nat.le_add_right n 1)))
    · exact abs_le.mp ((le_max_right _ _).trans (hN₂.le.trans (by
        exact_mod_cast (le_max_right N₁ N₂).trans (Nat.le_add_right n 1))))
  change ∀ᵐ p ∂volume.restrict D, Function.uncurry u p = Function.uncurry v p
  rw [ae_iff, Measure.restrict_apply' (measurableSet_Ioi.prod MeasurableSet.univ)]
  have hsub : {p | ¬ Function.uncurry u p = Function.uncurry v p} ∩ D ⊆
      ⋃ n : ℕ, {p | ¬ Function.uncurry u p = Function.uncurry v p} ∩ Q n := fun p hp ↦ by
    rcases mem_iUnion.mp (hcov hp.2) with ⟨n, hn⟩; exact mem_iUnion.mpr ⟨n, hp.1, hn⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n ↦ by
    rw [← Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc)]
    exact ae_iff.mp (hQ_ae n))

end SharedHelpers

/-! ### Section 1: Preliminary Bounds, Mollifiers, and Kružkov Doubling -/

section Doubling

private lemma kruzkovDiff_norm_le {fc : ℝ → ℝ} {L : ℝ≥0} (hfc : LipschitzWith L fc)
    {B Cdt Cdx u v dt dx : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) (hdt : |dt| ≤ Cdt) (hdx : |dx| ≤ Cdx) :
    ‖|u - v| * dt + TauCeti.PDE.kruzkovFlux fc v u * dx‖ ≤
      2 * B * Cdt + 2 * (L : ℝ) * B * Cdx := by
  have huv : |u - v| ≤ 2 * B := by
    have h := abs_sub_le u 0 v; rw [sub_zero, zero_sub, abs_neg] at h; linarith
  have hfl : |TauCeti.PDE.kruzkovFlux fc v u| ≤ 2 * (L : ℝ) * B :=
    (abs_kruzkovFlux_le_of_lip hfc v u).trans
      ((mul_le_mul_of_nonneg_left huv (NNReal.coe_nonneg L)).trans_eq (by ring))
  have h1 : ‖|u - v| * dt‖ ≤ 2 * B * Cdt := by
    rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul huv hdt (abs_nonneg _) (by linarith [abs_nonneg (u - v)])
  have h2 : ‖TauCeti.PDE.kruzkovFlux fc v u * dx‖ ≤ 2 * (L : ℝ) * B * Cdx := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul hfl hdx (abs_nonneg _)
      (by linarith [abs_nonneg (TauCeti.PDE.kruzkovFlux fc v u)])
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma kruzkovDiff_sub_le {fc : ℝ → ℝ} {L : ℝ≥0} (hfc : LipschitzWith L fc)
    (u v₁ v₀ dt dx : ℝ) :
    (|u - v₁| * dt + TauCeti.PDE.kruzkovFlux fc v₁ u * dx) -
      (|u - v₀| * dt + TauCeti.PDE.kruzkovFlux fc v₀ u * dx) ≤
      (|dt| + (L : ℝ) * |dx|) * |v₁ - v₀| := by
  have h1 : |(|u - v₁| - |u - v₀|) * dt| ≤ |dt| * |v₁ - v₀| := by
    rw [abs_mul, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |(|u - v₁| - |u - v₀|)| ≤ |(u - v₁) - (u - v₀)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |v₁ - v₀| := by rw [show u - v₁ - (u - v₀) = -(v₁ - v₀) by ring, abs_neg]
  have h2 : |(TauCeti.PDE.kruzkovFlux fc v₁ u - TauCeti.PDE.kruzkovFlux fc v₀ u) * dx| ≤
      (L : ℝ) * |dx| * |v₁ - v₀| := by
    rw [abs_mul, mul_comm, TauCeti.PDE.kruzkovFlux_comm fc v₁ u,
      TauCeti.PDE.kruzkovFlux_comm fc v₀ u]
    have hfl := TauCeti.PDE.abs_kruzkovFlux_sub_le
      (fun x z ↦ by simpa [Real.dist_eq] using hfc.dist_le_mul x z) u v₁ v₀
    exact (mul_le_mul_of_nonneg_left hfl (abs_nonneg _)).trans_eq (by ring)
  calc (|u - v₁| * dt + TauCeti.PDE.kruzkovFlux fc v₁ u * dx) -
        (|u - v₀| * dt + TauCeti.PDE.kruzkovFlux fc v₀ u * dx)
      = (|u - v₁| - |u - v₀|) * dt +
          (TauCeti.PDE.kruzkovFlux fc v₁ u - TauCeti.PDE.kruzkovFlux fc v₀ u) * dx := by ring
    _ ≤ |(|u - v₁| - |u - v₀|) * dt| +
          |(TauCeti.PDE.kruzkovFlux fc v₁ u - TauCeti.PDE.kruzkovFlux fc v₀ u) * dx| :=
        add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ (|dt| + (L : ℝ) * |dx|) * |v₁ - v₀| := by linarith

private lemma kruzkovDiff_integrableOn {fc : ℝ → ℝ} {L : ℝ≥0} (hfc : LipschitzWith L fc)
    {u w : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu_m : AEStronglyMeasurable u (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)))
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)))
    (hub : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |u p| ≤ B)
    (hwb : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |w p| ≤ B)
    {φ : ℝ × ℝ → ℝ} (hφ : IsSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      |u p - w p| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux fc (w p) (u p) * deriv (fun y ↦ φ (p.1, y)) p.2)
      (Ioi (0 : ℝ) ×ˢ univ) volume := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hdt := (integrable_deriv_t_smoothCompactTest hφ).integrableOn (s := D)
  have hdx := (integrable_deriv_x_smoothCompactTest hφ).integrableOn (s := D)
  refine ((hdt.norm.const_mul (2 * B)).mono' ((hu_m.sub hw_m).norm.mul hdt.aestronglyMeasurable)
    (by filter_upwards [hub, hwb] with p hp hq
        change ‖|u p - w p| * deriv (fun s ↦ φ (s, p.2)) p.1‖ ≤
          2 * B * ‖deriv (fun s ↦ φ (s, p.2)) p.1‖
        rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
        have huv : |u p - w p| ≤ 2 * B := by
          have h := abs_sub_le (u p) 0 (w p); rw [sub_zero, zero_sub, abs_neg] at h; linarith
        exact mul_le_mul huv le_rfl (abs_nonneg _) (by positivity))).add
    ((hdx.norm.const_mul (2 * (L : ℝ) * B)).mono'
      (((lipschitzWith_kruzkovFlux_pair hfc).continuous.comp_aestronglyMeasurable
        (hu_m.prodMk hw_m)).mul hdx.aestronglyMeasurable) (by
          filter_upwards [hub, hwb] with p hp hq
          change ‖TauCeti.PDE.kruzkovFlux fc (w p) (u p) * deriv (fun y ↦ φ (p.1, y)) p.2‖ ≤
            2 * (L : ℝ) * B * ‖deriv (fun y ↦ φ (p.1, y)) p.2‖
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          have huv : |u p - w p| ≤ 2 * B := by
            have h := abs_sub_le (u p) 0 (w p); rw [sub_zero, zero_sub, abs_neg] at h; linarith
          have hfl : |TauCeti.PDE.kruzkovFlux fc (w p) (u p)| ≤ 2 * (L : ℝ) * B :=
            (abs_kruzkovFlux_le_of_lip hfc (w p) (u p)).trans
              ((mul_le_mul_of_nonneg_left huv (NNReal.coe_nonneg L)).trans_eq (by ring))
          exact mul_le_mul hfl le_rfl (abs_nonneg _) (by positivity)))

private lemma doubling_1d_mol_step {fc : ℝ → ℝ} {L : ℝ≥0} (hfc : LipschitzWith L fc)
    {u v : ℝ × ℝ → ℝ}
    (hu : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) fc u)
    (hv : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) fc v)
    {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |u p| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |v p| ≤ B)
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hφ_min : ∀ p ∈ tsupport φ, 2 * δ₀ < p.1)
    {ρ : ℝ → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ)
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_ts : tsupport ρ ⊆ Metric.closedBall 0 δ₀)
    {κ : ℝ → ℝ} (hκ_cd : ContDiff ℝ ∞ κ) (hκ_cs : HasCompactSupport κ)
    (hκ_nn : ∀ x, 0 ≤ κ x) (hκ_ts : tsupport κ ⊆ Metric.closedBall 0 1) :
    (0 ≤ ∫ r : ℝ × ℝ, (ρ r.1 * κ r.2) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      (|u p - (Ioi (0 : ℝ) ×ˢ univ).indicator v (p - r)| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux fc ((Ioi (0 : ℝ) ×ˢ univ).indicator v (p - r)) (u p) *
          deriv (fun y ↦ φ (p.1, y)) p.2)) ∧
    Integrable (fun r : ℝ × ℝ ↦ (ρ r.1 * κ r.2) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      (|u p - (Ioi (0 : ℝ) ×ˢ univ).indicator v (p - r)| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux fc ((Ioi (0 : ℝ) ×ˢ univ).indicator v (p - r)) (u p) *
          deriv (fun y ↦ φ (p.1, y)) p.2)) volume := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ; let μD : Measure (ℝ × ℝ) := volume.restrict D
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hφs := hφ.isSmoothCompactTestOn; have hφ1 := contDiff_one_of_infty hφs.contDiff
  have hρ1 := contDiff_one_of_infty hρ_cd; have hκ1 := contDiff_one_of_infty hκ_cd
  let Φ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q ↦ φ p * ρ (p.1 - q.1) * κ (p.2 - q.2)
  have hΦ_test_p : ∀ q, IsNonnegSmoothCompactTestOn D (fun p ↦ Φ p q) := fun q ↦
    ⟨⟨((hφs.contDiff.mul (hρ_cd.comp (contDiff_fst.sub contDiff_const))).mul
        (hκ_cd.comp (contDiff_snd.sub contDiff_const))),
      HasCompactSupport.of_support_subset_isCompact hφs.hasCompactSupport.isCompact fun p hp ↦
        subset_tsupport φ fun h0 ↦ Function.mem_support.mp hp (by dsimp only [Φ]; rw [h0]; ring),
      fun p hp ↦ hφs.tsupport_subset (closure_minimal (fun p' hp' ↦
        subset_tsupport φ fun h0 ↦ Function.mem_support.mp hp' (by dsimp only [Φ]; rw [h0]; ring))
        (isClosed_tsupport φ) hp)⟩,
      fun p ↦ mul_nonneg (mul_nonneg (hφ.nonneg p) (hρ_nn _)) (hκ_nn _)⟩
  have hΦ_test_q : ∀ p, IsNonnegSmoothCompactTestOn D (fun q ↦ Φ p q) := fun p ↦ by
    refine ⟨⟨((contDiff_const.mul (hρ_cd.comp (contDiff_const.sub contDiff_fst))).mul
        (hκ_cd.comp (contDiff_const.sub contDiff_snd))),
      HasCompactSupport.of_support_subset_isCompact
        ((ProperSpace.isCompact_closedBall p.1 δ₀).prod (ProperSpace.isCompact_closedBall p.2 1))
        fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
      fun q ↦ mul_nonneg (mul_nonneg (hφ.nonneg p) (hρ_nn _)) (hκ_nn _)⟩
    · have hρq := hρ_ts (subset_tsupport ρ fun h0 ↦
        Function.mem_support.mp hq (by dsimp only [Φ]; rw [h0]; ring))
      have hκq := hκ_ts (subset_tsupport κ fun h0 ↦
        Function.mem_support.mp hq (by dsimp only [Φ]; rw [h0]; ring))
      rw [Metric.mem_closedBall, dist_zero_right] at hρq hκq
      exact ⟨by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hρq,
        by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hκq⟩
    · by_cases hp : p ∈ tsupport φ
      · have hsub : tsupport (fun q ↦ Φ p q) ⊆ Metric.closedBall p.1 δ₀ ×ˢ univ :=
          closure_minimal (fun q' hq' ↦ by
            have hρq := hρ_ts (subset_tsupport ρ fun h0 ↦
              Function.mem_support.mp hq' (by dsimp only [Φ]; rw [h0]; ring))
            rw [Metric.mem_closedBall, dist_zero_right] at hρq
            exact ⟨by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hρq, trivial⟩)
            (Metric.isClosed_closedBall.prod isClosed_univ)
        have hq1 := (hsub hq).1; rw [Metric.mem_closedBall, Real.dist_eq] at hq1
        exact ⟨mem_Ioi.mpr (by linarith [hφ_min p hp, (abs_le.mp hq1).1]), trivial⟩
      · have h0 : (fun q ↦ Φ p q) = 0 := funext fun q ↦ by simp [Φ, eq_zero_of_notMem_tsupport hp]
        rw [h0, tsupport_zero] at hq; exact hq.elim
  have hdt_p : ∀ p q : ℝ × ℝ, deriv (fun s ↦ Φ (s, p.2) q) p.1 =
      deriv (fun s ↦ φ (s, p.2)) p.1 * ρ (p.1 - q.1) * κ (p.2 - q.2) +
        φ p * deriv ρ (p.1 - q.1) * κ (p.2 - q.2) := fun p q ↦ by
    have hd1 : HasDerivAt (fun s ↦ φ (s, p.2)) (deriv (fun s ↦ φ (s, p.2)) p.1) p.1 :=
      ((hφ1.comp ((contDiff_id (𝕜 := ℝ) (E := ℝ)).prodMk
        (contDiff_const (c := p.2)))).differentiable one_ne_zero p.1).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ ρ (s - q.1)) (deriv ρ (p.1 - q.1)) p.1 := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hρ1.differentiable one_ne_zero (p.1 - q.1)).hasDerivAt.comp p.1
          ((hasDerivAt_id p.1).sub_const q.1)
    convert ((hd1.mul hd2).mul_const (κ (p.2 - q.2))).deriv using 1; ring
  have hdt_q : ∀ p q : ℝ × ℝ, deriv (fun s ↦ Φ p (s, q.2)) q.1 =
      -(φ p * deriv ρ (p.1 - q.1) * κ (p.2 - q.2)) := fun p q ↦ by
    have hd2 : HasDerivAt (fun s ↦ ρ (p.1 - s)) (-deriv ρ (p.1 - q.1)) q.1 := by
      simpa only [Function.comp_def, id_eq, zero_sub, mul_neg, mul_one] using
        (hρ1.differentiable one_ne_zero (p.1 - q.1)).hasDerivAt.comp q.1
          ((hasDerivAt_const q.1 p.1).sub (hasDerivAt_id q.1))
    convert ((hd2.const_mul (φ p)).mul_const (κ (p.2 - q.2))).deriv using 1; ring
  have hdx_p : ∀ p q : ℝ × ℝ, deriv (fun y ↦ Φ (p.1, y) q) p.2 =
      deriv (fun y ↦ φ (p.1, y)) p.2 * ρ (p.1 - q.1) * κ (p.2 - q.2) +
        φ p * ρ (p.1 - q.1) * deriv κ (p.2 - q.2) := fun p q ↦ by
    have hd1 : HasDerivAt (fun y ↦ φ (p.1, y)) (deriv (fun y ↦ φ (p.1, y)) p.2) p.2 :=
      ((hφ1.comp ((contDiff_const (c := p.1)).prodMk
        (contDiff_id (𝕜 := ℝ) (E := ℝ)))).differentiable one_ne_zero p.2).hasDerivAt
    have hd2 : HasDerivAt (fun y ↦ κ (y - q.2)) (deriv κ (p.2 - q.2)) p.2 := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hκ1.differentiable one_ne_zero (p.2 - q.2)).hasDerivAt.comp p.2
          ((hasDerivAt_id p.2).sub_const q.2)
    convert ((hd1.mul_const (ρ (p.1 - q.1))).mul hd2).deriv using 1
  have hdx_q : ∀ p q : ℝ × ℝ, deriv (fun y ↦ Φ p (q.1, y)) q.2 =
      -(φ p * ρ (p.1 - q.1) * deriv κ (p.2 - q.2)) := fun p q ↦ by
    have hd2 : HasDerivAt (fun y ↦ κ (p.2 - y)) (-deriv κ (p.2 - q.2)) q.2 := by
      simpa only [Function.comp_def, id_eq, zero_sub, mul_neg, mul_one] using
        (hκ1.differentiable one_ne_zero (p.2 - q.2)).hasDerivAt.comp q.2
          ((hasDerivAt_const q.2 p.2).sub (hasDerivAt_id q.2))
    convert (hd2.const_mul (φ p * ρ (p.1 - q.1))).deriv using 1; ring
  let H₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
    |u pq.1 - v pq.2| * deriv (fun s ↦ Φ (s, pq.1.2) pq.2) pq.1.1 +
      TauCeti.PDE.kruzkovFlux fc (v pq.2) (u pq.1) * deriv (fun y ↦ Φ (pq.1.1, y) pq.2) pq.1.2
  let H₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
    |v pq.2 - u pq.1| * deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1 +
      TauCeti.PDE.kruzkovFlux fc (u pq.1) (v pq.2) * deriv (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2
  obtain ⟨Rφ, hRφ⟩ := hφs.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ)) := Metric.closedBall (0 : ℝ × ℝ) (max Rφ 0 + 1) ×ˢ
    Metric.closedBall (0 : ℝ × ℝ) (max Rφ 0 + max δ₀ 1 + 2)
  have hK_comp : IsCompact K :=
    (ProperSpace.isCompact_closedBall _ _).prod (ProperSpace.isCompact_closedBall _ _)
  have hK_fin : (μD.prod μD) K ≠ (∞ : ℝ≥0∞) :=
    ((show (μD.prod μD) K ≤ (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) K by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self K).trans_lt
      hK_comp.measure_lt_top).ne
  have hK_zero : ∀ pq ∉ K, H₁ pq = 0 ∧ H₂ pq = 0 := fun pq hpq ↦ by
    have hnot : pq.1 ∉ tsupport φ ∨ pq.1.1 - pq.2.1 ∉ tsupport ρ ∨
        pq.1.2 - pq.2.2 ∉ tsupport κ := by
      by_contra hall; push Not at hall
      have hp_mem := hRφ hall.1
      have hp_norm := hp_mem; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def,
        Real.norm_eq_abs, Real.norm_eq_abs] at hp_norm
      have hρb := hρ_ts hall.2.1; have hκb := hκ_ts hall.2.2
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hρb hκb
      refine hpq ⟨Metric.closedBall_subset_closedBall (by linarith [le_max_left Rφ 0]) hp_mem, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have hp1 : |pq.1.1| ≤ max Rφ 0 := (le_max_left _ _).trans
        (hp_norm.trans (le_max_left Rφ 0))
      have hp2 : |pq.1.2| ≤ max Rφ 0 := (le_max_right _ _).trans
        (hp_norm.trans (le_max_left Rφ 0))
      have ha1 : |pq.2.1| ≤ |pq.1.1| + |pq.1.1 - pq.2.1| := by
        have h := abs_sub_le pq.2.1 pq.1.1 0
        simp only [sub_zero, abs_sub_comm pq.2.1 pq.1.1] at h; linarith
      have ha2 : |pq.2.2| ≤ |pq.1.2| + |pq.1.2 - pq.2.2| := by
        have h := abs_sub_le pq.2.2 pq.1.2 0
        simp only [sub_zero, abs_sub_comm pq.2.2 pq.1.2] at h; linarith
      exact max_le (by linarith [le_max_left δ₀ 1]) (by linarith [le_max_right δ₀ 1])
    rcases hnot with h1 | h2 | h3
    · obtain ⟨hdt0, hdx0⟩ := deriv_tx_eq_zero_of_notMem_tsupport hφ1 h1
      exact ⟨by simp [H₁, hdt_p, hdx_p, eq_zero_of_notMem_tsupport h1, hdt0, hdx0],
        by simp [H₂, hdt_q, hdx_q, eq_zero_of_notMem_tsupport h1]⟩
    · exact ⟨by simp [H₁, hdt_p, hdx_p, eq_zero_of_notMem_tsupport h2,
          deriv_eq_zero_of_notMem_tsupport h2],
        by simp [H₂, hdt_q, hdx_q, eq_zero_of_notMem_tsupport h2,
          deriv_eq_zero_of_notMem_tsupport h2]⟩
    · exact ⟨by simp [H₁, hdt_p, hdx_p, eq_zero_of_notMem_tsupport h3,
          deriv_eq_zero_of_notMem_tsupport h3],
        by simp [H₂, hdt_q, hdx_q, eq_zero_of_notMem_tsupport h3,
          deriv_eq_zero_of_notMem_tsupport h3]⟩
  have hdt_φ_cont := continuous_deriv_t_real hφ1; have hdx_φ_cont := continuous_deriv_x_real hφ1
  have hu_m := hu.locallyIntegrableOn.aestronglyMeasurable.comp_fst (ν := μD)
  have hv_m := hv.locallyIntegrableOn.aestronglyMeasurable.comp_snd (μ := μD)
  have huv_b : ∀ᵐ pq ∂μD.prod μD, |u pq.1| ≤ B ∧ |v pq.2| ≤ B :=
    (Measure.quasiMeasurePreserving_fst.ae hub).and (Measure.quasiMeasurePreserving_snd.ae hvb)
  have hflux_m := (lipschitzWith_kruzkovFlux_pair hfc).continuous.comp_aestronglyMeasurable
    (hu_m.prodMk hv_m)
  have hρc := hρ_cd.continuous; have hκc := hκ_cd.continuous
  have hρdc := hρ1.continuous_deriv le_rfl; have hκdc := hκ1.continuous_deriv le_rfl
  have hφc := hφs.contDiff.continuous
  have hst : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ pq.1.1 - pq.2.1) := by fun_prop
  have hsx : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ pq.1.2 - pq.2.2) := by fun_prop
  have hcA : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      deriv (fun s ↦ Φ (s, pq.1.2) pq.2) pq.1.1) := by
    simp_rw [hdt_p]
    exact (((hdt_φ_cont.comp continuous_fst).mul (hρc.comp hst)).mul (hκc.comp hsx)).add
      (((hφc.comp continuous_fst).mul (hρdc.comp hst)).mul (hκc.comp hsx))
  have hcB : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1) := by simp_rw [hdt_q]; fun_prop
  have hcC : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      deriv (fun y ↦ Φ (pq.1.1, y) pq.2) pq.1.2) := by
    simp_rw [hdx_p]
    exact (((hdx_φ_cont.comp continuous_fst).mul (hρc.comp hst)).mul (hκc.comp hsx)).add
      (((hφc.comp continuous_fst).mul (hρc.comp hst)).mul (hκdc.comp hsx))
  have hcD : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      deriv (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2) := by simp_rw [hdx_q]; fun_prop
  obtain ⟨cA, hcA_b⟩ := hK_comp.exists_bound_of_continuousOn hcA.continuousOn
  obtain ⟨cB, hcB_b⟩ := hK_comp.exists_bound_of_continuousOn hcB.continuousOn
  obtain ⟨cC, hcC_b⟩ := hK_comp.exists_bound_of_continuousOn hcC.continuousOn
  obtain ⟨cD, hcD_b⟩ := hK_comp.exists_bound_of_continuousOn hcD.continuousOn
  let C₁ := max (max cA cB) (max cC cD) |> (max · 0)
  have hdom_nn : 0 ≤ 2 * B * C₁ + 2 * (L : ℝ) * B * C₁ := by positivity
  have hm_int : ∀ {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}, AEStronglyMeasurable F (μD.prod μD) →
      (∀ᵐ pq ∂μD.prod μD, pq ∈ K → ‖F pq‖ ≤ 2 * B * C₁ + 2 * (L : ℝ) * B * C₁) →
      (∀ pq ∉ K, F pq = 0) → Integrable F (μD.prod μD) := fun hFm hKb hFz ↦
    ((integrableOn_const (C := 2 * B * C₁ + 2 * (L : ℝ) * B * C₁) hK_fin).integrable_indicator
      hK_comp.measurableSet).mono hFm (by
      filter_upwards [hKb] with pq hq; by_cases hmem : pq ∈ K
      · rw [indicator_of_mem hmem, Real.norm_of_nonneg hdom_nn]; exact hq hmem
      · rw [indicator_of_notMem hmem, hFz pq hmem, norm_zero])
  have hH₁_int : Integrable H₁ (μD.prod μD) := hm_int
    (((hu_m.sub hv_m).norm.mul hcA.aestronglyMeasurable).add (hflux_m.mul hcC.aestronglyMeasurable))
    (huv_b.mono fun pq ⟨hp, hq⟩ hmem ↦ kruzkovDiff_norm_le hfc hp hq
      ((by simpa [Real.norm_eq_abs] using hcA_b pq hmem :
          |deriv (fun s ↦ Φ (s, pq.1.2) pq.2) pq.1.1| ≤ cA).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
      ((by simpa [Real.norm_eq_abs] using hcC_b pq hmem :
          |deriv (fun y ↦ Φ (pq.1.1, y) pq.2) pq.1.2| ≤ cC).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))))
    (fun pq hmem ↦ (hK_zero pq hmem).1)
  have hH₂_int : Integrable H₂ (μD.prod μD) := hm_int
    (((hv_m.sub hu_m).norm.mul hcB.aestronglyMeasurable).add
      ((hflux_m.congr (Filter.Eventually.of_forall fun pq ↦
        TauCeti.PDE.kruzkovFlux_comm fc (v pq.2) (u pq.1))).mul hcD.aestronglyMeasurable))
    (huv_b.mono fun pq ⟨hp, hq⟩ hmem ↦ kruzkovDiff_norm_le hfc hq hp
      ((by simpa [Real.norm_eq_abs] using hcB_b pq hmem :
          |deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1| ≤ cB).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
      ((by simpa [Real.norm_eq_abs] using hcD_b pq hmem :
          |deriv (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2| ≤ cD).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))))
    (fun pq hmem ↦ (hK_zero pq hmem).2)
  have hsum_nn : 0 ≤ ∫ pq, (H₁ pq + H₂ pq) ∂μD.prod μD := by
    have h1 : 0 ≤ ∫ pq, H₁ pq ∂μD.prod μD := by
      rw [integral_prod_symm _ hH₁_int]
      exact integral_nonneg fun q ↦ hu.entropy_ineq (v q) (hΦ_test_p q)
    have h2 : 0 ≤ ∫ pq, H₂ pq ∂μD.prod μD := by
      rw [integral_prod _ hH₂_int]
      exact integral_nonneg fun p ↦ hv.entropy_ineq (u p) (hΦ_test_q p)
    rw [integral_add hH₁_int hH₂_int]; linarith
  let v_ext : ℝ × ℝ → ℝ := D.indicator v
  let G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q ↦ (ρ (p.1 - q.1) * κ (p.2 - q.2)) *
    (|u p - v_ext q| * deriv (fun s ↦ φ (s, p.2)) p.1 +
      TauCeti.PDE.kruzkovFlux fc (v_ext q) (u p) * deriv (fun y ↦ φ (p.1, y)) p.2)
  rw [integral_prod (fun pq ↦ H₁ pq + H₂ pq) (hH₁_int.add hH₂_int)] at hsum_nn
  have hinner_eq : ∀ p, ∫ q, (H₁ (p, q) + H₂ (p, q)) ∂μD = ∫ q, G p q := fun p ↦ by
    dsimp only [μD]; rw [setIntegral_congr_fun hD_meas (g := fun q ↦ G p q) fun q hq ↦ by
      simp only [H₁, H₂, G, v_ext, indicator_of_mem hq, hdt_p, hdt_q, hdx_p, hdx_q,
        abs_sub_comm (v q) (u p), TauCeti.PDE.kruzkovFlux_comm fc (u p) (v q)]; ring]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_
    by_cases hp : p ∈ tsupport φ
    · by_cases hρ : p.1 - q.1 ∈ tsupport ρ
      · exfalso; have hρb := hρ_ts hρ
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hρb
        exact hq ⟨mem_Ioi.mpr (by linarith [hφ_min p hp, (abs_le.mp hρb).2]), trivial⟩
      · simp [G, eq_zero_of_notMem_tsupport hρ]
    · obtain ⟨hdt0, hdx0⟩ := deriv_tx_eq_zero_of_notMem_tsupport hφ1 hp; simp [G, hdt0, hdx0]
  simp_rw [hinner_eq] at hsum_nn
  have hqmp_sub : QuasiMeasurePreserving (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ pr.1 - pr.2)
      (μD.prod volume) volume := quasiMeasurePreserving_sub_prod
  have hG_int : Integrable (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ G pr.1 (pr.1 - pr.2))
      (μD.prod volume) := by
    let Kpr := tsupport φ ×ˢ (Metric.closedBall (0 : ℝ) δ₀ ×ˢ Metric.closedBall (0 : ℝ) 1)
    have hKpr_comp : IsCompact Kpr := hφs.hasCompactSupport.isCompact.prod
      ((ProperSpace.isCompact_closedBall 0 δ₀).prod (ProperSpace.isCompact_closedBall 0 1))
    have hKpr_fin : (μD.prod volume) Kpr ≠ (∞ : ℝ≥0∞) :=
      ((show (μD.prod volume) Kpr ≤ (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) Kpr by
        rw [Measure.volume_eq_prod]
        exact Measure.prod_mono Measure.restrict_le_self le_rfl _).trans_lt
        hKpr_comp.measure_lt_top).ne
    have hsub_m := ((aestronglyMeasurable_indicator_iff hD_meas).mpr
      hv.locallyIntegrableOn.aestronglyMeasurable).comp_quasiMeasurePreserving hqmp_sub
    have hu_m' := hu.locallyIntegrableOn.aestronglyMeasurable.comp_fst
      (ν := (volume : Measure (ℝ × ℝ)))
    have hG_m : AEStronglyMeasurable (fun pr : (ℝ × ℝ) × (ℝ × ℝ) ↦ G pr.1 (pr.1 - pr.2))
        (μD.prod volume) := by
      simp_rw [show ∀ pr : (ℝ × ℝ) × (ℝ × ℝ), G pr.1 (pr.1 - pr.2) = (ρ pr.2.1 * κ pr.2.2) *
        (|u pr.1 - v_ext (pr.1 - pr.2)| * deriv (fun s ↦ φ (s, pr.1.2)) pr.1.1 +
          TauCeti.PDE.kruzkovFlux fc (v_ext (pr.1 - pr.2)) (u pr.1) *
            deriv (fun y ↦ φ (pr.1.1, y)) pr.1.2) from fun pr ↦ by simp [G]]
      exact ((hρc.comp (continuous_fst.comp continuous_snd)).mul
        (hκc.comp (continuous_snd.comp continuous_snd))).aestronglyMeasurable.mul
        (((hu_m'.sub hsub_m).norm.mul (hdt_φ_cont.comp continuous_fst).aestronglyMeasurable).add
          (((lipschitzWith_kruzkovFlux_pair hfc).continuous.comp_aestronglyMeasurable
            (hu_m'.prodMk hsub_m)).mul (hdx_φ_cont.comp continuous_fst).aestronglyMeasurable))
    obtain ⟨Cρ, hCρ⟩ := hρ_cs.exists_bound_of_continuous hρc
    obtain ⟨Cκ, hCκ⟩ := hκ_cs.exists_bound_of_continuous hκc
    obtain ⟨Cdt, hCdt⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdt_φ_cont.continuousOn
    obtain ⟨Cdx, hCdx⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdx_φ_cont.continuousOn
    let M2 := max Cρ 0 * max Cκ 0 * (2 * B * max Cdt 0 + 2 * (L : ℝ) * B * max Cdx 0)
    have hM2_nn : 0 ≤ M2 := by dsimp only [M2]; positivity
    refine ((integrableOn_const (C := M2) hKpr_fin).integrable_indicator
      hKpr_comp.measurableSet).mono hG_m ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hub).and
      (hqmp_sub.ae (ae_abs_indicator_le hD_meas hB hvb))] with pr ⟨hp, hq⟩
    by_cases hmem : pr ∈ Kpr
    · rw [indicator_of_mem hmem, Real.norm_of_nonneg hM2_nn]
      dsimp only [G]; simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel]; rw [norm_mul]
      have h1 : ‖ρ pr.2.1 * κ pr.2.2‖ ≤ max Cρ 0 * max Cκ 0 := by
        rw [norm_mul]; exact mul_le_mul ((hCρ pr.2.1).trans (le_max_left _ _))
          ((hCκ pr.2.2).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      exact mul_le_mul h1 (kruzkovDiff_norm_le hfc hp hq
        ((hCdt pr.1 hmem.1).trans (le_max_left Cdt 0))
        ((hCdx pr.1 hmem.1).trans (le_max_left Cdx 0))) (norm_nonneg _) (by positivity)
    · rw [indicator_of_notMem hmem, norm_zero]
      have hnot : pr.1 ∉ tsupport φ ∨ pr.2.1 ∉ tsupport ρ ∨ pr.2.2 ∉ tsupport κ := by
        by_contra hall; push Not at hall; exact hmem ⟨hall.1, hρ_ts hall.2.1, hκ_ts hall.2.2⟩
      rcases hnot with h1 | h2 | h3
      · obtain ⟨hdt0, hdx0⟩ := deriv_tx_eq_zero_of_notMem_tsupport hφ1 h1; simp [G, hdt0, hdx0]
      · simp [G, eq_zero_of_notMem_tsupport h2]
      · simp [G, eq_zero_of_notMem_tsupport h3]
  have hsub_eq : ∫ p in D, ∫ q, G p q = ∫ r, ∫ p in D, G p (p - r) := by
    have h1 : ∀ p, ∫ q, G p q = ∫ r, G p (p - r) := fun p ↦ by
      rw [Measure.volume_eq_prod]; exact (integral_sub_left_eq_self (fun q ↦ G p q) _ p).symm
    simp_rw [h1]; rw [← integral_prod _ hG_int, integral_prod_symm _ hG_int]
  have heq_r : ∀ r, (∫ p in D, G p (p - r)) = (ρ r.1 * κ r.2) *
      ∫ p in D, (|u p - v_ext (p - r)| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux fc (v_ext (p - r)) (u p) * deriv (fun y ↦ φ (p.1, y)) p.2) :=
    fun r ↦ by simp only [G, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel, integral_const_mul]
  rw [hsub_eq] at hsum_nn
  exact ⟨hsum_nn.trans_eq (integral_congr_ae (Filter.Eventually.of_forall heq_r)),
    (hG_int.integral_prod_right).congr (Filter.Eventually.of_forall heq_r)⟩

/-- **Kružkov doubling-of-variables entropy inequality** in one space dimension: for a locally
Lipschitz scalar flux $f : \mathbb{R} \to \mathbb{R}$ and two bounded interior 1D Kružkov entropy
solutions $u, v$ on $D = (0, \infty) \times \mathbb{R}$ with $|u|, |v| \le B$ almost everywhere,
the $L^1$ difference $|u - v|$ satisfies the distributional entropy inequality against every
non-negative smooth compactly supported test function $\varphi \in C_c^\infty(D; [0, \infty))$. -/
theorem satisfiesKruzkovEntropy1DOn_doubling {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u v : ℝ × ℝ → ℝ}
    (hu : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f u)
    (hv : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f v)
    {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |u p| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |v p| ≤ B)
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ) :
    0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|u p - v p| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        Real.sign (u p - v p) * (f (u p) - f (v p)) * deriv (fun y ↦ φ (p.1, y)) p.2) := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hD_open : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  have hφs := hφ.isSmoothCompactTestOn; have hφ1 := contDiff_one_of_infty hφs.contDiff
  obtain ⟨L, hLip⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := -B) (b := B))
  let fc : ℝ → ℝ := fun r ↦ f (max (-B) (min B r))
  have hfc_lip := clampIcc_lipschitzWith hB hLip
  have hfc_eq : EqOn f fc (Icc (-B) B) := fun r hr ↦ by
    dsimp only [fc]; rw [min_eq_right hr.2, max_eq_right hr.1]
  have hu_fc := (satisfiesKruzkovEntropy1DOn_congr_flux_of_ae_mem_Icc hD_open hfc_eq
    (hub.mono fun _ h ↦ abs_le.mp h)).mp hu
  have hv_fc := (satisfiesKruzkovEntropy1DOn_congr_flux_of_ae_mem_Icc hD_open hfc_eq
    (hvb.mono fun _ h ↦ abs_le.mp h)).mp hv
  have hcongr_fc : ∫ p in D,
        (|u p - v p| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (u p - v p) * (f (u p) - f (v p)) * deriv (fun y ↦ φ (p.1, y)) p.2) =
      ∫ p in D, (|u p - v p| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux fc (v p) (u p) * deriv (fun y ↦ φ (p.1, y)) p.2) := by
    refine integral_congr_ae ?_; filter_upwards [hub, hvb] with p hp hq
    rw [hfc_eq (abs_le.mp hp), hfc_eq (abs_le.mp hq), TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]
  rw [hcongr_fc]
  by_cases hemp : (tsupport φ).Nonempty
  · obtain ⟨p₀, hp₀, hp₀_min⟩ := hφs.hasCompactSupport.isCompact.exists_isMinOn hemp
      continuous_fst.continuousOn
    have hp₀_pos : 0 < p₀.1 := (hφs.tsupport_subset hp₀).1
    let δ₀ : ℝ := min (p₀.1 / 3) 1; have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) zero_lt_one
    have hφ_min : ∀ p ∈ tsupport φ, 2 * δ₀ < p.1 := fun p hp ↦ by
      have h1 : δ₀ ≤ p₀.1 / 3 := min_le_left _ _; have h2 : p₀.1 ≤ p.1 := hp₀_min hp; linarith
    let v_ext : ℝ × ℝ → ℝ := D.indicator v
    have hv_ext_b : ∀ᵐ x ∂volume, |v_ext x| ≤ B := ae_abs_indicator_le hD_meas hB hvb
    obtain ⟨Rφ, hRφ⟩ := hφs.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let K' : Set (ℝ × ℝ) := D ∩ Metric.closedBall 0 (max Rφ 0 + 2)
    let vK : ℝ × ℝ → ℝ := K'.indicator v
    have hvK_int : Integrable vK volume :=
      (show IntegrableOn v K' volume from Integrable.mono' (integrableOn_const (C := B)
        ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne)
        (hv_fc.locallyIntegrableOn.aestronglyMeasurable.mono_set inter_subset_left)
        (by filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hvb] with p hp
            simpa [Real.norm_eq_abs] using hp)).integrable_indicator
        (hD_meas.inter measurableSet_closedBall)
    let I : ℝ × ℝ → ℝ := fun r ↦ ∫ p in D,
      (|u p - v_ext (p - r)| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux fc (v_ext (p - r)) (u p) * deriv (fun y ↦ φ (p.1, y)) p.2)
    have hI0 : I 0 = ∫ p in D, (|u p - v p| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux fc (v p) (u p) * deriv (fun y ↦ φ (p.1, y)) p.2) :=
      setIntegral_congr_fun hD_meas fun p hp ↦ by simp [v_ext, indicator_of_mem hp]
    rw [← hI0]; refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hdt_φ_cont := continuous_deriv_t_real hφ1; have hdx_φ_cont := continuous_deriv_x_real hφ1
    obtain ⟨Cdt, hCdt⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdt_φ_cont.continuousOn
    obtain ⟨Cdx, hCdx⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdx_φ_cont.continuousOn
    let Ctot := max Cdt 0 + max Cdx 0 * (L : ℝ) + 1
    have hCtot_pos : 0 < Ctot := by positivity
    have htend : Tendsto (fun h : ℝ × ℝ ↦ ∫ p, ‖vK (p - h) - vK p‖) (𝓝 0) (𝓝 0) := by
      simp_rw [Measure.volume_eq_prod]
      exact tendsto_integral_norm_comp_sub (Measure.volume_eq_prod ℝ ℝ ▸ hvK_int)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp htend (η / Ctot) (div_pos hη hCtot_pos)
    let δ : ℝ := min δ₀ (min (δ₁ / 2) 1)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (by positivity) zero_lt_one)
    have hδ_le_δ₀ := min_le_left δ₀ (min (δ₁ / 2) 1)
    have hδ_le_1 := (min_le_right δ₀ (min (δ₁ / 2) 1)).trans (min_le_right _ _)
    have hδ_lt_δ₁ : δ < δ₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    obtain ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_ts, hρ_one⟩ := exists_unit_mollifier (E := ℝ) hδ_pos
    obtain ⟨κ, hκ_cd, hκ_cs, hκ_nn, hκ_ts, hκ_one⟩ := exists_unit_mollifier (E := ℝ) hδ_pos
    obtain ⟨hstep, hLHS_int⟩ := doubling_1d_mol_step hfc_lip hu_fc hv_fc hB hub hvb hφ hδ₀_pos
      hφ_min hρ_cd hρ_cs hρ_nn (hρ_ts.trans (Metric.closedBall_subset_closedBall hδ_le_δ₀))
      hκ_cd hκ_cs hκ_nn (hκ_ts.trans (Metric.closedBall_subset_closedBall hδ_le_1))
    have hIntI : ∀ s : ℝ × ℝ, IntegrableOn (fun p ↦
        |u p - v_ext (p - s)| * deriv (fun s' ↦ φ (s', p.2)) p.1 +
          TauCeti.PDE.kruzkovFlux fc (v_ext (p - s)) (u p) * deriv (fun y ↦ φ (p.1, y)) p.2)
        D volume := fun s ↦
      kruzkovDiff_integrableOn hfc_lip hB hu_fc.locallyIntegrableOn.aestronglyMeasurable
        ((((aestronglyMeasurable_indicator_iff hD_meas).mpr
          hv_fc.locallyIntegrableOn.aestronglyMeasurable).comp_quasiMeasurePreserving
          (measurePreserving_sub_right_prod s).quasiMeasurePreserving).mono_measure
          Measure.restrict_le_self)
        hub (ae_restrict_of_ae
          ((measurePreserving_sub_right_prod s).quasiMeasurePreserving.ae hv_ext_b)) hφs
    have hI_le : ∀ r : ℝ × ℝ, |r.1| ≤ δ → |r.2| ≤ δ → I r ≤ I 0 + η := fun r hr1 hr2 ↦ by
      have hr_norm : ‖r‖ < δ₁ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_lt (hr1.trans_lt hδ_lt_δ₁) (hr2.trans_lt hδ_lt_δ₁)
      have htr := hδ₁ (x := r) (by simpa [dist_zero_right] using hr_norm)
      rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
      have hvK_sub : Integrable (fun p ↦ vK (p - r)) volume := by
        rw [Measure.volume_eq_prod] at hvK_int ⊢; exact hvK_int.comp_sub_right r
      have hdiff_le : I r - I 0 ≤ Ctot * ∫ p, ‖vK (p - r) - vK p‖ := by
        dsimp only [I]; rw [← integral_sub (hIntI r) (hIntI 0)]
        have hpt : (fun p ↦
            (|u p - v_ext (p - r)| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              TauCeti.PDE.kruzkovFlux fc (v_ext (p - r)) (u p) * deriv (fun y ↦ φ (p.1, y)) p.2) -
            (|u p - v_ext (p - 0)| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              TauCeti.PDE.kruzkovFlux fc (v_ext (p - 0)) (u p) *
                deriv (fun y ↦ φ (p.1, y)) p.2)) ≤ᵐ[volume.restrict D]
            fun p ↦ Ctot * ‖vK (p - r) - vK p‖ := by
          filter_upwards [ae_restrict_mem hD_meas] with p hpD
          by_cases hpφ : p ∈ tsupport φ
          · have hpK : p ∈ K' := ⟨hpD, Metric.closedBall_subset_closedBall
              (by linarith [le_max_left Rφ 0]) (hRφ hpφ)⟩
            have hprD : p - r ∈ D := ⟨mem_Ioi.mpr (by
              rw [Prod.fst_sub]
              linarith [hφ_min p hpφ, (le_abs_self r.1).trans (hr1.trans hδ_le_δ₀)]),
              trivial⟩
            have hprK : p - r ∈ K' := ⟨hprD, by
              have h1 := hRφ hpφ; rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
              have hr_le : ‖r‖ ≤ 1 := by
                rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
                exact max_le (hr1.trans hδ_le_1) (hr2.trans hδ_le_1)
              exact (norm_sub_le p r).trans (by linarith [le_max_left Rφ 0])⟩
            have hc1 : |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ Cdt := by
              simpa only [Real.norm_eq_abs] using hCdt p hpφ
            have hc2 : |deriv (fun y ↦ φ (p.1, y)) p.2| ≤ Cdx := by
              simpa only [Real.norm_eq_abs] using hCdx p hpφ
            have hdt_b : |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ max Cdt 0 :=
              hc1.trans (le_max_left Cdt 0)
            have hdx_b : |deriv (fun y ↦ φ (p.1, y)) p.2| ≤ max Cdx 0 :=
              hc2.trans (le_max_left Cdx 0)
            have hsub_le := (kruzkovDiff_sub_le hfc_lip (u p) (v_ext (p - r)) (v_ext (p - 0))
              (deriv (fun s ↦ φ (s, p.2)) p.1) (deriv (fun y ↦ φ (p.1, y)) p.2)).trans
              (mul_le_mul_of_nonneg_right (add_le_add hdt_b
                (mul_le_mul_of_nonneg_left hdx_b (NNReal.coe_nonneg L))) (abs_nonneg _))
            refine hsub_le.trans ?_
            simp only [v_ext, vK, indicator_of_mem hprD, indicator_of_mem hpD,
              indicator_of_mem hprK, indicator_of_mem hpK, sub_zero, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (by dsimp only [Ctot]; linarith) (abs_nonneg _)
          · obtain ⟨hdt0, hdx0⟩ := deriv_tx_eq_zero_of_notMem_tsupport hφ1 hpφ
            simp only [hdt0, hdx0, mul_zero, add_zero, sub_self]
            exact mul_nonneg hCtot_pos.le (norm_nonneg _)
        calc ∫ p in D, _ ≤ ∫ p in D, Ctot * ‖vK (p - r) - vK p‖ :=
              integral_mono_ae ((hIntI r).sub (hIntI 0))
                ((hvK_sub.sub hvK_int).norm.const_mul Ctot).integrableOn hpt
          _ ≤ ∫ p, Ctot * ‖vK (p - r) - vK p‖ :=
              setIntegral_le_integral ((hvK_sub.sub hvK_int).norm.const_mul Ctot)
                (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hCtot_pos.le (norm_nonneg _))
          _ = Ctot * ∫ p, ‖vK (p - r) - vK p‖ := integral_const_mul _ _
      have hlt : Ctot * ∫ p, ‖vK (p - r) - vK p‖ < η :=
        (mul_lt_mul_of_pos_left htr hCtot_pos).trans_eq (mul_div_cancel₀ η hCtot_pos.ne')
      linarith
    obtain ⟨hprod_int, hprod_one⟩ := prod_mollifier_integrable_and_integral
      hρ_cd hρ_cs hρ_one hκ_cd hκ_cs hκ_one
    have hupper : ∫ r : ℝ × ℝ, (ρ r.1 * κ r.2) * I r ≤
        ∫ r : ℝ × ℝ, (ρ r.1 * κ r.2) * (I 0 + η) := by
      refine integral_mono hLHS_int (hprod_int.mul_const (I 0 + η)) fun r ↦ ?_
      by_cases hr : r.1 ∈ tsupport ρ ∧ r.2 ∈ tsupport κ
      · exact mul_le_mul_of_nonneg_left
          (hI_le r (by simpa [Metric.mem_closedBall, dist_zero_right] using hρ_ts hr.1)
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hκ_ts hr.2))
          (mul_nonneg (hρ_nn r.1) (hκ_nn r.2))
      · rcases not_and_or.mp hr with h1 | h2
        · simp [eq_zero_of_notMem_tsupport h1]
        · simp [eq_zero_of_notMem_tsupport h2]
    rw [integral_mul_const, hprod_one, one_mul] at hupper; exact hstep.trans hupper
  · rw [not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ p, |u p - v p| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux fc (v p) (u p) * deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := fun p ↦ by
      obtain ⟨hdt0, hdx0⟩ := deriv_tx_eq_zero_of_notMem_tsupport hφ1 (p := p) (by simp [hemp])
      simp [hdt0, hdx0]
    rw [setIntegral_congr_fun hD_meas fun p _ ↦ hzero p]; simp

end Doubling

/-! ### Section 2: Finite-Speed Cone $L^1$ Contraction and Uniqueness -/

section ConeContraction

private lemma cone_integral_le_of_delta {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u₀ v₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hv₀ : MemLp v₀ ∞ volume)
    {u v : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) (hv : IsBoundaryEntropySolution f v₀ v)
    {B : ℝ} (hB : 0 ≤ B) {L : ℝ≥0} (hLip : LipschitzOnWith L f (Icc (-B) B))
    (hub : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |u p.1 p.2| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |v p.1 p.2| ≤ B)
    {a b R δ : ℝ} (ha : 0 < a) (_hR : 0 < R) (hδ_pos : 0 < δ)
    (h3δ_a : 3 * δ ≤ a) (h3δ_ba : 3 * δ ≤ b - a) (x₀ : ℝ) :
    ∫ p in Icc a (b - δ) ×ˢ Icc (x₀ - R) (x₀ + R), |u p.1 p.2 - v p.1 p.2| ≤
      (b - a + δ) *
        ∫ x in Icc (x₀ - R - (L : ℝ) * b - 2 * δ) (x₀ + R + (L : ℝ) * b + 2 * δ),
          |u₀ x - v₀ x| := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hab : a < b := by linarith
  obtain ⟨α, hα_cd, hα_d_nn, hα0, hα1, hα_01, hα_ts⟩ := exists_smooth_ramp
  have hα1_cd := contDiff_one_of_infty hα_cd
  have hα_mono : Monotone α := monotone_of_deriv_nonneg (hα1_cd.differentiable one_ne_zero) hα_d_nn
  let g : ℝ → ℝ := fun t ↦ α ((t - (a - δ)) / δ) * (1 - α ((t - (b - δ)) / δ))
  have hg_cd : ContDiff ℝ ∞ g :=
    (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
      (contDiff_const.sub (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const δ)))
  have hg_01 : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := fun t ↦
    ⟨mul_nonneg (hα_01 _).1 (sub_nonneg.mpr (hα_01 _).2),
      (mul_le_of_le_one_left (sub_nonneg.mpr (hα_01 _).2) (hα_01 _).2).trans
        (sub_le_self 1 (hα_01 _).1)⟩
  have hg_lo : ∀ t ≤ a - δ, g t = 0 := fun t ht ↦ by
    dsimp only [g]; rw [hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le), zero_mul]
  have hg_hi : ∀ t ≥ b, g t = 0 := fun t ht ↦ by
    dsimp only [g]
    rw [hα1 ((t - (b - δ)) / δ) ((one_le_div hδ_pos).mpr (by linarith)), sub_self, mul_zero]
  have hg_one : ∀ t ∈ Icc a (b - δ), g t = 1 := fun t ht ↦ by
    dsimp only [g]
    rw [hα1 ((t - (a - δ)) / δ) ((one_le_div hδ_pos).mpr (by linarith [ht.1])),
      hα0 ((t - (b - δ)) / δ) (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hδ_pos.le),
      sub_zero, mul_one]
  let η : ℝ → ℝ := fun t ↦ ∫ s in t..b, g s
  have hη_hd : ∀ t, HasDerivAt η (-g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_left (hg_cd.continuous.intervalIntegrable t b)
      hg_cd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg_cd.continuous.continuousAt
  have hη_deriv : deriv η = fun t ↦ -g t := funext fun t ↦ (hη_hd t).deriv
  have hη_cd : ContDiff ℝ ∞ η :=
    contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hη_hd t).differentiableAt, hη_deriv ▸ hg_cd.neg⟩
  have hη_anti : Antitone η :=
    antitone_of_deriv_nonpos ((contDiff_one_of_infty hη_cd).differentiable one_ne_zero)
      fun t ↦ by rw [hη_deriv]; linarith [(hg_01 t).1]
  have hη_hi : ∀ t ≥ b, η t = 0 := fun t ht ↦ by
    dsimp only [η]; rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs; exact hg_hi s hs.1, intervalIntegral.integral_zero, neg_zero]
  have hη_nn : ∀ t, 0 ≤ η t := fun t ↦ by
    rcases le_total t b with htb | hbt
    · exact intervalIntegral.integral_nonneg htb fun s _ ↦ (hg_01 s).1
    · rw [hη_hi t hbt]
  have hη_0 : η 0 ≤ b - a + δ := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hg_cd.continuous.intervalIntegrable (0 : ℝ) (a - δ))
      (hg_cd.continuous.intervalIntegrable (a - δ) b)
    have h0a : ∫ s in (0 : ℝ)..(a - δ), g s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hs; exact hg_lo s hs.2, intervalIntegral.integral_zero]
    have hab_le : ∫ s in (a - δ)..b, g s ≤ ∫ _ in (a - δ)..b, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hg_cd.continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun s _ ↦ (hg_01 s).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hab_le
    change ∫ s in (0 : ℝ)..b, g s ≤ b - a + δ; linarith
  let rx : ℝ → ℝ := fun x ↦ √((x - x₀) ^ 2 + δ ^ 2)
  have hrx_pos : ∀ x, 0 < rx x := fun x ↦ Real.sqrt_pos.mpr (by positivity)
  have hrx_cd : ContDiff ℝ ∞ rx :=
    ((contDiff_id.sub (contDiff_const (c := x₀))).pow 2 |>.add
      (contDiff_const (c := δ ^ 2))).sqrt fun x ↦ by positivity
  have hrx_hd : ∀ x, HasDerivAt rx ((x - x₀) / rx x) x := fun x ↦ by
    have hsq : HasDerivAt (fun y ↦ (y - x₀) ^ 2 + δ ^ 2) (2 * (x - x₀)) x := by
      simpa using (((hasDerivAt_id x).sub_const x₀).pow 2).add_const (δ ^ 2)
    convert hsq.sqrt (by positivity) using 1
    have hne : rx x ≠ 0 := (hrx_pos x).ne'; dsimp only [rx]; field_simp [hne]
  have hrx_abs : ∀ x, |x - x₀| ≤ rx x := fun x ↦ Real.abs_le_sqrt (by linarith [sq_nonneg δ])
  have hrx_up : ∀ x, rx x ≤ |x - x₀| + δ := fun x ↦
    Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [sq_abs (x - x₀), abs_nonneg (x - x₀), hδ_pos]⟩
  have hrx_dlip : ∀ x, |deriv rx x| ≤ 1 := fun x ↦ by
    rw [(hrx_hd x).deriv, abs_div, abs_of_pos (hrx_pos x)]
    exact div_le_one_of_le₀ (hrx_abs x) (hrx_pos x).le
  let S : ℝ × ℝ → ℝ := fun p ↦ (rx p.2 - (R + (L : ℝ) * (b - p.1) + δ)) / δ
  let ψ : ℝ × ℝ → ℝ := fun p ↦ 1 - α (S p)
  have hS_cd : ContDiff ℝ ∞ S := ((hrx_cd.comp contDiff_snd).sub (((contDiff_const (c := R)).add
    ((contDiff_const (c := (L : ℝ))).mul ((contDiff_const (c := b)).sub contDiff_fst))).add
      (contDiff_const (c := δ)))).div_const δ
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_const.sub (hα_cd.comp hS_cd)
  have hψ_01 : ∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1 := fun p ↦
    ⟨sub_nonneg.mpr (hα_01 _).2, sub_le_self 1 (hα_01 _).1⟩
  have hψ_anti : ∀ t ≥ 0, ∀ x, ψ (t, x) ≤ ψ (0, x) := fun t ht x ↦
    sub_le_sub_left (hα_mono (div_le_div_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left (by linarith : b - t ≤ b) (NNReal.coe_nonneg L)])
      hδ_pos.le)) 1
  let Rx : ℝ := R + (L : ℝ) * b + 2 * δ
  have hψ_out : ∀ t ≥ 0, ∀ x, Rx ≤ |x - x₀| → ψ (t, x) = 0 := fun t ht x hx ↦ by
    have hS1 : 1 ≤ S (t, x) := (one_le_div hδ_pos).mpr (by
      linarith [hrx_abs x,
        mul_le_mul_of_nonneg_left (by linarith : b - t ≤ b) (NNReal.coe_nonneg L)])
    dsimp only [ψ]; rw [hα1 _ hS1, sub_self]
  have hψ_one : ∀ p ∈ Icc a (b - δ) ×ˢ Icc (x₀ - R) (x₀ + R), ψ p = 1 := fun p hp ↦ by
    have hx : |p.2 - x₀| ≤ R := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hLbt : 0 ≤ (L : ℝ) * (b - p.1) := mul_nonneg (NNReal.coe_nonneg L) (by linarith [hp.1.2])
    dsimp only [ψ]; rw [hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith [hrx_up p.2]) hδ_pos.le),
      sub_zero]
  have hψ_dt : ∀ p : ℝ × ℝ,
      HasDerivAt (fun s ↦ ψ (s, p.2)) (-(deriv α (S p) * ((L : ℝ) / δ))) p.1 := fun p ↦ by
    have h1 : HasDerivAt (fun s ↦ rx p.2 - (R + (L : ℝ) * (b - s) + δ)) (L : ℝ) p.1 := by
      convert (hasDerivAt_const p.1 (rx p.2)).sub (((hasDerivAt_const p.1 R).add
        (((hasDerivAt_const p.1 b).sub (hasDerivAt_id' p.1)).const_mul (L : ℝ))).add_const δ)
        using 1; ring
    exact (((hα1_cd.differentiable one_ne_zero (S p)).hasDerivAt.comp p.1
      (h1.div_const δ)).const_sub 1).congr_deriv (by ring)
  have hψ_dx : ∀ p : ℝ × ℝ,
      HasDerivAt (fun y ↦ ψ (p.1, y)) (-(deriv α (S p) * (deriv rx p.2 / δ))) p.2 := fun p ↦ by
    have hSd : HasDerivAt (fun y ↦ (rx y - (R + (L : ℝ) * (b - p.1) + δ)) / δ)
        (deriv rx p.2 / δ) p.2 := by
      have h := ((hrx_hd p.2).sub_const (R + (L : ℝ) * (b - p.1) + δ)).div_const δ
      rwa [← (hrx_hd p.2).deriv] at h
    exact (((hα1_cd.differentiable one_ne_zero (S p)).hasDerivAt.comp p.2
      hSd).const_sub 1).congr_deriv (by ring)
  let β : ℝ → ℝ := fun s ↦ α (2 * s - 1)
  have hβ_cd : ContDiff ℝ ∞ β := hα_cd.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hβ_deriv : ∀ s, deriv β s = 2 * deriv α (2 * s - 1) := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r - 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
    have h2 := ((hα1_cd.differentiable one_ne_zero (2 * s - 1)).hasDerivAt.comp s h1).deriv
    simp only [Function.comp_def] at h2; change deriv (fun r ↦ α (2 * r - 1)) s = _; rw [h2]; ring
  have hβ_d_nn : ∀ s, 0 ≤ deriv β s := fun s ↦ by
    rw [hβ_deriv]; exact mul_nonneg zero_le_two (hα_d_nn _)
  have hβ0 : ∀ s ≤ 0, β s = 0 := fun s hs ↦ hα0 _ (by linarith)
  have hβ1 : ∀ s ≥ 1, β s = 1 := fun s hs ↦ hα1 _ (by linarith)
  have hβ_ts : tsupport (deriv β) ⊆ Ioo (0 : ℝ) 1 := by
    have hsub : tsupport (deriv β) ⊆ (fun s : ℝ ↦ 2 * s - 1) ⁻¹' tsupport (deriv α) :=
      closure_minimal (fun s hs ↦ subset_tsupport (deriv α) fun h0 ↦
        Function.mem_support.mp hs (by rw [hβ_deriv, h0, mul_zero]))
        ((isClosed_tsupport (deriv α)).preimage (by fun_prop))
    intro s hs; have hoo := hα_ts (hsub hs); exact ⟨by linarith [hoo.1], by linarith [hoo.2]⟩
  let ψ₀ : ℝ → ℝ := fun x ↦ η 0 * ψ (0, x)
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ :=
    contDiff_const.mul (hψ_cd.comp (contDiff_const.prodMk contDiff_id))
  have hψ₀_nn : ∀ x, 0 ≤ ψ₀ x := fun x ↦ mul_nonneg (hη_nn 0) (hψ_01 (0, x)).1
  have hψ₀_cs : HasCompactSupport ψ₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x₀ - Rx) (b := x₀ + Rx))
      fun x hx ↦ Classical.byContradiction fun hni ↦ hx (by
        have hrx : Rx ≤ |x - x₀| := not_lt.mp fun hlt ↦ hni (by
          have ha1 := (abs_lt.mp hlt).1; have ha2 := (abs_lt.mp hlt).2
          exact ⟨by linarith, by linarith⟩)
        dsimp only [ψ₀]; rw [hψ_out 0 le_rfl x hrx, mul_zero])
  have htr_u := hu.tendsto_ramp_init_trace hf hu₀ hψ₀_cd hψ₀_cs hψ₀_nn hβ_cd hβ_d_nn hβ0 hβ1 hβ_ts
  have htr_v := hv.tendsto_ramp_init_trace hf hv₀ hψ₀_cd hψ₀_cs hψ₀_nn hβ_cd hβ_d_nn hβ0 hβ1 hβ_ts
  have hLip_fc : ∀ x y, |x| ≤ B → |y| ≤ B → |f x - f y| ≤ (L : ℝ) * |x - y| := fun x y hx hy ↦ by
    simpa [Real.dist_eq] using hLip.dist_le_mul x (abs_le.mp hx) y (abs_le.mp hy)
  have hu_m := hu.memLp_top.aestronglyMeasurable; have hv_m := hv.memLp_top.aestronglyMeasurable
  have hsgn_b : ∀ r : ℝ, |Real.sign r| ≤ 1 := fun r ↦ by
    rcases lt_trichotomy r 0 with h | h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [h, Real.sign_zero, abs_zero]; exact zero_le_one
    · rw [Real.sign_of_pos h]; norm_num
  have hflux_b : ∀ᵐ p ∂volume.restrict D,
      |Real.sign (u p.1 p.2 - v p.1 p.2) * (f (u p.1 p.2) - f (v p.1 p.2))| ≤ 2 * (L : ℝ) * B := by
    filter_upwards [hub, hvb] with p hp hq; rw [abs_mul]
    have huv : |u p.1 p.2 - v p.1 p.2| ≤ 2 * B := by
      have h := abs_sub_le (u p.1 p.2) 0 (v p.1 p.2); rw [sub_zero, zero_sub, abs_neg] at h
      linarith [hp, hq]
    have hfl := (hLip_fc _ _ hp hq).trans (mul_le_mul_of_nonneg_left huv (NNReal.coe_nonneg L))
    exact (mul_le_mul (hsgn_b _) hfl (abs_nonneg _) zero_le_one).trans_eq (by ring)
  have hflux_m : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.sign (u p.1 p.2 - v p.1 p.2) * (f (u p.1 p.2) - f (v p.1 p.2)))
      (volume.restrict D) := by
    let fc : ℝ → ℝ := fun r ↦ f (max (-B) (min B r))
    have hfc_eq : EqOn f fc (Icc (-B) B) := fun r hr ↦ by
      dsimp only [fc]; rw [min_eq_right hr.2, max_eq_right hr.1]
    have hae : (fun p : ℝ × ℝ ↦ Real.sign (u p.1 p.2 - v p.1 p.2) *
          (f (u p.1 p.2) - f (v p.1 p.2))) =ᵐ[volume.restrict D]
        fun p : ℝ × ℝ ↦ TauCeti.PDE.kruzkovFlux fc (v p.1 p.2) (u p.1 p.2) := by
      filter_upwards [hub, hvb] with p hp hq
      rw [hfc_eq (abs_le.mp hp), hfc_eq (abs_le.mp hq),
        TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]
    exact ((lipschitzWith_kruzkovFlux_pair (clampIcc_lipschitzWith hB hLip)).continuous
      |>.comp_aestronglyMeasurable (hu_m.prodMk hv_m)).congr hae.symm
  have huv_abs_b : ∀ᵐ p ∂volume.restrict D, |u p.1 p.2 - v p.1 p.2| ≤ 2 * B :=
    (hub.and hvb).mono fun p ⟨hp, hq⟩ ↦ by
      have h := abs_sub_le (u p.1 p.2) 0 (v p.1 p.2); rw [sub_zero, zero_sub, abs_neg] at h
      linarith
  have huv_abs_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |u p.1 p.2 - v p.1 p.2|)
      (volume.restrict D) := by
    simpa only [Real.norm_eq_abs, Function.uncurry, Pi.sub_apply] using (hu_m.sub hv_m).norm
  have hstep_eps : ∀ ε : ℝ, 0 < ε → 2 * ε < a - δ →
      ∫ p in Icc a (b - δ) ×ˢ Icc (x₀ - R) (x₀ + R), |u p.1 p.2 - v p.1 p.2| ≤
        (∫ p in D, ((2 * ε)⁻¹ * deriv β (p.1 / (2 * ε))) * ψ₀ p.2 * |u p.1 p.2 - u₀ p.2|) +
        (∫ p in D, ((2 * ε)⁻¹ * deriv β (p.1 / (2 * ε))) * ψ₀ p.2 * |v p.1 p.2 - v₀ p.2|) +
        η 0 * ∫ x : ℝ, ψ (0, x) * |u₀ x - v₀ x| := by
    intro ε hε_pos h2ε_lt
    let χ : ℝ → ℝ := fun t ↦ α ((t - ε) / ε)
    have hχ_cd : ContDiff ℝ ∞ χ := hα_cd.comp ((contDiff_id.sub contDiff_const).div_const ε)
    have hχ_01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := fun t ↦ hα_01 _
    have hχ_lo : ∀ t ≤ ε, χ t = 0 := fun t ht ↦
      hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hε_pos.le)
    have hχ_hi : ∀ t ≥ 2 * ε, χ t = 1 := fun t ht ↦ hα1 _ ((one_le_div hε_pos).mpr (by linarith))
    have hχ_deriv : ∀ t, deriv χ t = (2 * ε)⁻¹ * deriv β (t / (2 * ε)) := fun t ↦ by
      rw [deriv_scaled_ramp hα1_cd ε ε t, hβ_deriv,
        show 2 * (t / (2 * ε)) - 1 = (t - ε) / ε by field_simp [hε_pos.ne']]
      field_simp [hε_pos.ne']
    have hχ_d_nn : ∀ t, 0 ≤ deriv χ t := fun t ↦ by
      rw [hχ_deriv]; exact mul_nonneg (inv_nonneg.mpr (by positivity)) (hβ_d_nn _)
    let φ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * η p.1 * ψ p
    have hφ_box : tsupport φ ⊆ Icc ε b ×ˢ Icc (x₀ - Rx) (x₀ + Rx) :=
      closure_minimal (fun p hp ↦ by
        have ht1 : ε < p.1 := by_contra fun hle ↦
          Function.mem_support.mp hp (by simp [φ, hχ_lo p.1 (not_lt.mp hle)])
        have ht2 : p.1 < b := by_contra fun hle ↦
          Function.mem_support.mp hp (by simp [φ, hη_hi p.1 (not_lt.mp hle)])
        have hx12 : |p.2 - x₀| < Rx := by_contra fun hle ↦
          Function.mem_support.mp hp (by simp [φ, hψ_out p.1 (by linarith) p.2 (not_lt.mp hle)])
        exact ⟨⟨ht1.le, ht2.le⟩,
          ⟨by linarith [(abs_lt.mp hx12).1], by linarith [(abs_lt.mp hx12).2]⟩⟩)
        (isClosed_Icc.prod isClosed_Icc)
    have hφ_test : IsNonnegSmoothCompactTestOn D φ :=
      ⟨⟨((hχ_cd.comp contDiff_fst).mul (hη_cd.comp contDiff_fst)).mul hψ_cd,
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
          (fun _ hp ↦ hφ_box (subset_tsupport φ hp)),
        fun p hp ↦ ⟨mem_Ioi.mpr (lt_of_lt_of_le hε_pos (hφ_box hp).1.1), trivial⟩⟩,
        fun p ↦ mul_nonneg (mul_nonneg (hχ_01 p.1).1 (hη_nn p.1)) (hψ_01 p).1⟩
    have hdb := satisfiesKruzkovEntropy1DOn_doubling hf hu.satisfiesKruzkovEntropy1DOn
      hv.satisfiesKruzkovEntropy1DOn hB hub hvb hφ_test
    dsimp only [Function.uncurry] at hdb
    have hdt_φ : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ (s, p.2)) p.1 =
        deriv χ p.1 * η p.1 * ψ p - χ p.1 * g p.1 * ψ p +
          χ p.1 * η p.1 * (-(deriv α (S p) * ((L : ℝ) / δ))) := fun p ↦ by
      have hd1 : HasDerivAt (fun s ↦ χ s * η s)
          (deriv χ p.1 * η p.1 + χ p.1 * (-g p.1)) p.1 :=
        (((contDiff_one_of_infty hχ_cd).differentiable one_ne_zero p.1).hasDerivAt).mul
          (hη_hd p.1)
      have hd2 := hd1.mul (hψ_dt p)
      change HasDerivAt (fun s ↦ φ (s, p.2)) _ p.1 at hd2
      rw [hd2.deriv]; ring
    have hdx_φ : ∀ p : ℝ × ℝ, deriv (fun y ↦ φ (p.1, y)) p.2 =
        χ p.1 * η p.1 * (-(deriv α (S p) * (deriv rx p.2 / δ))) := fun p ↦ by
      convert ((hψ_dx p).const_mul (χ p.1 * η p.1)).deriv using 1
    let w1 : ℝ × ℝ → ℝ := fun p ↦ deriv χ p.1 * η p.1 * ψ p
    let w2 : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * g p.1 * ψ p
    let w3t : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * η p.1 * (-(deriv α (S p) * ((L : ℝ) / δ)))
    let w3x : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * η p.1 * (-(deriv α (S p) * (deriv rx p.2 / δ)))
    have hcs_K : ∀ q : ℝ × ℝ → ℝ, (∀ p ∉ Icc 0 b ×ˢ Icc (x₀ - Rx) (x₀ + Rx), q p = 0) →
        HasCompactSupport q := fun q hq ↦
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
        fun p hp ↦ Classical.byContradiction fun hni ↦ hp (hq p hni)
    have hw_out : ∀ p ∉ Icc 0 b ×ˢ Icc (x₀ - Rx) (x₀ + Rx),
        w1 p = 0 ∧ w2 p = 0 ∧ w3t p = 0 ∧ w3x p = 0 := fun p hp ↦ by
      by_cases ht0 : p.1 ≤ 0
      · have hd0 : deriv χ p.1 = 0 := by
          rw [hχ_deriv]; exact mul_eq_zero_of_right _ (eq_zero_of_notMem_tsupport fun hm ↦ by
            have h1 : p.1 / (2 * ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht0 (by positivity)
            linarith [(hβ_ts hm).1])
        simp [w1, w2, w3t, w3x, hχ_lo p.1 (by linarith), hd0]
      · by_cases htb : b ≤ p.1
        · simp [w1, w2, w3t, w3x, hη_hi p.1 htb, hg_hi p.1 htb]
        · have hrx : Rx ≤ |p.2 - x₀| := not_lt.mp fun hlt ↦ hp ⟨⟨(not_le.mp ht0).le,
            (not_le.mp htb).le⟩, ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩⟩
          have hS1 : 1 ≤ S p := (one_le_div hδ_pos).mpr (by
            dsimp only [Rx] at hrx
            linarith [hrx_abs p.2, mul_le_mul_of_nonneg_left (by linarith [not_le.mp ht0] :
              b - p.1 ≤ b) (NNReal.coe_nonneg L)])
          have hdα0 : deriv α (S p) = 0 :=
            eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hα_ts hm).2]
          simp [w1, w2, w3t, w3x, hψ_out p.1 (not_le.mp ht0).le p.2 hrx, hdα0]
    have hαd_cd := (contDiff_infty_iff_deriv.mp hα_cd).2
    have hχd_cd := (contDiff_infty_iff_deriv.mp hχ_cd).2
    have hrxd_cd := (contDiff_infty_iff_deriv.mp hrx_cd).2
    have hi_uv : ∀ {w : ℝ × ℝ → ℝ}, Continuous w →
        (∀ p ∉ Icc 0 b ×ˢ Icc (x₀ - Rx) (x₀ + Rx), w p = 0) →
        IntegrableOn (fun p ↦ |u p.1 p.2 - v p.1 p.2| * w p) D volume := fun hwc hwo ↦
      integrableOn_mul_bdd_cs (C := 2 * B) (by positivity) huv_abs_m
        (huv_abs_b.mono fun _ h ↦ by rwa [abs_abs]) hwc (hcs_K _ hwo)
    have hi1 : IntegrableOn (fun p ↦ |u p.1 p.2 - v p.1 p.2| * w1 p) D volume :=
      hi_uv (((hχd_cd.comp contDiff_fst).mul (hη_cd.comp contDiff_fst)).mul hψ_cd).continuous
        (fun p hp ↦ (hw_out p hp).1)
    have hi2 : IntegrableOn (fun p ↦ |u p.1 p.2 - v p.1 p.2| * w2 p) D volume :=
      hi_uv (((hχ_cd.comp contDiff_fst).mul (hg_cd.comp contDiff_fst)).mul hψ_cd).continuous
        (fun p hp ↦ (hw_out p hp).2.1)
    have hi3t : IntegrableOn (fun p ↦ |u p.1 p.2 - v p.1 p.2| * w3t p) D volume :=
      hi_uv (((hχ_cd.comp contDiff_fst).mul (hη_cd.comp contDiff_fst)).mul
        ((hαd_cd.comp hS_cd).mul contDiff_const).neg).continuous (fun p hp ↦ (hw_out p hp).2.2.1)
    have hi3x : IntegrableOn (fun p ↦ Real.sign (u p.1 p.2 - v p.1 p.2) *
        (f (u p.1 p.2) - f (v p.1 p.2)) * w3x p) D volume :=
      integrableOn_mul_bdd_cs (by positivity) hflux_m hflux_b
        (((hχ_cd.comp contDiff_fst).mul (hη_cd.comp contDiff_fst)).mul
          ((hαd_cd.comp hS_cd).mul ((hrxd_cd.comp contDiff_snd).div_const δ)).neg).continuous
        (hcs_K w3x fun p hp ↦ (hw_out p hp).2.2.2)
    have hsplit : ∫ p in D, (|u p.1 p.2 - v p.1 p.2| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (u p.1 p.2 - v p.1 p.2) * (f (u p.1 p.2) - f (v p.1 p.2)) *
            deriv (fun y ↦ φ (p.1, y)) p.2) =
        (∫ p in D, |u p.1 p.2 - v p.1 p.2| * w1 p) -
          (∫ p in D, |u p.1 p.2 - v p.1 p.2| * w2 p) +
          ∫ p in D, (|u p.1 p.2 - v p.1 p.2| * w3t p +
            Real.sign (u p.1 p.2 - v p.1 p.2) * (f (u p.1 p.2) - f (v p.1 p.2)) * w3x p) := by
      calc ∫ p in D, _ = ∫ p in D, ((|u p.1 p.2 - v p.1 p.2| * w1 p -
              |u p.1 p.2 - v p.1 p.2| * w2 p) + (|u p.1 p.2 - v p.1 p.2| * w3t p +
              Real.sign (u p.1 p.2 - v p.1 p.2) * (f (u p.1 p.2) - f (v p.1 p.2)) * w3x p)) :=
            setIntegral_congr_fun hD_meas fun p _ ↦ by
              rw [hdt_φ p, hdx_φ p]; dsimp only [w1, w2, w3t, w3x]; ring
        _ = (∫ p in D, (|u p.1 p.2 - v p.1 p.2| * w1 p - |u p.1 p.2 - v p.1 p.2| * w2 p)) +
              ∫ p in D, (|u p.1 p.2 - v p.1 p.2| * w3t p +
                Real.sign (u p.1 p.2 - v p.1 p.2) * (f (u p.1 p.2) - f (v p.1 p.2)) * w3x p) :=
            integral_add (hi1.sub hi2) (hi3t.add hi3x)
        _ = _ := by rw [integral_sub hi1 hi2]
    rw [hsplit] at hdb
    have h3_le : ∫ p in D, (|u p.1 p.2 - v p.1 p.2| * w3t p +
        Real.sign (u p.1 p.2 - v p.1 p.2) * (f (u p.1 p.2) - f (v p.1 p.2)) * w3x p) ≤ 0 := by
      refine integral_nonpos_of_ae ?_; filter_upwards [hub, hvb] with p hp hq
      have hfac : 0 ≤ χ p.1 * η p.1 * (deriv α (S p) / δ) :=
        mul_nonneg (mul_nonneg (hχ_01 p.1).1 (hη_nn p.1)) (div_nonneg (hα_d_nn _) hδ_pos.le)
      have hfl : |Real.sign (u p.1 p.2 - v p.1 p.2) * (f (u p.1 p.2) - f (v p.1 p.2)) *
          deriv rx p.2| ≤ (L : ℝ) * |u p.1 p.2 - v p.1 p.2| := by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul (hsgn_b _) (hLip_fc _ _ hp hq) (abs_nonneg _) zero_le_one)
          (hrx_dlip p.2) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      calc |u p.1 p.2 - v p.1 p.2| * w3t p +
            Real.sign (u p.1 p.2 - v p.1 p.2) * (f (u p.1 p.2) - f (v p.1 p.2)) * w3x p
          = -(χ p.1 * η p.1 * (deriv α (S p) / δ)) * ((L : ℝ) * |u p.1 p.2 - v p.1 p.2| +
              Real.sign (u p.1 p.2 - v p.1 p.2) * (f (u p.1 p.2) - f (v p.1 p.2)) * deriv rx p.2) :=
            by dsimp only [w3t, w3x]; ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hfac)
            (by linarith [(abs_le.mp hfl).1])
    have h2_ge : ∫ p in Icc a (b - δ) ×ˢ Icc (x₀ - R) (x₀ + R), |u p.1 p.2 - v p.1 p.2| ≤
        ∫ p in D, |u p.1 p.2 - v p.1 p.2| * w2 p := by
      have hsub : Icc a (b - δ) ×ˢ Icc (x₀ - R) (x₀ + R) ⊆ D := fun p hp ↦
        ⟨mem_Ioi.mpr (lt_of_lt_of_le ha hp.1.1), trivial⟩
      have h1 : ∫ p in Icc a (b - δ) ×ˢ Icc (x₀ - R) (x₀ + R), |u p.1 p.2 - v p.1 p.2| =
          ∫ p in Icc a (b - δ) ×ˢ Icc (x₀ - R) (x₀ + R), |u p.1 p.2 - v p.1 p.2| * w2 p :=
        setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ by
          simp [w2, hχ_hi p.1 (by linarith [hp.1.1]), hg_one p.1 hp.1, hψ_one p hp]
      rw [h1]; exact setIntegral_mono_set hi2 (Filter.Eventually.of_forall fun p ↦
        mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (hχ_01 p.1).1 (hg_01 p.1).1) (hψ_01 p).1))
        (Filter.Eventually.of_forall hsub)
    let wt : ℝ → ℝ := fun t ↦ (2 * ε)⁻¹ * deriv β (t / (2 * ε))
    have hwt_cd : ContDiff ℝ ∞ wt :=
      contDiff_const.mul ((contDiff_infty_iff_deriv.mp hβ_cd).2.comp (contDiff_id.div_const _))
    have hwt_cs : HasCompactSupport wt :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 2 * ε))
        fun t ht ↦ Classical.byContradiction fun hni ↦ ht (by
          dsimp only [wt]
          have hz : deriv β (t / (2 * ε)) = 0 := eq_zero_of_notMem_tsupport fun hm ↦ by
            have hoo := hβ_ts hm
            rw [mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)] at hoo
            exact hni ⟨by linarith, by linarith⟩
          rw [hz, mul_zero])
    have hwt_int1 : ∫ t in Ioi (0 : ℝ), wt t = 1 := by
      dsimp only [wt]; simpa only [sub_zero] using
        integral_deriv_ramp_Ioi hβ_cd hβ0 hβ1 hβ_ts le_rfl (by positivity)
    have h1_u₀v₀ : Integrable (fun x : ℝ ↦ ψ₀ x * |u₀ x - v₀ x|) volume :=
      integrableOn_univ.mp ((integrableOn_mul_bdd_cs (s := univ)
        (C := (eLpNorm (fun x ↦ u₀ x - v₀ x) ∞ volume).toReal) ENNReal.toReal_nonneg
        ((hu₀.sub hv₀).aestronglyMeasurable.norm.mono_measure Measure.restrict_le_self)
        (ae_restrict_of_ae ((ae_abs_le_toReal_eLpNorm (hu₀.sub hv₀)).mono fun x hx ↦ by
          change |(|u₀ x - v₀ x|)| ≤ _; rwa [abs_abs]))
        hψ₀_cd.continuous hψ₀_cs).congr_fun (fun _ _ ↦ mul_comm _ _) MeasurableSet.univ)
    have hi_prod_0 : IntegrableOn (fun p : ℝ × ℝ ↦ wt p.1 * ψ₀ p.2 * |u₀ p.2 - v₀ p.2|)
        D volume := by
      change Integrable _ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)))
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      exact ((hwt_cd.continuous.integrable_of_hasCompactSupport hwt_cs).integrableOn.mul_prod
        h1_u₀v₀).congr (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)
    have hi_prod_uv : ∀ {w : ℝ → ℝ → ℝ} {w₀ : ℝ → ℝ}, MemLp w₀ ∞ volume →
        AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1 p.2) (volume.restrict D) →
        (∀ᵐ p ∂volume.restrict D, |w p.1 p.2| ≤ B) →
        IntegrableOn (fun p : ℝ × ℝ ↦ wt p.1 * ψ₀ p.2 * |w p.1 p.2 - w₀ p.2|) D volume :=
      fun {w w₀} hw₀ hw_m hwb ↦ by
        have hcs : HasCompactSupport (fun p : ℝ × ℝ ↦ wt p.1 * ψ₀ p.2) :=
          HasCompactSupport.of_support_subset_isCompact (hwt_cs.isCompact.prod hψ₀_cs.isCompact)
            fun p hp ↦ ⟨subset_tsupport wt fun h0 ↦ Function.mem_support.mp hp (by simp [h0]),
              subset_tsupport ψ₀ fun h0 ↦ Function.mem_support.mp hp (by simp [h0])⟩
        have hq : ∀ᵐ p : ℝ × ℝ ∂volume.restrict D, |w₀ p.2| ≤ (eLpNorm w₀ ∞ volume).toReal :=
          ae_restrict_of_ae (by
            rw [Measure.volume_eq_prod]
            exact Measure.quasiMeasurePreserving_snd.ae (ae_abs_le_toReal_eLpNorm hw₀))
        have hbm : ∀ᵐ p ∂volume.restrict D,
            |(|w p.1 p.2 - w₀ p.2|)| ≤ B + (eLpNorm w₀ ∞ volume).toReal :=
          (hwb.and hq).mono fun p ⟨hp1, hp2⟩ ↦ by
            rw [abs_abs]
            have h := abs_sub_le (w p.1 p.2) 0 (w₀ p.2); rw [sub_zero, zero_sub, abs_neg] at h
            linarith
        have hw₀_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w₀ p.2) (volume.restrict D) := by
          have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w₀ p.2) (volume.prod volume) :=
            hw₀.aestronglyMeasurable.comp_snd (μ := volume)
          rw [← Measure.volume_eq_prod] at h1
          exact h1.mono_measure Measure.restrict_le_self
        have hw_abs_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |w p.1 p.2 - w₀ p.2|)
            (volume.restrict D) := by
          simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hw_m.sub hw₀_m).norm
        exact (integrableOn_mul_bdd_cs (C := B + (eLpNorm w₀ ∞ volume).toReal) (by positivity)
          hw_abs_m hbm ((hwt_cd.continuous.comp continuous_fst).mul
            (hψ₀_cd.continuous.comp continuous_snd)) hcs).congr_fun
          (fun _ _ ↦ mul_comm _ _) hD_meas
    have hi_prod_u := hi_prod_uv hu₀ hu_m hub; have hi_prod_v := hi_prod_uv hv₀ hv_m hvb
    have h0_eq : ∫ p in D, wt p.1 * ψ₀ p.2 * |u₀ p.2 - v₀ p.2| =
        η 0 * ∫ x : ℝ, ψ (0, x) * |u₀ x - v₀ x| := by
      rw [setIntegral_Ioi_prod_univ_eq_iterated_tx hi_prod_0]
      simp_rw [show ∀ t x, wt t * ψ₀ x * |u₀ x - v₀ x| = wt t * (ψ₀ x * |u₀ x - v₀ x|) from
        fun _ _ ↦ mul_assoc _ _ _, integral_const_mul, integral_mul_const, hwt_int1, one_mul]
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only [ψ₀]; ring)
    have h1_le : ∫ p in D, |u p.1 p.2 - v p.1 p.2| * w1 p ≤
        (∫ p in D, wt p.1 * ψ₀ p.2 * |u p.1 p.2 - u₀ p.2|) +
        (∫ p in D, wt p.1 * ψ₀ p.2 * |v p.1 p.2 - v₀ p.2|) +
        η 0 * ∫ x : ℝ, ψ (0, x) * |u₀ x - v₀ x| := by
      calc ∫ p in D, |u p.1 p.2 - v p.1 p.2| * w1 p
          ≤ ∫ p in D, ((wt p.1 * ψ₀ p.2 * |u p.1 p.2 - u₀ p.2| +
              wt p.1 * ψ₀ p.2 * |v p.1 p.2 - v₀ p.2|) + wt p.1 * ψ₀ p.2 * |u₀ p.2 - v₀ p.2|) := by
            refine integral_mono_ae hi1 ((hi_prod_u.add hi_prod_v).add hi_prod_0) ?_
            filter_upwards [ae_restrict_mem hD_meas] with p hpD
            have hwt_nn : 0 ≤ wt p.1 := by dsimp only [wt]; rw [← hχ_deriv p.1]; exact hχ_d_nn p.1
            have hw1_le : w1 p ≤ wt p.1 * ψ₀ p.2 := by
              dsimp only [w1, ψ₀]; rw [hχ_deriv p.1, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hη_anti hpD.1.le)
                (hψ_anti p.1 hpD.1.le p.2) (hψ_01 p).1 (hη_nn 0)) hwt_nn
            have htri : |u p.1 p.2 - v p.1 p.2| ≤
                |u p.1 p.2 - u₀ p.2| + |v p.1 p.2 - v₀ p.2| + |u₀ p.2 - v₀ p.2| := by
              linarith [abs_sub_le (u p.1 p.2) (u₀ p.2) (v p.1 p.2),
                abs_sub_le (u₀ p.2) (v₀ p.2) (v p.1 p.2), abs_sub_comm (v₀ p.2) (v p.1 p.2)]
            calc |u p.1 p.2 - v p.1 p.2| * w1 p
                ≤ |u p.1 p.2 - v p.1 p.2| * (wt p.1 * ψ₀ p.2) :=
                  mul_le_mul_of_nonneg_left hw1_le (abs_nonneg _)
              _ ≤ (|u p.1 p.2 - u₀ p.2| + |v p.1 p.2 - v₀ p.2| + |u₀ p.2 - v₀ p.2|) *
                    (wt p.1 * ψ₀ p.2) :=
                  mul_le_mul_of_nonneg_right htri (mul_nonneg hwt_nn (hψ₀_nn p.2))
              _ = _ := by ring
        _ = _ := by
            have hadd1 := integral_add (hi_prod_u.add hi_prod_v) hi_prod_0
            have hadd2 := integral_add hi_prod_u hi_prod_v
            dsimp only [Pi.add_apply] at hadd1 hadd2
            rw [hadd1, hadd2, h0_eq]
    linarith
  have haδ_pos : 0 < a - δ := by linarith
  let eps : ℕ → ℝ := fun m ↦ (a - δ) / (m + 4 : ℝ)
  have heps_pos : ∀ m, 0 < eps m := fun m ↦ by dsimp only [eps]; positivity
  have h2eps_lt : ∀ m, 2 * eps m < a - δ := fun m ↦ by
    dsimp only [eps]; rw [show 2 * ((a - δ) / (m + 4 : ℝ)) = (a - δ) * (2 / (m + 4 : ℝ)) by ring]
    exact mul_lt_of_lt_one_right haδ_pos
      ((div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 4)).mpr (by linarith))
  have h2eps_lim : Tendsto (fun m : ℕ ↦ 2 * eps m) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [mul_zero] using ((tendsto_const_nhds (x := a - δ)).div_atTop
        (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)).const_mul 2,
      Filter.Eventually.of_forall fun m ↦ mul_pos zero_lt_two (heps_pos m)⟩
  have hconc1 : ∫ p in Icc a (b - δ) ×ˢ Icc (x₀ - R) (x₀ + R), |u p.1 p.2 - v p.1 p.2| ≤
      η 0 * ∫ x : ℝ, ψ (0, x) * |u₀ x - v₀ x| := by
    have hlim_rhs : Tendsto (fun m : ℕ ↦
        (∫ p in D, ((2 * eps m)⁻¹ * deriv β (p.1 / (2 * eps m))) * ψ₀ p.2 *
            |u p.1 p.2 - u₀ p.2|) +
        (∫ p in D, ((2 * eps m)⁻¹ * deriv β (p.1 / (2 * eps m))) * ψ₀ p.2 *
            |v p.1 p.2 - v₀ p.2|) +
        η 0 * ∫ x : ℝ, ψ (0, x) * |u₀ x - v₀ x|) atTop
        (𝓝 ((0 + 0) + η 0 * ∫ x : ℝ, ψ (0, x) * |u₀ x - v₀ x|)) :=
      ((htr_u.comp h2eps_lim).add (htr_v.comp h2eps_lim)).add tendsto_const_nhds
    have hle := ge_of_tendsto hlim_rhs
      (Filter.Eventually.of_forall fun m ↦ hstep_eps (eps m) (heps_pos m) (h2eps_lt m))
    simpa only [zero_add] using hle
  have hconc2 : ∫ x : ℝ, ψ (0, x) * |u₀ x - v₀ x| ≤
      ∫ x in Icc (x₀ - Rx) (x₀ + Rx), |u₀ x - v₀ x| := by
    have hi_lhs : Integrable (fun x : ℝ ↦ ψ (0, x) * |u₀ x - v₀ x|) volume := by
      have hcs0 : HasCompactSupport (fun x ↦ ψ (0, x)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x₀ - Rx) (b := x₀ + Rx))
          fun x hx ↦ Classical.byContradiction fun hni ↦ hx (hψ_out 0 le_rfl x (not_lt.mp fun hlt ↦
            hni (by have ha1 := (abs_lt.mp hlt).1; have ha2 := (abs_lt.mp hlt).2
                    exact ⟨by linarith, by linarith⟩)))
      exact integrableOn_univ.mp ((integrableOn_mul_bdd_cs (s := univ)
        (C := (eLpNorm (fun x ↦ u₀ x - v₀ x) ∞ volume).toReal) ENNReal.toReal_nonneg
        ((hu₀.sub hv₀).aestronglyMeasurable.norm.mono_measure Measure.restrict_le_self)
        (ae_restrict_of_ae ((ae_abs_le_toReal_eLpNorm (hu₀.sub hv₀)).mono fun x hx ↦ by
          change |(|u₀ x - v₀ x|)| ≤ _; rwa [abs_abs]))
        (hψ_cd.continuous.comp (continuous_const.prodMk continuous_id)) hcs0).congr_fun
        (fun _ _ ↦ mul_comm _ _) MeasurableSet.univ)
    have hi_rhs : IntegrableOn (fun x : ℝ ↦ |u₀ x - v₀ x|) (Icc (x₀ - Rx) (x₀ + Rx)) volume :=
      ((hu₀.sub hv₀).locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc |>.abs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (x₀ - Rx) (x₀ + Rx))
      fun x hx ↦ by rw [hψ_out 0 le_rfl x (not_lt.mp fun hlt ↦
        hx ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩), zero_mul]]
    exact setIntegral_mono hi_lhs.integrableOn hi_rhs fun x ↦
      mul_le_of_le_one_left (abs_nonneg _) (hψ_01 (0, x)).2
  have hconc3 : η 0 * ∫ x in Icc (x₀ - Rx) (x₀ + Rx), |u₀ x - v₀ x| ≤
      (b - a + δ) * ∫ x in Icc (x₀ - Rx) (x₀ + Rx), |u₀ x - v₀ x| :=
    mul_le_mul_of_nonneg_right hη_0 (integral_nonneg fun _ ↦ abs_nonneg _)
  have hconc_mid := mul_le_mul_of_nonneg_left hconc2 (hη_nn 0)
  dsimp only [Rx] at hconc2 hconc3
  rw [show x₀ - (R + (L : ℝ) * b + 2 * δ) = x₀ - R - (L : ℝ) * b - 2 * δ by ring,
    show x₀ + (R + (L : ℝ) * b + 2 * δ) = x₀ + R + (L : ℝ) * b + 2 * δ by ring] at hconc3 hconc_mid
  linarith

/-- **Finite-speed cone $L^1$ contraction** for global boundary Kružkov entropy solutions: on any
cylinder $[a, b] \times [x_0 - R, x_0 + R]$ with $0 < a < b$ and $R > 0$,
$$\int_a^b \int_{x_0 - R}^{x_0 + R} |u(t, x) - v(t, x)|\,dx\,dt
  \le (b - a) \int_{x_0 - R - L b}^{x_0 + R + L b} |u_0(x) - v_0(x)|\,dx.$$ -/
theorem boundaryEntropy_cone_integral_le {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u₀ v₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hv₀ : MemLp v₀ ∞ volume)
    {u v : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) (hv : IsBoundaryEntropySolution f v₀ v)
    {B : ℝ} (hB : 0 ≤ B) {L : ℝ≥0} (hLip : LipschitzOnWith L f (Icc (-B) B))
    (hub : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |u p.1 p.2| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |v p.1 p.2| ≤ B)
    {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hR : 0 < R) (x₀ : ℝ) :
    ∫ p in Icc a b ×ˢ Icc (x₀ - R) (x₀ + R), |u p.1 p.2 - v p.1 p.2| ≤
      (b - a) * ∫ x in Icc (x₀ - R - (L : ℝ) * b) (x₀ + R + (L : ℝ) * b), |u₀ x - v₀ x| := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  let δ₀ : ℝ := min (a / 4) ((b - a) / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by linarith)
  let δ : ℕ → ℝ := fun n ↦ δ₀ / (n + 1 : ℝ)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_le_δ₀ : ∀ n, δ n ≤ δ₀ := fun n ↦
    div_le_self hδ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_nhds (x := δ₀)).div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let Q : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (x₀ - R) (x₀ + R)
  have hQ_sub : Q ⊆ D := fun p hp ↦ ⟨mem_Ioi.mpr (lt_of_lt_of_le ha hp.1.1), trivial⟩
  have huv_int_Q : IntegrableOn (fun p : ℝ × ℝ ↦ |u p.1 p.2 - v p.1 p.2|) Q volume :=
    Integrable.mono' (integrableOn_const (C := 2 * B)
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
      ((hu.memLp_top.aestronglyMeasurable.sub hv.memLp_top.aestronglyMeasurable).norm.mono_set
        hQ_sub) (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ_sub hub,
            ae_restrict_of_ae_restrict_of_subset hQ_sub hvb] with p hp hq
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          have h := abs_sub_le (u p.1 p.2) 0 (v p.1 p.2); rw [sub_zero, zero_sub, abs_neg] at h
          linarith)
  let Qn : ℕ → Set (ℝ × ℝ) := fun n ↦ Icc a (b - δ n) ×ˢ Icc (x₀ - R) (x₀ + R)
  have hQn_meas : ∀ n, MeasurableSet (Qn n) := fun _ ↦ measurableSet_Icc.prod measurableSet_Icc
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hLHS_lim : Tendsto (fun n : ℕ ↦ ∫ p in Qn n, |u p.1 p.2 - v p.1 p.2|) atTop
      (𝓝 (∫ p in Q, |u p.1 p.2 - v p.1 p.2|)) := by
    have hQn_ind : ∀ n, ∫ p in Qn n, |u p.1 p.2 - v p.1 p.2| =
        ∫ p, (Qn n).indicator (fun p : ℝ × ℝ ↦ |u p.1 p.2 - v p.1 p.2|) p :=
      fun n ↦ (integral_indicator (hQn_meas n)).symm
    simp_rw [hQn_ind]; rw [← integral_indicator hQ_meas]
    refine tendsto_integral_of_dominated_convergence
      (Q.indicator (fun p : ℝ × ℝ ↦ |u p.1 p.2 - v p.1 p.2|))
      (fun n ↦ (aestronglyMeasurable_indicator_iff (hQn_meas n)).mpr
        ((hu.memLp_top.aestronglyMeasurable.sub hv.memLp_top.aestronglyMeasurable).norm.mono_set
          (fun p hp ↦ hQ_sub ⟨⟨hp.1.1, by linarith [hp.1.2, hδ_pos n]⟩, hp.2⟩)))
      (huv_int_Q.integrable_indicator hQ_meas) (fun n ↦ Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) p)]
        by_cases hp : p ∈ Qn n
        · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ Q from
            ⟨⟨hp.1.1, by linarith [hp.1.2, hδ_pos n]⟩, hp.2⟩)]
        · rw [indicator_of_notMem hp]; exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) p) ?_
    have hnull : volume ({b} ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
    by_cases hpQ : p ∈ Q
    · have hlt : p.1 < b := lt_of_le_of_ne hpQ.1.2 fun hEq ↦ hp ⟨hEq, trivial⟩
      obtain ⟨N, hN⟩ := (hδ_lim.eventually (Iio_mem_nhds (sub_pos.mpr hlt))).exists_forall_of_atTop
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
        have h1 := hN n hn
        change Q.indicator (fun p : ℝ × ℝ ↦ |u p.1 p.2 - v p.1 p.2|) p =
          (Qn n).indicator (fun p : ℝ × ℝ ↦ |u p.1 p.2 - v p.1 p.2|) p
        rw [indicator_of_mem hpQ, indicator_of_mem (show p ∈ Qn n from
          ⟨⟨hpQ.1.1, by linarith⟩, hpQ.2⟩)]⟩)
    · have hnot : ∀ n, p ∉ Qn n := fun n hm ↦ hpQ ⟨⟨hm.1.1, by linarith [hm.1.2, hδ_pos n]⟩, hm.2⟩
      exact tendsto_const_nhds.congr fun n ↦ by
        rw [indicator_of_notMem hpQ, indicator_of_notMem (hnot n)]
  let c₀ : ℝ := x₀ - R - (L : ℝ) * b; let d₀ : ℝ := x₀ + R + (L : ℝ) * b
  let Jn : ℕ → Set ℝ := fun n ↦ Icc (c₀ - 2 * δ n) (d₀ + 2 * δ n)
  let Jbig : Set ℝ := Icc (c₀ - 2 * δ₀) (d₀ + 2 * δ₀)
  have hJbig_int : IntegrableOn (fun x : ℝ ↦ |u₀ x - v₀ x|) Jbig volume :=
    ((hu₀.sub hv₀).locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc |>.abs
  have hu₀v₀_m : AEStronglyMeasurable (fun x : ℝ ↦ |u₀ x - v₀ x|) volume :=
    (hu₀.aestronglyMeasurable.sub hv₀.aestronglyMeasurable).norm
  have hRHS_lim : Tendsto (fun n : ℕ ↦ (b - a + δ n) * ∫ x in Jn n, |u₀ x - v₀ x|) atTop
      (𝓝 ((b - a) * ∫ x in Icc c₀ d₀, |u₀ x - v₀ x|)) := by
    have hba_lim : Tendsto (fun n : ℕ ↦ b - a + δ n) atTop (𝓝 (b - a)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := b - a)).add hδ_lim
    refine hba_lim.mul ?_
    have hJn_ind : ∀ n, ∫ x in Jn n, |u₀ x - v₀ x| =
        ∫ x, (Jn n).indicator (fun x ↦ |u₀ x - v₀ x|) x := fun n ↦
      (integral_indicator measurableSet_Icc).symm
    simp_rw [hJn_ind]; rw [← integral_indicator measurableSet_Icc]
    refine tendsto_integral_of_dominated_convergence (Jbig.indicator (fun x ↦ |u₀ x - v₀ x|))
      (fun n ↦ hu₀v₀_m.indicator measurableSet_Icc)
      (hJbig_int.integrable_indicator measurableSet_Icc)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)]
        by_cases hx : x ∈ Jn n
        · rw [indicator_of_mem hx, indicator_of_mem
            (Icc_subset_Icc (by linarith [hδ_le_δ₀ n]) (by linarith [hδ_le_δ₀ n]) hx)]
        · rw [indicator_of_notMem hx]; exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) x) ?_
    have hnull : volume ({c₀, d₀} : Set ℝ) = 0 := by
      rw [← singleton_union]; exact measure_union_null Real.volume_singleton Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x _
    by_cases hx0 : x ∈ Icc c₀ d₀
    · exact tendsto_const_nhds.congr fun n ↦ by
        rw [indicator_of_mem hx0, indicator_of_mem (show x ∈ Jn n from
          ⟨by linarith [hx0.1, hδ_pos n], by linarith [hx0.2, hδ_pos n]⟩)]
    · have hxc : x < c₀ ∨ d₀ < x := (not_and_or.mp hx0).imp not_le.mp not_le.mp
      have hev : ∀ᶠ n : ℕ in atTop, x ∉ Jn n := by
        have h2δ : Tendsto (fun n ↦ 2 * δ n) atTop (𝓝 0) := by
          simpa only [mul_zero] using hδ_lim.const_mul 2
        rcases hxc with hlt | hgt
        · obtain ⟨N, hN⟩ := (h2δ.eventually (Iio_mem_nhds (sub_pos.mpr hlt))).exists_forall_of_atTop
          exact eventually_atTop.mpr ⟨N, fun n hn hm ↦ by linarith [hN n hn, hm.1]⟩
        · obtain ⟨N, hN⟩ := (h2δ.eventually (Iio_mem_nhds (sub_pos.mpr hgt))).exists_forall_of_atTop
          exact eventually_atTop.mpr ⟨N, fun n hn hm ↦ by linarith [hN n hn, hm.2]⟩
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
        change (Icc c₀ d₀).indicator (fun x ↦ |u₀ x - v₀ x|) x =
          (Jn n).indicator (fun x ↦ |u₀ x - v₀ x|) x
        rw [indicator_of_notMem hx0, indicator_of_notMem hn])
  refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall fun n ↦ ?_)
  have h3a : 3 * δ n ≤ a := by linarith [hδ_le_δ₀ n, min_le_left (a / 4) ((b - a) / 4)]
  have h3ba : 3 * δ n ≤ b - a := by linarith [hδ_le_δ₀ n, min_le_right (a / 4) ((b - a) / 4)]
  simpa only [c₀, d₀, Qn, Jn] using
    cone_integral_le_of_delta hf hu₀ hv₀ hu hv hB hLip hub hvb ha hR (hδ_pos n) h3a h3ba x₀

/-- **Almost-everywhere uniqueness** on $(0, \infty) \times \mathbb{R}$ of global boundary Kružkov
entropy solutions sharing the same initial datum $u_0 \in L^\infty(\mathbb{R})$ and locally
Lipschitz flux $f : \mathbb{R} \to \mathbb{R}$. -/
theorem boundaryEntropy_uniqueness_ae {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u v : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) (hv : IsBoundaryEntropySolution f u₀ v) :
    Function.uncurry u =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry v := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  let B : ℝ := max |(eLpNorm (Function.uncurry u) ∞ (volume.restrict D)).toReal|
    |(eLpNorm (Function.uncurry v) ∞ (volume.restrict D)).toReal|
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have hub : ∀ᵐ p ∂volume.restrict D, |u p.1 p.2| ≤ B :=
    (ae_abs_le_toReal_eLpNorm hu.memLp_top).mono fun p hp ↦
      (hp.trans (le_abs_self _)).trans (le_max_left _ _)
  have hvb : ∀ᵐ p ∂volume.restrict D, |v p.1 p.2| ≤ B :=
    (ae_abs_le_toReal_eLpNorm hv.memLp_top).mono fun p hp ↦
      (hp.trans (le_abs_self _)).trans (le_max_right _ _)
  obtain ⟨L, hLip⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := -B) (b := B))
  refine ae_eq_of_eqOn_boxes hu.memLp_top.aestronglyMeasurable hv.memLp_top.aestronglyMeasurable
    hub hvb fun a b R ha hab hR ↦ ?_
  have hcone := boundaryEntropy_cone_integral_le hf hu₀ hu₀ hu hv hB hLip hub hvb ha hab hR 0
  simp only [sub_self, abs_zero, integral_zero, mul_zero, zero_sub, zero_add] at hcone
  exact le_antisymm hcone (integral_nonneg fun _ ↦ abs_nonneg _)

end ConeContraction


end ScalarConservation
