module

public import PaperLib.Probability.Diffusion.ExtrinsicBrownianSDE
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Existence and Non-Explosion Promotion of Riemannian Brownian Motion
Glues the truncated extrinsic Hsu–Itô SDE solutions from
`PaperLib.Probability.Diffusion.ExtrinsicBrownianSDE` along concentric geodesic-ball exit times on
`ℱ₀.ambientNullAugmentation P₀` to construct an exploding Riemannian Brownian motion on `OnePoint M`
(`exists_isExplodingRiemannianBrownianMotion`), and promotes non-exploding realizations to global
`M`-valued Riemannian Brownian motions
(`exists_isRiemannianBrownianMotion_of_ae_explosionTime_eq_top`,
`isStochasticallyComplete_of_forall_ae_explosionTime_eq_top`).

## References

* Karen Habermann, Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*,
  arXiv:2510.24593 (2025) (CC BY 4.0). -/

public section
noncomputable section

open Bundle Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal InnerProductSpace Manifold Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

local notation "Euc(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "C_inf" => ((⊤ : ℕ∞) : WithTop ℕ∞)
private lemma two_le_C_inf : (2 : WithTop ℕ∞) ≤ C_inf := WithTop.coe_le_coe.mpr le_top
private lemma continuous_of_dist_le_mul {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {g : α → β} {L : ℝ} (hL : 0 ≤ L) (h : ∀ x y, dist (g x) (g y) ≤ L * dist x y) :
    Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) h).continuous
private lemma integral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hmap : ∫ r in Ioc (0 : ℝ) (t : ℝ), f r.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) =
      ∫ s in ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ), f s ∂nnvolume := by
    simpa only [Real.toNNReal_coe] using
      NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
        (fun r : ℝ ↦ f r.toNNReal) (Ioc (0 : ℝ) (t : ℝ))
  rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr fun r (hr : r ∈ Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le] at hmap
  rw [hmap, show ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t by ext; simp]
section AmbientAugmentationHelpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma martingale_ambientNullAugmentation [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) :
    Martingale M (ℱ.ambientNullAugmentation P) P := by
  have hadp : StronglyAdapted (ℱ.ambientNullAugmentation P) M :=
    fun t ↦ (hM.stronglyMeasurable t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t)
  refine (hadp.martingale_iff_setIntegral_eq hM.integrable).mpr fun s t hst A hA ↦ ?_
  obtain ⟨_, B, hB, hAB⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff P s A).mp hA
  exact (setIntegral_congr_set hAB).trans
    ((hM.setIntegral_eq hst hB).trans (setIntegral_congr_set hAB.symm))
private lemma brownianIntegrable_ambientNullAugmentation
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable (ℱ.ambientNullAugmentation P) P H :=
  ⟨hH.isStronglyPredictable.mono
    (Filtration.predictable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ)),
    hH.memLp⟩
private lemma brownianIntegrable_of_bdd [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {H : ℝ≥0 → Ω → ℝ} (hp : IsStronglyPredictable ℱ H) {B : ℝ} (hB : ∀ s ω, |H s ω| ≤ B) :
    BrownianIntegrable ℱ P H := by
  simpa using ((brownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
    ⟨stronglyMeasurable_const, memLp_const 1⟩).mul_of_bound hp B fun s ω ↦ by
      rw [Real.norm_eq_abs]; exact hB s ω
private lemma brownianIntegrable_ambientNullAugmentation_congr
    {ℱ : Filtration ℝ≥0 mΩ} {H₀ H₁ : ℝ≥0 → Ω → ℝ} (hH₀ : BrownianIntegrable ℱ P H₀)
    (hp₁ : IsStronglyPredictable (ℱ.ambientNullAugmentation P) H₁)
    (hae : ∀ᵐ ω ∂P, ∀ s, H₁ s ω = H₀ s ω) :
    BrownianIntegrable (ℱ.ambientNullAugmentation P) P H₁ :=
  ⟨hp₁, fun T ↦ by
    have hm := (brownianIntegrable_ambientNullAugmentation hH₀).memLp T
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def] at hm ⊢
    exact hm.ae_eq ((Measure.quasiMeasurePreserving_snd.ae hae).mono fun ⟨s, _⟩ hω ↦ by
      simp [Function.uncurry, hω s])⟩
private lemma nnvolume_restrict_singleton_withTop (t : ℝ≥0) (z : WithTop ℝ≥0) :
    (nnvolume.restrict (Ioc 0 t)) {s : ℝ≥0 | (s : WithTop ℝ≥0) = z} = 0 := by
  cases z with
  | top =>
    have h0 : {s : ℝ≥0 | (s : WithTop ℝ≥0) = ⊤} = ∅ :=
      Set.ext fun _ ↦ iff_of_false WithTop.coe_ne_top id
    rw [h0, measure_empty]
  | coe u =>
    have hu_eq : {s : ℝ≥0 | (s : WithTop ℝ≥0) = (u : WithTop ℝ≥0)} = {u} :=
      Set.ext fun _ ↦ WithTop.coe_inj
    rw [hu_eq, Measure.restrict_apply' measurableSet_Ioc]
    refine measure_mono_null inter_subset_left ?_
    rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
      image_singleton, Real.volume_singleton]
private lemma ae_eq_condExp_of_ambientNullAugmentation [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (s : ℝ≥0) {g : Ω → ℝ}
    (hg_sm : StronglyMeasurable[ℱ.ambientNullAugmentation P s] g) (hg_int : Integrable g P) :
    P[g | ℱ s] =ᵐ[P] g := by
  have h2 : P[g | ℱ s] =ᵐ[P] P[g | ℱ.ambientNullAugmentation P s] :=
    ae_eq_condExp_of_forall_setIntegral_eq ((ℱ.ambientNullAugmentation P).le s) hg_int
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ by
        obtain ⟨_, B, hB, hAB⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff P s A).mp hA
        exact (setIntegral_congr_set hAB).trans
          ((setIntegral_condExp (ℱ.le s) hg_int hB).trans (setIntegral_congr_set hAB.symm)))
      ((stronglyMeasurable_condExp (m := ℱ s)).mono
        ((Filtration.ambientNullAugmentation P).le_closure ℱ s)).aestronglyMeasurable
  exact h2.trans (EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable ((ℱ.ambientNullAugmentation P).le s) hg_sm hg_int))
private lemma itoIntegral_ambientNullAugmentation_indist
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) :
    hW.ambientNullAugmentation.itoIntegral H ≡ᵐ[P] hW.itoIntegral H := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ℱ₁ := ℱ.ambientNullAugmentation P
  let hW₁ := hW.ambientNullAugmentation
  have hH₁ : BrownianIntegrable ℱ₁ P H := brownianIntegrable_ambientNullAugmentation hH
  have hI₀ := hW.isBrownianItoIntegral_itoIntegral hc hH
  refine IsBrownianItoIntegral.indist hW₁ hH₁
    (hW₁.isBrownianItoIntegral_itoIntegral hc hH₁) <| isBrownianItoIntegral_iff.mpr
    ⟨martingale_ambientNullAugmentation hI₀.martingale,
      hI₀.isStronglyPredictable.mono
        (Filtration.predictable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ)),
      hI₀.ae_continuous, hI₀.memLp, fun t n τ a hτ ha ha₂ ht ↦ ?_⟩
  let a₀ : ℕ → ℕ → Ω → ℝ := fun m j ↦ if j < n m then P[a m j | ℱ (τ m j)] else 0
  have ha₀ (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ m j)] (a₀ m j) := by
    dsimp only [a₀]; rw [ite_eq_left hj]; exact stronglyMeasurable_condExp
  have ha_eq (m j : ℕ) (hj : j < n m) : a₀ m j =ᵐ[P] a m j := by
    dsimp only [a₀]; rw [ite_eq_left hj]
    exact ae_eq_condExp_of_ambientNullAugmentation (τ m j) (ha m j hj)
      ((ha₂ m j hj).integrable one_le_two)
  have ha₀₂ (m j : ℕ) (hj : j < n m) : MemLp (a₀ m j) 2 P :=
    (ha₂ m j hj).ae_eq (ha_eq m j hj).symm
  have ha_ae (m : ℕ) : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (n m), a₀ m j ω = a m j ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦ ha_eq m j (Finset.mem_range.mp hj)
  have hhold_ae (m : ℕ) :
      (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a₀ m) p.1 p.2 - H p.1 p.2)
        =ᵐ[(timeMeasure t).prod P]
      (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ha_ae m)] with ⟨s, ω⟩ hω
    simp only [simpleHolding_def]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      by_cases hs : s ∈ Ioc (τ m j) (τ m (j + 1)) <;> simp [hs, hω j hj]
  have hgains_ae (m : ℕ) :
      simpleGains (τ m) (n m) (a₀ m) W t - hW.itoIntegral H t =ᵐ[P]
        simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t := by
    filter_upwards [ha_ae m] with ω hω
    simp only [Pi.sub_apply, simpleGains_def]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hω j hj]
  exact (hI₀.tendsto_simpleGains t n τ a₀ hτ ha₀ ha₀₂
    (ht.congr fun m ↦ eLpNorm_congr_ae (hhold_ae m).symm)).congr
    fun m ↦ eLpNorm_congr_ae (hgains_ae m)

end AmbientAugmentationHelpers
section StoppedMultiItoHelpers
private lemma integral_Ioc_ite_le_eq_stoppedProcess_gen {Ω : Type*} {f : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0) ∂nnvolume) =
      MeasureTheory.stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, f s ω' ∂nnvolume) τ t ω := by
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦
      ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hle)
  · cases hτ : τ ω with
    | top => exact absurd (hτ ▸ le_top) hle
    | coe u =>
      have hut : u ≤ t := WithTop.coe_le_coe.mp (hτ ▸ (lt_of_not_ge hle).le)
      rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le, show (τ ω).untopA = u by rw [hτ]; rfl,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1 with s; by_cases hs : s ∈ Ioc 0 u
      · rw [indicator_of_mem (mem_Ioc.mpr ⟨(mem_Ioc.mp hs).1, (mem_Ioc.mp hs).2.trans hut⟩),
          indicator_of_mem hs, ite_eq_left (WithTop.coe_le_coe.mpr (mem_Ioc.mp hs).2)]
      · rw [indicator_of_notMem hs]; by_cases hst : s ∈ Ioc 0 t
        · rw [indicator_of_mem hst,
            ite_eq_right fun h ↦ hs (mem_Ioc.mpr ⟨(mem_Ioc.mp hst).1, WithTop.coe_le_coe.mp h⟩)]
        · rw [indicator_of_notMem hst]

private lemma isMultiItoProcess_stoppedProcess_of_continuous {κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : κ, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : κ → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (hcX : ∀ ω, Continuous (fun t ↦ X t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsMultiItoProcess ℱ W P hW (MeasureTheory.stoppedProcess X τ) X₀
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then a t ω else 0)
      (fun j t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then b j t ω else 0) := by
  have hcont_stop (ω : Ω) : Continuous (fun t ↦ MeasureTheory.stoppedProcess X τ t ω) :=
    continuous_stoppedProcess (hcX ω) τ
  have hpred_stop : IsStronglyPredictable ℱ (MeasureTheory.stoppedProcess X τ) :=
    ((hX.isStronglyPredictable_X.isStronglyProgressive.stoppedProcess
      hτ).stronglyAdapted).isStronglyPredictable_of_continuous hcont_stop
  have hmem_stop (t : ℝ≥0) : MemLp (MeasureTheory.stoppedProcess X τ t) 2 P := by
    refine (hX.memLp_sSup_abs_Icc hW_cont t).mono
      (((hpred_stop.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    have hbdd := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).image (hcX ω).abs |>.bddAbove
    rw [Real.norm_eq_abs, Real.norm_of_nonneg
      (le_csSup_of_le hbdd ⟨0, ⟨le_rfl, _root_.zero_le⟩, rfl⟩ (abs_nonneg _))]
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle]; exact le_csSup hbdd ⟨t, ⟨_root_.zero_le, le_rfl⟩, rfl⟩
    · cases hτw : τ ω with
      | top => exact absurd (hτw ▸ le_top) hle
      | coe u =>
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le, show (τ ω).untopA = u by rw [hτw]; rfl]
        exact le_csSup hbdd
          ⟨u, ⟨_root_.zero_le, WithTop.coe_le_coe.mp (hτw ▸ (lt_of_not_ge hle).le)⟩, rfl⟩
  have ha_int := hX.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn
  have hrhs_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦
      X₀ ω + (∫ s in Ioc 0 t, a s ω ∂nnvolume) + ∑ j : κ, (hW j).itoIntegral (b j) t ω) := by
    filter_upwards [ha_int, ae_all_iff.mpr fun j ↦
      (hW j).ae_continuous_itoIntegral (hW_cont j) (hX.brownianIntegrable_diff j)] with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add
      (continuous_finsetSum Finset.univ fun j _ ↦ hcI j)
  refine isMultiItoProcess_iff.mpr ⟨hX.stronglyMeasurable_init, hX.memLp_init, hpred_stop,
    .of_forall hcont_stop, hmem_stop, hX.brownianIntegrable_drift.ite_le hτ,
    fun j ↦ (hX.brownianIntegrable_diff j).ite_le hτ, fun t ↦ ?_⟩
  filter_upwards [(indist_iff_forall_ae_eq (.of_forall hcX) hrhs_cont).mpr hX.ae_eq,
    ae_all_iff.mpr fun j ↦
      ((hW j).stoppedProcess_itoIntegral_indist (hW_cont j) (hX.brownianIntegrable_diff j) hτ)]
    with ω hω hstop
  rw [integral_Ioc_ite_le_eq_stoppedProcess_gen, show (∑ j : κ, (hW j).itoIntegral
      (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then b j s ω' else 0) t ω) =
      ∑ j : κ, MeasureTheory.stoppedProcess ((hW j).itoIntegral (b j)) τ t ω from
      Finset.sum_congr rfl fun j _ ↦ (hstop j t).symm]
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · simp only [stoppedProcess_eq_of_le hle]; exact hω t
  · simp only [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; exact hω (τ ω).untopA

private lemma isMultiItoProcess_sub_gen {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : κ, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ} {a₁ a₂ : ℝ≥0 → Ω → ℝ} {b₁ b₂ : κ → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a₁ b₁) (hY : IsMultiItoProcess ℱ W P hW Y Y₀ a₂ b₂) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ X t ω - Y t ω) (fun ω ↦ X₀ ω - Y₀ ω)
      (fun t ω ↦ a₁ t ω - a₂ t ω) (fun j t ω ↦ b₁ j t ω - b₂ j t ω) := by
  refine isMultiItoProcess_iff.mpr
    ⟨hX.stronglyMeasurable_init.sub hY.stronglyMeasurable_init, hX.memLp_init.sub hY.memLp_init,
      hX.isStronglyPredictable_X.sub hY.isStronglyPredictable_X,
      (hX.ae_continuous_X.and hY.ae_continuous_X).mono fun _ ⟨hx, hy⟩ ↦ hx.sub hy,
      fun t ↦ (hX.memLp_X t).sub (hY.memLp_X t),
      hX.brownianIntegrable_drift.sub hY.brownianIntegrable_drift,
      fun j ↦ (hX.brownianIntegrable_diff j).sub (hY.brownianIntegrable_diff j), fun t ↦ ?_⟩
  filter_upwards [hX.ae_eq t, hY.ae_eq t,
    ((hX.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae,
    ((hY.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae,
    ae_all_iff.mpr fun j ↦ ((hW j).itoIntegral_sub_indist (hW_cont j)
      (hX.brownianIntegrable_diff j) (hY.brownianIntegrable_diff j)).ae_eq_eval t]
    with ω hx hy hi₁ hi₂ hib
  rw [timeMeasure_eq_nnvolume_restrict] at hi₁ hi₂
  change IntegrableOn (fun s ↦ a₁ s ω) (Ioc 0 t) nnvolume at hi₁
  change IntegrableOn (fun s ↦ a₂ s ω) (Ioc 0 t) nnvolume at hi₂
  rw [hx, hy, integral_sub hi₁ hi₂, show ∑ j : κ, (hW j).itoIntegral
      (fun s ω' ↦ b₁ j s ω' - b₂ j s ω') t ω =
      (∑ j : κ, (hW j).itoIntegral (b₁ j) t ω) - ∑ j : κ, (hW j).itoIntegral (b₂ j) t ω by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hib j]; ring

private lemma indist_zero_of_stopped_lipschitz_diff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {ζ : ℝ≥0 → Ω → Euc(d)} {da : Fin d → ℝ≥0 → Ω → ℝ} {dg : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hZ : ∀ i : Fin d, IsMultiItoProcess ℱ W P hW (fun t ω ↦ (ζ t ω).ofLp i) (fun _ ↦ 0)
      (da i) (dg i)) {L : ℝ} (_hL : 0 ≤ L)
    (hda_le : ∀ s ω, (∑ i : Fin d, (da i s ω) ^ 2) ≤ L ^ 2 * ‖ζ s ω‖ ^ 2)
    (hdg_le : ∀ i j s ω, (dg i j s ω) ^ 2 ≤ L ^ 2 * ‖ζ s ω‖ ^ 2) : ζ ≡ᵐ[P] 0 := by
  have hnorm_sq (v : Euc(d)) : ‖v‖ ^ 2 = ∑ i : Fin d, (v.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]
  have hζ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ ζ t ω) := by
    filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ (hZ i).ae_continuous_X] with ω hω
    rw [show (fun t ↦ ζ t ω) = fun t ↦ ∑ i : Fin d, (ζ t ω).ofLp i • EuclideanSpace.single i 1 by
      ext t j; simp [EuclideanSpace.single, Pi.single_apply]]
    exact continuous_finsetSum Finset.univ fun i _ ↦ (hω i).smul continuous_const
  have hζ_lp (u : ℝ≥0) : MemLp (ζ u) 2 P := by
    rw [show ζ u = fun ω ↦ ∑ i : Fin d, (ζ u ω).ofLp i • EuclideanSpace.single i 1 by
      ext ω j; simp [EuclideanSpace.single, Pi.single_apply]]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ))).comp_memLp' ((hZ i).memLp_X u)
  have hint_norm_sq (u : ℝ≥0) :=
    (memLp_two_iff_integrable_sq_norm (hζ_lp u).aestronglyMeasurable).mp (hζ_lp u)
  have hint_prod (s : ℝ≥0) : Integrable (fun p : ℝ≥0 × Ω ↦ ‖ζ p.1 p.2‖ ^ 2)
      ((timeMeasure s).prod P) := by
    have _ : IsFiniteMeasure (timeMeasure s) := ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      ((hZ i).memLp_timeMeasure hW_cont s).integrable_sq).congr
      (.of_forall fun p ↦ (hnorm_sq (ζ p.1 p.2)).symm)
  refine (indist_iff_forall_ae_eq hζ_cont (.of_forall fun _ ↦ continuous_const)).mpr fun T ↦ ?_
  let K : ℝ := 3 * L ^ 2 * ((T : ℝ) + (d : ℝ) ^ 3)
  let φ (r : ℝ) : ℝ := ∫ ω, ‖ζ r.toNNReal ω‖ ^ 2 ∂P
  have hcont_i (i : Fin d) :
      ContinuousOn (fun r : ℝ ↦ ∫ ω, ((ζ r.toNNReal ω).ofLp i) ^ 2 ∂P) (Icc 0 (T : ℝ)) := by
    let S (ω : Ω) : ℝ := sSup ((fun s ↦ |(ζ s ω).ofLp i|) '' Icc 0 T)
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (bound := fun ω ↦ (S ω) ^ 2)
      (fun r ↦ ((hZ i).memLp_X r.val.toNNReal).integrable_sq.aestronglyMeasurable) (fun r ↦ ?_)
      ((hZ i).memLp_sSup_abs_Icc hW_cont T).integrable_sq ?_
    · filter_upwards [(hZ i).ae_continuous_X] with ω hω
      have hr : r.val.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.property.1]; exact r.property.2
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        (le_csSup (isCompact_Icc.image hω.abs).bddAbove
          ⟨r.val.toNNReal, ⟨_root_.zero_le, hr⟩, rfl⟩) 2
    · filter_upwards [(hZ i).ae_continuous_X] with ω hω
      exact (hω.comp (continuous_real_toNNReal.comp continuous_subtypeVal)).pow 2
  have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) := by
    rw [show φ = fun r : ℝ ↦ ∑ i : Fin d, ∫ ω, ((ζ r.toNNReal ω).ofLp i) ^ 2 ∂P from
      funext fun r ↦ by
        dsimp only [φ]; simp_rw [hnorm_sq]
        exact integral_finsetSum Finset.univ fun i _ ↦ ((hZ i).memLp_X _).integrable_sq]
    exact continuousOn_finsetSum Finset.univ fun i _ ↦ hcont_i i
  have hφ_ineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), φ r ≤ 0 + K * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr; let s : ℝ≥0 := r.toNNReal
    have hsT : s ≤ T := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]; exact hr.2
    let μ := (timeMeasure s).prod P
    have hcoord_le (i : Fin d) := (hZ i).integral_sq_le_of_le hW_cont (le_rfl : s ≤ s)
    simp only [zero_pow two_ne_zero, integral_zero, mul_zero, zero_add,
      Fintype.card_fin] at hcoord_le
    have htot := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin d) _ ↦ hcoord_le i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    have hda_sum : (∑ i : Fin d, ∫ p, (da i p.1 p.2) ^ 2 ∂μ) ≤ L ^ 2 * ∫ p, ‖ζ p.1 p.2‖ ^ 2 ∂μ := by
      change (∑ i : Fin d, ∫ p, (Function.uncurry (da i) p) ^ 2 ∂μ) ≤ _
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        (((hZ i).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq), ← integral_const_mul]
      exact integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦
        (((hZ i).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq))
        ((hint_prod s).const_mul _) (.of_forall fun p ↦ hda_le p.1 p.2)
    have hdg_sum : (∑ i : Fin d, ∑ j : Fin d, ∫ p, (dg i j p.1 p.2) ^ 2 ∂μ) ≤
        (d : ℝ) ^ 2 * L ^ 2 * ∫ p, ‖ζ p.1 p.2‖ ^ 2 ∂μ := by
      have hij (i j : Fin d) : ∫ p, (dg i j p.1 p.2) ^ 2 ∂μ ≤ L ^ 2 * ∫ p, ‖ζ p.1 p.2‖ ^ 2 ∂μ := by
        rw [← integral_const_mul]
        exact integral_mono_ae
          ((((hZ i).brownianIntegrable_diff j).memLp_timeMeasure s).integrable_sq)
          ((hint_prod s).const_mul _) (.of_forall fun p ↦ hdg_le i j p.1 p.2)
      calc (∑ i : Fin d, ∑ j : Fin d, ∫ p, (dg i j p.1 p.2) ^ 2 ∂μ)
          ≤ ∑ _i : Fin d, ∑ _j : Fin d, L ^ 2 * ∫ p, ‖ζ p.1 p.2‖ ^ 2 ∂μ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j
        _ = (d : ℝ) ^ 2 * L ^ 2 * ∫ p, ‖ζ p.1 p.2‖ ^ 2 ∂μ := by simp; ring
    have hda_nn : 0 ≤ ∑ i : Fin d, ∫ p, (da i p.1 p.2) ^ 2 ∂μ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hfub : ∫ p, ‖ζ p.1 p.2‖ ^ 2 ∂μ = ∫ u in (0 : ℝ)..r, φ u := by
      rw [integral_prod _ (hint_prod s), timeMeasure_eq_nnvolume_restrict,
        integral_Ioc_nnvolume_eq_intervalIntegral, Real.coe_toNNReal r hr.1]
    have hφs : φ r = ∑ i : Fin d, ∫ ω, ((ζ s ω).ofLp i) ^ 2 ∂P := by
      dsimp only [φ, s]; simp_rw [hnorm_sq]
      exact integral_finsetSum Finset.univ fun i _ ↦ ((hZ i).memLp_X s).integrable_sq
    rw [hφs]; dsimp only [K, μ] at hda_sum hdg_sum htot ⊢; rw [hfub] at hda_sum hdg_sum
    nlinarith [mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hsT) hda_nn, T.coe_nonneg,
      (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc (by positivity)
    ((ae_restrict_mem measurableSet_Icc).mono hφ_ineq)
    ⟨T.coe_nonneg, le_rfl⟩ (hφ_ineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩)
  simp only [φ, Real.toNNReal_coe, zero_mul] at hgr
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hint_norm_sq T)).mp
    (le_antisymm hgr (integral_nonneg fun _ ↦ sq_nonneg _))] with ω hω
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)

end StoppedMultiItoHelpers
section TubularExtensionHelpers
private def clampReal (B x : ℝ) : ℝ := max (-B) (min B x)
private lemma continuous_clampReal (B : ℝ) : Continuous (clampReal B) :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma abs_clampReal_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clampReal B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
private lemma clampReal_eq_self {B x : ℝ} (hx : |x| ≤ B) : clampReal B x = x := by
  rcases abs_le.mp hx with ⟨h1, h2⟩; dsimp only [clampReal]; rw [min_eq_right h2, max_eq_right h1]
private lemma abs_immersionProjMatrix_le_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {N : ℕ} {f : M → Euc(N)}
    (hf_inner : ∀ p (v w : TangentSpace I p), ⟪v, w⟫_ℝ = ⟪mvfderiv I f p v, mvfderiv I f p w⟫_ℝ)
    (p : M) (i j : Fin N) : |immersionProjMatrix I f p i j| ≤ (Module.finrank ℝ E : ℝ) := by
  rw [immersionProjMatrix_apply]; let b_on := stdOrthonormalBasis ℝ (TangentSpace I p)
  have h_unit (α : Fin (Module.finrank ℝ (TangentSpace I p))) (l : Fin N) :
      |(mvfderiv I f p (b_on α)).ofLp l| ≤ 1 := by
    have hiso : ‖mvfderiv I f p (b_on α)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
        ← hf_inner, real_inner_self_eq_norm_sq, b_on.orthonormal.1 α, one_pow]
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le _ l).trans_eq hiso
  calc |∑ α, (mvfderiv I f p (b_on α)).ofLp i * (mvfderiv I f p (b_on α)).ofLp j|
      ≤ ∑ _α : Fin (Module.finrank ℝ (TangentSpace I p)), (1 : ℝ) * 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
        rw [abs_mul]; exact mul_le_mul (h_unit α i) (h_unit α j) (abs_nonneg _) zero_le_one
    _ = (Module.finrank ℝ E : ℝ) := by simp; rfl
private lemma exists_contDiff_extension_of_smoothCompactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M]
    {N : ℕ} {f : M → Euc(N)} (hf_cont : Continuous f) {W : Set (Euc(N))} (hW_open : IsOpen W)
    (hfW : range f ⊆ W) {r : Euc(N) → M} (hr_cmd : ContMDiffOn 𝓘(ℝ, Euc(N)) I C_inf r W)
    (hrf : ∀ p : M, r (f p) = p) (y : M) {φ : M → ℝ} (hφ : φ ∈ smoothCompactSupportDomain I M) :
    ∃ (k₀ : ℕ) (Φ : Euc(N) → ℝ) (C_Φ : ℝ), tsupport φ ⊆ Metric.ball y (k₀ + 1 : ℝ) ∧
      ContDiff ℝ C_inf Φ ∧ HasCompactSupport Φ ∧ 0 ≤ C_Φ ∧
      (∀ z : Euc(N), ∀ i : Fin N, |fderiv ℝ Φ z (EuclideanSpace.single i 1)| ≤ C_Φ) ∧
      (∀ p : M, Φ (f p) = φ p) := by
  classical
  rw [mem_smoothCompactSupportDomain_iff] at hφ
  obtain ⟨R, hR⟩ := hφ.2.isBounded.subset_ball y; obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max R 0)
  have hsupp_ball : tsupport φ ⊆ Metric.ball y (k₀ + 1 : ℝ) :=
    hR.trans (Metric.ball_subset_ball (by linarith [le_max_left R 0]))
  have hK_comp : IsCompact (f '' Metric.closedBall y (k₀ + 1 : ℝ)) :=
    (isCompact_closedBall y (k₀ + 1 : ℝ)).image hf_cont
  obtain ⟨V, hV_open, hKV, hclV_W, hclV_comp⟩ :=
    exists_open_between_and_isCompact_closure hK_comp hW_open ((image_subset_range f _).trans hfW)
  obtain ⟨θ, hθ_cd, -, hθ_supp_eq, hθ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV_open hK_comp.isClosed hKV
  have hθ_supp : tsupport θ ⊆ closure V := by rw [tsupport, hθ_supp_eq]
  have hθ_W : tsupport θ ⊆ W := hθ_supp.trans hclV_W
  let Φ : Euc(N) → ℝ := W.indicator fun z ↦ θ z * φ (r z)
  have hΦ_cmd_W : ContMDiffOn 𝓘(ℝ, Euc(N)) 𝓘(ℝ) C_inf Φ W :=
    ((contMDiff_iff_contDiff.mpr hθ_cd).contMDiffOn.mul
      (hφ.1.comp_contMDiffOn hr_cmd)).congr fun z hz ↦ indicator_of_mem hz _
  have hΦ_cmd_out : ContMDiffOn 𝓘(ℝ, Euc(N)) 𝓘(ℝ) C_inf Φ (tsupport θ)ᶜ :=
    (contMDiffOn_const (I' := 𝓘(ℝ)) (c := (0 : ℝ))).congr fun z hz ↦ by
      have hz0 : θ z = 0 := image_eq_zero_of_notMem_tsupport hz
      by_cases hzW : z ∈ W <;> simp [Φ, hzW, hz0]
  have hΦ_cd : ContDiff ℝ C_inf Φ := contMDiff_iff_contDiff.mp fun z ↦
    if hz : z ∈ W then (hΦ_cmd_W z hz).contMDiffAt (hW_open.mem_nhds hz)
    else (hΦ_cmd_out z (fun h ↦ hz (hθ_W h))).contMDiffAt
      ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h ↦ hz (hθ_W h))
  have hΦ_hcs : HasCompactSupport Φ := by
    refine IsCompact.of_isClosed_subset
      (IsCompact.of_isClosed_subset hclV_comp (isClosed_tsupport θ) hθ_supp) (isClosed_tsupport Φ)
      (closure_minimal (fun z hz ↦ by_contra fun hzθ ↦ hz ?_) (isClosed_tsupport _))
    have hz0 : θ z = 0 := image_eq_zero_of_notMem_tsupport hzθ
    by_cases hzW : z ∈ W <;> simp [Φ, hzW, hz0]
  choose Ci hCi using fun i : Fin N ↦ hΦ_hcs.exists_bound_of_continuousOn
    (((hΦ_cd.of_le two_le_C_inf).fderiv_right (m := 1) le_rfl).continuous.clm_apply
      (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).continuousOn
  refine ⟨k₀, Φ, ∑ i : Fin N, max (Ci i) 0, hsupp_ball, hΦ_cd, hΦ_hcs,
    Finset.sum_nonneg fun i _ ↦ le_max_right (Ci i) 0, fun z i ↦ ?_, fun p ↦ ?_⟩
  · refine (?_ : |fderiv ℝ Φ z (EuclideanSpace.single i 1)| ≤ max (Ci i) 0).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (Ci j) 0) (Finset.mem_univ i))
    by_cases hz : z ∈ tsupport Φ
    · simpa only [Real.norm_eq_abs] using (hCi i z hz).trans (le_max_left (Ci i) 0)
    · have h0 : fderiv ℝ Φ z (EuclideanSpace.single i 1) = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]; simp
      rw [h0, abs_zero]; exact le_max_right (Ci i) 0
  · dsimp only [Φ]; rw [indicator_of_mem (hfW (mem_range_self p)), hrf p]
    by_cases hp : p ∈ Metric.closedBall y (k₀ + 1 : ℝ)
    · rw [(hθ_one (f p)).mp ⟨p, hp, rfl⟩, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun hs ↦
        hp (Metric.ball_subset_closedBall (hsupp_ball hs)), mul_zero]
private lemma exists_radial_cutoff_domain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I C_inf M]
    (y : M) (m : ℕ) : ∃ η : M → ℝ, η ∈ smoothCompactSupportDomain I M ∧
      (∀ p : M, 0 ≤ η p ∧ η p ≤ 1) ∧ (∀ p ∈ Metric.closedBall y (m + 1 : ℝ), η p = 1) ∧
      tsupport η ⊆ Metric.ball y (m + 2 : ℝ) := by
  have hK : IsCompact (Metric.closedBall y (m + 1 : ℝ)) := isCompact_closedBall y (m + 1 : ℝ)
  obtain ⟨V, hV_open, hKV, hclV_ball, hclV_comp⟩ := exists_open_between_and_isCompact_closure hK
    Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith : (m : ℝ) + 1 < (m : ℝ) + 2))
  obtain ⟨η, hη_cmd, hη_rng, hη_supp_eq, hη_one⟩ :=
    exists_contMDiff_support_eq_eq_one_iff I (n := (⊤ : ℕ∞)) hV_open hK.isClosed hKV
  have hsupp_V : tsupport η ⊆ closure V := by rw [tsupport, hη_supp_eq]
  exact ⟨η, mem_smoothCompactSupportDomain_iff.mpr
      ⟨hη_cmd, IsCompact.of_isClosed_subset hclV_comp (isClosed_tsupport η) hsupp_V⟩,
    fun p ↦ hη_rng (mem_range_self p), fun p hp ↦ (hη_one p).mp hp, hsupp_V.trans hclV_ball⟩
private lemma exists_gt_tendsto_of_denseRange {d : ℕ → ℝ≥0} (hd : DenseRange d) (u : ℝ≥0) :
    ∃ n : ℕ → ℕ, (∀ k : ℕ, u < d (n k) ∧ d (n k) < u + ⟨1 / (k + 1 : ℝ), by positivity⟩) ∧
      Tendsto (fun k ↦ d (n k)) atTop (𝓝 u) := by
  choose n hn using fun k : ℕ ↦ hd.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_add_of_pos_right u
      (NNReal.coe_pos.mp (by change (0 : ℝ) < 1 / (k + 1 : ℝ); positivity) :
        (0 : ℝ≥0) < ⟨1 / (k + 1 : ℝ), by positivity⟩)))
  refine ⟨n, hn, NNReal.tendsto_coe.mp ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ (u : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (u : ℝ)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ NNReal.coe_le_coe.mpr (hn k).1.le) (fun k ↦ NNReal.coe_le_coe.mpr (hn k).2.le)
end TubularExtensionHelpers
section ExplodingExistence
private lemma lift_sde_coord_ambientNullAugmentation {N : ℕ}
    {bk : Euc(N) → Euc(N)} {σk : Euc(N) → Matrix (Fin N) (Fin N) ℝ}
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : Euc(N),
      ‖bk z₁ - bk z₂‖ ≤ L * ‖z₁ - z₂‖ ∧ ∀ i j : Fin N, |σk z₁ i j - σk z₂ i j| ≤ L * ‖z₁ - z₂‖)
    {z₀ : Euc(N)} {Zk Z'k : ℝ≥0 → MultiWienerSpace (Fin N) → Euc(N)}
    (hSDE : IsMultiItoSDESolution (multiWienerFiltration (Fin N))
      (multiWienerCoord (κ := Fin N)) (multiWienerMeasure (Fin N))
      (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord j) bk σk (fun _ ↦ z₀) Zk)
    (hZ'_cont : ∀ ω, Continuous (fun t ↦ Z'k t ω))
    (hZ'_pred : IsStronglyPredictable
      ((multiWienerFiltration (Fin N)).ambientNullAugmentation (multiWienerMeasure (Fin N))) Z'k)
    (hZ'_indist : Z'k ≡ᵐ[multiWienerMeasure (Fin N)] Zk) (i : Fin N) :
    IsMultiItoProcess
      ((multiWienerFiltration (Fin N)).ambientNullAugmentation (multiWienerMeasure (Fin N)))
      (multiWienerCoord (κ := Fin N)) (multiWienerMeasure (Fin N))
      (fun j ↦ (isFilteredPreBrownianReal_multiWienerCoord j).ambientNullAugmentation)
      (fun t ω ↦ (Z'k t ω).ofLp i) (fun _ ↦ z₀.ofLp i)
      (fun t ω ↦ (bk (Z'k t ω)).ofLp i) (fun j t ω ↦ σk (Z'k t ω) i j) := by
  let P₀ := multiWienerMeasure (Fin N)
  let ℱ₁ := (multiWienerFiltration (Fin N)).ambientNullAugmentation P₀
  let hW₀ := fun j : Fin N ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin N) j
  let hW₁ := fun j : Fin N ↦ (hW₀ j).ambientNullAugmentation
  have hW_cont (j : Fin N) : ∀ᵐ ω ∂P₀, Continuous (fun t ↦ multiWienerCoord j t ω) :=
    .of_forall (continuous_multiWienerCoord j)
  have hci := hSDE.coord i
  obtain ⟨Lk, hLk0, hLk⟩ := hlip
  have hbk_cont : Continuous bk :=
    continuous_of_dist_le_mul hLk0 fun z₁ z₂ ↦ by simpa [dist_eq_norm] using (hLk z₁ z₂).1
  have hσk_cont (l j : Fin N) : Continuous (fun z ↦ σk z l j) :=
    continuous_of_dist_le_mul hLk0 fun z₁ z₂ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using (hLk z₁ z₂).2 l j
  have ha_pred : IsStronglyPredictable ℱ₁ (fun t ω ↦ (bk (Z'k t ω)).ofLp i) :=
    ((EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).continuous.comp hbk_cont).comp_stronglyMeasurable
      hZ'_pred
  have hb_pred (j : Fin N) : IsStronglyPredictable ℱ₁ (fun t ω ↦ σk (Z'k t ω) i j) :=
    (hσk_cont i j).comp_stronglyMeasurable hZ'_pred
  have hb_ae (j : Fin N) (T : ℝ≥0) :
      Function.uncurry (fun t ω ↦ σk (Zk t ω) i j) =ᵐ[(timeMeasure T).prod P₀]
        Function.uncurry (fun t ω ↦ σk (Z'k t ω) i j) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZ'_indist] with ⟨s, ω⟩ hω
    simp [Function.uncurry, hω s]
  refine isMultiItoProcess_iff.mpr
    ⟨stronglyMeasurable_const, memLp_const _,
      ((EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).continuous).comp_stronglyMeasurable hZ'_pred,
      .of_forall fun ω ↦ ((EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).continuous).comp (hZ'_cont ω),
      fun t ↦ (hci.memLp_X t).ae_eq
        ((hZ'_indist.ae_eq_eval t).symm.mono fun _ h ↦ congrArg (fun v ↦ v.ofLp i) h),
      brownianIntegrable_ambientNullAugmentation_congr hci.brownianIntegrable_drift ha_pred
        (hZ'_indist.mono fun _ h s ↦ by simp [h s]),
      fun j ↦ brownianIntegrable_ambientNullAugmentation_congr (hci.brownianIntegrable_diff j)
        (hb_pred j) (hZ'_indist.mono fun _ h s ↦ by simp [h s]), fun t ↦ ?_⟩
  have hbi₀ := fun j : Fin N ↦
    brownianIntegrable_ambientNullAugmentation (hci.brownianIntegrable_diff j)
  filter_upwards [hZ'_indist, hci.ae_eq t,
    ae_all_iff.mpr fun j ↦ (itoIntegral_ambientNullAugmentation_indist (hW₀ j) (hW_cont j)
      (hci.brownianIntegrable_diff j)).ae_eq_eval t,
    ae_all_iff.mpr fun j ↦ ((hW₁ j).itoIntegral_congr_indist (hW_cont j) (hbi₀ j)
      (hb_pred j) (hb_ae j)).ae_eq_eval t]
    with ω hZeq hrep hlift hcongr
  rw [hZeq t, hrep,
    show (∫ s in Ioc 0 t, (bk (Zk s ω)).ofLp i ∂nnvolume) =
        ∫ s in Ioc 0 t, (bk (Z'k s ω)).ofLp i ∂nnvolume from
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hZeq s],
    show (∑ j : Fin N, (hW₀ j).itoIntegral (fun s ω' ↦ σk (Zk s ω') i j) t ω) =
        ∑ j : Fin N, (hW₁ j).itoIntegral (fun s ω' ↦ σk (Z'k s ω') i j) t ω from
      Finset.sum_congr rfl fun j _ ↦ (hlift j).symm.trans (hcongr j)]

private lemma mem_closedBall_of_le_hittingAfter_tubular
    {M : Type*} [MetricSpace M] {N : ℕ} {W : Set (Euc(N))} {r : Euc(N) → M}
    (hr_cont : ContinuousOn r W) {y : M} {z₀ : Euc(N)} (hz₀_W : z₀ ∈ W) (hrz₀ : r z₀ = y)
    {Ω₀ : Type*} {Z_l : ℝ≥0 → Ω₀ → Euc(N)}
    (hz0 : ∀ ω, Z_l 0 ω = z₀) (hcont : ∀ ω, Continuous (fun t ↦ Z_l t ω))
    (hmemW : ∀ ω t, Z_l t ω ∈ W)
    {k : ℕ} (hUk_open : IsOpen (W ∩ r ⁻¹' Metric.ball y (k + 1 : ℝ)))
    {ω : Ω₀} {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤
      Function.hittingAfter (Z_l · ω) (W ∩ r ⁻¹' Metric.ball y (k + 1 : ℝ))ᶜ 0) :
    r (Z_l s ω) ∈ Metric.closedBall y (k + 1 : ℝ) := by
  let Uk := W ∩ r ⁻¹' Metric.ball y (k + 1 : ℝ)
  have h0_pos : (0 : WithTop ℝ≥0) < Function.hittingAfter (Z_l · ω) Ukᶜ 0 := by
    by_contra hle
    have h0 : Function.hittingAfter (Z_l · ω) Ukᶜ 0 = (0 : ℝ≥0) :=
      le_antisymm (not_lt.mp hle) bot_le
    obtain ⟨u, hu_eq, _, hu_mem⟩ :=
      hUk_open.isClosed_compl.exists_hittingAfter_eq_of_isRightContinuous
        (hcont ω).isRightContinuous (by rw [h0]; exact WithTop.coe_ne_top)
    have hu0 : u = 0 := WithTop.coe_injective (hu_eq.symm.trans h0); subst hu0
    exact hu_mem ⟨hz0 ω ▸ hz₀_W, by
      rw [mem_preimage, hz0 ω, hrz₀, Metric.mem_ball, dist_self]; positivity⟩
  rcases lt_or_eq_of_le hs with hlt | heq
  · have hmemU : Z_l s ω ∈ Uk := by
      by_contra hnot; exact hlt.not_ge (Function.hittingAfter_le_of_mem _root_.zero_le hnot)
    exact Metric.ball_subset_closedBall hmemU.2
  · have hs_pos : (0 : ℝ) < (s : ℝ) := by
      have hsp : (0 : ℝ≥0) < s := WithTop.coe_lt_coe.mp (heq ▸ h0_pos); exact_mod_cast hsp
    have hcr : Continuous (fun u : ℝ≥0 ↦ r (Z_l u ω)) :=
      hr_cont.comp_continuous (hcont ω) (hmemW ω)
    let seq : ℕ → ℝ≥0 := fun n ↦ ⟨(s : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)),
      mul_nonneg s.val_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity))⟩
    have hseq_mem (n : ℕ) : r (Z_l (seq n) ω) ∈ Metric.closedBall y (k + 1 : ℝ) := by
      have hlt : (seq n : WithTop ℝ≥0) < Function.hittingAfter (Z_l · ω) Ukᶜ 0 := by
        rw [← heq, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe]
        exact mul_lt_of_lt_one_right hs_pos ((div_lt_one (by positivity)).mpr (lt_add_one _))
      have hmemU : Z_l (seq n) ω ∈ Uk := by
        by_contra hnot; exact hlt.not_ge (Function.hittingAfter_le_of_mem _root_.zero_le hnot)
      exact Metric.ball_subset_closedBall hmemU.2
    have hseq_tend : Tendsto seq atTop (𝓝 s) := by
      refine NNReal.tendsto_coe.mp ?_
      have h1 : Tendsto (fun n : ℕ ↦ (s : ℝ) * (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (s : ℝ)) := by
        simpa only [sub_zero, mul_one] using
          (tendsto_const_nhds (x := (s : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      refine h1.congr fun n ↦ ?_
      change (s : ℝ) * (1 - 1 / ((n : ℝ) + 1)) = (s : ℝ) * ((n : ℝ) / ((n : ℝ) + 1))
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]; ring
    exact Metric.isClosed_closedBall.mem_of_tendsto (hcr.tendsto s |>.comp hseq_tend)
      (Eventually.of_forall hseq_mem)

private lemma hittingAfter_le_of_eq_on_inf {Ω₀ α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsClosed S) {X₁ X₂ : ℝ≥0 → Ω₀ → α} {ω : Ω₀} (hc₂ : Continuous (fun t ↦ X₂ t ω))
    (heq : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤
        Function.hittingAfter (X₁ · ω) S 0 ⊓ Function.hittingAfter (X₂ · ω) S 0 →
      X₁ t ω = X₂ t ω) :
    Function.hittingAfter (X₁ · ω) S 0 ≤ Function.hittingAfter (X₂ · ω) S 0 := by
  by_contra hgt; have hlt := lt_of_not_ge hgt
  obtain ⟨u, hu_eq, _, hu_mem⟩ :=
    hS.exists_hittingAfter_eq_of_isRightContinuous hc₂.isRightContinuous (ne_top_of_lt hlt)
  exact hlt.not_ge ((Function.hittingAfter_le_of_mem _root_.zero_le
    ((heq u (le_inf (hu_eq ▸ hlt.le) (hu_eq ▸ le_rfl))).symm ▸ hu_mem)).trans_eq hu_eq.symm)

/-- **Existence of exploding Riemannian Brownian motion** on any proper smooth boundaryless
Riemannian manifold `(M, g)` in universe `u` from any starting point `y : M`. -/
theorem exists_isExplodingRiemannianBrownianMotion.{u}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I C_inf M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I C_inf E (fun x : M ↦ TangentSpace I x)] (y : M) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → OnePoint M),
      IsExplodingRiemannianBrownianMotion I y ℱ X P := by
  classical
  obtain ⟨N, f, W, r, b, σ_mat, Z, hf, hW_open, hfW, hr_cmd, hrf, hlip, hball, hSDE, hinv⟩ :=
    exists_truncatedExtrinsicBrownianSDE_family (I := I) y
  have hf_inner (p : M) (v w : TangentSpace I p) :
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f p v, mvfderiv I f p w⟫_ℝ := by
    rw [← PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  let Ω₀ : Type := MultiWienerSpace (Fin N)
  let P₀ : Measure Ω₀ := multiWienerMeasure (Fin N)
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) := multiWienerFiltration (Fin N)
  let W_coord := multiWienerCoord (κ := Fin N)
  let hW₀ := fun j : Fin N ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin N) j
  have hW_cont (j : Fin N) : ∀ᵐ ω ∂P₀, Continuous (fun t ↦ W_coord j t ω) :=
    .of_forall (continuous_multiWienerCoord j)
  let ℱ₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) := ℱ₀.ambientNullAugmentation P₀
  let hW₁ := fun j : Fin N ↦ (hW₀ j).ambientNullAugmentation
  have hZ_good : ∀ᵐ ω ∂P₀, ∀ k : ℕ, Z k 0 ω = f y ∧ Continuous (fun t ↦ Z k t ω) ∧
      ∀ t : ℝ≥0, Z k t ω ∈ W ∧ Z k t ω = f (r (Z k t ω)) ∧
        r (Z k t ω) ∈ Metric.ball y (k + 3 : ℝ) :=
    ae_all_iff.mpr fun k ↦ ((hSDE k).zero_ae_eq hW_cont).and ((hSDE k).ae_continuous.and (hinv k))
  let S₁ : Set Ω₀ := {ω | ¬ ∀ k : ℕ, Z k 0 ω = f y ∧ Continuous (fun t ↦ Z k t ω) ∧
    ∀ t : ℝ≥0, Z k t ω ∈ W ∧ Z k t ω = f (r (Z k t ω)) ∧ r (Z k t ω) ∈ Metric.ball y (k + 3 : ℝ)}
  let E₁ : Set Ω₀ := toMeasurable P₀ S₁
  have hP₀_E₁ : P₀ E₁ = 0 := (measure_toMeasurable S₁).trans hZ_good
  let Z' : ℕ → ℝ≥0 → Ω₀ → Euc(N) := fun k t ω ↦ if ω ∈ E₁ then f y else Z k t ω
  have hfy_W : f y ∈ W := hfW (mem_range_self y)
  have hZ'_props (k : ℕ) (ω : Ω₀) : Z' k 0 ω = f y ∧ Continuous (fun t ↦ Z' k t ω) ∧
      ∀ t : ℝ≥0, Z' k t ω ∈ W ∧ Z' k t ω = f (r (Z' k t ω)) ∧
        r (Z' k t ω) ∈ Metric.ball y (k + 3 : ℝ) := by
    by_cases hω : ω ∈ E₁
    · simp only [Z', hω, ↓reduceIte, continuous_const, hfy_W, hrf y, Metric.mem_ball, dist_self,
        true_and]; exact fun _ ↦ by positivity
    · have hg : ω ∉ S₁ := fun hs ↦ hω (subset_toMeasurable P₀ S₁ hs)
      simp only [S₁, Set.mem_ofPred_eq, Classical.not_not] at hg; simpa [Z', hω] using hg k
  have hZ'_indist (k : ℕ) : Z' k ≡ᵐ[P₀] Z k := by
    filter_upwards [compl_mem_ae_iff.mpr hP₀_E₁] with ω hω t; simp [Z', show ω ∉ E₁ from hω]
  have hZ'_adp (k : ℕ) : Adapted ℱ₁ (Z' k) := Adapted.ambientNullAugmentation_of_ae_eq
    (fun t ↦ ((hSDE k).isStronglyPredictable.stronglyAdapted t).measurable)
    (fun t ↦ Measurable.ite (measurableSet_toMeasurable P₀ S₁) measurable_const
      (((hSDE k).isStronglyPredictable.stronglyAdapted t).mono (ℱ₀.le t)).measurable)
    (fun t ↦ (hZ'_indist k).symm.ae_eq_eval t)
  have hZ'_pred (k : ℕ) : IsStronglyPredictable ℱ₁ (Z' k) :=
    (hZ'_adp k).stronglyAdapted.isStronglyPredictable_of_continuous fun ω ↦ (hZ'_props k ω).2.1
  have hZ'_ito₁ (k : ℕ) (i : Fin N) :=
    lift_sde_coord_ambientNullAugmentation (hlip k) (hSDE k) (fun ω ↦ (hZ'_props k ω).2.1)
      (hZ'_pred k) (hZ'_indist k) i
  let U : ℕ → Set (Euc(N)) := fun k ↦ W ∩ r ⁻¹' Metric.ball y (k + 1 : ℝ)
  have hU_open (k : ℕ) : IsOpen (U k) :=
    hr_cmd.continuousOn.isOpen_inter_preimage hW_open Metric.isOpen_ball
  have hU_mono : Monotone U := fun k l hkl z hz ↦
    ⟨hz.1, Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hkl 1) hz.2⟩
  let τ : ℕ → Ω₀ → WithTop ℝ≥0 := fun k ω ↦ Function.hittingAfter (Z' k · ω) (U k)ᶜ 0
  have hτ_stop (k : ℕ) : IsStoppingTime ℱ₁ (τ k) :=
    (hZ'_adp k).isStoppingTime_hittingAfter_compl_of_isOpen
      (fun ω ↦ (hZ'_props k ω).2.1) (hU_open k) 0
  have hτ_pos (k : ℕ) (ω : Ω₀) : (0 : WithTop ℝ≥0) < τ k ω := by
    by_contra hle; have h0 : τ k ω = (0 : ℝ≥0) := le_antisymm (not_lt.mp hle) bot_le
    obtain ⟨u, hu_eq, _, hu_mem⟩ :=
      (hU_open k).isClosed_compl.exists_hittingAfter_eq_of_isRightContinuous
        (hZ'_props k ω).2.1.isRightContinuous
        (by change τ k ω ≠ ⊤; rw [h0]; exact WithTop.coe_ne_top)
    have hu0 : u = 0 := WithTop.coe_injective (hu_eq.symm.trans h0); subst hu0
    exact hu_mem ⟨(hZ'_props k ω).1 ▸ hfy_W, by
      rw [mem_preimage, (hZ'_props k ω).1, hrf y, Metric.mem_ball, dist_self]; positivity⟩
  have hmem_cb {k l : ℕ} {ω : Ω₀} {s : ℝ≥0}
      (hs : (s : WithTop ℝ≥0) ≤ Function.hittingAfter (Z' l · ω) (U k)ᶜ 0) :
      r (Z' l s ω) ∈ Metric.closedBall y (k + 1 : ℝ) :=
    mem_closedBall_of_le_hittingAfter_tubular hr_cmd.continuousOn hfy_W (hrf y)
      (fun ω' ↦ (hZ'_props l ω').1) (fun ω' ↦ (hZ'_props l ω').2.1)
      (fun ω' u ↦ ((hZ'_props l ω').2.2 u).1) (hU_open k) hs
  have hconsist (k l : ℕ) (hkl : k ≤ l) : ∀ᵐ ω ∂P₀,
      τ k ω ≤ τ l ω ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ k ω → Z' k t ω = Z' l t ω := by
    let τ' : Ω₀ → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (Z' l · ω) (U k)ᶜ 0
    let σ : Ω₀ → WithTop ℝ≥0 := τ k ⊓ τ'
    have hσ_stop : IsStoppingTime ℱ₁ σ := (hτ_stop k).min
      ((hZ'_adp l).isStoppingTime_hittingAfter_compl_of_isOpen
        (fun ω ↦ (hZ'_props l ω).2.1) (hU_open k) 0)
    let ζ : ℝ≥0 → Ω₀ → Euc(N) := fun t ω ↦
      MeasureTheory.stoppedProcess (Z' k) σ t ω - MeasureTheory.stoppedProcess (Z' l) σ t ω
    let da (i : Fin N) (s : ℝ≥0) (ω : Ω₀) : ℝ :=
      (if (s : WithTop ℝ≥0) ≤ σ ω then (b k (Z' k s ω)).ofLp i else 0) -
        (if (s : WithTop ℝ≥0) ≤ σ ω then (b l (Z' l s ω)).ofLp i else 0)
    let dg (i j : Fin N) (s : ℝ≥0) (ω : Ω₀) : ℝ :=
      (if (s : WithTop ℝ≥0) ≤ σ ω then σ_mat k (Z' k s ω) i j else 0) -
        (if (s : WithTop ℝ≥0) ≤ σ ω then σ_mat l (Z' l s ω) i j else 0)
    have hζ_ito (i : Fin N) : IsMultiItoProcess ℱ₁ W_coord P₀ hW₁
        (fun t ω ↦ (ζ t ω).ofLp i) (fun _ ↦ 0) (da i) (dg i) := by
      have hsub := isMultiItoProcess_sub_gen (ℱ := ℱ₁) (W := W_coord) (P := P₀) (hW := hW₁) hW_cont
        (isMultiItoProcess_stoppedProcess_of_continuous hW_cont (hZ'_ito₁ k i)
          (fun ω ↦ ((EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).continuous).comp (hZ'_props k ω).2.1)
          hσ_stop)
        (isMultiItoProcess_stoppedProcess_of_continuous hW_cont (hZ'_ito₁ l i)
          (fun ω ↦ ((EuclideanSpace.proj i : Euc(N) →L[ℝ] ℝ).continuous).comp (hZ'_props l ω).2.1)
          hσ_stop)
      have hζ_i : (fun t ω ↦ MeasureTheory.stoppedProcess (fun u ω' ↦ (Z' k u ω').ofLp i) σ t ω -
          MeasureTheory.stoppedProcess (fun u ω' ↦ (Z' l u ω').ofLp i) σ t ω) =
          fun t ω ↦ (ζ t ω).ofLp i := by
        ext t ω; dsimp only [ζ]; by_cases hle : (t : WithTop ℝ≥0) ≤ σ ω
        · simp only [stoppedProcess_eq_of_le hle]; rfl
        · simp only [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; rfl
      have h0 : (fun _ : Ω₀ ↦ (f y).ofLp i - (f y).ofLp i) = fun _ ↦ 0 := by ext; exact sub_self _
      rwa [h0, hζ_i] at hsub
    obtain ⟨Lk, hLk0, hLk⟩ := hlip k
    have hcoeff_eq {s : ℝ≥0} {ω : Ω₀} (hs : (s : WithTop ℝ≥0) ≤ σ ω) :
        b l (Z' l s ω) = b k (Z' l s ω) ∧ σ_mat l (Z' l s ω) = σ_mat k (Z' l s ω) := by
      have hmk := hmem_cb (hs.trans inf_le_right)
      have hml := Metric.closedBall_subset_closedBall
        (by linarith [show (k : ℝ) ≤ l from Nat.cast_le.mpr hkl] : (k : ℝ) + 1 ≤ (l : ℝ) + 1) hmk
      rw [((hZ'_props l ω).2.2 s).2.1]
      exact ⟨(hball l _ hml).1.trans (hball k _ hmk).1.symm,
        (hball l _ hml).2.trans (hball k _ hmk).2.symm⟩
    filter_upwards [indist_zero_of_stopped_lipschitz_diff hW_cont hζ_ito hLk0
      (fun s ω ↦ by
        dsimp only [da]; by_cases hs : (s : WithTop ℝ≥0) ≤ σ ω
        · simp only [hs, ↓reduceIte, (hcoeff_eq hs).1]
          rw [show (∑ i : Fin N, ((b k (Z' k s ω)).ofLp i - (b k (Z' l s ω)).ofLp i) ^ 2) =
              ‖b k (Z' k s ω) - b k (Z' l s ω)‖ ^ 2 by
            rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs],
            ← mul_pow, show ζ s ω = Z' k s ω - Z' l s ω by
              dsimp only [ζ]; rw [stoppedProcess_eq_of_le hs, stoppedProcess_eq_of_le hs]]
          exact pow_le_pow_left₀ (norm_nonneg _) (hLk _ _).1 2
        · simp only [hs, ↓reduceIte, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero]
          positivity)
      (fun i j s ω ↦ by
        dsimp only [dg]; by_cases hs : (s : WithTop ℝ≥0) ≤ σ ω
        · simp only [hs, ↓reduceIte, (hcoeff_eq hs).2]
          rw [show ζ s ω = Z' k s ω - Z' l s ω by
              dsimp only [ζ]; rw [stoppedProcess_eq_of_le hs, stoppedProcess_eq_of_le hs],
            ← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hLk _ _).2 i j) 2
        · simp only [hs, ↓reduceIte, sub_self, zero_pow two_ne_zero]; positivity)] with ω hω
    have heq_σ (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ σ ω) : Z' k t ω = Z' l t ω := by
      have h0 : ζ t ω = 0 := hω t; dsimp only [ζ] at h0
      rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht] at h0; exact sub_eq_zero.mp h0
    have hτk_eq_τ' : τ k ω = τ' ω := le_antisymm
      (hittingAfter_le_of_eq_on_inf (hU_open k).isClosed_compl (hZ'_props l ω).2.1 heq_σ)
      (hittingAfter_le_of_eq_on_inf (hU_open k).isClosed_compl (hZ'_props k ω).2.1 fun t ht ↦
        (heq_σ t (by simpa [σ, inf_comm] using ht)).symm)
    exact ⟨hτk_eq_τ'.trans_le (Function.hittingAfter_set_antitone (Z' l · ω) 0
      (compl_subset_compl.mpr (hU_mono hkl))),
      fun t ht ↦ heq_σ t (by simpa [σ, hτk_eq_τ'] using ht)⟩
  let ζ_raw : Ω₀ → WithTop ℝ≥0 := fun ω ↦ ⨆ k : ℕ, τ k ω
  let X_raw : ℝ≥0 → Ω₀ → OnePoint M := fun t ω ↦
    if hex : ∃ k : ℕ, (t : WithTop ℝ≥0) < τ k ω then
      (r (Z' (Nat.find hex) t ω) : OnePoint M)
    else OnePoint.infty
  have hconsist_all : ∀ᵐ ω ∂P₀, ∀ k l : ℕ, k ≤ l →
      τ k ω ≤ τ l ω ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ k ω → Z' k t ω = Z' l t ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun l ↦
      if hkl : k ≤ l then (hconsist k l hkl).mono fun _ h _ ↦ h
      else .of_forall fun _ h ↦ absurd h hkl
  let S_cons : Set Ω₀ := {ω | ¬ ∀ k l : ℕ, k ≤ l →
    τ k ω ≤ τ l ω ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ k ω → Z' k t ω = Z' l t ω}
  let E_cons : Set Ω₀ := toMeasurable P₀ S_cons
  have hE_cons_null : P₀ E_cons = 0 := (measure_toMeasurable S_cons).trans hconsist_all
  have hX_raw_eq_of_lt {ω : Ω₀}
      (hω : ∀ k l : ℕ, k ≤ l → τ k ω ≤ τ l ω ∧
        ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ k ω → Z' k t ω = Z' l t ω)
      {k : ℕ} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < τ k ω) :
      X_raw t ω = (r (Z' k t ω) : OnePoint M) := by
    have hex : ∃ n : ℕ, (t : WithTop ℝ≥0) < τ n ω := ⟨k, ht⟩
    simp only [X_raw, hex, ↓reduceDIte]; congr 2
    exact (hω (Nat.find hex) k (Nat.find_min' hex ht)).2 t (Nat.find_spec hex).le
  have hX_raw_eq_infty {ω : Ω₀} {t : ℝ≥0} (hnot : ¬ ∃ k : ℕ, (t : WithTop ℝ≥0) < τ k ω) :
      X_raw t ω = OnePoint.infty := by simp only [X_raw, hnot, ↓reduceDIte]
  have hτ_strict_lt_ζ {ω : Ω₀}
      (hω : ∀ k l : ℕ, k ≤ l → τ k ω ≤ τ l ω ∧
        ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ k ω → Z' k t ω = Z' l t ω)
      (hfin : ζ_raw ω < ⊤) (k : ℕ) : τ k ω < ζ_raw ω := by
    cases hζ : ζ_raw ω with
    | top => exact absurd (hζ ▸ hfin) (lt_irrefl ⊤)
    | coe t_inf =>
      rcases lt_or_eq_of_le (hζ ▸ le_iSup (fun n ↦ τ n ω) k : τ k ω ≤ t_inf) with hlt | heq
      · exact hlt
      · have heq3 : τ (k + 3) ω = (t_inf : WithTop ℝ≥0) :=
          le_antisymm (hζ ▸ le_iSup (fun n ↦ τ n ω) (k + 3)) (heq ▸ (hω k (k + 3) (by omega)).1)
        obtain ⟨u, hu_eq, _, hu_mem⟩ :=
          (hU_open (k + 3)).isClosed_compl.exists_hittingAfter_eq_of_isRightContinuous
            (hZ'_props (k + 3) ω).2.1.isRightContinuous
            (by change τ (k + 3) ω ≠ ⊤; rw [heq3]; exact WithTop.coe_ne_top)
        have hut : u = t_inf := WithTop.coe_injective (hu_eq.symm.trans heq3); subst hut
        have hZ_eq : Z' k u ω = Z' (k + 3) u ω := (hω k (k + 3) (by omega)).2 u (heq ▸ le_rfl)
        have hdist_lt : dist (r (Z' k u ω)) y < (k : ℝ) + 3 :=
          Metric.mem_ball.mp ((hZ'_props k ω).2.2 u).2.2
        have hnot_ball : r (Z' (k + 3) u ω) ∉ Metric.ball y ((k + 3 : ℕ) + 1 : ℝ) := fun hb ↦
          hu_mem ⟨((hZ'_props (k + 3) ω).2.2 u).1, hb⟩
        rw [← hZ_eq, Metric.mem_ball, not_lt] at hnot_ball
        push_cast at hnot_ball; linarith
  have hex_mart_for_obs : ∀ φ ∈ smoothCompactSupportDomain I M,
      ∃ (I_φ f_lim : ℝ≥0 → Ω₀ → ℝ),
        Martingale I_φ ℱ₁ P₀ ∧
        (∀ᵐ ω ∂P₀, Continuous (fun t ↦ I_φ t ω)) ∧
        (∀ t : ℝ≥0, StronglyMeasurable[ℱ₁ t] (f_lim t) ∧
          (∀ ω ∉ E_cons, f_lim t ω = onePointZeroExt φ (X_raw t ω)) ∧
          dynkinProcess (onePointHalfLaplaceBeltrami I) X_raw (onePointZeroExt φ) t =ᵐ[P₀]
            I_φ t) := by
    intro φ hφ
    have hφ_dom := mem_smoothCompactSupportDomain_iff.mp hφ
    obtain ⟨k₀, Φ, C_Φ, hsupp_φ, hΦ_cd, hΦ_hcs, hC_Φ0, hΦ_d1, hΦ_comp⟩ :=
      exists_contDiff_extension_of_smoothCompactSupport hf.contMDiff.continuous hW_open hfW
        hr_cmd hrf y hφ
    let H_seq (k : ℕ) (j : Fin N) (s : ℝ≥0) (ω : Ω₀) : ℝ :=
      if (s : WithTop ℝ≥0) ≤ τ k ω then
        ∑ i : Fin N, fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) *
          immersionProjMatrix I f (r (Z' k s ω)) i j
      else 0
    let B_H : ℝ := (N : ℝ) * C_Φ * (Module.finrank ℝ E : ℝ)
    have hBH0 : 0 ≤ B_H := by positivity
    have hH_seq_bdd (k : ℕ) (j : Fin N) (s : ℝ≥0) (ω : Ω₀) : |H_seq k j s ω| ≤ B_H := by
      dsimp only [H_seq, B_H]; split_ifs
      · calc |∑ i : Fin N, fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) *
                immersionProjMatrix I f (r (Z' k s ω)) i j|
            ≤ ∑ _i : Fin N, C_Φ * (Module.finrank ℝ E : ℝ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [abs_mul]
              exact mul_le_mul (hΦ_d1 _ i) (abs_immersionProjMatrix_le_finrank hf_inner _ i j)
                (abs_nonneg _) hC_Φ0
          _ = (N : ℝ) * C_Φ * (Module.finrank ℝ E : ℝ) := by simp; ring
      · rw [abs_zero]; exact hBH0
    have hH_seq_pred (k : ℕ) (j : Fin N) : IsStronglyPredictable ℱ₁ (H_seq k j) := by
      let g_ij (i : Fin N) (z : Euc(N)) : ℝ :=
        W.piecewise (fun w ↦ immersionProjMatrix I f (r w) i j) (fun _ ↦ 0) z
      have hg_meas (i : Fin N) : Measurable (g_ij i) :=
        (((contMDiff_immersionProjMatrix (I := I) hf.contMDiff i j).comp_contMDiffOn
          hr_cmd).continuousOn).measurable_piecewise continuousOn_const hW_open.measurableSet
      have hsum_pred : IsStronglyPredictable ℱ₁ (fun s ω ↦ ∑ i : Fin N,
          fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) *
            immersionProjMatrix I f (r (Z' k s ω)) i j) := by
        rw [show (fun s ω ↦ ∑ i : Fin N,
              fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) *
                immersionProjMatrix I f (r (Z' k s ω)) i j) =
            fun s ω ↦ ∑ i : Fin N,
              fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) * g_ij i (Z' k s ω) by
          ext s ω; exact Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [g_ij]; rw [piecewise_eq_of_mem _ _ _ ((hZ'_props k ω).2.2 s).1]]
        change StronglyMeasurable[ℱ₁.predictable] _
        rw [show Function.uncurry (fun s ω ↦ ∑ i : Fin N,
              fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) * g_ij i (Z' k s ω)) =
            ∑ i : Fin N, Function.uncurry (fun s ω ↦
              fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) * g_ij i (Z' k s ω)) by
          ext ⟨s, ω⟩; simp]
        refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
        have hf1 : Continuous (fun z : Euc(N) ↦ fderiv ℝ Φ z (EuclideanSpace.single i 1)) :=
          ((hΦ_cd.of_le two_le_C_inf).fderiv_right (m := 1) le_rfl).continuous.clm_apply
            continuous_const
        exact (hf1.comp_stronglyMeasurable (hZ'_pred k)).mul
          ((@Measurable.comp _ _ _ ℱ₁.predictable _ _ _ _ (hg_meas i)
            (hZ'_pred k).measurable).stronglyMeasurable)
      exact hsum_pred.ite_le (hτ_stop k)
    have hH_seq_bi (k : ℕ) (j : Fin N) : BrownianIntegrable ℱ₁ P₀ (H_seq k j) :=
      brownianIntegrable_of_bdd (hH_seq_pred k j) (hH_seq_bdd k j)
    let H_lim (j : Fin N) (s : ℝ≥0) (ω : Ω₀) : ℝ :=
      clampReal B_H (limUnder atTop fun k : ℕ ↦ H_seq k j s ω)
    have hH_lim_pred (j : Fin N) : IsStronglyPredictable ℱ₁ (H_lim j) := by
      let : MeasurableSpace (ℝ≥0 × Ω₀) := ℱ₁.predictable
      exact (continuous_clampReal B_H).comp_stronglyMeasurable
        (StronglyMeasurable.limUnder fun k ↦ hH_seq_pred k j)
    have hH_lim_bi (j : Fin N) : BrownianIntegrable ℱ₁ P₀ (H_lim j) :=
      brownianIntegrable_of_bdd (hH_lim_pred j) fun _ _ ↦ abs_clampReal_le hBH0 _
    let I_φ : ℝ≥0 → Ω₀ → ℝ := fun t ω ↦ ∑ j : Fin N, (hW₁ j).itoIntegral (H_lim j) t ω
    have hI_mart : Martingale I_φ ℱ₁ P₀ := by
      rw [show I_φ = ∑ j ∈ Finset.univ, (hW₁ j).itoIntegral (H_lim j) by ext t ω; simp [I_φ]]
      exact Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp [martingale_zero])
        fun j s hj ih ↦ by
          rw [Finset.sum_insert hj]
          exact ((hW₁ j).martingale_itoIntegral (hW_cont j) (hH_lim_bi j)).add ih
    have hI_cont : ∀ᵐ ω ∂P₀, Continuous (fun t ↦ I_φ t ω) := by
      filter_upwards [ae_all_iff.mpr fun j : Fin N ↦
        (hW₁ j).ae_continuous_itoIntegral (hW_cont j) (hH_lim_bi j)] with ω hω
      exact continuous_finsetSum Finset.univ fun j _ ↦ hω j
    have hstep_k (k : ℕ) (hk : k₀ + 1 ≤ k) (t : ℝ≥0) :
        MeasureTheory.stoppedProcess (fun u ω ↦ Φ (Z' k u ω)) (τ k) t =ᵐ[P₀] fun ω ↦
          φ y + (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ k ω then
              ProbabilityTheory.halfLaplaceBeltrami I φ (r (Z' k s ω)) else 0) ∂nnvolume) +
            ∑ j : Fin N, (hW₁ j).itoIntegral (H_seq k j) t ω := by
      have hZk_loc (i : Fin N) : IsMultiLocalItoProcess (fun u ω ↦ (Z k u ω).ofLp i)
          (fun _ ↦ (f y).ofLp i) (fun u ω ↦ (b k (Z k u ω)).ofLp i)
          (fun j u ω ↦ σ_mat k (Z k u ω) i j) :=
        isMultiLocalItoProcess_of_isMultiItoProcess ((hSDE k).coord i)
      have hito_Φ := IsMultiLocalItoProcess.comp_contDiff_euclidean hZk_loc
        (hΦ_cd.of_le two_le_C_inf)
      obtain ⟨Lk, hLk0, hLk⟩ := hlip k
      have hσ_cont (i j : Fin N) : Continuous (fun z ↦ σ_mat k z i j) :=
        continuous_of_dist_le_mul hLk0 fun z₁ z₂ ↦ by
          simpa [Real.dist_eq, dist_eq_norm] using (hLk z₁ z₂).2 i j
      choose Cp hCp using fun p : Fin N × Fin N ↦
        hΦ_hcs.exists_bound_of_continuousOn (hσ_cont p.1 p.2).continuousOn
      let Mσ_k : ℝ := ∑ p : Fin N × Fin N, max (Cp p) 0
      have hMσ_k (z : Euc(N)) (hz : z ∈ tsupport Φ) (i j : Fin N) : |σ_mat k z i j| ≤ Mσ_k :=
        (by simpa only [Real.norm_eq_abs] using (hCp (i, j) z hz).trans (le_max_left _ 0) :
          |σ_mat k z i j| ≤ max (Cp (i, j)) 0).trans
          (Finset.single_le_sum (fun p _ ↦ le_max_right (Cp p) 0) (Finset.mem_univ (i, j)))
      let bΦ₀ (j : Fin N) (s : ℝ≥0) (ω : Ω₀) : ℝ :=
        ∑ i : Fin N, fderiv ℝ Φ (Z k s ω) (EuclideanSpace.single i 1) * σ_mat k (Z k s ω) i j
      have hbΦ₀_bi (j : Fin N) : BrownianIntegrable ℱ₀ P₀ (bΦ₀ j) :=
        brownianIntegrable_of_bdd (hito_Φ.locallyBrownianIntegrable_diff j).isStronglyPredictable
          (B := (N : ℝ) * C_Φ * Mσ_k) fun s ω ↦ by
            dsimp only [bΦ₀]; by_cases hz : Z k s ω ∈ tsupport Φ
            · calc |∑ i : Fin N, fderiv ℝ Φ (Z k s ω) (EuclideanSpace.single i 1) *
                      σ_mat k (Z k s ω) i j|
                  ≤ ∑ _i : Fin N, C_Φ * Mσ_k := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                    rw [abs_mul]
                    exact mul_le_mul (hΦ_d1 _ i) (hMσ_k _ hz i j) (abs_nonneg _) hC_Φ0
                _ = (N : ℝ) * C_Φ * Mσ_k := by simp; ring
            · have h0 : ∀ i : Fin N,
                  fderiv ℝ Φ (Z k s ω) (EuclideanSpace.single i 1) = 0 := fun i ↦ by
                rw [(notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]; simp
              simp only [h0, zero_mul, Finset.sum_const_zero, abs_zero]
              positivity
      let bΦ₁ (j : Fin N) (s : ℝ≥0) (ω : Ω₀) : ℝ :=
        ∑ i : Fin N, fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) * σ_mat k (Z' k s ω) i j
      have hbΦ₁_pred (j : Fin N) : IsStronglyPredictable ℱ₁ (bΦ₁ j) := by
        change StronglyMeasurable[ℱ₁.predictable] _
        rw [show Function.uncurry (bΦ₁ j) = ∑ i : Fin N, Function.uncurry (fun s ω ↦
            fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) * σ_mat k (Z' k s ω) i j) by
          ext ⟨s, ω⟩; simp [bΦ₁]]
        refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
        have hf1 : Continuous (fun z : Euc(N) ↦ fderiv ℝ Φ z (EuclideanSpace.single i 1)) :=
          ((hΦ_cd.of_le two_le_C_inf).fderiv_right (m := 1) le_rfl).continuous.clm_apply
            continuous_const
        exact (hf1.comp_stronglyMeasurable (hZ'_pred k)).mul
          ((hσ_cont i j).comp_stronglyMeasurable (hZ'_pred k))
      have hbΦ₁_bi (j : Fin N) : BrownianIntegrable ℱ₁ P₀ (bΦ₁ j) :=
        brownianIntegrable_ambientNullAugmentation_congr (hbΦ₀_bi j) (hbΦ₁_pred j)
          ((hZ'_indist k).mono fun _ h s ↦ by simp [bΦ₀, bΦ₁, h s])
      have hito_Z' : (fun u ω ↦ Φ (Z' k u ω)) ≡ᵐ[P₀] fun u ω ↦
          φ y + (∫ s in Ioc 0 u, ((∑ i : Fin N,
              fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) * (b k (Z' k s ω)).ofLp i) +
            (1 / 2 : ℝ) * ∑ i : Fin N, ∑ l : Fin N,
              fderiv ℝ (fderiv ℝ Φ) (Z' k s ω)
                (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) *
                ∑ j : Fin N, σ_mat k (Z' k s ω) i j * σ_mat k (Z' k s ω) l j) ∂nnvolume) +
            ∑ j : Fin N, (hW₁ j).itoIntegral (bΦ₁ j) u ω := by
        filter_upwards [hZ'_indist k, hito_Φ.eq_indist,
          multiWienerLocalItoIntegral_eq_multiItoIntegral hbΦ₀_bi,
          ae_all_iff.mpr fun j ↦ itoIntegral_ambientNullAugmentation_indist (hW₀ j) (hW_cont j)
            (hbΦ₀_bi j),
          ae_all_iff.mpr fun j ↦ (hW₁ j).itoIntegral_congr_indist (hW_cont j)
            (brownianIntegrable_ambientNullAugmentation (hbΦ₀_bi j)) (hbΦ₁_pred j) fun T ↦ by
              filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hZ'_indist k)] with ⟨s, ω⟩ hω
              simp [Function.uncurry, bΦ₀, bΦ₁, hω s]]
          with ω hZeq hrep hloc2ito hlift hcongr u
        rw [hZeq u, hrep u, hΦ_comp y, hloc2ito u, multiItoIntegral_apply]
        congr 1
        · congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [hZeq s]
        · exact Finset.sum_congr rfl fun j _ ↦ (hlift j u).symm.trans (hcongr j u)
      have hstop_I (j : Fin N) :=
        (hW₁ j).stoppedProcess_itoIntegral_indist (hW_cont j) (hbΦ₁_bi j) (hτ_stop k)
      have hcongr_H (j : Fin N) :
          (hW₁ j).itoIntegral (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ k ω then bΦ₁ j s ω else 0)
            ≡ᵐ[P₀] (hW₁ j).itoIntegral (H_seq k j) :=
        (hW₁ j).itoIntegral_congr_indist (hW_cont j) ((hbΦ₁_bi j).ite_le (hτ_stop k))
          (hH_seq_pred k j) fun T ↦ .of_forall fun ⟨s, ω⟩ ↦ by
            change (if (s : WithTop ℝ≥0) ≤ τ k ω then bΦ₁ j s ω else 0) = H_seq k j s ω
            dsimp only [bΦ₁, H_seq]
            by_cases hs : (s : WithTop ℝ≥0) ≤ τ k ω
            · rw [ite_eq_left hs, ite_eq_left hs]
              have hZk_eq : Z' k s ω = f (r (Z' k s ω)) := ((hZ'_props k ω).2.2 s).2.1
              have hσ_eq := (hball k _ (hmem_cb hs)).2
              exact Finset.sum_congr rfl fun i _ ↦ by conv_lhs => rw [hZk_eq, hσ_eq, ← hZk_eq]
            · rw [ite_eq_right hs, ite_eq_right hs]
      filter_upwards [hito_Z', ae_all_iff.mpr hstop_I, ae_all_iff.mpr hcongr_H]
        with ω hrep hst hcH
      have hdr_eq (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) ≤ τ k ω) :
          ((∑ i : Fin N,
              fderiv ℝ Φ (Z' k s ω) (EuclideanSpace.single i 1) * (b k (Z' k s ω)).ofLp i) +
            (1 / 2 : ℝ) * ∑ i : Fin N, ∑ l : Fin N,
              fderiv ℝ (fderiv ℝ Φ) (Z' k s ω)
                (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) *
                ∑ j : Fin N, σ_mat k (Z' k s ω) i j * σ_mat k (Z' k s ω) l j) =
            ProbabilityTheory.halfLaplaceBeltrami I φ (r (Z' k s ω)) := by
        obtain ⟨hbk_eq, hσk_eq⟩ := hball k (r (Z' k s ω)) (hmem_cb hs)
        have hid := halfLaplaceBeltrami_comp_isometricImmersion hf.contMDiff hf_inner
          (hΦ_cd.of_le two_le_C_inf) (r (Z' k s ω))
        rw [show Φ ∘ f = φ from funext hΦ_comp] at hid
        rw [((hZ'_props k ω).2.2 s).2.1, hrf, hbk_eq, hσk_eq]
        simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hid.symm
      rw [show (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ k ω then
            ProbabilityTheory.halfLaplaceBeltrami I φ (r (Z' k s ω)) else 0) ∂nnvolume) =
          MeasureTheory.stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, ((∑ i : Fin N,
              fderiv ℝ Φ (Z' k s ω') (EuclideanSpace.single i 1) * (b k (Z' k s ω')).ofLp i) +
            (1 / 2 : ℝ) * ∑ i : Fin N, ∑ l : Fin N,
              fderiv ℝ (fderiv ℝ Φ) (Z' k s ω')
                (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) *
                ∑ j : Fin N, σ_mat k (Z' k s ω') i j * σ_mat k (Z' k s ω') l j) ∂nnvolume)
            (τ k) t ω by
        rw [← integral_Ioc_ite_le_eq_stoppedProcess_gen]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        by_cases hs : (s : WithTop ℝ≥0) ≤ τ k ω
        · rw [ite_eq_left hs, ite_eq_left hs, hdr_eq s hs]
        · rw [ite_eq_right hs, ite_eq_right hs],
        show (∑ j : Fin N, (hW₁ j).itoIntegral (H_seq k j) t ω) =
          ∑ j : Fin N, MeasureTheory.stoppedProcess ((hW₁ j).itoIntegral (bΦ₁ j)) (τ k) t ω from
          Finset.sum_congr rfl fun j _ ↦ (hcH j t).symm.trans (hst j t).symm]
      by_cases hle : (t : WithTop ℝ≥0) ≤ τ k ω
      · simp only [stoppedProcess_eq_of_le hle]; exact hrep t
      · simp only [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; exact hrep (τ k ω).untopA
    let f_seq (k : ℕ) (t : ℝ≥0) (ω : Ω₀) : ℝ :=
      MeasureTheory.stoppedProcess (fun u ω' ↦ Φ (Z' k u ω')) (τ k) t ω
    let f_lim (t : ℝ≥0) (ω : Ω₀) : ℝ := limUnder atTop fun k ↦ f_seq k t ω
    have hf_seq_tend {t : ℝ≥0} {ω : Ω₀}
        (hω : ∀ k l : ℕ, k ≤ l → τ k ω ≤ τ l ω ∧
          ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ k ω → Z' k s ω = Z' l s ω) :
        Tendsto (fun k ↦ f_seq k t ω) atTop (𝓝 (onePointZeroExt φ (X_raw t ω))) := by
      by_cases hex : ∃ k : ℕ, (t : WithTop ℝ≥0) < τ k ω
      · obtain ⟨k₁, hk₁⟩ := hex
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop k₁] with k hk
        have ht_lt : (t : WithTop ℝ≥0) < τ k ω := hk₁.trans_le (hω k₁ k hk).1
        dsimp only [f_seq]
        rw [stoppedProcess_eq_of_le ht_lt.le, ((hZ'_props k ω).2.2 t).2.1, hΦ_comp,
          hX_raw_eq_of_lt hω ht_lt, onePointZeroExt_coe]
      · rw [hX_raw_eq_infty hex, onePointZeroExt_infty]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with k hk
        have hle : τ k ω ≤ (t : WithTop ℝ≥0) := not_lt.mp fun hlt ↦ hex ⟨k, hlt⟩
        have hfin_ζ : ζ_raw ω < ⊤ :=
          (iSup_le fun n ↦ not_lt.mp fun hlt ↦ hex ⟨n, hlt⟩).trans_lt (WithTop.coe_lt_top t)
        obtain ⟨u, hu_eq, _, hu_mem⟩ :=
          (hU_open k).isClosed_compl.exists_hittingAfter_eq_of_isRightContinuous
            (hZ'_props k ω).2.1.isRightContinuous ((hτ_strict_lt_ζ hω hfin_ζ k).trans hfin_ζ).ne
        have hnot_ball : r (Z' k u ω) ∉ Metric.ball y (k + 1 : ℝ) := fun hb ↦
          hu_mem ⟨((hZ'_props k ω).2.2 u).1, hb⟩
        have hnot_supp : r (Z' k u ω) ∉ tsupport φ := fun hs ↦
          hnot_ball (Metric.ball_subset_ball
            (by exact_mod_cast Nat.add_le_add_right (Nat.le_of_succ_le hk) 1) (hsupp_φ hs))
        dsimp only [f_seq]
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hut : u = t := WithTop.coe_injective (hu_eq.symm.trans heq); subst hut
          rw [stoppedProcess_eq_of_le heq.symm.le, ((hZ'_props k ω).2.2 u).2.1, hΦ_comp,
            image_eq_zero_of_notMem_tsupport hnot_supp]
        · rw [stoppedProcess_eq_of_ge hle,
            show (τ k ω).untopA = u by dsimp only [τ]; rw [hu_eq]; rfl,
            ((hZ'_props k ω).2.2 u).2.1, hΦ_comp, image_eq_zero_of_notMem_tsupport hnot_supp]
    have hΦZ_pred (k : ℕ) : IsStronglyPredictable ℱ₁ (fun u ω' ↦ Φ (Z' k u ω')) :=
      hΦ_cd.continuous.comp_stronglyMeasurable (hZ'_pred k)
    refine ⟨I_φ, f_lim, hI_mart, hI_cont, fun t ↦
      ⟨by
        let : MeasurableSpace Ω₀ := ℱ₁ t
        exact StronglyMeasurable.limUnder fun k ↦
          ((hΦZ_pred k).isStronglyProgressive.stoppedProcess (hτ_stop k)).stronglyAdapted t,
        fun ω hnot ↦ (hf_seq_tend (Classical.not_not.mp fun hnc ↦
          hnot (subset_toMeasurable P₀ S_cons hnc))).limUnder_eq, ?_⟩⟩
    have hl2_j (j : Fin N) : Tendsto (fun k ↦ eLpNorm
        ((hW₁ j).itoIntegral (H_seq k j) t - (hW₁ j).itoIntegral (H_lim j) t) 2 P₀)
        atTop (𝓝 0) := by
      have hm_k (k : ℕ) :
          MemLp (Function.uncurry (H_seq k j - H_lim j)) 2 ((timeMeasure t).prod P₀) :=
        ((hH_seq_bi k j).sub (hH_lim_bi j)).memLp_timeMeasure t
      have hdiff_eq (k : ℕ) :
          eLpNorm ((hW₁ j).itoIntegral (H_seq k j) t - (hW₁ j).itoIntegral (H_lim j) t) 2 P₀ =
            eLpNorm (Function.uncurry (H_seq k j - H_lim j)) 2 ((timeMeasure t).prod P₀) := by
        rw [← (hW₁ j).eLpNorm_itoIntegral_eq (hW_cont j) ((hH_seq_bi k j).sub (hH_lim_bi j)) t]
        exact eLpNorm_congr_ae (((hW₁ j).itoIntegral_sub_indist (hW_cont j)
          (hH_seq_bi k j) (hH_lim_bi j)).ae_eq_eval t).symm
      simp_rw [hdiff_eq]; refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hm_k ?_
      have _ : IsFiniteMeasure (timeMeasure t) :=
        ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
      rw [show (0 : ℝ) = ∫ _ : ℝ≥0 × Ω₀, (0 : ℝ) ∂((timeMeasure t).prod P₀) by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B_H) ^ 2)
        (fun k ↦ (hm_k k).integrable_sq.aestronglyMeasurable) (integrable_const _)
        (fun k ↦ .of_forall fun ⟨s, ω⟩ ↦ by
          have hcl : |H_lim j s ω| ≤ B_H := abs_clampReal_le hBH0 _
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (by linarith [hH_seq_bdd k j s ω, hcl])) 2) ?_
      have hae_ω : ∀ᵐ ω ∂P₀, ∀ᵐ s ∂(timeMeasure t),
          Tendsto (fun k ↦ (H_seq k j s ω - H_lim j s ω) ^ 2) atTop (𝓝 0) := by
        filter_upwards [hconsist_all] with ω hω
        have hsing : (timeMeasure t) {s : ℝ≥0 | (s : WithTop ℝ≥0) = ζ_raw ω} = 0 := by
          rw [timeMeasure_eq_nnvolume_restrict]; exact nnvolume_restrict_singleton_withTop t _
        filter_upwards [compl_mem_ae_iff.mpr hsing] with s hs_ne
        have hconv : Tendsto (fun k ↦ H_seq k j s ω) atTop (𝓝 (H_lim j s ω)) := by
          rcases lt_or_gt_of_ne (show (s : WithTop ℝ≥0) ≠ ζ_raw ω from hs_ne) with hlt | hgt
          · obtain ⟨k₁, hk₁⟩ := lt_iSup_iff.mp hlt
            have hev : (fun k ↦ H_seq k j s ω) =ᶠ[atTop] fun _ ↦ H_seq k₁ j s ω :=
              (eventually_ge_atTop k₁).mono fun k hk ↦ by
                dsimp only [H_seq]; rw [ite_eq_left (hk₁.trans_le (hω k₁ k hk).1).le,
                  ite_eq_left hk₁.le, (hω k₁ k hk).2 s hk₁.le]
            rw [show H_lim j s ω = H_seq k₁ j s ω by
              dsimp only [H_lim]; rw [(tendsto_const_nhds.congr' hev.symm).limUnder_eq]
              exact clampReal_eq_self (hH_seq_bdd k₁ j s ω)]
            exact tendsto_const_nhds.congr' hev.symm
          · have hev (k : ℕ) : H_seq k j s ω = 0 :=
              ite_eq_right (not_le.mpr ((le_iSup (fun n ↦ τ n ω) k).trans_lt hgt))
            rw [show H_lim j s ω = 0 by
              dsimp only [H_lim]; simp_rw [hev]; rw [tendsto_const_nhds.limUnder_eq]
              exact clampReal_eq_self (by rwa [abs_zero])]
            simp_rw [hev]; exact tendsto_const_nhds
        simpa [sub_self] using (hconv.sub (tendsto_const_nhds (x := H_lim j s ω))).pow 2
      exact (Measure.measurePreserving_swap (μ := timeMeasure t)
        (ν := P₀)).quasiMeasurePreserving.ae ((Measure.ae_prod_iff_ae_ae
          ((measurableSet_tendsto (𝓝 0) fun k ↦
            ((((hH_seq_pred k j).mono ℱ₁.predictable_le_prod).measurable).sub
              (((hH_lim_pred j).mono ℱ₁.predictable_le_prod).measurable)).pow_const 2).preimage
            measurable_swap)).mpr hae_ω)
    have hl2_sum : Tendsto (fun k ↦ eLpNorm
        ((fun ω ↦ ∑ j : Fin N, (hW₁ j).itoIntegral (H_seq k j) t ω) - I_φ t) 2 P₀) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hl2_j j)
        (fun _ ↦ _root_.zero_le) fun k ↦ ?_
      rw [show ((fun ω ↦ ∑ j : Fin N, (hW₁ j).itoIntegral (H_seq k j) t ω) - I_φ t) =
          ∑ j ∈ Finset.univ, ((hW₁ j).itoIntegral (H_seq k j) t -
            (hW₁ j).itoIntegral (H_lim j) t) by ext ω; simp [I_φ, Finset.sum_sub_distrib]]
      exact eLpNorm_sum_le one_le_two
    obtain ⟨ψ, hψ_mono, hae_ito⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
        hl2_sum).exists_seq_tendsto_ae
    obtain ⟨B_L, hBL0, hBL⟩ := exists_abs_onePointZeroExt_le
      (continuous_halfLaplaceBeltrami (hφ_dom.1.of_le two_le_C_inf)) hφ_dom.2.halfLaplaceBeltrami
    filter_upwards [hconsist_all, hae_ito, ae_all_iff.mpr fun m : ℕ ↦ hstep_k (ψ (m + k₀ + 1))
      (Nat.le_trans (by omega : k₀ + 1 ≤ m + k₀ + 1) (hψ_mono.id_le (m + k₀ + 1))) t]
      with ω hω hito_lim hstep_m
    let idx (m : ℕ) : ℕ := ψ (m + k₀ + 1)
    have hdr_tend : Tendsto (fun m : ℕ ↦ ∫ s in Ioc 0 t,
          (if (s : WithTop ℝ≥0) ≤ τ (idx m) ω then
            ProbabilityTheory.halfLaplaceBeltrami I φ (r (Z' (idx m) s ω)) else 0) ∂nnvolume)
        atTop (𝓝 (∫ s in Ioc 0 t,
          onePointHalfLaplaceBeltrami I (onePointZeroExt φ) (X_raw s ω) ∂nnvolume)) := by
      have _ : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B_L)
        (fun m ↦ (((continuous_halfLaplaceBeltrami (hφ_dom.1.of_le two_le_C_inf)).comp
            (hr_cmd.continuousOn.comp_continuous (hZ'_props (idx m) ω).2.1
              fun s ↦ ((hZ'_props (idx m) ω).2.2 s).1)).measurable.ite
          (measurableSet_le WithTop.continuous_coe.measurable measurable_const)
          measurable_const).aestronglyMeasurable)
        (integrable_const B_L)
        (fun m ↦ .of_forall fun s ↦ by
          rw [Real.norm_eq_abs]; split_ifs
          · simpa only [onePointZeroExt_coe] using hBL (r (Z' (idx m) s ω) : OnePoint M)
          · rw [abs_zero]; exact hBL0) ?_
      filter_upwards [compl_mem_ae_iff.mpr (nnvolume_restrict_singleton_withTop t (ζ_raw ω))]
        with s hs_ne
      rw [onePointHalfLaplaceBeltrami_onePointZeroExt]
      rcases lt_or_gt_of_ne (show (s : WithTop ℝ≥0) ≠ ζ_raw ω from hs_ne) with hlt | hgt
      · obtain ⟨k₁, hk₁⟩ := lt_iSup_iff.mp hlt
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(hψ_mono.tendsto_atTop.comp
          (tendsto_add_atTop_nat (k₀ + 1))).eventually_ge_atTop k₁] with m hm
        have hs_lt : (s : WithTop ℝ≥0) < τ (idx m) ω := hk₁.trans_le (hω k₁ (idx m) hm).1
        rw [ite_eq_left hs_lt.le, hX_raw_eq_of_lt hω hs_lt, onePointZeroExt_coe]
      · rw [hX_raw_eq_infty fun ⟨n, hn⟩ ↦
            (hn.trans_le (le_iSup (fun k ↦ τ k ω) n)).not_ge hgt.le, onePointZeroExt_infty]
        exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun m ↦
          (ite_eq_right (not_le.mpr ((le_iSup (fun k ↦ τ k ω) (idx m)).trans_lt hgt))).symm
    have heq_lim := tendsto_nhds_unique
      ((hf_seq_tend hω).comp (hψ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat (k₀ + 1))))
      (((tendsto_const_nhds.add hdr_tend).add
        (hito_lim.comp (tendsto_add_atTop_nat (k₀ + 1)))).congr fun m ↦ (hstep_m m).symm)
    rw [dynkinProcess_apply, show X_raw 0 ω = (y : OnePoint M) by
        rw [hX_raw_eq_of_lt hω (hτ_pos 0 ω), (hZ'_props 0 ω).1, hrf y],
      onePointZeroExt_coe, ← integral_Ioc_nnvolume_eq_intervalIntegral
        (f := fun u ↦ onePointHalfLaplaceBeltrami I (onePointZeroExt φ) (X_raw u ω))]
    linarith [heq_lim]
  choose η hη_dom _ hη_one _ using fun m : ℕ ↦ exists_radial_cutoff_domain (I := I) y m
  choose I_η _ _ hI_η_cont hI_η_eval using fun m : ℕ ↦ hex_mart_for_obs (η m) (hη_dom m)
  let d_seq : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hd_dense : DenseRange d_seq := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hX_raw_cont : ∀ᵐ ω ∂P₀, Continuous (fun t ↦ X_raw t ω) := by
    filter_upwards [hconsist_all, ae_all_iff.mpr hI_η_cont,
      ae_all_iff.mpr fun m : ℕ ↦ ae_all_iff.mpr fun n : ℕ ↦ (hI_η_eval m (d_seq n)).2.2]
      with ω hω hcI hdyn_eq
    have hX0 : X_raw 0 ω = (y : OnePoint M) := by
      rw [hX_raw_eq_of_lt hω (hτ_pos 0 ω), (hZ'_props 0 ω).1, hrf y]
    have hcont_lt {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < ζ_raw ω) :
        ContinuousAt (fun u ↦ X_raw u ω) t := by
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp ht
      exact (OnePoint.continuous_coe.comp (hr_cmd.continuousOn.comp_continuous
        (hZ'_props k ω).2.1 fun u ↦ ((hZ'_props k ω).2.2 u).1)).continuousAt.congr_of_eventuallyEq
        (((WithTop.continuous_coe.tendsto t).eventually_lt_const hk).mono
          fun u hu ↦ hX_raw_eq_of_lt hω hu)
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    rcases lt_or_ge (t : WithTop ℝ≥0) (ζ_raw ω) with ht_lt | ht_ge
    · exact hcont_lt ht_lt
    · have hfin_ζ : ζ_raw ω < ⊤ := ht_ge.trans_lt (WithTop.coe_lt_top t)
      cases hζ : ζ_raw ω with
      | top => exact absurd (hζ ▸ hfin_ζ) (lt_irrefl ⊤)
      | coe t_inf =>
        rcases lt_or_eq_of_le (WithTop.coe_le_coe.mp (hζ ▸ ht_ge)) with ht_gt | ht_eq
        · exact continuous_const.continuousAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds ht_gt) fun u hu ↦
              hX_raw_eq_infty fun ⟨k, hk⟩ ↦
                (hk.trans_le (hζ ▸ le_iSup (fun n ↦ τ n ω) k)).not_gt
                  (WithTop.coe_lt_coe.mpr hu))
        · rw [ht_eq] at hζ
          have hη_tend_zero (m : ℕ) :
              Tendsto (fun u : ℝ≥0 ↦ onePointZeroExt (η m) (X_raw u ω)) (𝓝 t) (𝓝 0) := by
            have hηm_dom := mem_smoothCompactSupportDomain_iff.mp (hη_dom m)
            let g_m : ℝ≥0 → ℝ :=
              fun s ↦ onePointHalfLaplaceBeltrami I (onePointZeroExt (η m)) (X_raw s ω)
            obtain ⟨B_m, _, hBm⟩ := exists_abs_onePointZeroExt_le
              (continuous_halfLaplaceBeltrami (hηm_dom.1.of_le two_le_C_inf))
              hηm_dom.2.halfLaplaceBeltrami
            have hg_meas : Measurable g_m := by
              have hc_on : ContinuousOn g_m (Iio t) := fun s hs ↦ by
                dsimp only [g_m]; rw [onePointHalfLaplaceBeltrami_onePointZeroExt]
                exact ((continuous_onePointZeroExt
                  (continuous_halfLaplaceBeltrami (hηm_dom.1.of_le two_le_C_inf))
                  hηm_dom.2.halfLaplaceBeltrami).continuousAt.comp
                  (hcont_lt (hζ ▸ WithTop.coe_lt_coe.mpr hs))).continuousWithinAt
              rw [show g_m = (Iio t).piecewise g_m (fun _ ↦ 0) by
                ext s; by_cases hs : s ∈ Iio t
                · exact (piecewise_eq_of_mem _ _ _ hs).symm
                · rw [piecewise_eq_of_notMem _ _ _ hs]; dsimp only [g_m]
                  rw [hX_raw_eq_infty fun ⟨k, hk⟩ ↦
                    (hk.trans_le (hζ ▸ le_iSup (fun n ↦ τ n ω) k)).not_ge
                      (WithTop.coe_le_coe.mpr (not_lt.mp hs)), onePointHalfLaplaceBeltrami_infty]]
              exact hc_on.measurable_piecewise continuousOn_const isOpen_Iio.measurableSet
            have hg_int (T : ℝ≥0) : IntegrableOn g_m (Ioc 0 T) nnvolume := by
              have _ : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
                ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
              exact Integrable.of_bound hg_meas.aestronglyMeasurable B_m (.of_forall fun s ↦ by
                rw [Real.norm_eq_abs]; dsimp only [g_m]
                rw [onePointHalfLaplaceBeltrami_onePointZeroExt]; exact hBm _)
            let G_int : ℝ≥0 → ℝ := fun u ↦ ∫ s in Ioc 0 u, g_m s ∂nnvolume
            have hG_cont : Continuous G_int := continuous_integral_Ioc_of_forall_integrable hg_int
            have hG_const_ge {u : ℝ≥0} (hu : t ≤ u) : G_int u = G_int t := by
              have htail : ∫ s in Ioc t u, g_m s ∂nnvolume = 0 :=
                (setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
                  dsimp only [g_m]; rw [hX_raw_eq_infty fun ⟨k, hk⟩ ↦ (hk.trans_le
                    (hζ ▸ le_iSup (fun n ↦ τ n ω) k)).not_ge (WithTop.coe_le_coe.mpr hs.1.le),
                    onePointHalfLaplaceBeltrami_infty]).trans (by simp)
              dsimp only [G_int]
              rw [← Ioc_union_Ioc_eq_Ioc (_root_.zero_le : (0 : ℝ≥0) ≤ t) hu, setIntegral_union
                (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 t) (h2 : _ ∈ Ioc t u) ↦ h1.2.not_gt h2.1)
                measurableSet_Ioc (hg_int t)
                ((hg_int u).mono_set (Ioc_subset_Ioc_left (_root_.zero_le : (0 : ℝ≥0) ≤ t))),
                htail, add_zero]
            have hI_at_t : I_η m t ω = -η m y - G_int t := by
              obtain ⟨n_ab, hn_ab, hd_tend⟩ := exists_gt_tendsto_of_denseRange hd_dense t
              exact tendsto_nhds_unique ((hcI m).tendsto t |>.comp hd_tend)
                (tendsto_const_nhds.congr fun k ↦ by
                  have hgt := (hn_ab k).1; have h1 := (hdyn_eq m (n_ab k)).symm
                  rw [dynkinProcess_apply, hX_raw_eq_infty fun ⟨j, hj⟩ ↦
                    (hj.trans_le (hζ ▸ le_iSup (fun r ↦ τ r ω) j)).not_ge
                      (WithTop.coe_le_coe.mpr hgt.le), hX0, onePointZeroExt_infty,
                    onePointZeroExt_coe, ← integral_Ioc_nnvolume_eq_intervalIntegral
                      (f := fun s ↦ onePointHalfLaplaceBeltrami I (onePointZeroExt (η m))
                        (X_raw s ω))] at h1
                  change I_η m (d_seq (n_ab k)) ω = 0 - η m y - G_int (d_seq (n_ab k)) at h1
                  rw [hG_const_ge hgt.le] at h1
                  dsimp only [Function.comp_apply]; linarith)
            have heq_lt (u : ℝ≥0) (hu : u < t) :
                onePointZeroExt (η m) (X_raw u ω) = η m y + G_int u + I_η m u ω := by
              obtain ⟨n_u, -, hdu_tend⟩ := exists_gt_tendsto_of_denseRange hd_dense u
              exact tendsto_nhds_unique
                (((continuous_onePointZeroExt hηm_dom.1.continuous hηm_dom.2).continuousAt.comp
                  (hcont_lt (hζ ▸ WithTop.coe_lt_coe.mpr hu))).tendsto.comp hdu_tend)
                ((((continuous_const.add hG_cont).add (hcI m)).tendsto u |>.comp hdu_tend).congr
                  fun k ↦ by
                    have h1 := hdyn_eq m (n_u k)
                    rw [dynkinProcess_apply, hX0, onePointZeroExt_coe,
                      ← integral_Ioc_nnvolume_eq_intervalIntegral
                        (f := fun s ↦ onePointHalfLaplaceBeltrami I (onePointZeroExt (η m))
                          (X_raw s ω))] at h1
                    change onePointZeroExt (η m) (X_raw (d_seq (n_u k)) ω) - η m y -
                      G_int (d_seq (n_u k)) = I_η m (d_seq (n_u k)) ω at h1
                    dsimp only [Function.comp_apply, Pi.add_apply]; linarith)
            have hcomb : Tendsto (fun u : ℝ≥0 ↦ η m y + G_int u + I_η m u ω) (𝓝 t) (𝓝 0) := by
              rw [← show η m y + G_int t + I_η m t ω = 0 by linarith [hI_at_t]]
              exact ((continuous_const.add hG_cont).add (hcI m)).tendsto t
            rw [Metric.tendsto_nhds] at hcomb ⊢; intro ε hε; filter_upwards [hcomb ε hε] with u hu
            by_cases hlt : u < t
            · rwa [heq_lt u hlt]
            · rw [hX_raw_eq_infty fun ⟨k, hk⟩ ↦ (hk.trans_le
                (hζ ▸ le_iSup (fun n ↦ τ n ω) k)).not_ge (WithTop.coe_le_coe.mpr (not_lt.mp hlt)),
                onePointZeroExt_infty]; simpa using hε
          rw [ContinuousAt, hX_raw_eq_infty fun ⟨k, hk⟩ ↦
            (hk.trans_le (hζ ▸ le_iSup (fun n ↦ τ n ω) k)).not_ge le_rfl]
          refine (OnePoint.hasBasis_nhds_infty (X := M)).tendsto_right_iff.mpr fun K ⟨_, hK_c⟩ ↦ ?_
          obtain ⟨R, hKR⟩ := hK_c.isBounded.subset_ball y
          obtain ⟨m, hm⟩ := exists_nat_gt (max R 0)
          filter_upwards [(hη_tend_zero m).eventually
            (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
          rw [← OnePoint.compl_image_coe K]; rintro ⟨p, hpK, hpu⟩
          rw [← hpu, onePointZeroExt_coe, hη_one m p
            (hKR.trans ((Metric.ball_subset_ball (by linarith [le_max_left R 0])).trans
              Metric.ball_subset_closedBall) hpK)] at hu
          linarith [mem_Iio.mp hu]
  let S_cont : Set Ω₀ := {ω | ¬ Continuous (fun t ↦ X_raw t ω)}
  let E_clean : Set Ω₀ := E_cons ∪ toMeasurable P₀ S_cont
  have hE_clean_null : P₀ E_clean = 0 :=
    measure_union_null hE_cons_null ((measure_toMeasurable S_cont).trans hX_raw_cont)
  have hE_clean_sm (t : ℝ≥0) : MeasurableSet[ℱ₁ t] E_clean :=
    ℱ₀.measurableSet_ambientNullAugmentation_of_null P₀ t
      ((measurableSet_toMeasurable P₀ S_cons).union (measurableSet_toMeasurable P₀ S_cont))
      hE_clean_null
  let X_clean : ℝ≥0 → Ω₀ → OnePoint M :=
    fun t ω ↦ if ω ∈ E_clean then (y : OnePoint M) else X_raw t ω
  have hX_clean_0 (ω : Ω₀) : X_clean 0 ω = (y : OnePoint M) := by
    by_cases hω : ω ∈ E_clean
    · simp [X_clean, hω]
    · simp only [X_clean, hω, ↓reduceIte]
      rw [hX_raw_eq_of_lt (Classical.not_not.mp fun hnc ↦
          hω (Or.inl (subset_toMeasurable P₀ S_cons hnc))) (hτ_pos 0 ω), (hZ'_props 0 ω).1, hrf y]
  have hX_clean_cont (ω : Ω₀) : Continuous (fun t ↦ X_clean t ω) := by
    by_cases hω : ω ∈ E_clean
    · simp only [X_clean, hω, ↓reduceIte]; exact continuous_const
    · simp only [X_clean, hω, ↓reduceIte]
      exact Classical.not_not.mp fun hnc ↦ hω (Or.inr (subset_toMeasurable P₀ S_cont hnc))
  have hX_clean_abs (ω : Ω₀) {s t : ℝ≥0} (hst : s ≤ t) (hs : X_clean s ω = OnePoint.infty) :
      X_clean t ω = OnePoint.infty := by
    by_cases hω : ω ∈ E_clean
    · simp only [X_clean, hω, ↓reduceIte] at hs; exact absurd hs (OnePoint.coe_ne_infty y)
    · simp only [X_clean, hω, ↓reduceIte] at hs ⊢; refine hX_raw_eq_infty fun ⟨k, htk⟩ ↦ ?_
      have hex : ∃ n : ℕ, (s : WithTop ℝ≥0) < τ n ω :=
        ⟨k, (WithTop.coe_le_coe.mpr hst).trans_lt htk⟩
      have h1 : X_raw s ω = (r (Z' (Nat.find hex) s ω) : OnePoint M) := by
        simp only [X_raw, hex, ↓reduceDIte]
      exact OnePoint.coe_ne_infty _ (h1.symm.trans hs)
  have hX_clean_adp : ∀ ⦃φ : M → ℝ⦄, φ ∈ smoothCompactSupportDomain I M →
      StronglyAdapted ℱ₁ (fun t ω ↦ onePointZeroExt φ (X_clean t ω)) := fun φ hφ t ↦ by
    obtain ⟨_, f_lim, -, -, hf_eval⟩ := hex_mart_for_obs φ hφ; dsimp only
    rw [show (fun ω ↦ onePointZeroExt φ (X_clean t ω)) =
        fun ω ↦ if ω ∈ E_clean then φ y else f_lim t ω by
      ext ω; by_cases hω : ω ∈ E_clean <;> simp only [X_clean, hω, ↓reduceIte, onePointZeroExt_coe]
      exact ((hf_eval t).2.1 ω fun hc ↦ hω (Or.inl hc)).symm]
    exact stronglyMeasurable_const.ite (hE_clean_sm t) (hf_eval t).1
  have hX_clean_expl : IsExplodingRiemannianBrownianMotion I y ℱ₁ X_clean P₀ := by
    rw [isExplodingRiemannianBrownianMotion_iff]
    refine ⟨inferInstance, .of_forall hX_clean_0, .of_forall hX_clean_cont,
      .of_forall fun ω _ _ hst hs ↦ hX_clean_abs ω hst hs, hX_clean_adp, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩; have hφ_dom := mem_smoothCompactSupportDomain_iff.mp hφ
    obtain ⟨I_φ, _, hI_mart, -, hI_eval⟩ := hex_mart_for_obs φ hφ
    have hLφ_dom : ProbabilityTheory.halfLaplaceBeltrami I φ ∈ smoothCompactSupportDomain I M := by
      refine mem_smoothCompactSupportDomain_iff.mpr ⟨?_, hφ_dom.2.halfLaplaceBeltrami⟩
      rw [halfLaplaceBeltrami_def]
      exact contMDiff_const.mul (TauCeti.Manifold.contMDiff_laplaceBeltrami
        (n := C_inf) (m := C_inf) (k := C_inf) (by simp) (by simp) hφ_dom.1)
    let L_proc : ℝ≥0 → Ω₀ → ℝ :=
      fun s ω ↦ onePointHalfLaplaceBeltrami I (onePointZeroExt φ) (X_clean s ω)
    have hL_cont (ω : Ω₀) : Continuous (fun s ↦ L_proc s ω) := by
      dsimp only [L_proc]; simp_rw [onePointHalfLaplaceBeltrami_onePointZeroExt]
      exact (continuous_onePointZeroExt (continuous_halfLaplaceBeltrami
        (hφ_dom.1.of_le two_le_C_inf)) hφ_dom.2.halfLaplaceBeltrami).comp (hX_clean_cont ω)
    have hL_pred : IsStronglyPredictable ℱ₁ L_proc :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun s ↦ by
        dsimp only [L_proc]; simp_rw [onePointHalfLaplaceBeltrami_onePointZeroExt]
        exact hX_clean_adp hLφ_dom s) hL_cont
    have hdyn_adp : StronglyAdapted ℱ₁
        (dynkinProcess (onePointHalfLaplaceBeltrami I) X_clean (onePointZeroExt φ)) := fun t ↦ by
      rw [show dynkinProcess (onePointHalfLaplaceBeltrami I) X_clean (onePointZeroExt φ) t =
          fun ω ↦ onePointZeroExt φ (X_clean t ω) - onePointZeroExt φ (X_clean 0 ω) -
            ∫ s in Ioc 0 t, L_proc s ω ∂nnvolume by
        ext ω; rw [dynkinProcess_apply, integral_Ioc_nnvolume_eq_intervalIntegral]]
      exact ((hX_clean_adp hφ t).sub ((hX_clean_adp hφ 0).mono (ℱ₁.mono _root_.zero_le))).sub
        ((isStronglyPredictable_integral_Ioc hL_pred).stronglyAdapted t)
    refine ⟨fun t ↦ .of_forall fun ω ↦
        ((hL_cont ω).comp continuous_real_toNNReal).intervalIntegrable 0 t,
      hI_mart.congr hdyn_adp fun t ↦ ?_⟩
    filter_upwards [(hI_eval t).2.2, compl_mem_ae_iff.mpr hE_clean_null] with ω h1 hω
    rw [← h1]; simp only [dynkinProcess_apply, X_clean, show ω ∉ E_clean from hω, ↓reduceIte]
  let Ω : Type u := ULift.{u} Ω₀; let e : Ω ≃ᵐ Ω₀ := MeasurableEquiv.ulift
  let P : Measure Ω := P₀.map e.symm
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    { seq := fun t ↦ (ℱ₁ t).comap ULift.down
      mono' := fun _ _ hst ↦ MeasurableSpace.comap_mono (ℱ₁.mono hst)
      le' := fun t ↦ (MeasurableSpace.comap_mono (ℱ₁.le t)).trans e.measurable.comap_le }
  let X : ℝ≥0 → Ω → OnePoint M := fun t ω ↦ X_clean t ω.down
  have hsol₁ := (isExplodingRiemannianBrownianMotion_iff.mp hX_clean_expl).2.2.2.2.2
  refine ⟨Ω, inferInstance, P, ℱ, X, isExplodingRiemannianBrownianMotion_iff.mpr
    ⟨(Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance,
      .of_forall fun ω ↦ hX_clean_0 ω.down, .of_forall fun ω ↦ hX_clean_cont ω.down,
      .of_forall fun ω _ _ hst hs ↦ hX_clean_abs ω.down hst hs,
      fun φ hφ t ↦ (hX_clean_adp hφ t).comp_measurable (comap_measurable ULift.down),
      fun g hg ↦ ?_⟩⟩
  have hM₁ := hsol₁.martingale_dynkinProcess hg
  have hadp_D : StronglyAdapted ℱ (dynkinProcess (onePointHalfLaplaceBeltrami I) X g) :=
    fun r ↦ (hM₁.stronglyMeasurable r).comp_measurable (comap_measurable ULift.down)
  refine ⟨fun t ↦ e.symm.measurableEmbedding.ae_map_iff.mpr (hsol₁.intervalIntegrable hg t),
    (hadp_D.martingale_iff_setIntegral_eq fun r ↦ (integrable_map_equiv e.symm
      (dynkinProcess (onePointHalfLaplaceBeltrami I) X g r)).mpr
      (hM₁.integrable r)).mpr fun s t hst _ ⟨B, hB, hBA⟩ ↦ ?_⟩
  subst hBA
  rw [e.symm.measurableEmbedding.setIntegral_map, e.symm.measurableEmbedding.setIntegral_map]
  exact hM₁.setIntegral_eq hst hB
end ExplodingExistence
/-- **Non-explosion promotion**: any `IsExplodingRiemannianBrownianMotion` whose explosion time is
almost surely `⊤` promotes on `ℱ.ambientNullAugmentation P` to a global `M`-valued
`IsRiemannianBrownianMotion`. -/
theorem exists_isRiemannianBrownianMotion_of_ae_explosionTime_eq_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M Ω : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {y : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I y ℱ X P)
    (hnoexp : ∀ᵐ ω ∂P, explosionTime X ω = ⊤) :
    ∃ B : ℝ≥0 → Ω → M, IsRiemannianBrownianMotion I y (ℱ.ambientNullAugmentation P) B P := by
  classical
  rcases isExplodingRiemannianBrownianMotion_iff.mp hX with ⟨hP, h0, hcont, _, hadp, hsol⟩
  let ℱ' := ℱ.ambientNullAugmentation P
  let S : Set Ω := {ω | ¬ (X 0 ω = (y : OnePoint M) ∧ Continuous (fun t ↦ X t ω) ∧
    explosionTime X ω = ⊤)}
  let N_bad : Set Ω := toMeasurable P S
  have hN_null : P N_bad = 0 := (measure_toMeasurable S).trans (h0.and (hcont.and hnoexp))
  have hN_sm (t : ℝ≥0) : MeasurableSet[ℱ' t] N_bad :=
    ℱ.measurableSet_ambientNullAugmentation_of_null P t (measurableSet_toMeasurable P S) hN_null
  let B : ℝ≥0 → Ω → M := fun t ω ↦ if ω ∈ N_bad then y else (X t ω).elim y id
  have hgood {ω : Ω} (hω : ω ∉ N_bad) : X 0 ω = (y : OnePoint M) ∧ Continuous (fun t ↦ X t ω) ∧
      ∀ t : ℝ≥0, (B t ω : OnePoint M) = X t ω := by
    have hg : X 0 ω = (y : OnePoint M) ∧ Continuous (fun t ↦ X t ω) ∧ explosionTime X ω = ⊤ :=
      Classical.not_not.mp fun hnc ↦ hω (subset_toMeasurable P S hnc)
    refine ⟨hg.1, hg.2.1, fun t ↦ ?_⟩; simp only [B, hω, ↓reduceIte]
    induction hXt : X t ω using OnePoint.rec with
    | infty => exact absurd hXt (explosionTime_eq_top_iff.mp hg.2.2 t)
    | coe _ => rfl
  have hB0 (ω : Ω) : B 0 ω = y := by
    by_cases hω : ω ∈ N_bad
    · simp [B, hω]
    · exact OnePoint.coe_injective ((hgood hω).2.2 0 |>.trans (hgood hω).1)
  have hB_cont (ω : Ω) : Continuous (fun t ↦ B t ω) := by
    by_cases hω : ω ∈ N_bad
    · simp only [B, hω, ↓reduceIte]; exact continuous_const
    · rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      exact (hgood hω).2.1.congr fun t ↦ ((hgood hω).2.2 t).symm
  have hB_adp : ∀ ⦃φ : M → ℝ⦄, φ ∈ smoothCompactSupportDomain I M →
      StronglyAdapted ℱ' (fun t ω ↦ φ (B t ω)) := fun φ hφ t ↦ by
    dsimp only; rw [show (fun ω ↦ φ (B t ω)) =
        fun ω ↦ if ω ∈ N_bad then φ y else onePointZeroExt φ (X t ω) by
      ext ω; by_cases hω : ω ∈ N_bad
      · simp [B, hω]
      · rw [ite_eq_right hω, ← (hgood hω).2.2 t, onePointZeroExt_coe]]
    exact stronglyMeasurable_const.ite (hN_sm t)
      ((hadp hφ t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t))
  refine ⟨B, isRiemannianBrownianMotion_iff.mpr
    ⟨hP, .of_forall hB0, .of_forall hB_cont, hB_adp, fun φ hφ ↦ ?_⟩⟩
  have hφ_cd := (mem_smoothCompactSupportDomain_iff.mp hφ).1
  have hM_X : Martingale
      (dynkinProcess (onePointHalfLaplaceBeltrami I) X (onePointZeroExt φ)) ℱ' P :=
    martingale_ambientNullAugmentation (hsol.martingale_dynkinProcess ⟨φ, hφ, rfl⟩)
  have hdyn_eq (t : ℝ≥0) : dynkinProcess (halfLaplaceBeltrami I) B φ t = fun ω ↦
      if ω ∈ N_bad then -∫ s in (0 : ℝ)..(t : ℝ), halfLaplaceBeltrami I φ y
      else dynkinProcess (onePointHalfLaplaceBeltrami I) X (onePointZeroExt φ) t ω := by
    ext ω; by_cases hω : ω ∈ N_bad
    · simp [dynkinProcess_apply, B, hω]
    · simp only [hω, ↓reduceIte, dynkinProcess_apply, onePointHalfLaplaceBeltrami_onePointZeroExt]
      have hc := (hgood hω).2.2; rw [← hc t, ← hc 0, onePointZeroExt_coe, onePointZeroExt_coe]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [← hc s.toNNReal, onePointZeroExt_coe]
  refine ⟨fun t ↦ .of_forall fun ω ↦
      ((continuous_halfLaplaceBeltrami (hφ_cd.of_le two_le_C_inf)).comp
        ((hB_cont ω).comp continuous_real_toNNReal)).intervalIntegrable 0 t,
    hM_X.congr (fun t ↦ by
      rw [hdyn_eq t]; exact stronglyMeasurable_const.ite (hN_sm t) (hM_X.stronglyMeasurable t))
      fun t ↦ ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
  rw [hdyn_eq t]; simp [show ω ∉ N_bad from hω]
/-- **Stochastic completeness reduction**: a proper smooth boundaryless Riemannian manifold `(M, g)`
is stochastically complete if and only if every exploding Riemannian Brownian motion on `(M, g)` has
almost surely infinite explosion time. -/
theorem isStochasticallyComplete_of_forall_ae_explosionTime_eq_top.{u}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I C_inf M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I C_inf E (fun x : M ↦ TangentSpace I x)] :
    IsStochasticallyComplete I M ↔
      ∀ (x : M) {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
        (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → OnePoint M),
        IsExplodingRiemannianBrownianMotion I x ℱ X P → ∀ᵐ ω ∂P, explosionTime X ω = ⊤ := by
  rw [isStochasticallyComplete_iff]
  refine ⟨fun hSC x _ _ P ℱ X hX ↦ (hSC x).2 P ℱ X hX, fun h x ↦ ⟨?_, fun P ℱ X hX ↦ h x P ℱ X hX⟩⟩
  obtain ⟨Ω, mΩ, P, ℱ, X, hX⟩ := exists_isExplodingRiemannianBrownianMotion (I := I) x
  obtain ⟨B, hB⟩ := exists_isRiemannianBrownianMotion_of_ae_explosionTime_eq_top hX (h x P ℱ X hX)
  exact ⟨Ω, mΩ, P, ℱ.ambientNullAugmentation P, B, hB⟩

end PaperLib.ProbabilityTheory
end
end
