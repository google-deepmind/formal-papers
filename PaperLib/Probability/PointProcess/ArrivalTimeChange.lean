module

public import PaperLib.Probability.RandomAssignment.Cavity
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Renewal.ArrivalMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime
import TauCeti.Probability.RandomMeasure.Cumulative
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Exponential Arrival Duality, Monotone Time-Change, and Weibull–Cavity Recursions

Renewal–Poisson inter-arrival duality on $\mathbb{R}_+$, cumulative-intensity time-change to unit
rate with the uniform-integrability dichotomy for rescaled Poisson counts, and the Weibull
intensity bridge between marked Poisson void probabilities and the Mézard–Parisi cavity recursion.

## Main declarations
- `MeasureTheory.Measure.interarrivalTime`: inter-arrival waiting times $\Delta_n(\mu)$.
- `TauCeti.Probability.isPoissonRandomMeasure_renewalArrivalMeasure`,
  `TauCeti.Probability.IsPoissonRandomMeasure.map_interarrivalTime_eq_infinitePi`:
  exponential renewal–Poisson duality and almost-sure renewal reconstruction.
- `TauCeti.Probability.IsPoissonRandomMeasure.map_eq_nnvolume`,
  `TauCeti.Probability.IsPoissonRandomMeasure.uniformIntegrable_measureReal_Ioc_div`,
  `TauCeti.Probability.IsPoissonRandomMeasure.not_uniformIntegrable_measureReal_Ioc_div`:
  cumulative-intensity time-change and uniform-integrability dichotomy.
- `ProbabilityTheory.weibullIntensity`, `ProbabilityTheory.markedArrivalInfimum`,
  `ProbabilityTheory.weibull_cavity_tfae`: Weibull–cavity RDE and zero–one dichotomy.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace MeasureTheory.Measure
/-- The $n$-th inter-arrival waiting time $\Delta_n(\mu) \in \mathbb{R}_+$ of a measure $\mu$. -/
def interarrivalTime (μ : Measure ℝ≥0) : ℕ → ℝ≥0
  | 0 => (μ.occurrenceTime 0).toNNReal
  | n + 1 => (μ.occurrenceTime (n + 1)).toNNReal - (μ.occurrenceTime n).toNNReal

/-- Defining equation for `MeasureTheory.Measure.interarrivalTime`. -/
theorem interarrivalTime_def (μ : Measure ℝ≥0) : μ.interarrivalTime = fun
    | 0 => (μ.occurrenceTime 0).toNNReal
    | n + 1 => (μ.occurrenceTime (n + 1)).toNNReal - (μ.occurrenceTime n).toNNReal := (rfl)

/-- Initial inter-arrival waiting time $\Delta_0(\mu) = \pi_{\mathbb{R}_+}(\tau_0(\mu))$. -/
@[simp, grind =] theorem interarrivalTime_zero (μ : Measure ℝ≥0) :
    μ.interarrivalTime 0 = (μ.occurrenceTime 0).toNNReal := (rfl)

/-- Successor inter-arrival waiting time $\Delta_{n + 1}(\mu)$. -/
@[simp, grind =] theorem interarrivalTime_succ (μ : Measure ℝ≥0) (n : ℕ) :
    μ.interarrivalTime (n + 1) =
      (μ.occurrenceTime (n + 1)).toNNReal - (μ.occurrenceTime n).toNNReal := (rfl)

/-- Every inter-arrival waiting time of the zero measure vanishes. -/
@[simp, grind =] theorem interarrivalTime_zero_measure (n : ℕ) :
    (0 : Measure ℝ≥0).interarrivalTime n = 0 := by cases n <;> simp

/-- Each coordinate $\mu \mapsto \Delta_n(\mu)$ is measurable on `Measure ℝ≥0`. -/
@[fun_prop] theorem measurable_interarrivalTime (n : ℕ) :
    Measurable fun μ : Measure ℝ≥0 ↦ μ.interarrivalTime n := by
  cases n with
  | zero => exact (measurable_occurrenceTime 0).ennreal_toNNReal
  | succ n =>
    exact (measurable_occurrenceTime (n + 1)).ennreal_toNNReal.sub
      (measurable_occurrenceTime n).ennreal_toNNReal

/-- The sequence map $\mu \mapsto (\Delta_n(\mu))_{n \in \mathbb{N}}$ is measurable. -/
@[fun_prop] theorem measurable_interarrivalTime_pi :
    Measurable fun μ : Measure ℝ≥0 ↦ μ.interarrivalTime :=
  measurable_pi_iff.mpr measurable_interarrivalTime

/-- When $\tau_n(\mu) < \infty$, the inter-arrival gaps telescope to $\tau_n(\mu)$. -/
theorem sum_range_interarrivalTime {μ : Measure ℝ≥0} {n : ℕ} (hfin : μ.occurrenceTime n ≠ ∞) :
    ∑ k ∈ Finset.range (n + 1), μ.interarrivalTime k = (μ.occurrenceTime n).toNNReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle := μ.monotone_occurrenceTime (Nat.le_succ n)
    rw [Finset.sum_range_succ, ih (ne_top_of_le_ne_top hfin hle), interarrivalTime_succ,
      add_tsub_cancel_of_le (ENNReal.toNNReal_mono hfin hle)]

/-- Equivariance of `occurrenceTime` under a continuous strictly increasing bijection of `ℝ≥0`. -/
theorem occurrenceTime_map_of_strictMono (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    {φ : ℝ≥0 → ℝ≥0} (hcont : Continuous φ) (hmono : StrictMono φ) (h0 : φ 0 = 0)
    (htop : Tendsto φ atTop atTop) (n : ℕ) : (μ.map φ).occurrenceTime n =
      if μ.occurrenceTime n = ∞ then ∞ else (φ (μ.occurrenceTime n).toNNReal : ℝ≥0∞) := by
  have : IsLocallyFiniteMeasure (μ.map φ) := ⟨fun y ↦
    let ⟨u, hu⟩ := (htop.eventually_gt_atTop y).exists; ⟨Iio (φ u), Iio_mem_nhds hu, by
      rw [Measure.map_apply hcont.measurable measurableSet_Iio]
      exact (measure_mono fun _ hx ↦ (hmono.lt_iff_lt.mp hx).le).trans_lt measure_Iic_lt_top⟩⟩
  refine ENNReal.eq_of_forall_le_nnreal_iff fun s ↦ ?_
  obtain ⟨_, hb⟩ := (htop.eventually_ge_atTop s).exists
  obtain ⟨u, _, rfl⟩ := intermediate_value_Icc bot_le hcont.continuousOn ⟨h0.symm ▸ bot_le, hb⟩
  rw [occurrenceTime_le_iff, Measure.map_apply hcont.measurable measurableSet_Iic,
    show φ ⁻¹' Iic (φ u) = Iic u by ext x; simp [hmono.le_iff_le], ← occurrenceTime_le_iff]
  split_ifs with hinf
  · simp [hinf]
  · rw [ENNReal.coe_le_coe, hmono.le_iff_le, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hinf]
end MeasureTheory.Measure
namespace TauCeti.Probability
section ExponentialArrivalDuality
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
/-- **Pathwise inter-arrival recovery** on $\Xi_T(\omega)$. -/
@[simp, grind =] theorem interarrivalTime_renewalArrivalMeasure {Ω₀ : Type*} (T : ℕ → Ω₀ → ℝ≥0)
    (ω : Ω₀) (n : ℕ) : (renewalArrivalMeasure T ω).interarrivalTime n = T n ω := by
  cases n with
  | zero => simp [arrival_succ]
  | succ n => simp only [Measure.interarrivalTime_succ, occurrenceTime_renewalArrivalMeasure,
      ENNReal.toNNReal_coe, arrival_succ, add_tsub_cancel_left]

private lemma eq_renewalArrivalMeasure_interarrival (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) (hfin : ∀ n, μ.occurrenceTime n < ∞) :
    μ = renewalArrivalMeasure (fun n (_ : Unit) ↦ μ.interarrivalTime n) () := by
  refine Measure.ext_of_Iic' μ _ (fun _ ↦ measure_Iic_lt_top.ne) fun t ↦ ?_
  obtain ⟨k, hk⟩ := hint.exists_eq_natCast measurableSet_Iic (measure_Iic_lt_top (a := t))
  rw [renewalArrivalMeasure_Iic, hk, renewalCount_def]
  have hiff (n : ℕ) : arrival (fun j (_ : Unit) ↦ μ.interarrivalTime j) (n + 1) () ≤ t ↔ n < k := by
    rw [arrival_def, μ.sum_range_interarrivalTime (hfin n).ne, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (hfin n).ne, μ.occurrenceTime_le_iff, hk]; exact_mod_cast Nat.succ_le_iff
  rw [(tsum_eq_sum (s := Finset.range k) fun n hn ↦
      ite_eq_right_iff.mpr fun hle ↦ (hn (Finset.mem_range.mpr ((hiff n).mp hle))).elim).trans
    (Finset.sum_congr rfl fun n hn ↦
      ite_eq_left_iff.mpr fun hnot ↦ (hnot ((hiff n).mpr (Finset.mem_range.mp hn))).elim)]; simp

/-- When $T_0$ has law $\mathrm{Exp}(r)$, $\Xi_T$ almost surely assigns zero mass to $\{0\}$. -/
theorem ae_renewalArrivalMeasure_singleton_zero {T : ℕ → Ω → ℝ≥0} {r : ℝ}
    (hlaw : HasLaw (fun ω ↦ (T 0 ω : ℝ)) (expMeasure r) P) :
    ∀ᵐ ω ∂P, renewalArrivalMeasure T ω {0} = 0 := by
  filter_upwards [ae_pos_of_hasLaw_expMeasure hlaw] with ω hω
  exact renewalArrivalMeasure_singleton_zero T (by exact_mod_cast hω)

/-- **Forward exponential renewal-to-Poisson theorem** (`ℝ≥0` rate). -/
theorem isPoissonRandomMeasure_renewalArrivalMeasure_nnreal {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    IsPoissonRandomMeasure P (renewalArrivalMeasure T) ((r : ℝ≥0∞) • nnvolume) := by
  let := hindep.isProbabilityMeasure; let Λ : Measure ℝ≥0 := (r : ℝ≥0∞) • nnvolume
  have : IsLocallyFiniteMeasure Λ := nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hPi : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let := hPi.isProbabilityMeasure; let X : ℝ≥0 → Ω → ℕ := renewalCountNat T
  have hX_meas (t : ℝ≥0) : Measurable (X t) := measurable_renewalCountNat hT t
  have hX_indep : HasIndepIncrements X P := by
    refine (Filtration.stronglyAdapted_natural fun t ↦ (hX_meas t).stronglyMeasurable
      ).adapted.hasIndepIncrements fun s t hst ↦ ?_
    have hc := (indepFun_renewalCountNat_future_history_of_expMeasure hT hindep hlaw s).comp
      (measurable_pi_apply (t - s)) measurable_id
    have heq1 : ((fun f : ℝ≥0 → ℕ ↦ f (t - s)) ∘
        fun ω s₁ ↦ renewalCountNat T (s + s₁) ω - renewalCountNat T s ω) = X t - X s := by
      funext ω; simp [X, add_tsub_cancel_of_le hst]
    have hinc : IndepFun (X t - X s) (fun ω (u : Iic s) ↦ X u.val ω) P := by
      simpa only [heq1, Function.id_comp] using hc
    refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).mp hinc) ?_
    simp only [Filtration.natural]; refine iSup₂_le fun u hu ↦ ?_
    rw [show X u = (fun f : Iic s → ℕ ↦ f ⟨u, hu⟩) ∘ (fun ω (v : Iic s) ↦ X v.val ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨u, hu⟩ : Iic s)).comap_le
  let Y : ℝ≥0 → Measure ℝ≥0 → ℕ := fun t μ ↦ ⌊(μ (Ioc 0 t)).toNNReal⌋₊
  have hZ_id : IdentDistrib (fun ω t ↦ (X t ω : ℤ)) (fun μ t ↦ (Y t μ : ℤ)) P Λ.poissonLaw := by
    refine (hX_indep.natCast fun _ _ hst ↦
        Eventually.of_forall fun ω ↦ monotone_renewalCountNat T ω hst).identDistrib
      (hPi.hasIndepIncrements_nat_count.natCast fun _ _ hst ↦
        hPi.ae_monotone_nat_count.mono fun _ hμ ↦ hμ hst)
      (fun t ↦ (measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (hX_meas t))
      (fun t ↦ (measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (hPi.measurable_nat_count t))
      ?_ (Eventually.of_forall fun μ ↦ by simp [Y]) fun s t hst ↦ ?_
    · filter_upwards [ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure hindep hlaw] with ω hω
      have hrc : (renewalCountNat T 0 ω : ℝ≥0∞) = 0 := (hω 0).symm.trans (by simp)
      simp [X, (by exact_mod_cast hrc : renewalCountNat T 0 ω = 0)]
    · have hl1 : HasLaw (fun ω ↦ X t ω - X s ω) (poissonMeasure (r * (t - s))) P := by
        simpa [X, add_tsub_cancel_of_le hst] using
          hasLaw_renewalCountNat_sub_poissonMeasure hT hindep hlaw s (t - s)
      have hid_z := (hl1.identDistrib (hPi.hasLaw_nat_count_sub_smul_nnvolume hst)).comp
        (measurable_of_countable (Nat.cast : ℕ → ℤ))
      refine (IdentDistrib.of_ae_eq hid_z.aemeasurable_fst
        (Eventually.of_forall fun ω ↦ Int.ofNat_sub (monotone_renewalCountNat T ω hst))).symm.trans
        (hid_z.trans (IdentDistrib.of_ae_eq hid_z.aemeasurable_snd ?_))
      filter_upwards [hPi.ae_monotone_nat_count] with μ hμ; exact Int.ofNat_sub (hμ hst)
  let toENN : (ℝ≥0 → ℤ) → (ℝ≥0 → ℝ≥0∞) := fun z t ↦ (Int.toNat (z t) : ℝ≥0∞)
  have hhid := hZ_id.comp (measurable_pi_iff.mpr fun t ↦
    (measurable_of_countable (fun k : ℤ ↦ (Int.toNat k : ℝ≥0∞))).comp (measurable_pi_apply t))
  have hc1 : (toENN ∘ fun ω t ↦ (X t ω : ℤ)) =ᵐ[P] fun ω t ↦ renewalArrivalMeasure T ω (Iic t) := by
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with ω hω
    funext t; simp [toENN, X, renewalArrivalMeasure_Iic, natCast_renewalCountNat hω]
  have hc2 : (toENN ∘ fun μ t ↦ (Y t μ : ℤ)) =ᵐ[Λ.poissonLaw] fun μ t ↦ μ (Iic t) := by
    have hzero_Pi : ∀ᵐ μ ∂Λ.poissonLaw, μ {0} = 0 := by
      rw [ae_iff]; have hv := hPi.voidProb_eq (measurableSet_singleton (0 : ℝ≥0))
      rw [Measure.voidProb_def, show Λ {0} = 0 by simp [Λ], ENNReal.expNeg_zero, ENNReal.coe_one]
        at hv; exact (prob_compl_eq_zero_iff (measurableSet_eq_fun
        (Measure.measurable_coe (measurableSet_singleton 0)) measurable_const)).mpr hv
    filter_upwards [hzero_Pi, hPi.ae_isLocallyFiniteMeasure, hPi.ae_isIntegerValued]
      with μ h0 hlf hint
    have : IsLocallyFiniteMeasure μ := hlf; have hint' : μ.IsIntegerValued := hint; funext t
    obtain ⟨k, hk⟩ := hint'.exists_eq_natCast measurableSet_Ioc
      (measure_Ioc_lt_top (μ := μ) (a := 0) (b := t))
    have hdiff : Ioc (0 : ℝ≥0) t = Iic t \ {0} := by ext x; simp [pos_iff_ne_zero, and_comm]
    rw [show μ (Iic t) = μ (Ioc 0 t) by rw [hdiff, measure_sdiff_null h0]]; simp [toENN, Y, hk]
  have hfin_T : ∀ᵐ ω ∂P, ∀ t, renewalArrivalMeasure T ω (Iic t) ≠ ∞ := by
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with ω hω t
    rw [renewalArrivalMeasure_Iic, ← natCast_renewalCountNat hω]; exact ENNReal.natCast_ne_top _
  have hfin_Pi : ∀ᵐ μ ∂Λ.poissonLaw, ∀ t, μ (Iic t) ≠ ∞ := by
    filter_upwards [hPi.ae_isLocallyFiniteMeasure] with μ hlf _
    have : IsLocallyFiniteMeasure μ := hlf; exact measure_Iic_lt_top.ne
  exact hPi.of_identDistrib (measurable_renewalArrivalMeasure hT)
    ((identDistrib_measure_iff_Iic (measurable_renewalArrivalMeasure hT).aemeasurable
      measurable_id.aemeasurable hfin_T hfin_Pi).mpr
      ((IdentDistrib.of_ae_eq hhid.aemeasurable_fst hc1).symm.trans
        (hhid.trans (IdentDistrib.of_ae_eq hhid.aemeasurable_snd hc2)))).symm

/-- **Forward exponential renewal-to-Poisson theorem** ($r > 0$). -/
theorem isPoissonRandomMeasure_renewalArrivalMeasure {T : ℕ → Ω → ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    IsPoissonRandomMeasure P (renewalArrivalMeasure T) (ENNReal.ofReal r • nnvolume) := by
  have hr₀ : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.le
  have hcoe : (r.toNNReal : ℝ≥0∞) = ENNReal.ofReal r := by simp [ENNReal.ofReal]
  exact hcoe ▸ isPoissonRandomMeasure_renewalArrivalMeasure_nnreal hT hindep
    fun n ↦ by simpa [hr₀] using hlaw n

private lemma map_coe_nnrealExpMeasure {r : ℝ} (hr : 0 < r) :
    (nnrealExpMeasure r).map NNReal.toReal = expMeasure r := by
  let := isProbabilityMeasure_expMeasure hr
  rw [nnrealExpMeasure_def, Measure.map_map (by fun_prop) measurable_real_toNNReal]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_pos_expMeasure r] with x hx; exact Real.coe_toNNReal x hx.le

/-- **Converse joint inter-arrival law** $\mathrm{Exp}_+(r)^{\otimes \mathbb{N}}$ ($r > 0$). -/
theorem IsPoissonRandomMeasure.map_interarrivalTime_eq_infinitePi {N : Ω → Measure ℝ≥0} {r : ℝ}
    (hr : 0 < r) (h : IsPoissonRandomMeasure P N (ENNReal.ofReal r • nnvolume)) :
    P.map (fun ω n ↦ (N ω).interarrivalTime n) =
      Measure.infinitePi (fun _ : ℕ ↦ (expMeasure r).map Real.toNNReal) := by
  let := isProbabilityMeasure_nnrealExpMeasure hr
  let P_can : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r
  have hW_meas (n : ℕ) : Measurable (fun w : ℕ → ℝ≥0 ↦ w n) := measurable_pi_apply n
  have hPois_can := isPoissonRandomMeasure_renewalArrivalMeasure hr hW_meas
    (iIndepFun_eval_infinitePi fun _ : ℕ ↦ nnrealExpMeasure r) fun n ↦ by
      have hmap := (hasLaw_map (P := nnrealExpMeasure r) (X := NNReal.toReal)
        (by fun_prop)).fun_comp
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure r) n).hasLaw
      rwa [map_coe_nnrealExpMeasure hr] at hmap
  have hcomp_N : P.map (fun ω n ↦ (N ω).interarrivalTime n) =
      (P.map N).map Measure.interarrivalTime :=
    (Measure.map_map Measure.measurable_interarrivalTime_pi h.measurable).symm
  have hcomp_W : (P_can.map (renewalArrivalMeasure fun n (w : ℕ → ℝ≥0) ↦ w n)).map
      Measure.interarrivalTime = P_can := by
    rw [Measure.map_map Measure.measurable_interarrivalTime_pi
      (measurable_renewalArrivalMeasure hW_meas)]
    have hid : Measure.interarrivalTime ∘ renewalArrivalMeasure (fun n (w : ℕ → ℝ≥0) ↦ w n) = id :=
      by funext w n; exact interarrivalTime_renewalArrivalMeasure _ w n
    rw [hid, Measure.map_id]
  rw [hcomp_N, h.map_eq hPois_can, hcomp_W]; simp_rw [← nnrealExpMeasure_def]; rfl

/-- Each $\Delta_n(N)$ ($r > 0$) has law $\mathrm{Exp}_+(r)$. -/
theorem IsPoissonRandomMeasure.hasLaw_interarrivalTime {N : Ω → Measure ℝ≥0} {r : ℝ} (hr : 0 < r)
    (h : IsPoissonRandomMeasure P N (ENNReal.ofReal r • nnvolume)) (n : ℕ) :
    HasLaw (fun ω ↦ (N ω).interarrivalTime n) ((expMeasure r).map Real.toNNReal) P := by
  let := isProbabilityMeasure_nnrealExpMeasure hr
  refine ⟨((Measure.measurable_interarrivalTime n).comp h.measurable).aemeasurable, ?_⟩
  rw [show (fun ω ↦ (N ω).interarrivalTime n) =
      (fun w : ℕ → ℝ≥0 ↦ w n) ∘ fun ω k ↦ (N ω).interarrivalTime k from rfl,
    ← Measure.map_map (g := fun w : ℕ → ℝ≥0 ↦ w n) (f := fun ω k ↦ (N ω).interarrivalTime k)
      (measurable_pi_apply n) (Measure.measurable_interarrivalTime_pi.comp h.measurable),
    h.map_interarrivalTime_eq_infinitePi hr]; simp_rw [← nnrealExpMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ nnrealExpMeasure r) n

/-- Real-coerced gap law $\mathrm{Exp}(r)$ ($r > 0$). -/
theorem IsPoissonRandomMeasure.hasLaw_coe_interarrivalTime {N : Ω → Measure ℝ≥0} {r : ℝ}
    (hr : 0 < r) (h : IsPoissonRandomMeasure P N (ENNReal.ofReal r • nnvolume)) (n : ℕ) :
    HasLaw (fun ω ↦ ((N ω).interarrivalTime n : ℝ)) (expMeasure r) P := by
  have hm := (hasLaw_map (P := (expMeasure r).map Real.toNNReal) (X := NNReal.toReal)
    (by fun_prop)).fun_comp (h.hasLaw_interarrivalTime hr n)
  rwa [← nnrealExpMeasure_def, map_coe_nnrealExpMeasure hr] at hm

/-- Mutual independence of $(\Delta_n(N))_{n \in \mathbb{N}}$ ($r > 0$) under $P$. -/
theorem IsPoissonRandomMeasure.iIndepFun_interarrivalTime {N : Ω → Measure ℝ≥0} {r : ℝ}
    (hr : 0 < r) (h : IsPoissonRandomMeasure P N (ENNReal.ofReal r • nnvolume)) :
    ProbabilityTheory.iIndepFun (fun n ω ↦ (N ω).interarrivalTime n) P := by
  let := h.isProbabilityMeasure
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun n ω ↦ (N ω).interarrivalTime n)
    (fun n ↦ (Measure.measurable_interarrivalTime n).comp h.measurable),
    h.map_interarrivalTime_eq_infinitePi hr]
  congr 1; funext n; exact (h.hasLaw_interarrivalTime hr n).map_eq.symm

/-- **Almost-sure renewal reconstruction** $N(\omega) = \Xi_{\Delta(N)}(\omega)$ ($r > 0$). -/
theorem IsPoissonRandomMeasure.ae_eq_renewalArrivalMeasure_interarrivalTime {N : Ω → Measure ℝ≥0}
    {r : ℝ} (hr : 0 < r) (h : IsPoissonRandomMeasure P N (ENNReal.ofReal r • nnvolume)) :
    ∀ᵐ ω ∂P, N ω = renewalArrivalMeasure (fun n ω' ↦ (N ω').interarrivalTime n) ω := by
  have hcoe : (r.toNNReal : ℝ≥0∞) = ENNReal.ofReal r := by simp [ENNReal.ofReal]
  have h' : IsPoissonRandomMeasure P N ((r.toNNReal : ℝ≥0∞) • nnvolume) := hcoe.symm ▸ h
  have : IsLocallyFiniteMeasure ((r.toNNReal : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  filter_upwards [h'.ae_isLocallyFiniteMeasure, h'.ae_isIntegerValued,
    h'.ae_forall_occurrenceTime_pos_lt_top (Real.toNNReal_pos.mpr hr)] with ω hlf hint hocc
  let := hlf; simpa only [renewalArrivalMeasure_def, arrival_def] using
    eq_renewalArrivalMeasure_interarrival (N ω) hint fun n ↦ (hocc n).2
end ExponentialArrivalDuality
section TimeChangeAndUniformIntegrability
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ≥0} {r : ℝ≥0}
/-- Pushforward to unit rate `nnvolume` when $\varphi_* \Lambda = \mathrm{Leb}_+$. -/
theorem IsPoissonRandomMeasure.map_eq_nnvolume {X : Type*} [MeasurableSpace X]
    {N' : Ω → Measure X} {Λ : Measure X} (h : IsPoissonRandomMeasure P N' Λ) {φ : X → ℝ≥0}
    (hφ : Measurable φ) (hΛ : Λ.map φ = nnvolume) :
    IsPoissonRandomMeasure P (fun ω ↦ (N' ω).map φ) nnvolume := hΛ ▸ h.map hφ

/-- Cumulative-intensity pushforward identity $\varphi_* \Lambda = \mathrm{Leb}_+$. -/
theorem map_eq_nnvolume_of_Iic {Λ : Measure ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (hcont : Continuous φ)
    (hmono : StrictMono φ) (h0 : φ 0 = 0) (htop : Tendsto φ atTop atTop)
    (hIic : ∀ t : ℝ≥0, Λ (Iic t) = (φ t : ℝ≥0∞)) : Λ.map φ = nnvolume := by
  have hsurj : Surjective φ := fun y ↦ let ⟨_, hb⟩ := (htop.eventually_ge_atTop y).exists
    let ⟨a, _, ha⟩ := intermediate_value_Icc bot_le hcont.continuousOn ⟨h0.symm ▸ bot_le, hb⟩
    ⟨a, ha⟩
  have hpre (u : ℝ≥0) : φ ⁻¹' Iic (φ u) = Iic u := by ext x; simp [hmono.le_iff_le]
  refine Measure.ext_of_Iic' (Λ.map φ) nnvolume (fun s ↦ ?_) (fun s ↦ ?_)
  · obtain ⟨u, rfl⟩ := hsurj s
    rw [Measure.map_apply hcont.measurable measurableSet_Iic, hpre, hIic]; exact ENNReal.coe_ne_top
  · obtain ⟨u, rfl⟩ := hsurj s
    rw [Measure.map_apply hcont.measurable measurableSet_Iic, hpre, hIic, nnvolume_Iic]

/-- Continuous strictly-increasing cumulative-intensity time-change to unit rate `nnvolume`. -/
theorem IsPoissonRandomMeasure.map_eq_nnvolume_of_Iic {Λ : Measure ℝ≥0}
    (h : IsPoissonRandomMeasure P N Λ) {φ : ℝ≥0 → ℝ≥0} (hcont : Continuous φ)
    (hmono : StrictMono φ) (h0 : φ 0 = 0) (htop : Tendsto φ atTop atTop)
    (hIic : ∀ t : ℝ≥0, Λ (Iic t) = (φ t : ℝ≥0∞)) :
    IsPoissonRandomMeasure P (fun ω ↦ (N ω).map φ) nnvolume :=
  h.map_eq_nnvolume hcont.measurable
    (TauCeti.Probability.map_eq_nnvolume_of_Iic hcont hmono h0 htop hIic)

private lemma measurable_measureReal_Ioc_div (hN : Measurable N) (t : ℝ≥0) :
    Measurable fun ω ↦ (N ω).real (Ioc 0 t) / (t : ℝ) := by
  simp only [measureReal_def]
  exact (((Measure.measurable_coe measurableSet_Ioc).comp hN).ennreal_toReal).div_const _

private lemma hasLaw_measureReal_Ioc (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume))
    (t : ℝ≥0) : HasLaw (fun ω ↦ (N ω).real (Ioc 0 t))
      ((poissonMeasure (r * t)).map (Nat.cast : ℕ → ℝ)) P := by
  have : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hcount : HasLaw (fun ω ↦ ⌊(N ω (Ioc 0 t)).toNNReal⌋₊) (poissonMeasure (r * t)) P := by
    simpa using h.hasLaw_nat_count_Ioc_smul_nnvolume 0 t
  refine ((hasLaw_map (P := poissonMeasure (r * t))
    (X := (Nat.cast : ℕ → ℝ)) (measurable_of_countable _).aemeasurable).fun_comp hcount).congr ?_
  filter_upwards [h.ae_exists_eq_natCast (A := Ioc 0 t) measurableSet_Ioc measure_Ioc_lt_top]
    with ω ⟨k, hk⟩; simp [measureReal_def, hk]

private lemma memLp_measureReal_Ioc (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume))
    (t : ℝ≥0) (p : ℝ≥0) : MemLp (fun ω ↦ (N ω).real (Ioc 0 t)) p P := by
  have hlaw := hasLaw_measureReal_Ioc h t
  exact (IdentDistrib.mk measurable_id.aemeasurable hlaw.aemeasurable
    (by rw [Measure.map_id, hlaw.map_eq])).memLp_snd (memLp_id_map_cast_poissonMeasure (r * t) p)

/-- Exact first moment $\mathbb{E}[C_t] = r t$ for $C_t(\omega) := N(\omega)((0, t])$. -/
theorem IsPoissonRandomMeasure.integral_measureReal_Ioc
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (t : ℝ≥0) :
    ∫ ω, (N ω).real (Ioc 0 t) ∂P = (r : ℝ) * (t : ℝ) := by
  simpa [NNReal.coe_mul] using
    integral_of_hasLaw_map_cast_poissonMeasure (hasLaw_measureReal_Ioc h t)

/-- Exact second raw moment $\mathbb{E}[C_t^2] = (r t)^2 + r t$ of $C_t(\omega)$. -/
theorem IsPoissonRandomMeasure.integral_sq_measureReal_Ioc
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (t : ℝ≥0) :
    ∫ ω, ((N ω).real (Ioc 0 t)) ^ 2 ∂P = ((r : ℝ) * (t : ℝ)) ^ 2 + (r : ℝ) * (t : ℝ) := by
  simpa [NNReal.coe_mul] using
    ((hasLaw_measureReal_Ioc h t).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans
      (integral_sq_map_cast_poissonMeasure (r * t))

/-- Exact second moment $\mathbb{E}[(C_t / t)^2] = r^2 + r / t$ for $t > 0$. -/
theorem IsPoissonRandomMeasure.integral_div_sq_measureReal_Ioc
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, ((N ω).real (Ioc 0 t) / (t : ℝ)) ^ 2 ∂P = (r : ℝ) ^ 2 + (r : ℝ) / (t : ℝ) := by
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht.ne'
  simp_rw [div_pow, integral_div, h.integral_sq_measureReal_Ioc t]; field_simp

/-- **Shifted uniform integrability** of $\{C_t / t\}_{t \ge t_0}$ in $L^1(P)$ ($t_0 > 0$). -/
theorem IsPoissonRandomMeasure.uniformIntegrable_measureReal_Ioc_div
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    UniformIntegrable (fun (t : {t : ℝ≥0 // t₀ ≤ t}) ω ↦ (N ω).real (Ioc 0 t.val) / (t.val : ℝ))
      1 P := by
  let := h.isProbabilityMeasure
  let f : {t : ℝ≥0 // t₀ ≤ t} → Ω → ℝ := fun t ω ↦ (N ω).real (Ioc 0 t.val) / (t.val : ℝ)
  have hf_meas (t : {t : ℝ≥0 // t₀ ≤ t}) := measurable_measureReal_Ioc_div h.measurable t.val
  have hsq_le (t : {t : ℝ≥0 // t₀ ≤ t}) : ∫⁻ ω, ENNReal.ofReal (‖f t ω‖ ^ 2) ∂P ≤
      ENNReal.ofReal ((r : ℝ) ^ 2 + (r : ℝ) / (t₀ : ℝ)) := by
    have hsq_int : Integrable (fun ω ↦ (f t ω) ^ 2) P := by
      simpa only [f, div_pow] using (MeasureTheory.MemLp.integrable_sq
        (memLp_measureReal_Ioc h t.val 2)).div_const ((t.val : ℝ) ^ 2)
    rw [lintegral_congr (fun _ ↦ by simp : ∀ ω, ENNReal.ofReal (‖f t ω‖ ^ 2) =
        ENNReal.ofReal (f t ω ^ 2)),
      ← ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
      h.integral_div_sq_measureReal_Ioc (ht₀.trans_le t.property)]
    exact ENNReal.ofReal_le_ofReal (add_le_add_right (div_le_div_of_nonneg_left r.coe_nonneg
      (NNReal.coe_pos.mpr ht₀) (NNReal.coe_le_coe.mpr t.property)) _)
  have hsuper : Tendsto (fun x : ℝ ↦ x ^ 2 / x) atTop atTop := tendsto_id.congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [sq, mul_div_cancel_right₀ x hx.ne']
  refine ⟨TauCeti.unifIntegrable_of_lintegral_ofReal_le (Φ := fun x ↦ x ^ 2) hsuper
      (fun t ↦ (hf_meas t).aestronglyMeasurable) ENNReal.ofReal_ne_top hsq_le,
    (iSup_le (a := ↑(1 + ((r : ℝ) ^ 2 + (r : ℝ) / (t₀ : ℝ)).toNNReal))
      fun t ↦ ?_).trans_lt ENNReal.coe_lt_top⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (hf_meas t).aestronglyMeasurable]
  have hdom (ω : Ω) : ‖f t ω‖ₑ ≤ 1 + ENNReal.ofReal (‖f t ω‖ ^ 2) := by
    rw [← ofReal_norm]
    have h1 : ‖f t ω‖ ≤ 1 + ‖f t ω‖ ^ 2 := by nlinarith [sq_nonneg (‖f t ω‖ - 1)]
    exact (ENNReal.ofReal_le_ofReal h1).trans
      (by rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one])
  calc ∫⁻ ω, ‖f t ω‖ₑ ∂P ≤ ∫⁻ ω, (1 + ENNReal.ofReal (‖f t ω‖ ^ 2)) ∂P := lintegral_mono hdom
    _ = 1 + ∫⁻ ω, ENNReal.ofReal (‖f t ω‖ ^ 2) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + ENNReal.ofReal ((r : ℝ) ^ 2 + (r : ℝ) / (t₀ : ℝ)) := by gcongr; exact hsq_le t
    _ = ↑(1 + ((r : ℝ) ^ 2 + (r : ℝ) / (t₀ : ℝ)).toNNReal) := by
        rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.ofReal]

private lemma setIntegral_measureReal_Ioc_div_gt_le
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (M : ℝ) (t : {t : ℝ≥0 // 0 < t}) :
    ∫ ω in {ω | M < (N ω).real (Ioc 0 t.val) / (t.val : ℝ)},
        (N ω).real (Ioc 0 t.val) / (t.val : ℝ) ∂P ≤ (r : ℝ) := by
  let := h.isProbabilityMeasure; refine (setIntegral_le_integral
    ((memLp_one_iff_integrable.mp (memLp_measureReal_Ioc h t.val 1)).div_const _)
    (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg t.val.coe_nonneg)).trans_eq ?_
  rw [integral_div, h.integral_measureReal_Ioc t.val,
    mul_div_cancel_right₀ (r : ℝ) (NNReal.coe_ne_zero.mpr t.property.ne')]

/-- Upper bound $r$ on the tail set integrals over $\{t : \mathbb{R}_{\ge 0} \mid 0 < t\}$. -/
theorem IsPoissonRandomMeasure.bddAbove_range_setIntegral_measureReal_Ioc_div_gt
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (M : ℝ) :
    BddAbove (range fun t : {t : ℝ≥0 // 0 < t} ↦
      ∫ ω in {ω | M < (N ω).real (Ioc 0 t.val) / (t.val : ℝ)},
        (N ω).real (Ioc 0 t.val) / (t.val : ℝ) ∂P) :=
  ⟨(r : ℝ), by rintro _ ⟨t, rfl⟩; exact setIntegral_measureReal_Ioc_div_gt_le h M t⟩

private lemma setIntegral_measureReal_Ioc_div_gt_short
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ t : {t : ℝ≥0 // 0 < t}, ∫ ω in {ω | M < (N ω).real (Ioc 0 t.val) / (t.val : ℝ)},
        (N ω).real (Ioc 0 t.val) / (t.val : ℝ) ∂P = (r : ℝ) := by
  let := h.isProbabilityMeasure; have : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  let t₁ : ℝ≥0 := (M.toNNReal + 2)⁻¹; have ht₁_pos : 0 < t₁ := inv_pos.mpr (by positivity)
  have ht₁_real : (t₁ : ℝ) = (M + 2)⁻¹ := by simp [t₁, Real.coe_toNNReal M hM]
  refine ⟨⟨t₁, ht₁_pos⟩, ?_⟩; dsimp only
  let S : Set Ω := {ω | M < (N ω).real (Ioc 0 t₁) / (t₁ : ℝ)}; rw [← integral_indicator
    (measurableSet_lt measurable_const (measurable_measureReal_Ioc_div h.measurable t₁))]
  have hae : S.indicator (fun ω ↦ (N ω).real (Ioc 0 t₁) / (t₁ : ℝ)) =ᵐ[P]
      fun ω ↦ (N ω).real (Ioc 0 t₁) / (t₁ : ℝ) := by
    filter_upwards [h.ae_exists_eq_natCast (A := Ioc 0 t₁) measurableSet_Ioc measure_Ioc_lt_top]
      with ω ⟨k, hk⟩; have hval : (N ω).real (Ioc 0 t₁) = (k : ℝ) := by simp [measureReal_def, hk]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [S, hval, indicator_apply]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      exact indicator_of_mem (by rw [hval, ht₁_real, div_inv_eq_mul]; nlinarith :
        M < (N ω).real (Ioc 0 t₁) / (t₁ : ℝ)) _
  rw [integral_congr_ae hae, integral_div, h.integral_measureReal_Ioc t₁,
    mul_div_cancel_right₀ (r : ℝ) (NNReal.coe_ne_zero.mpr ht₁_pos.ne')]

/-- **Exact short-horizon tail supremum** ($M \ge 0$). -/
theorem IsPoissonRandomMeasure.iSup_setIntegral_measureReal_Ioc_div_gt
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) {M : ℝ} (hM : 0 ≤ M) :
    (⨆ t : {t : ℝ≥0 // 0 < t}, ∫ ω in {ω | M < (N ω).real (Ioc 0 t.val) / (t.val : ℝ)},
        (N ω).real (Ioc 0 t.val) / (t.val : ℝ) ∂P) = (r : ℝ) := by
  have : Nonempty {t : ℝ≥0 // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  refine le_antisymm (ciSup_le (setIntegral_measureReal_Ioc_div_gt_le h M)) ?_
  obtain ⟨t₁, ht₁⟩ := setIntegral_measureReal_Ioc_div_gt_short h hM
  exact ht₁ ▸ le_ciSup (h.bddAbove_range_setIntegral_measureReal_Ioc_div_gt M) t₁

/-- **Short-horizon failure of uniform integrability** when $r > 0$. -/
theorem IsPoissonRandomMeasure.not_uniformIntegrable_measureReal_Ioc_div
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) :
    ¬ UniformIntegrable (fun (t : {t : ℝ≥0 // 0 < t}) ω ↦ (N ω).real (Ioc 0 t.val) / (t.val : ℝ))
      1 P := by
  let := h.isProbabilityMeasure; intro hui
  obtain ⟨C, hC⟩ := hui.spec one_ne_zero ENNReal.one_ne_top
    (ENNReal.ofReal_pos.mpr (half_pos (NNReal.coe_pos.mpr hr)))
  obtain ⟨t, ht⟩ := setIntegral_measureReal_Ioc_div_gt_short h (M := (C : ℝ)) C.coe_nonneg
  let f : Ω → ℝ := fun ω ↦ (N ω).real (Ioc 0 t.val) / (t.val : ℝ)
  have hf_meas : Measurable f := measurable_measureReal_Ioc_div h.measurable t.val
  have hf_nn (ω : Ω) : 0 ≤ f ω := div_nonneg measureReal_nonneg t.val.coe_nonneg
  have hf_int : Integrable f P :=
    (memLp_one_iff_integrable.mp (memLp_measureReal_Ioc h t.val 1)).div_const _
  have hsub : {ω | (C : ℝ) < f ω} ⊆ {ω | C ≤ ‖f ω‖₊} := fun ω hω ↦ by
    exact_mod_cast hω.le.trans_eq (Real.norm_of_nonneg (hf_nn ω)).symm
  have heLp := (eLpNorm_one_eq_lintegral_eNorm (hf_meas.indicator
    (measurableSet_le measurable_const hf_meas.nnNorm)).aestronglyMeasurable).symm.trans_le (hC t)
  have hle_lint : ENNReal.ofReal (r : ℝ) ≤ ENNReal.ofReal ((r : ℝ) / 2) := by
    calc ENNReal.ofReal (r : ℝ) = ENNReal.ofReal (∫ ω in {ω | (C : ℝ) < f ω}, f ω ∂P) := by rw [ht]
      _ = ∫⁻ ω in {ω | (C : ℝ) < f ω}, ENNReal.ofReal (f ω) ∂P :=
          ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nn)
      _ = ∫⁻ ω, ‖({ω | (C : ℝ) < f ω}.indicator f ω)‖ₑ ∂P := by
          rw [← lintegral_indicator (measurableSet_lt measurable_const hf_meas)]
          refine lintegral_congr fun ω ↦ ?_
          by_cases hω : (C : ℝ) < f ω <;> simp [hω, Real.eNorm_of_nonneg (hf_nn ω)]
      _ ≤ ∫⁻ ω, ‖({ω | C ≤ ‖f ω‖₊}.indicator f ω)‖ₑ ∂P := lintegral_mono fun ω ↦ by
          by_cases hω : ω ∈ {ω | (C : ℝ) < f ω}
          · rw [indicator_of_mem hω, indicator_of_mem (hsub hω)]
          · rw [indicator_of_notMem hω]; simp
      _ ≤ ENNReal.ofReal ((r : ℝ) / 2) := heLp
  exact not_lt_of_ge hle_lint ((ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr)).mpr
    (half_lt_self (NNReal.coe_pos.mpr hr)))
end TimeChangeAndUniformIntegrability
end TauCeti.Probability
namespace ProbabilityTheory
section WeibullCavity
/-- The Weibull power-law intensity measure $\mu_d$ on $\mathbb{R}$. -/
def weibullIntensity (d : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun x ↦ ENNReal.ofReal (d * x ^ (d - 1))

/-- Defining equation for `ProbabilityTheory.weibullIntensity`. -/
theorem weibullIntensity_def (d : ℝ) : weibullIntensity d =
    (volume.restrict (Ioi (0 : ℝ))).withDensity fun x ↦ ENNReal.ofReal (d * x ^ (d - 1)) := (rfl)

/-- Set evaluation of `weibullIntensity d` on a measurable set $B \subseteq \mathbb{R}$. -/
@[grind =] theorem weibullIntensity_apply (d : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    weibullIntensity d B = ∫⁻ x in B ∩ Ioi (0 : ℝ), ENNReal.ofReal (d * x ^ (d - 1)) := by
  rw [weibullIntensity_def, withDensity_apply _ hB, Measure.restrict_restrict hB]

/-- For $d \le 0$, the Weibull intensity measure $\mu_d$ vanishes identically. -/
@[simp, grind =] theorem weibullIntensity_of_nonpos {d : ℝ} (hd : d ≤ 0) :
    weibullIntensity d = 0 := by
  ext B hB; rw [weibullIntensity_apply d hB]
  change ∫⁻ x in B ∩ Ioi (0 : ℝ), ENNReal.ofReal (d * x ^ (d - 1)) = 0
  refine (setLIntegral_congr_fun (hB.inter measurableSet_Ioi) fun x hx ↦ ?_).trans lintegral_zero
  exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hd (rpow_nonneg hx.2.le _))

/-- The Weibull intensity measure vanishes on $(-\infty, 0]$. -/
@[simp, grind =] theorem weibullIntensity_Iic_zero (d : ℝ) : weibullIntensity d (Iic 0) = 0 := by
  rw [weibullIntensity_apply d measurableSet_Iic]; simp [eq_empty_iff_forall_notMem.mpr fun x
    (hx : x ∈ Iic (0 : ℝ) ∩ Ioi 0) ↦ not_lt_of_ge (mem_Iic.mp hx.1) (mem_Ioi.mp hx.2)]

/-- For $d > 0$ and $0 \le a \le b$, $\mu_d((a, b]) = b^d - a^d$. -/
theorem weibullIntensity_Ioc {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b) :
    weibullIntensity d (Ioc a b) = ENNReal.ofReal (b ^ d - a ^ d) := by
  rw [weibullIntensity_apply d measurableSet_Ioc,
    inter_eq_left.mpr fun x (hx : x ∈ Ioc a b) ↦ ha.trans_lt hx.1]
  have hint : IntervalIntegrable (fun x : ℝ ↦ d * x ^ (d - 1)) volume a b := by
    simpa only [mul_comm d] using (intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b)
      (r := d - 1) (by linarith)).const_mul d
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun x : ℝ ↦ d * x ^ (d - 1) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun x hx ↦
      mul_nonneg hd.le (rpow_nonneg (ha.trans hx.1.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint) hnn,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, mul_div_cancel₀ _ hd.ne']

/-- The Weibull intensity measure is locally finite on $\mathbb{R}$ for every $d \in \mathbb{R}$. -/
instance instIsLocallyFiniteMeasureWeibullIntensity (d : ℝ) :
    IsLocallyFiniteMeasure (weibullIntensity d) := by
  rcases le_or_gt d 0 with hd | hd
  · rw [weibullIntensity_of_nonpos hd]; infer_instance
  · refine ⟨fun x ↦ ⟨Ioo (x - 1) (max 0 x + 1), Ioo_mem_nhds (by linarith)
      (lt_of_le_of_lt (le_max_right 0 x) (lt_add_one _)), ?_⟩⟩
    refine (measure_mono (s := Ioo (x - 1) (max 0 x + 1)) (t := Iic 0 ∪ Ioc 0 (max 0 x + 1))
      fun y hy ↦ (le_or_gt y 0).imp id fun hy0 ↦ ⟨hy0, hy.2.le⟩).trans_lt
      ((measure_union_le _ _).trans_lt ?_)
    rw [weibullIntensity_Iic_zero, zero_add, weibullIntensity_Ioc hd le_rfl (by positivity)]
    exact ENNReal.ofReal_lt_top

/-- The Weibull intensity measure is $\sigma$-finite for every $d \in \mathbb{R}$. -/
instance instSigmaFiniteWeibullIntensity (d : ℝ) : SigmaFinite (weibullIntensity d) := inferInstance

/-- The Weibull intensity measure is atomless (`NullSingletonClass`) for all $d \in \mathbb{R}$. -/
instance instNullSingletonClassWeibullIntensity (d : ℝ) :
    NullSingletonClass (weibullIntensity d) := ⟨fun x ↦ by
  rw [weibullIntensity_apply d (measurableSet_singleton x)]
  simp [Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left Real.volume_singleton)]⟩

/-- Pushforward of $\mathrm{Leb}|_{(0, \infty)}$ along $s \mapsto s^{1 / d}$ ($d > 0$). -/
theorem map_rpow_restrict_Ioi_eq_weibullIntensity {d : ℝ} (hd : 0 < d) :
    (volume.restrict (Ioi (0 : ℝ))).map (fun s : ℝ ↦ s ^ (1 / d)) = weibullIntensity d := by
  let μ := (volume.restrict (Ioi (0 : ℝ))).map (fun s : ℝ ↦ s ^ (1 / d))
  have hmeas : Measurable (fun s : ℝ ↦ s ^ (1 / d)) := by fun_prop
  have hle_iff {s b : ℝ} (hs : 0 < s) (hb : 0 < b) : s ^ (1 / d) ≤ b ↔ s ≤ b ^ d :=
    ⟨fun h ↦ by
      have h1 := rpow_le_rpow (rpow_nonneg hs.le _) h hd.le
      rwa [← rpow_mul hs.le, one_div_mul_cancel hd.ne', rpow_one] at h1, fun h ↦ by
      have h1 := rpow_le_rpow hs.le h (one_div_pos.mpr hd).le
      rwa [← rpow_mul hb.le, mul_one_div_cancel hd.ne', rpow_one] at h1⟩
  have hlt_iff {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) : a < s ^ (1 / d) ↔ a ^ d < s :=
    ⟨fun h ↦ ha.eq_or_lt.elim (fun ha0 ↦ by rw [← ha0, zero_rpow hd.ne']; exact hs) fun ha_pos ↦ by
      have h1 := rpow_lt_rpow ha_pos.le h hd
      rwa [← rpow_mul hs.le, one_div_mul_cancel hd.ne', rpow_one] at h1, fun h ↦ by
      have h1 := rpow_lt_rpow (rpow_nonneg ha d) h (one_div_pos.mpr hd)
      rwa [← rpow_mul ha, mul_one_div_cancel hd.ne', rpow_one] at h1⟩
  have : IsLocallyFiniteMeasure μ := ⟨fun x ↦ ⟨Iio (max 0 x + 1), Iio_mem_nhds
    (lt_of_le_of_lt (le_max_right 0 x) (lt_add_one _)), by
    rw [Measure.map_apply hmeas measurableSet_Iio, Measure.restrict_apply (hmeas measurableSet_Iio)]
    have hsub : (fun s : ℝ ↦ s ^ (1 / d)) ⁻¹' Iio (max 0 x + 1) ∩ Ioi 0 ⊆
        Ioc 0 ((max 0 x + 1) ^ d) := fun _ ⟨hs, hs0⟩ ↦ ⟨hs0, (hle_iff hs0 (by positivity)).mp hs.le⟩
    exact (measure_mono hsub).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)⟩⟩
  refine Measure.ext_of_Ioc μ (weibullIntensity d) fun a b hab ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Ioc, Measure.restrict_apply (hmeas measurableSet_Ioc)]
  rcases le_or_gt b 0 with hb0 | hb0
  · rw [(eq_empty_iff_forall_notMem.mpr fun _ ⟨hs, hs0⟩ ↦
      not_le_of_gt (rpow_pos_of_pos hs0 _) (hs.2.trans hb0) :
        (fun s : ℝ ↦ s ^ (1 / d)) ⁻¹' Ioc a b ∩ Ioi 0 = ∅), measure_empty,
      measure_mono_null (s := Ioc a b) (t := Iic 0) (fun _ hx ↦ hx.2.trans hb0)
        (weibullIntensity_Iic_zero d)]
  · have hset : (fun s : ℝ ↦ s ^ (1 / d)) ⁻¹' Ioc a b ∩ Ioi 0 = Ioc (max 0 a ^ d) (b ^ d) := by
      ext s; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioi]
      exact ⟨fun ⟨⟨has, hsb⟩, hs0⟩ ↦ ⟨(hlt_iff hs0 (le_max_left 0 a)).mp
          (max_lt (rpow_pos_of_pos hs0 _) has), (hle_iff hs0 hb0).mp hsb⟩,
        fun ⟨has, hsb⟩ ↦ let hs0 := (rpow_nonneg (le_max_left 0 a) d).trans_lt has
          ⟨⟨(le_max_right 0 a).trans_lt ((hlt_iff hs0 (le_max_left 0 a)).mpr has),
            (hle_iff hs0 hb0).mpr hsb⟩, hs0⟩⟩
    have hsub_a : Ioc a (max 0 a) ⊆ Iic 0 := fun u ⟨hu1, hu2⟩ ↦
      (le_max_iff.mp hu2).elim id fun hua ↦ (lt_irrefl u (hua.trans_lt hu1)).elim
    rw [hset, Real.volume_Ioc, (Ioc_union_Ioc_eq_Ioc (le_max_right 0 a)
        (max_le hb0.le hab.le)).symm, measure_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc, measure_mono_null hsub_a (weibullIntensity_Iic_zero d), zero_add,
      weibullIntensity_Ioc hd (le_max_left 0 a) (max_le hb0.le hab.le)]

/-- Pushforward of `nnvolume` along $s \mapsto (s : \mathbb{R})^{1 / d}$ ($d > 0$) gives $\mu_d$. -/
theorem map_rpow_nnvolume_eq_weibullIntensity {d : ℝ} (hd : 0 < d) :
    nnvolume.map (fun s : ℝ≥0 ↦ (s : ℝ) ^ (1 / d)) = weibullIntensity d := by
  rw [show (fun s : ℝ≥0 ↦ (s : ℝ) ^ (1 / d)) = (fun x : ℝ ↦ x ^ (1 / d)) ∘ NNReal.toReal from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_coe_nnvolume,
    ← restrict_Ioi_eq_restrict_Ici, map_rpow_restrict_Ioi_eq_weibullIntensity hd]
end WeibullCavity
end ProbabilityTheory
namespace TauCeti.Probability
/-- Pushing a unit-rate Poisson random measure forward along $s \mapsto s^{1 / d}$ ($d > 0$). -/
theorem IsPoissonRandomMeasure.map_rpow_weibullIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₀ : Ω → Measure ℝ≥0} {d : ℝ} (hd : 0 < d)
    (hN₀ : IsPoissonRandomMeasure P N₀ nnvolume) :
    IsPoissonRandomMeasure P (fun ω ↦ (N₀ ω).map (fun s : ℝ≥0 ↦ (s : ℝ) ^ (1 / d)))
      (weibullIntensity d) := map_rpow_nnvolume_eq_weibullIntensity hd ▸
    hN₀.map (by fun_prop : Measurable fun s : ℝ≥0 ↦ (s : ℝ) ^ (1 / d))
end TauCeti.Probability
namespace ProbabilityTheory
section MarkedSurvivalAndCavity
/-- Marked arrival sublevel region $A_x \subseteq \mathbb{R} \times \mathbb{R}$. -/
def markedArrivalSublevel (x : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 - p.2 ≤ x}

/-- Defining equation for `ProbabilityTheory.markedArrivalSublevel`. -/
theorem markedArrivalSublevel_def (x : ℝ) :
    markedArrivalSublevel x = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 - p.2 ≤ x} := (rfl)

/-- Membership characterization for `ProbabilityTheory.markedArrivalSublevel`. -/
@[simp, grind =] theorem mem_markedArrivalSublevel_iff {x : ℝ} {p : ℝ × ℝ} :
    p ∈ markedArrivalSublevel x ↔ 0 < p.1 ∧ p.1 - p.2 ≤ x := Iff.rfl

/-- Borel measurability of $A_x \subseteq \mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_markedArrivalSublevel (x : ℝ) : MeasurableSet (markedArrivalSublevel x) := by
  rw [markedArrivalSublevel_def]
  exact (measurableSet_lt (by fun_prop : Measurable fun _ : ℝ × ℝ ↦ (0 : ℝ)) measurable_fst).inter
    (measurableSet_le (measurable_fst.sub measurable_snd) (by fun_prop : Measurable fun _ ↦ x))

/-- Monotonicity of $x \mapsto A_x$ under set inclusion. -/
theorem markedArrivalSublevel_mono {x y : ℝ} (hxy : x ≤ y) :
    markedArrivalSublevel x ⊆ markedArrivalSublevel y := fun _ hp ↦ ⟨hp.1, hp.2.trans hxy⟩

/-- The marked arrival infimum $\mathfrak{m}(\Gamma) \in [-\infty, \infty]$ in `EReal`. -/
def markedArrivalInfimum (Γ : Measure (ℝ × ℝ)) : EReal :=
  sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | Γ (markedArrivalSublevel x) ≠ 0})

/-- Defining equation for `ProbabilityTheory.markedArrivalInfimum`. -/
theorem markedArrivalInfimum_def (Γ : Measure (ℝ × ℝ)) : markedArrivalInfimum Γ =
    sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | Γ (markedArrivalSublevel x) ≠ 0}) := (rfl)

/-- The marked arrival infimum of the zero measure is $\top$. -/
@[simp, grind =] theorem markedArrivalInfimum_zero : markedArrivalInfimum 0 = ⊤ := by
  simp [markedArrivalInfimum_def]

private lemma coe_le_markedArrivalInfimum_of_eq_zero {Γ : Measure (ℝ × ℝ)} {u : ℝ}
    (hu : Γ (markedArrivalSublevel u) = 0) : (u : EReal) ≤ markedArrivalInfimum Γ := by
  rw [markedArrivalInfimum_def]; refine le_sInf ?_; rintro _ ⟨y, hy, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hlt ↦
    hy (measure_mono_null (markedArrivalSublevel_mono hlt.le) hu))

/-- Giry measurability of $\Gamma \mapsto \mathfrak{m}(\Gamma)$. -/
@[fun_prop] theorem measurable_markedArrivalInfimum : Measurable markedArrivalInfimum := by
  have hrat (Γ : Measure (ℝ × ℝ)) (b : EReal) : markedArrivalInfimum Γ < b ↔
      ∃ q : ℚ, ((q : ℝ) : EReal) < b ∧ Γ (markedArrivalSublevel (q : ℝ)) ≠ 0 := by
    rw [markedArrivalInfimum_def, sInf_lt_iff]
    refine ⟨?_, fun ⟨q, hqb, hq⟩ ↦ ⟨((q : ℝ) : EReal), ⟨q, hq, rfl⟩, hqb⟩⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, hxb⟩; induction b using EReal.rec with
    | bot => exact (not_lt_bot hxb).elim
    | top =>
      obtain ⟨q, hxq⟩ := exists_rat_gt x
      exact ⟨q, EReal.coe_lt_top _,
        fun h0 ↦ hx (measure_mono_null (markedArrivalSublevel_mono hxq.le) h0)⟩
    | coe b =>
      obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hxb)
      exact ⟨q, EReal.coe_lt_coe_iff.mpr hqb,
        fun h0 ↦ hx (measure_mono_null (markedArrivalSublevel_mono hxq.le) h0)⟩
  refine measurable_of_Iio fun b ↦ ?_; have heq : markedArrivalInfimum ⁻¹' Iio b =
      ⋃ q : ℚ, {Γ : Measure (ℝ × ℝ) | ((q : ℝ) : EReal) < b} ∩
        {Γ : Measure (ℝ × ℝ) | Γ (markedArrivalSublevel (q : ℝ)) ≠ 0} := by
    ext Γ; simp only [mem_preimage, mem_Iio, hrat, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  rw [heq]; exact MeasurableSet.iUnion fun _ ↦ (MeasurableSet.const _).inter
    ((measurableSet_eq_fun (Measure.measurable_coe (measurableSet_markedArrivalSublevel _))
      measurable_const).compl)

/-- Tonelli identity $(\mu_d \otimes \nu)(A_x) = \int \max(0, x + z)^d\,\nu(dz)$ ($d > 0$). -/
theorem weibullIntensity_prod_markedArrivalSublevel {d : ℝ} (hd : 0 < d) (ν : Measure ℝ)
    [SigmaFinite ν] (x : ℝ) : (weibullIntensity d).prod ν (markedArrivalSublevel x) =
      ∫⁻ z, ENNReal.ofReal (max 0 (x + z) ^ d) ∂ν := by
  rw [Measure.prod_apply_symm (measurableSet_markedArrivalSublevel x)]
  refine lintegral_congr fun z ↦ ?_
  have hslice : (fun ξ : ℝ ↦ (ξ, z)) ⁻¹' markedArrivalSublevel x = Ioc 0 (max 0 (x + z)) := by
    ext ξ; simp only [mem_preimage, mem_markedArrivalSublevel_iff, mem_Ioc]
    exact ⟨fun ⟨h0, hle⟩ ↦ ⟨h0, (by linarith : ξ ≤ x + z).trans (le_max_right 0 (x + z))⟩,
      fun ⟨h0, hle⟩ ↦ ⟨h0, (le_total 0 (x + z)).elim
        (fun hxz ↦ by rw [max_eq_right hxz] at hle; linarith)
        fun hxz ↦ (not_le_of_gt h0 (by rwa [max_eq_left hxz] at hle)).elim⟩⟩
  rw [hslice, weibullIntensity_Ioc hd le_rfl (le_max_left 0 (x + z)), zero_rpow hd.ne', sub_zero]

private lemma lintegral_max_rpow_eq_cavityLIntegral {d : ℝ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (x : ℝ) : ∫⁻ z, ENNReal.ofReal (max 0 (x + z) ^ d) ∂ν =
      cavityLIntegral d (fun y ↦ ν.real (Ioi y)) x := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul ν
    (Eventually.of_forall fun z ↦ le_max_left 0 (x + z)) (by fun_prop) hd]
  have hshift : ∫⁻ t in Ioi (0 : ℝ), ν {z | t < max 0 (x + z)} * ENNReal.ofReal (t ^ (d - 1)) =
      ∫⁻ y in Ioi (-x), ν {z | x + y < max 0 (x + z)} * ENNReal.ofReal ((x + y) ^ (d - 1)) := by
    have hmeas_g : Measurable (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun u ↦ ν {z | u < max 0 (x + z)} * ENNReal.ofReal (u ^ (d - 1))) t) :=
      ((Antitone.measurable fun _ _ ht ↦ measure_mono fun _ hz ↦
        lt_of_le_of_lt ht hz).mul (by fun_prop)).indicator measurableSet_Ioi
    rw [← lintegral_indicator measurableSet_Ioi,
      ← (measurePreserving_add_left volume x).lintegral_comp hmeas_g]
    have hcomp : (fun y : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun u ↦ ν {z | u < max 0 (x + z)} * ENNReal.ofReal (u ^ (d - 1))) (x + y)) =
          (Ioi (-x)).indicator (fun y ↦ ν {z | x + y < max 0 (x + z)} *
            ENNReal.ofReal ((x + y) ^ (d - 1))) := by
      ext y; by_cases hy : -x < y
      · rw [indicator_of_mem (mem_Ioi.mpr (by linarith)), indicator_of_mem (mem_Ioi.mpr hy)]
      · rw [indicator_of_notMem (by simpa using (by linarith : ¬ 0 < x + y)),
          indicator_of_notMem (by simpa using hy)]
    rw [hcomp, lintegral_indicator measurableSet_Ioi]
  have hmeas_y : Measurable (fun y : ℝ ↦
      ν {z | x + y < max 0 (x + z)} * ENNReal.ofReal ((x + y) ^ (d - 1))) :=
    (Antitone.measurable fun y₁ y₂ hy ↦ measure_mono fun _ hz ↦
      lt_of_le_of_lt (by linarith : x + y₁ ≤ x + y₂) hz).mul (by fun_prop)
  rw [hshift, ← lintegral_const_mul _ hmeas_y, cavityLIntegral_apply]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy_pos : 0 < x + y := by linarith [mem_Ioi.mp hy]
  have hset : {z : ℝ | x + y < max 0 (x + z)} = Ioi y := by
    ext z; simp only [mem_ofPred_eq, mem_Ioi, lt_max_iff]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ (lt_irrefl (0 : ℝ) (hy_pos.trans h0)).elim)
      (fun hxz ↦ by linarith), fun hzy ↦ Or.inr (by linarith)⟩
  rw [hset, ← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg,
    ← ENNReal.ofReal_mul hd.le]; congr 1; ring

/-- Cavalieri layer-cake identity $(\mu_d \otimes \nu)(A_x) = I_d(f_\nu)(x)$. -/
theorem weibullIntensity_prod_markedArrivalSublevel_eq_cavityLIntegral {d : ℝ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    (weibullIntensity d).prod ν (markedArrivalSublevel x) =
      cavityLIntegral d (fun y ↦ ν.real (Ioi y)) x :=
  (weibullIntensity_prod_markedArrivalSublevel hd ν x).trans
    (lintegral_max_rpow_eq_cavityLIntegral hd ν x)

/-- Finiteness of $I_d(f_\nu)(x)$ is independent of $x \in \mathbb{R}$ when $d > 0$. -/
theorem cavityLIntegral_survival_lt_top_iff {d : ℝ} (hd : 0 < d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (x x₀ : ℝ) : cavityLIntegral d (fun y ↦ ν.real (Ioi y)) x < ∞ ↔
      cavityLIntegral d (fun y ↦ ν.real (Ioi y)) x₀ < ∞ := by
  have hle (a b : ℝ) (hfin : cavityLIntegral d (fun y ↦ ν.real (Ioi y)) b < ∞) :
      cavityLIntegral d (fun y ↦ ν.real (Ioi y)) a < ∞ := by
    rw [← lintegral_max_rpow_eq_cavityLIntegral hd ν] at hfin ⊢
    have hpt (z : ℝ) : ENNReal.ofReal (max 0 (a + z) ^ d) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d * |a - b| ^ d) +
          ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal (max 0 (b + z) ^ d) := by
      have h1 : max 0 (a + z) ≤ 2 * max (|a - b|) (max 0 (b + z)) := max_le (by positivity) (by
        linarith [le_max_left (|a - b|) (max 0 (b + z)),
          le_max_right (|a - b|) (max 0 (b + z)), le_abs_self (a - b), le_max_right 0 (b + z)])
      have hpow : max 0 (a + z) ^ d ≤ (2 : ℝ) ^ d * max (|a - b|) (max 0 (b + z)) ^ d :=
        (rpow_le_rpow (le_max_left 0 _) h1 hd.le).trans_eq (mul_rpow zero_le_two (by positivity))
      rcases le_total (|a - b|) (max 0 (b + z)) with hcmp | hcmp
      · rw [max_eq_right hcmp] at hpow; exact (ENNReal.ofReal_le_ofReal hpow).trans
          ((ENNReal.ofReal_mul (by positivity)).trans_le le_add_self)
      · rw [max_eq_left hcmp] at hpow; exact (ENNReal.ofReal_le_ofReal hpow).trans le_self_add
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin⟩
  exact ⟨hle x₀ x, hle x x₀⟩
section MarkedPoisson
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (ℝ × ℝ)}
  {d : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
private lemma exists_nat_measureReal_Ioi_neg_pos : ∃ n : ℕ, 0 < ν.real (Ioi (-(n : ℝ))) := by
  by_contra hall0; have h0 : ν (⋃ n : ℕ, Ioi (-(n : ℝ))) = 0 := measure_iUnion_null fun n ↦ by
    by_contra hne; exact hall0 ⟨n, ENNReal.toReal_pos hne (measure_ne_top _ _)⟩
  have hcov : ⋃ n : ℕ, Ioi (-(n : ℝ)) = (univ : Set ℝ) := by
    ext z; simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (-z); exact ⟨n, by linarith⟩
  rw [hcov, measure_univ] at h0; exact one_ne_zero h0

private lemma voidProb_markedArrivalSublevel_eq_expNeg (hd : 0 < d)
    (hM : IsPoissonRandomMeasure P M ((weibullIntensity d).prod ν)) (x : ℝ) :
    P {ω | M ω (markedArrivalSublevel x) = 0} =
      (ENNReal.expNeg (cavityLIntegral d (fun y ↦ ν.real (Ioi y)) x) : ℝ≥0∞) := by
  have hv := hM.voidProb_eq (measurableSet_markedArrivalSublevel x)
  rwa [Measure.voidProb_def, weibullIntensity_prod_markedArrivalSublevel_eq_cavityLIntegral hd ν x]
    at hv

/-- Extended-valued marked survival void formula $P(M(A_x) = 0) = (\mathcal{T}_d f_\nu)(x)$. -/
theorem voidProb_markedArrivalSublevel_eq_ofReal_cavityOp (hd : 0 < d)
    (hM : IsPoissonRandomMeasure P M ((weibullIntensity d).prod ν)) (x : ℝ) :
    P {ω | M ω (markedArrivalSublevel x) = 0} =
      ENNReal.ofReal (cavityOp d (fun y ↦ ν.real (Ioi y)) x) := by
  rw [voidProb_markedArrivalSublevel_eq_expNeg hd hM x, cavityOp_apply]
  induction cavityLIntegral d (fun y ↦ ν.real (Ioi y)) x using ENNReal.recTopCoe with
  | top => simp
  | coe a => simp [ENNReal.expNeg_coe, ENNReal.ofReal]

/-- Real-valued marked survival void formula $P(\{M(A_x) = 0\}) = (\mathcal{T}_d f_\nu)(x)$. -/
theorem measureReal_void_markedArrivalSublevel_eq_cavityOp (hd : 0 < d)
    (hM : IsPoissonRandomMeasure P M ((weibullIntensity d).prod ν)) (x : ℝ) :
    P.real {ω | M ω (markedArrivalSublevel x) = 0} = cavityOp d (fun y ↦ ν.real (Ioi y)) x := by
  rw [measureReal_def, voidProb_markedArrivalSublevel_eq_ofReal_cavityOp hd hM x,
    ENNReal.toReal_ofReal (cavityOp_mem_Icc d _ x).1]

/-- **Infinite-cavity dichotomy** when $I_d(f_\nu)(0) = \infty$. -/
theorem ae_markedArrivalInfimum_eq_bot_of_cavityLIntegral_eq_top (hd : 0 < d)
    (hM : IsPoissonRandomMeasure P M ((weibullIntensity d).prod ν))
    (htop : cavityLIntegral d (fun y ↦ ν.real (Ioi y)) 0 = ∞) :
    (∀ x : ℝ, cavityLIntegral d (fun y ↦ ν.real (Ioi y)) x = ∞) ∧
      ∀ᵐ ω ∂P, markedArrivalInfimum (M ω) = ⊥ := by
  let := hM.isProbabilityMeasure
  have hall (x : ℝ) : cavityLIntegral d (fun y ↦ ν.real (Ioi y)) x = ∞ := by
    by_contra hx
    exact ((cavityLIntegral_survival_lt_top_iff hd ν x 0).mp (lt_top_iff_ne_top.mpr hx)).ne htop
  refine ⟨hall, ?_⟩; have hne (m : ℕ) : ∀ᵐ ω ∂P, M ω (markedArrivalSublevel (-(m : ℝ))) ≠ 0 := by
    rw [ae_iff]; have hset : {ω | ¬M ω (markedArrivalSublevel (-(m : ℝ))) ≠ 0} =
        {ω | M ω (markedArrivalSublevel (-(m : ℝ))) = 0} := by ext ω; simp
    rw [hset, voidProb_markedArrivalSublevel_eq_ofReal_cavityOp hd hM, cavityOp_apply,
      ite_eq_left (hall _), ENNReal.ofReal_zero]
  filter_upwards [ae_all_iff.mpr hne] with ω hω
  rw [markedArrivalInfimum_def, eq_bot_iff, _root_.sInf_le_iff]; intro b hb
  induction b using EReal.rec with
  | bot => exact le_rfl
  | top => exact (not_lt_of_ge (hb ⟨(0 : ℝ), by simpa using hω 0, rfl⟩) (EReal.coe_lt_top 0)).elim
  | coe b =>
    obtain ⟨m, hm⟩ := exists_nat_gt (-b)
    exact (not_lt_of_ge (hb ⟨-(m : ℝ), hω m, rfl⟩) (EReal.coe_lt_coe_iff.mpr (by linarith))).elim

private lemma ae_markedArrivalInfimum_lt_top (hd : 0 < d)
    (hM : IsPoissonRandomMeasure P M ((weibullIntensity d).prod ν)) :
    ∀ᵐ ω ∂P, markedArrivalInfimum (M ω) < ⊤ := by
  let := hM.isProbabilityMeasure; obtain ⟨R, hR_pos⟩ := exists_nat_measureReal_Ioi_neg_pos (ν := ν)
  have hR : ν (Ici (-(R : ℝ))) ≠ 0 := fun h0 ↦
    hR_pos.ne' (by simp [measureReal_def, measure_mono_null Ioi_subset_Ici_self h0])
  have hlim_top : Tendsto (fun m : ℕ ↦ cavityLIntegral d (fun y ↦ ν.real (Ioi y)) (m : ℝ))
      atTop (𝓝 ∞) := by
    have h1 := (tendsto_rpow_atTop hd).comp
      (tendsto_atTop_add_const_right atTop (-(R : ℝ)) tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((m : ℝ) - R) ^ d) * ν (Ici (-(R : ℝ))))
        atTop (𝓝 ∞) := by
      simpa [sub_eq_add_neg, ENNReal.top_mul hR] using ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal_atTop.comp h1) (Or.inr (measure_ne_top ν (Ici (-(R : ℝ)))))
    refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun B ↦ ?_
    filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.mp h2 B, eventually_gt_atTop R] with m hB hm
    rw [← lintegral_max_rpow_eq_cavityLIntegral hd ν]
    refine hB.trans_le ((setLIntegral_const _ _).symm.trans_le
      ((setLIntegral_mono' measurableSet_Ici fun z hz ↦ ?_).trans (setLIntegral_le_lintegral _ _)))
    have hle_z : (m : ℝ) - R ≤ max 0 ((m : ℝ) + z) :=
      (by linarith [mem_Ici.mp hz] : (m : ℝ) - R ≤ (m : ℝ) + z).trans (le_max_right 0 _)
    exact ENNReal.ofReal_le_ofReal
      (rpow_le_rpow (by linarith [show (R : ℝ) < m from Nat.cast_lt.mpr hm]) hle_z hd.le)
  have hvoid_zero : Tendsto (fun m : ℕ ↦ P {ω | M ω (markedArrivalSublevel (m : ℝ)) = 0})
      atTop (𝓝 0) := by
    simp_rw [voidProb_markedArrivalSublevel_eq_expNeg hd hM]
    simpa only [Function.comp_def, ENNReal.expNeg_top, ENNReal.coe_zero] using
      ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto).comp hlim_top
  have hnull_top : P {ω | markedArrivalInfimum (M ω) = ⊤} = 0 := by
    refine le_antisymm (ge_of_tendsto hvoid_zero <| Eventually.of_forall fun m ↦
      measure_mono fun ω hω ↦ ?_) bot_le
    by_contra hne; have hsInf : markedArrivalInfimum (M ω) ≤ ((m : ℝ) : EReal) := by
      rw [markedArrivalInfimum_def]; exact sInf_le ⟨m, hne, rfl⟩
    rw [hω] at hsInf; exact not_lt_of_ge hsInf (EReal.coe_lt_top _)
  rw [ae_iff]; simpa [lt_top_iff_ne_top] using hnull_top

/-- **Finite-cavity dichotomy** and tail identity when $I_d(f_\nu)(0) < \infty$. -/
theorem ae_markedArrivalInfimum_lt_top_and_tail_of_cavityLIntegral_lt_top (hd : 0 < d)
    (hM : IsPoissonRandomMeasure P M ((weibullIntensity d).prod ν))
    (hfin0 : cavityLIntegral d (fun y ↦ ν.real (Ioi y)) 0 < ∞) :
    (∀ x : ℝ, cavityLIntegral d (fun y ↦ ν.real (Ioi y)) x < ∞) ∧
      (∀ᵐ ω ∂P, ⊥ < markedArrivalInfimum (M ω) ∧ markedArrivalInfimum (M ω) < ⊤) ∧
      ∀ x : ℝ, P.real {ω | (x : EReal) < markedArrivalInfimum (M ω)} =
        cavityOp d (fun y ↦ ν.real (Ioi y)) x := by
  let := hM.isProbabilityMeasure
  have hall (x : ℝ) : cavityLIntegral d (fun y ↦ ν.real (Ioi y)) x < ∞ :=
    (cavityLIntegral_survival_lt_top_iff hd ν x 0).mpr hfin0
  have hfin_int : ∫⁻ z, ENNReal.ofReal (max 0 z ^ d) ∂ν ≠ ∞ := by
    have h0 := lintegral_max_rpow_eq_cavityLIntegral hd ν 0
    simp only [zero_add] at h0; exact (h0.trans_lt hfin0).ne
  have hbot : ∀ᵐ ω ∂P, ⊥ < markedArrivalInfimum (M ω) := by
    have htend : Tendsto (fun m : ℕ ↦ cavityLIntegral d (fun y ↦ ν.real (Ioi y)) (-(m : ℝ)))
        atTop (𝓝 0) := by
      simp_rw [← lintegral_max_rpow_eq_cavityLIntegral hd ν]; rw [(lintegral_zero (μ := ν)).symm]
      refine tendsto_lintegral_of_dominated_convergence (fun z ↦ ENNReal.ofReal (max 0 z ^ d))
        (fun _ ↦ by fun_prop) (fun m ↦ Eventually.of_forall fun z ↦ ENNReal.ofReal_le_ofReal
          (rpow_le_rpow (le_max_left 0 _) (max_le_max le_rfl
            (by linarith [Nat.cast_nonneg (α := ℝ) m])) hd.le))
        hfin_int (Eventually.of_forall fun z ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt z
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
      rw [max_eq_left (by linarith [show (N : ℝ) ≤ m from Nat.cast_le.mpr hm]),
        zero_rpow hd.ne', ENNReal.ofReal_zero]
    have hvoid_tend : Tendsto (fun m : ℕ ↦ P {ω | M ω (markedArrivalSublevel (-(m : ℝ))) = 0})
        atTop (𝓝 1) := by
      simp_rw [voidProb_markedArrivalSublevel_eq_expNeg hd hM]
      simpa only [Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using
        ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto).comp htend
    have hunion_eq : P (⋃ m : ℕ, {ω | M ω (markedArrivalSublevel (-(m : ℝ))) = 0}) = 1 :=
      tendsto_nhds_unique (tendsto_measure_iUnion_atTop fun _ _ hm _ hω ↦
        measure_mono_null (markedArrivalSublevel_mono (neg_le_neg (Nat.cast_le.mpr hm))) hω)
        hvoid_tend
    have hae_union : ∀ᵐ ω ∂P, ∃ m : ℕ, M ω (markedArrivalSublevel (-(m : ℝ))) = 0 := by
      rw [ae_iff]; refine measure_mono_null (fun _ hω ↦ by simpa using hω)
        ((prob_compl_eq_zero_iff (MeasurableSet.iUnion fun _ ↦ measurableSet_eq_fun
          ((Measure.measurable_coe (measurableSet_markedArrivalSublevel _)).comp hM.measurable)
          measurable_const)).mpr hunion_eq)
    filter_upwards [hae_union] with ω ⟨m, hm⟩
    exact (EReal.bot_lt_coe (-(m : ℝ))).trans_le (coe_le_markedArrivalInfimum_of_eq_zero hm)
  refine ⟨hall, hbot.and (ae_markedArrivalInfimum_lt_top hd hM), fun x ↦ ?_⟩
  have hae_nat (k : ℕ) : ∀ᵐ ω ∂P, ∃ n : ℕ, M ω (markedArrivalSublevel (x + 1 / (k + 1 : ℝ))) = n :=
    hM.ae_exists_eq_natCast (measurableSet_markedArrivalSublevel _)
      (by rw [weibullIntensity_prod_markedArrivalSublevel_eq_cavityLIntegral hd ν]; exact hall _)
  have hae_eq : {ω | (x : EReal) < markedArrivalInfimum (M ω)} =ᵐ[P]
      {ω | M ω (markedArrivalSublevel x) = 0} := by
    filter_upwards [ae_all_iff.mpr hae_nat] with ω hω; refine ⟨fun hlt ↦ ?_, fun h0 ↦ ?_⟩
    · by_contra hne; have hsInf : markedArrivalInfimum (M ω) ≤ (x : EReal) := by
        rw [markedArrivalInfimum_def]; exact sInf_le ⟨x, hne, rfl⟩
      exact not_le_of_gt hlt hsInf
    · have hinter : (⋂ k : ℕ, markedArrivalSublevel (x + 1 / (k + 1 : ℝ))) =
          markedArrivalSublevel x := by
        ext p; simp only [mem_iInter, mem_markedArrivalSublevel_iff]
        refine ⟨fun hp ↦ ⟨(hp 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩,
          fun hp k ↦ ⟨hp.1, hp.2.trans (le_add_of_nonneg_right (by positivity))⟩⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; exact (hp k).2.trans (by linarith)
      have hanti : Antitone fun k : ℕ ↦ markedArrivalSublevel (x + 1 / (k + 1 : ℝ)) :=
        fun _ _ hk ↦ markedArrivalSublevel_mono (add_le_add_right (one_div_le_one_div_of_le
          (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) x)
      have hfin0_ω : M ω (markedArrivalSublevel (x + 1 / ((0 : ℕ) + 1 : ℝ))) ≠ ∞ := by
        obtain ⟨n, hn⟩ := hω 0; rw [hn]; exact ENNReal.natCast_ne_top n
      have htend_ω := tendsto_measure_iInter_atTop
        (fun _ ↦ (measurableSet_markedArrivalSublevel _).nullMeasurableSet) hanti ⟨0, hfin0_ω⟩
      rw [hinter, h0] at htend_ω
      obtain ⟨k, hk⟩ := (htend_ω.eventually (gt_mem_nhds zero_lt_one)).exists
      obtain ⟨n, hn⟩ := hω k; rw [Function.comp_apply, hn] at hk
      have hn0 : n = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hk)
      exact (EReal.coe_lt_coe_iff.mpr
        (lt_add_of_pos_right x (by positivity : 0 < 1 / (k + 1 : ℝ)))).trans_le
        (coe_le_markedArrivalInfimum_of_eq_zero (by rw [hn, hn0, Nat.cast_zero]))
  rw [measureReal_congr hae_eq, measureReal_void_markedArrivalSublevel_eq_cavityOp hd hM x]

/-- **Weibull–cavity fixed-point and minimum RDE equivalence** ($d > 0$). -/
theorem weibull_cavity_tfae (hd : 0 < d)
    (hM : IsPoissonRandomMeasure P M ((weibullIntensity d).prod ν)) :
    [IsCavitySolution d (fun y ↦ ν.real (Ioi y)),
      ∀ x : ℝ, P.real {ω | M ω (markedArrivalSublevel x) = 0} = ν.real (Ioi x),
      (∀ᵐ ω ∂P, ⊥ < markedArrivalInfimum (M ω) ∧ markedArrivalInfimum (M ω) < ⊤) ∧
        P.map (fun ω ↦ (markedArrivalInfimum (M ω)).toReal) = ν].TFAE := by
  let := hM.isProbabilityMeasure
  have hW_meas : Measurable fun ω ↦ (markedArrivalInfimum (M ω)).toReal :=
    measurable_ereal_toReal.comp (measurable_markedArrivalInfimum.comp hM.measurable)
  have hae_gt_of_fin
      (hae : ∀ᵐ ω ∂P, ⊥ < markedArrivalInfimum (M ω) ∧ markedArrivalInfimum (M ω) < ⊤) (y : ℝ) :
      {ω | y < (markedArrivalInfimum (M ω)).toReal} =ᵐ[P]
        {ω | (y : EReal) < markedArrivalInfimum (M ω)} := by
    filter_upwards [hae] with ω ⟨hbot, htop⟩
    conv_rhs => rw [← EReal.coe_toReal htop.ne hbot.ne']
    exact EReal.coe_lt_coe_iff.symm
  tfae_have 1 ↔ 2 := by
    rw [isCavitySolution_iff]; refine ⟨fun ⟨_, hfp⟩ x ↦ ?_,
      fun h ↦ ⟨fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩, fun x ↦ ?_⟩⟩
    · rw [measureReal_void_markedArrivalSublevel_eq_cavityOp hd hM x, ← hfp x]
    · rw [← measureReal_void_markedArrivalSublevel_eq_cavityOp hd hM x, h x]
  tfae_have 1 → 3 := by
    intro hsol; obtain ⟨n₀, hx₀⟩ := exists_nat_measureReal_Ioi_neg_pos (ν := ν)
    have hfin_x₀ : cavityLIntegral d (fun y ↦ ν.real (Ioi y)) (-(n₀ : ℝ)) < ∞ := by
      by_contra htop; have hfp := hsol.fixed_point (-(n₀ : ℝ))
      rw [cavityOp_apply, ite_eq_left (not_lt_top_iff.mp htop)] at hfp; linarith
    obtain ⟨_, hae, htail⟩ := ae_markedArrivalInfimum_lt_top_and_tail_of_cavityLIntegral_lt_top
      hd hM ((cavityLIntegral_survival_lt_top_iff hd ν (-(n₀ : ℝ)) 0).mp hfin_x₀)
    refine ⟨hae, Measure.ext_of_Iic _ _ fun x ↦ ?_⟩
    rw [Measure.map_apply hW_meas measurableSet_Iic]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have hcompl_P : (fun ω ↦ (markedArrivalInfimum (M ω)).toReal) ⁻¹' Iic x =
        {ω | x < (markedArrivalInfimum (M ω)).toReal}ᶜ := by ext ω; simp
    change P.real ((fun ω ↦ (markedArrivalInfimum (M ω)).toReal) ⁻¹' Iic x) = ν.real (Iic x)
    rw [hcompl_P, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hW_meas),
      measureReal_congr (hae_gt_of_fin hae x), htail x, ← hsol.fixed_point x,
      show Iic x = (Ioi x)ᶜ by ext y; simp, probReal_compl_eq_one_sub measurableSet_Ioi]
  tfae_have 3 → 2 := by
    rintro ⟨hae, hmap⟩ x; have hν_eq (y : ℝ) :
        ν.real (Ioi y) = P.real {ω | (y : EReal) < markedArrivalInfimum (M ω)} := by
      rw [← hmap, measureReal_def, Measure.map_apply hW_meas measurableSet_Ioi, ← measureReal_def]
      exact measureReal_congr (hae_gt_of_fin hae y)
    have hfin0 : cavityLIntegral d (fun y ↦ ν.real (Ioi y)) 0 < ∞ := by
      by_contra htop; have hbot_ae := (ae_markedArrivalInfimum_eq_bot_of_cavityLIntegral_eq_top
        hd hM (not_lt_top_iff.mp htop)).2
      obtain ⟨n₀, hx₀⟩ := exists_nat_measureReal_Ioi_neg_pos (ν := ν); set z : ℝ := -(n₀ : ℝ)
      have hempty : {ω | (z : EReal) < markedArrivalInfimum (M ω)} =ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [hbot_ae] with ω hω; simp [hω]
      rw [hν_eq z, measureReal_congr hempty, measureReal_empty] at hx₀; exact lt_irrefl 0 hx₀
    obtain ⟨_, _, htail⟩ :=
      ae_markedArrivalInfimum_lt_top_and_tail_of_cavityLIntegral_lt_top hd hM hfin0
    rw [hν_eq x, htail x, ← measureReal_void_markedArrivalSublevel_eq_cavityOp hd hM x]
  tfae_finish
end MarkedPoisson
/-- Non-vacuity witness on `nnvolume.poissonLaw` for the uniform-integrability dichotomy and
Weibull unit mass. -/
theorem exists_unit_poisson_timeChange_dichotomy :
    ∃ (P : Measure (Measure ℝ≥0)) (N : Measure ℝ≥0 → Measure ℝ≥0),
      IsProbabilityMeasure P ∧ IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • nnvolume) ∧
      UniformIntegrable
        (fun (t : {t : ℝ≥0 // (1 : ℝ≥0) ≤ t}) μ ↦ (N μ).real (Ioc 0 t.val) / (t.val : ℝ)) 1 P ∧
      ¬ UniformIntegrable
        (fun (t : {t : ℝ≥0 // 0 < t}) μ ↦ (N μ).real (Ioc 0 t.val) / (t.val : ℝ)) 1 P ∧
      weibullIntensity 1 (Ioc 0 1) = 1 := by
  have hPois : IsPoissonRandomMeasure nnvolume.poissonLaw id ((1 : ℝ≥0∞) • nnvolume) := by
    simpa only [one_smul] using isPoissonRandomMeasure_poissonLaw nnvolume
  refine ⟨nnvolume.poissonLaw, id, hPois.isProbabilityMeasure, hPois,
    hPois.uniformIntegrable_measureReal_Ioc_div zero_lt_one,
    hPois.not_uniformIntegrable_measureReal_Ioc_div zero_lt_one, ?_⟩
  rw [weibullIntensity_Ioc zero_lt_one le_rfl zero_le_one]; simp
end MarkedSurvivalAndCavity
end ProbabilityTheory
