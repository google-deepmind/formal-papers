module

public import PaperLib.Probability.LevyProcess.StorageWorkload
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.LevyProcess.SkorokhodDifferential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Storage Workload Markov Chains, Harris Recurrence, and Cesàro Ergodic Theorems

Grid-sampled and exponential-horizon embedded Markov transition kernels for the unit-release
Skorokhod storage workload driven by a càdlàg Lévy process or driftless subordinator, their
semigroup and power identities, stationary invariance and total-variation convergence to
`stationaryStorageLaw`, global Harris recurrence, Markov chain path-law realizations, pathwise
Cesàro ergodic theorems, and explicit gamma, zero-jump, and boundary sharpness witnesses.

## Main declarations

- `storageKernel`, `storageKernel_def`, `isMarkovKernel_storageKernel`, `storageKernel_apply`,
  `storageKernel_comp_eq_add`, `storageKernel_pow_eq`,
  `storageKernel_invariant_stationaryStorageLaw`, `tendsto_tvDist_storageKernel_pow`,
  `isHarrisRecurrent_storageKernel`.
- `storageExpKernel`, `storageExpKernel_def`, `isMarkovKernel_storageExpKernel`,
  `storageExpKernel_apply`, `storageExpKernel_invariant_stationaryStorageLaw`,
  `storageExpKernel_pow_apply`, `tendsto_tvDist_storageExpKernel_pow`,
  `isHarrisRecurrent_storageExpKernel`.
- `hasLaw_storageWorkload_nat_markovChainLaw`, `ae_tendsto_cesaro_storageWorkload_grid`,
  `ae_tendsto_cesaro_storageWorkload_grid_succ`, `hasLaw_storageWorkload_exp_markovChainLaw`,
  `ae_tendsto_cesaro_storageWorkload_exp`, `ae_tendsto_cesaro_storageWorkload_exp_succ`.
- `gammaStorage_markovChain_witness`, `zeroJumpStorage_markovChain_witness`,
  `storageKernel_pow_zero_ne_witness`.

## Source correspondence

- Standard storage-queue Markov chain and regenerative ergodicity theory: Prabhu (1998),
  *Stochastic Storage Processes*; Asmussen (2003), *Applied Probability and Queues*;
  Meyn and Tweedie (2009), *Markov Chains and Stochastic Stability*.
- Standard Lean axioms only.

## References

* Dennis Nieman, Michel Mandjes, Liron Ravner, *Input estimation from discrete workload
  observations in a L\'evy-driven storage system*, arXiv:2205.09980 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory
  (gammaLevyMeasure gammaProcess hasZeroDriftSubordinatorLaw_gammaProcess)

/-! ### Private Measurability and Pathwise Increment Helpers -/
section Helpers

/-- Extract the underlying `IsLevyProcess` witness from `HasZeroDriftSubordinatorLaw`. -/
theorem HasZeroDriftSubordinatorLaw.isLevyProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) : IsLevyProcess P J :=
  h.1.1

private theorem bdd_Icc_cadlag {f : ℝ → ℝ} (hf : IsCadlag (fun r : ℝ≥0 ↦ f (r : ℝ))) {t : ℝ}
    (ht : 0 ≤ t) : BddAbove (f '' Icc 0 t) ∧ BddBelow (f '' Icc 0 t) := by
  have hbd := isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))
  rw [show (fun r : ℝ≥0 ↦ f (r : ℝ)) '' Icc 0 ⟨t, ht⟩ = f '' Icc 0 t from ext fun _ ↦
    ⟨fun ⟨r, ⟨_, h⟩, hr⟩ ↦ ⟨r, ⟨r.val_nonneg, h⟩, hr⟩,
     fun ⟨r, ⟨h0, h⟩, hr⟩ ↦ ⟨⟨r, h0⟩, ⟨bot_le, h⟩, hr⟩⟩] at hbd
  exact ⟨hbd.bddAbove, hbd.bddBelow⟩

private theorem neg_sInf_sub_eq_sSup (f : ℝ → ℝ) (t : ℝ) :
    -sInf ((fun s ↦ f s - s) '' Icc 0 t) = sSup ((fun s ↦ s - f s) '' Icc 0 t) := by
  rw [← Real.sSup_neg]; congr 1; ext v; simp only [mem_image, Set.mem_neg]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, by linarith⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, by linarith⟩⟩

private theorem measurable_storageWorkload_init_max {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J) (t : ℝ) :
    Measurable (fun p : ℝ × Ω ↦ storageWorkload (max p.1 0) J (max t 0) p.2) :=
  hJ.measurable_storageWorkload_uncurry.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

private theorem measurable_storageWorkload_exp_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J) :
    Measurable (fun p : ℝ × ℝ × Ω ↦ storageWorkload (max p.1 0) J (max p.2.1 0) p.2.2) :=
  hJ.measurable_storageWorkload_uncurry.comp
    (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))

private theorem sfinite_expMeasure (ξ : ℝ) : SFinite (expMeasure ξ) := by
  rcases le_or_gt ξ 0 with hξ | hξ
  · rw [expMeasure_of_nonpos hξ]; infer_instance
  · have := isProbabilityMeasure_expMeasure hξ; infer_instance

private theorem cadlag_sSup_Icc_eq_iSup_dense {u : ℝ} (hu : 0 ≤ u) :
    ∃ d : ℕ → ℝ, (∀ n : ℕ, d n ∈ Icc 0 u) ∧ ∀ {f : ℝ → ℝ},
      IsCadlag (fun r : ℝ≥0 ↦ f (r : ℝ)) → 0 ≤ sSup (f '' Icc 0 u) →
      sSup (f '' Icc 0 u) = sSup (range fun n ↦ max 0 (f (d n))) := by
  let D : Set ℝ := (range ((↑) : ℚ → ℝ) ∩ Icc (0 : ℝ) u) ∪ {u}
  have hDsub : D ⊆ Icc 0 u :=
    union_subset inter_subset_right (singleton_subset_iff.mpr ⟨hu, le_rfl⟩)
  obtain ⟨d, hd⟩ := (((countable_range ((↑) : ℚ → ℝ)).mono inter_subset_left).union
    (countable_singleton u)).exists_eq_range ⟨u, Or.inr rfl⟩
  have hd_eq : D = range d := hd
  have hd_mem (n : ℕ) : d n ∈ Icc 0 u := hDsub (hd_eq ▸ ⟨n, rfl⟩)
  refine ⟨d, hd_mem, fun {f} hf hf0 ↦ ?_⟩
  have hbdd := (bdd_Icc_cadlag hf hu).1
  have hIm : sSup (f '' Icc 0 u) = sSup (range fun n ↦ f (d n)) := by
    rw [show (range fun n ↦ f (d n)) = f '' D from by rw [hd_eq, ← Set.range_comp]; rfl]
    refine le_antisymm (csSup_le ⟨f u, ⟨u, ⟨hu, le_rfl⟩, rfl⟩⟩ ?_)
      (csSup_le_csSup hbdd ⟨f u, u, Or.inr rfl, rfl⟩ (image_mono hDsub))
    rintro _ ⟨r, ⟨hr0, hru⟩, rfl⟩
    rcases eq_or_lt_of_le hru with rfl | hlt
    · exact le_csSup (hbdd.mono (image_mono hDsub)) ⟨r, Or.inr rfl, rfl⟩
    · by_contra! hgt
      have hrc : ContinuousWithinAt f (Ici r) r := by
        have hrc0 : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s) (Ici r.toNNReal) r.toNNReal :=
          Ioi_union_left (a := r.toNNReal) ▸ continuousWithinAt_union.mpr
            ⟨hf.isRightContinuous r.toNNReal, continuousWithinAt_singleton⟩
        simpa [ContinuousWithinAt, Real.coe_toNNReal r hr0] using (hrc0.tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto r).mono_left
            nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ (hs : r ≤ _) ↦
              Real.toNNReal_le_toNNReal hs⟩)).congr' (eventually_nhdsWithin_of_forall
          fun s (hs : r ≤ s) ↦ by
            change f (s.toNNReal : ℝ) = f s; rw [Real.coe_toNNReal s (hr0.trans hs)])
      obtain ⟨δ, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hrc.mono Ioi_subset_Ici_self).tendsto (Ioi_mem_nhds hgt))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt (show r < r + δ by linarith))
      exact not_lt_of_ge (le_csSup (hbdd.mono (image_mono hDsub)) ⟨(q : ℝ),
        Or.inl ⟨mem_range_self q, ⟨hr0.trans hq1.le, hq2.le.trans (min_le_left _ _)⟩⟩, rfl⟩)
        (hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
                   linarith [lt_of_lt_of_le hq2 (min_le_right _ _)], hq1⟩)
  have hbdR : BddAbove (range fun n ↦ max 0 (f (d n))) := ⟨sSup (f '' Icc 0 u), by
    rintro _ ⟨n, rfl⟩; exact max_le hf0 (le_csSup hbdd ⟨d n, hd_mem n, rfl⟩)⟩
  refine le_antisymm ?_ (csSup_le ⟨max 0 (f (d 0)), 0, rfl⟩ fun _ ⟨n, hn⟩ ↦
    hn ▸ max_le hf0 (le_csSup hbdd ⟨d n, hd_mem n, rfl⟩))
  rw [hIm]; exact csSup_le ⟨f (d 0), 0, rfl⟩ fun _ ⟨n, hn⟩ ↦
    hn ▸ (le_max_right 0 _).trans (le_csSup hbdR ⟨n, rfl⟩)

private theorem measurable_workload_eval_le {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ s) :
    ∃ fX : ℝ × (Set.Iic (⟨s, ht₀.trans hle⟩ : ℝ≥0) → ℝ) → ℝ, Measurable fX ∧
      ∀ {Ω : Type*} (x : ℝ) {K : ℝ → Ω → ℝ},
        (∀ ω, IsCadlag (fun r : ℝ≥0 ↦ K r ω)) → (∀ ω, K 0 ω = 0) →
        ∀ ω, fX (x, fun u ↦ K u.val ω) = storageWorkload (max x 0) K t₀ ω := by
  let s₀ : ℝ≥0 := ⟨s, ht₀.trans hle⟩; let t₀' : ℝ≥0 := ⟨t₀, ht₀⟩
  obtain ⟨dt, hdt_mem, hdt⟩ := cadlag_sSup_Icc_eq_iSup_dense ht₀
  let idx (n : ℕ) : Set.Iic s₀ := ⟨⟨dt n, (hdt_mem n).1⟩, (hdt_mem n).2.trans hle⟩
  let idxT : Set.Iic s₀ := ⟨t₀', hle⟩
  let fX (q : ℝ × (Set.Iic s₀ → ℝ)) : ℝ :=
    max (max q.1 0 + (q.2 idxT - t₀)) ((q.2 idxT - t₀) +
      (⨆ n : ℕ, ENNReal.ofReal (max 0 (dt n - q.2 (idx n)))).toReal)
  have hm : Measurable fX := by
    have h1 : Measurable fun q : ℝ × (Set.Iic s₀ → ℝ) ↦ max q.1 0 :=
      measurable_fst.max measurable_const
    have h2 : Measurable fun q : ℝ × (Set.Iic s₀ → ℝ) ↦ q.2 idxT - t₀ :=
      ((measurable_pi_apply idxT).comp measurable_snd).sub measurable_const
    have h3 : Measurable fun q : ℝ × (Set.Iic s₀ → ℝ) ↦
        (⨆ n : ℕ, ENNReal.ofReal (max 0 (dt n - q.2 (idx n)))).toReal :=
      (Measurable.iSup fun n : ℕ ↦ ENNReal.measurable_ofReal.comp
        (measurable_const.max (measurable_const.sub
          ((measurable_pi_apply (idx n)).comp measurable_snd)))).ennreal_toReal
    exact (h1.add h2).max (h2.add h3)
  refine ⟨fX, hm, fun {Ω} x K hKcad hK0 ω ↦ ?_⟩
  have hcad := NNReal.continuous_coe.isCadlag.sub (hKcad ω)
  have hS0 : 0 ≤ sSup ((fun r ↦ r - K r ω) '' Icc 0 t₀) :=
    le_csSup (bdd_Icc_cadlag hcad ht₀).1 ⟨0, ⟨le_rfl, ht₀⟩, by simp [hK0 ω]⟩
  have hbd : BddAbove (range fun n ↦ max 0 (dt n - K (dt n) ω)) :=
    ⟨sSup ((fun r ↦ r - K r ω) '' Icc 0 t₀), by
      rintro _ ⟨n, rfl⟩
      exact max_le hS0 (le_csSup (bdd_Icc_cadlag hcad ht₀).1 ⟨dt n, hdt_mem n, rfl⟩)⟩
  have hnt : (⨆ n : ℕ, ENNReal.ofReal (max 0 (dt n - K (dt n) ω))) ≠ ⊤ := ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_csSup hbd ⟨n, rfl⟩))
  have heq : (⨆ n : ℕ, ENNReal.ofReal (max 0 (dt n - K (dt n) ω))).toReal =
      sSup (range fun n ↦ max 0 (dt n - K (dt n) ω)) := le_antisymm
    (ENNReal.toReal_le_of_le_ofReal (le_csSup_of_le hbd ⟨0, rfl⟩ (le_max_left _ _))
      (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_csSup hbd ⟨n, rfl⟩)))
    (csSup_le ⟨max 0 (dt 0 - K (dt 0) ω), 0, rfl⟩ fun _ ⟨n, hn⟩ ↦ hn ▸
      (ENNReal.ofReal_le_iff_le_toReal hnt).mp
        (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (max 0 (dt m - K (dt m) ω))) n))
  change max (max x 0 + (K t₀ ω - t₀)) ((K t₀ ω - t₀) +
    (⨆ n : ℕ, ENNReal.ofReal (max 0 (dt n - K (dt n) ω))).toReal) =
    storageWorkload (max x 0) K t₀ ω
  rw [heq, ← hdt hcad hS0, storageWorkload_apply, skorokhodReflect_eq_max_sub_sInf,
    sub_eq_add_neg (K t₀ ω - t₀), neg_sInf_sub_eq_sSup]

private theorem measurable_future_workload_eval {t : ℝ} (ht : 0 ≤ t) :
    ∃ Φ : ℝ × (ℝ≥0 → ℝ) → ℝ, Measurable Φ ∧
      ∀ {Ω : Type*} (x : ℝ) {K : ℝ → Ω → ℝ},
        (∀ ω, IsCadlag (fun r : ℝ≥0 ↦ K r ω)) → (∀ ω, K 0 ω = 0) →
        ∀ ω, Φ (x, fun r : ℝ≥0 ↦ K r ω) = storageWorkload (max x 0) K t ω := by
  obtain ⟨fX, hfXm, hfXeq⟩ := measurable_workload_eval_le ht le_rfl
  let res : ℝ × (ℝ≥0 → ℝ) → ℝ × (Set.Iic (⟨t, ht⟩ : ℝ≥0) → ℝ) :=
    fun q ↦ (q.1, fun u ↦ q.2 u.val)
  have hrm : Measurable res :=
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.val).comp measurable_snd)
  exact ⟨fX ∘ res, hfXm.comp hrm, fun x K hKc hK0 ω ↦ hfXeq x hKc hK0 ω⟩

private theorem measurable_shift_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω (r : ℝ≥0) ↦ J (s + r) ω - J s ω) :=
  measurable_pi_iff.mpr fun r ↦
    (hJ.measurable_eval (add_nonneg hs r.val_nonneg)).sub (hJ.measurable_eval hs)

private theorem measurable_coord_nnreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J) : Measurable (fun ω (r : ℝ≥0) ↦ J r ω) :=
  measurable_pi_iff.mpr fun r ↦ hJ.measurable_eval r.val_nonneg

private theorem map_shift_increments_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J) {s : ℝ} (hs : 0 ≤ s) :
    P.map (fun ω (r : ℝ≥0) ↦ J (s + r) ω - J s ω) = P.map (fun ω (r : ℝ≥0) ↦ J r ω) := by
  have := hJ.isProbabilityMeasure
  let Z : Ω → ℝ≥0 → ℝ := fun ω r ↦ J (s + r) ω - J s ω
  let Jp : Ω → ℝ≥0 → ℝ := fun ω r ↦ J r ω
  have hZm : Measurable Z := measurable_shift_increments hJ hs
  have hJm : Measurable Jp := measurable_coord_nnreal hJ
  have hI (I : Finset ℝ≥0) : (P.map Z).map I.restrict = (P.map Jp).map I.restrict := by
    have hrm : Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
    rw [Measure.map_map hrm hZm, Measure.map_map hrm hJm]
    exact (hJ.identDistrib_shift_fin hs I).map_eq
  have : ∀ I : Finset ℝ≥0, IsFiniteMeasure ((P.map Z).map I.restrict) := fun _ ↦ inferInstance
  exact IsProjectiveLimit.unique (P := fun I : Finset ℝ≥0 ↦ (P.map Z).map I.restrict)
    (fun _ ↦ rfl) (fun I ↦ (hI I).symm)

private theorem map_prod_eq_bind_uncurry {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β)
    [SFinite ν] {f : α × β → γ} (hf : Measurable f) :
    (μ.prod ν).map f = μ.bind (fun a ↦ ν.map (fun b ↦ f (a, b))) := by
  have hm_left (a : α) : Measurable (fun b : β ↦ f (a, b)) := hf.comp measurable_prodMk_left
  have hkm : Measurable (fun a : α ↦ ν.map (fun b : β ↦ f (a, b))) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simp_rw [Measure.map_apply (hm_left _) hs]
      exact measurable_measure_prodMk_left (hf hs)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hf hs, Measure.bind_apply hs hkm.aemeasurable, Measure.prod_apply (hf hs)]
  refine lintegral_congr fun a ↦ ?_
  rw [Measure.map_apply (hm_left a) hs]; rfl

end Helpers

/-! ### Section 1: Grid Transition Kernel -/
section GridKernel

/-- Discrete-time Markov transition kernel on `ℝ` obtained by sampling the storage workload
driven by `J` over a deterministic horizon `max t 0`, clamping negative initial inputs to `0`. -/
def storageKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : ℝ → Ω → ℝ) (_hJ : IsLevyProcess P J) (t : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ P).map
    (fun p : ℝ × Ω ↦ storageWorkload (max p.1 0) J (max t 0) p.2)

theorem storageKernel_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : ℝ → Ω → ℝ) (hJ : IsLevyProcess P J) (t : ℝ) :
    storageKernel P J hJ t = (Kernel.id ×ₖ Kernel.const ℝ P).map
      (fun p : ℝ × Ω ↦ storageWorkload (max p.1 0) J (max t 0) p.2) := by
  rw [storageKernel]

instance isMarkovKernel_storageKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ℝ → Ω → ℝ) (hJ : IsLevyProcess P J) (t : ℝ) :
    IsMarkovKernel (storageKernel P J hJ t) := by
  rw [storageKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_storageWorkload_init_max hJ t)

@[simp, grind =] theorem storageKernel_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ℝ → Ω → ℝ) (hJ : IsLevyProcess P J) (t x : ℝ) :
    (storageKernel P J hJ t) x = P.map (fun ω ↦ storageWorkload (max x 0) J (max t 0) ω) := by
  rw [storageKernel_def, Kernel.map_apply _ (measurable_storageWorkload_init_max hJ t),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_storageWorkload_init_max hJ t) measurable_prodMk_left]
  rfl

/-- Semigroup property of the storage workload transition kernel on `[0, ∞)`. -/
theorem storageKernel_comp_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    storageKernel P J hJ t ∘ₖ storageKernel P J hJ s = storageKernel P J hJ (s + t) := by
  obtain ⟨Φ, hΦm, hΦeq⟩ := measurable_future_workload_eval ht
  let Z : Ω → ℝ≥0 → ℝ := fun ω r ↦ J (s + r) ω - J s ω
  let Jp : Ω → ℝ≥0 → ℝ := fun ω r ↦ J r ω
  have hZm : Measurable Z := measurable_shift_increments hJ hs
  have hJm : Measurable Jp := measurable_coord_nnreal hJ
  ext x B hB
  rw [Kernel.comp_apply, storageKernel_apply, storageKernel_apply, max_eq_left hs,
    max_eq_left (add_nonneg hs ht)]
  obtain ⟨fX, hfXm, hfXeq⟩ := measurable_workload_eval_le hs le_rfl
  let W : Ω → ℝ := fun ω ↦ storageWorkload (max x 0) J s ω
  have hWm : Measurable W := hJ.measurable_storageWorkload (max x 0) hs
  have hind : IndepFun W Z P := by
    rw [show W = (fun g : Set.Iic (⟨s, hs⟩ : ℝ≥0) → ℝ ↦ fX (x, g)) ∘
        (fun ω u ↦ J u.val ω) from funext fun ω ↦ (hfXeq x hJ.isCadlag hJ.zero_apply ω).symm]
    exact (hJ.indepFun_past_future_increments hs).symm.comp
      (hfXm.comp measurable_prodMk_left) measurable_id
  have hmap : P.map (fun ω ↦ (W ω, Z ω)) = (P.map W).prod (P.map Jp) := by
    rw [hind.map_prod_eq_prod_map_map hWm.aemeasurable hZm.aemeasurable,
      map_shift_increments_eq hJ hs]
  have hcomp_law : (P.map W).bind (fun y ↦ (storageKernel P J hJ t) y) =
      ((P.map W).prod (P.map Jp)).map Φ := by
    rw [map_prod_eq_bind_uncurry (P.map W) (P.map Jp) hΦm]
    congr 1; funext y
    rw [storageKernel_apply, max_eq_left ht]
    symm
    rw [show (fun b ↦ Φ (y, b)) = Φ ∘ Prod.mk y from rfl,
      Measure.map_map (hΦm.comp measurable_prodMk_left) hJm]
    congr 1; funext ω; exact hΦeq y hJ.isCadlag hJ.zero_apply ω
  have hadd_law : ((P.map W).prod (P.map Jp)).map Φ =
      P.map (fun ω ↦ storageWorkload (max x 0) J (s + t) ω) := by
    rw [← hmap, Measure.map_map hΦm (hWm.prodMk hZm)]
    congr 1; funext ω
    have hZshift := hΦeq (K := fun u ω' ↦ J (s + u) ω' - J s ω') (W ω)
      (hJ.isLevyProcess_shift hs).isCadlag (hJ.isLevyProcess_shift hs).zero_apply ω
    change Φ (W ω, fun r : ℝ≥0 ↦ J (s + r) ω - J s ω) = storageWorkload (max x 0) J (s + t) ω
    rw [hZshift, max_eq_left (storageWorkload_nonneg (hJ.isCadlag ω) hs), storageWorkload_apply,
      storageWorkload_add hs ht (hJ.isCadlag ω)]
  exact congrArg (· B) (hcomp_law.trans hadd_law)

/-- Successor-indexed power identity for the grid transition kernel. -/
theorem storageKernel_pow_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) :
    (storageKernel P J hJ t) ^ (n + 1) = storageKernel P J hJ (((n + 1 : ℕ) : ℝ) * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = 1 + (n + 1) by ring, Kernel.pow_add, pow_one, ih,
      storageKernel_comp_eq_add hJ (mul_nonneg (Nat.cast_nonneg _) ht) ht]
    congr 1; push_cast; ring

/-- Positive-integer power identity for the grid transition kernel: for `1 ≤ n` and `0 ≤ t`,
`(storageKernel P J hJ t) ^ n = storageKernel P J hJ ((n : ℝ) * t)`. -/
theorem storageKernel_pow_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J) {t : ℝ} (ht : 0 ≤ t)
    {n : ℕ} (hn : 1 ≤ n) :
    (storageKernel P J hJ t) ^ n = storageKernel P J hJ ((n : ℝ) * t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact storageKernel_pow_succ hJ ht m

/-- Pointwise power identity for the grid transition kernel from any nonnegative state `0 ≤ x`,
including `n = 0`. -/
theorem storageKernel_pow_apply_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J) {t x : ℝ} (ht : 0 ≤ t)
    (hx : 0 ≤ x) (n : ℕ) :
    ((storageKernel P J hJ t) ^ n) x = storageKernel P J hJ ((n : ℝ) * t) x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [pow_zero, Kernel.one_def, Kernel.id_apply, Nat.cast_zero, zero_mul,
      storageKernel_apply, le_refl, max_eq_left, max_eq_left hx]
    simp_rw [storageWorkload_zero hx (hJ.zero_apply _)]
    rw [Measure.map_const, measure_univ, one_smul]
  · rw [storageKernel_pow_eq hJ ht (Nat.one_le_iff_ne_zero.mpr hn)]

/-- Stationarity of `stationaryStorageLaw P J` under `storageKernel P J h.isLevyProcess t`. -/
theorem storageKernel_invariant_stationaryStorageLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {t : ℝ} (ht : 0 ≤ t) :
    (storageKernel P J h.isLevyProcess t).Invariant (stationaryStorageLaw P J) := by
  rw [Kernel.Invariant]
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  have hm : Measurable (fun p : ℝ × Ω ↦ storageWorkload (max p.1 0) J t p.2) := by
    simpa [max_eq_left ht] using measurable_storageWorkload_init_max h.isLevyProcess t
  calc (stationaryStorageLaw P J).bind (storageKernel P J h.isLevyProcess t)
      = (stationaryStorageLaw P J).bind
          (fun x ↦ P.map (fun ω ↦ storageWorkload (max x 0) J t ω)) := by
        congr 1; funext x; rw [storageKernel_apply, max_eq_left ht]
    _ = ((stationaryStorageLaw P J).prod P).map
          (fun p : ℝ × Ω ↦ storageWorkload (max p.1 0) J t p.2) :=
        (map_prod_eq_bind_uncurry _ _ hm).symm
    _ = stationaryStorageLaw P J :=
        h.map_storageWorkload_stationaryStorageLaw_eq hmean hlt ht

/-- Everywhere pointwise total-variation convergence of `(storageKernel P J h.isLevyProcess Δ) ^ n`
to `stationaryStorageLaw P J` when `0 < Δ`. -/
theorem tendsto_tvDist_storageKernel_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    Tendsto (fun n : ℕ ↦
        tvDist (((storageKernel P J h.isLevyProcess Δ) ^ n) x) (stationaryStorageLaw P J))
      atTop (𝓝 0) := by
  have hlim := (h.tendsto_tvDist_map_storageWorkload hmean hlt (le_max_right x 0)).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hΔ)
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only [Function.comp_def]
  rw [storageKernel_pow_eq h.isLevyProcess hΔ.le hn, storageKernel_apply,
    max_eq_left (mul_nonneg (Nat.cast_nonneg n) hΔ.le)]

/-- Global Harris recurrence of `storageKernel P J h.isLevyProcess Δ` with respect to
`stationaryStorageLaw P J` for every `0 < Δ`. -/
theorem isHarrisRecurrent_storageKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {Δ : ℝ} (hΔ : 0 < Δ) :
    (storageKernel P J h.isLevyProcess Δ).IsHarrisRecurrent (stationaryStorageLaw P J) := by
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  exact Kernel.isHarrisRecurrent_of_tendsto_tvDist
    (storageKernel_invariant_stationaryStorageLaw h hmean hlt hΔ.le)
    (tendsto_tvDist_storageKernel_pow h hmean hlt hΔ)

end GridKernel

/-! ### Section 2: Exponential-Horizon Transition Kernel -/
section ExpKernel

/-- Markov transition kernel on `ℝ` obtained by sampling the storage workload driven by `J` over
an independent rate-`ξ` exponential horizon, clamping negative initial inputs to `0`. -/
def storageExpKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : ℝ → Ω → ℝ) (_hJ : IsLevyProcess P J) (ξ : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ ((expMeasure ξ).prod P)).map
    (fun p : ℝ × ℝ × Ω ↦ storageWorkload (max p.1 0) J (max p.2.1 0) p.2.2)

theorem storageExpKernel_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : ℝ → Ω → ℝ) (hJ : IsLevyProcess P J) (ξ : ℝ) :
    storageExpKernel P J hJ ξ = (Kernel.id ×ₖ Kernel.const ℝ ((expMeasure ξ).prod P)).map
      (fun p : ℝ × ℝ × Ω ↦ storageWorkload (max p.1 0) J (max p.2.1 0) p.2.2) := by
  rw [storageExpKernel]

/-- For `0 < ξ`, `storageExpKernel P J hJ ξ` is a Markov kernel. -/
theorem isMarkovKernel_storageExpKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ℝ → Ω → ℝ) (hJ : IsLevyProcess P J) {ξ : ℝ} (hξ : 0 < ξ) :
    IsMarkovKernel (storageExpKernel P J hJ ξ) := by
  have := isProbabilityMeasure_expMeasure hξ
  rw [storageExpKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_storageWorkload_exp_prod hJ)

@[simp, grind =] theorem storageExpKernel_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ℝ → Ω → ℝ) (hJ : IsLevyProcess P J) (ξ x : ℝ) :
    (storageExpKernel P J hJ ξ) x = ((expMeasure ξ).prod P).map
      (fun p : ℝ × Ω ↦ storageWorkload (max x 0) J (max p.1 0) p.2) := by
  have := sfinite_expMeasure ξ
  rw [storageExpKernel_def, Kernel.map_apply _ (measurable_storageWorkload_exp_prod hJ),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_storageWorkload_exp_prod hJ) measurable_prodMk_left]
  rfl

/-- Stationarity of `stationaryStorageLaw P J` under `storageExpKernel P J h.isLevyProcess ξ`. -/
theorem storageExpKernel_invariant_stationaryStorageLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {ξ : ℝ} (hξ : 0 < ξ) :
    (storageExpKernel P J h.isLevyProcess ξ).Invariant (stationaryStorageLaw P J) := by
  have := isProbabilityMeasure_expMeasure hξ
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  have := isMarkovKernel_storageExpKernel P J h.isLevyProcess hξ
  let stat := stationaryStorageLaw P J
  have hm := measurable_storageWorkload_exp_prod h.isLevyProcess
  rw [Kernel.Invariant]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.bind_apply hA (storageExpKernel P J h.isLevyProcess ξ).aemeasurable]
  have hstep (x : ℝ) : (storageExpKernel P J h.isLevyProcess ξ x) A =
      ∫⁻ t, P {ω | storageWorkload (max x 0) J (max t 0) ω ∈ A} ∂expMeasure ξ := by
    have hm_left : Measurable (fun p : ℝ × Ω ↦ storageWorkload (max x 0) J (max p.1 0) p.2) :=
      hm.comp measurable_prodMk_left
    rw [storageExpKernel_apply, Measure.map_apply hm_left hA, Measure.prod_apply (hm_left hA)]
    rfl
  have hm_prod : Measurable (fun q : ℝ × ℝ ↦
      P {ω | storageWorkload (max q.1 0) J (max q.2 0) ω ∈ A}) :=
    measurable_measure_prodMk_left ((hm.comp ((measurable_fst.fst).prodMk
      ((measurable_fst.snd).prodMk measurable_snd))) hA)
  calc ∫⁻ x, (storageExpKernel P J h.isLevyProcess ξ x) A ∂stat
      = ∫⁻ x, ∫⁻ t, P {ω | storageWorkload (max x 0) J (max t 0) ω ∈ A} ∂expMeasure ξ ∂stat :=
        lintegral_congr hstep
    _ = ∫⁻ t, ∫⁻ x, P {ω | storageWorkload (max x 0) J (max t 0) ω ∈ A} ∂stat ∂expMeasure ξ :=
        lintegral_lintegral_swap hm_prod.aemeasurable
    _ = ∫⁻ _t, stat A ∂expMeasure ξ := lintegral_congr fun t ↦ by
        have hmt := measurable_storageWorkload_init_max h.isLevyProcess t
        have hinv_t := h.map_storageWorkload_stationaryStorageLaw_eq hmean hlt (le_max_right t 0)
        dsimp only [stat]
        symm
        calc (stationaryStorageLaw P J) A
            = (Measure.map (fun p : ℝ × Ω ↦ storageWorkload (max p.1 0) J (max t 0) p.2)
                ((stationaryStorageLaw P J).prod P)) A := congrArg (· A) hinv_t.symm
          _ = ∫⁻ x, P {ω | storageWorkload (max x 0) J (max t 0) ω ∈ A}
                ∂stationaryStorageLaw P J := by
              rw [Measure.map_apply hmt hA, Measure.prod_apply (hmt hA)]; rfl
    _ = stat A := by rw [lintegral_const, measure_univ, mul_one]

private theorem ae_nonneg_convolutionPower_expMeasure (ξ : ℝ) (n : ℕ) :
    ∀ᵐ x ∂((expMeasure ξ).convolutionPower n), 0 ≤ x := by
  have := sfinite_expMeasure ξ
  have hnot : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero]; exact ae_iff.mpr (by simp)
  | succ n ih =>
    have hm_add : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
    rw [Measure.convolutionPower_succ, Measure.conv, ae_iff, hnot,
      Measure.map_apply hm_add measurableSet_Iio]
    have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio (0 : ℝ) ⊆
        {p : ℝ × ℝ | p.1 ∈ Iio 0} ∪ {p : ℝ × ℝ | p.2 ∈ Iio 0} := fun p hp ↦ by
      by_contra h; simp only [mem_union, mem_ofPred_eq, mem_Iio, not_or, not_lt] at h
      exact not_le_of_gt (mem_preimage.mp hp) (add_nonneg h.1 h.2)
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · have h0 : ((expMeasure ξ).convolutionPower n) (Iio 0) = 0 := hnot ▸ ae_iff.mp ih
      rw [show ({p : ℝ × ℝ | p.1 ∈ Iio 0} : Set (ℝ × ℝ)) = Iio 0 ×ˢ univ by ext p; simp,
        Measure.prod_prod, h0, zero_mul]
    · have h0 : (expMeasure ξ) (Iio 0) = 0 :=
        hnot ▸ ae_iff.mp ((ae_pos_expMeasure ξ).mono fun _ h ↦ h.le)
      rw [show ({p : ℝ × ℝ | p.2 ∈ Iio 0} : Set (ℝ × ℝ)) = univ ×ˢ Iio 0 by ext p; simp,
        Measure.prod_prod, h0, mul_zero]

/-- Explicit `n`-step marginal law (`1 ≤ n`) of `storageExpKernel P J hJ ξ`: running the storage
workload over an Erlang-`(n, ξ)` convolution-power horizon `(expMeasure ξ).convolutionPower n`. -/
theorem storageExpKernel_pow_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ℝ → Ω → ℝ) (hJ : IsLevyProcess P J) {ξ : ℝ} (hξ : 0 < ξ)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((storageExpKernel P J hJ ξ ^ n) x) = (((expMeasure ξ).convolutionPower n).prod P).map
      (fun p : ℝ × Ω ↦ storageWorkload (max x 0) J (max p.1 0) p.2) := by
  have := isProbabilityMeasure_expMeasure hξ
  have := isMarkovKernel_storageExpKernel P J hJ hξ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero => rw [pow_one, Measure.convolutionPower_one, storageExpKernel_apply]
  | succ m ih =>
    have hm1 : Measurable (fun q : ℝ × Ω ↦ storageWorkload (max x 0) J (max q.1 0) q.2) :=
      (measurable_storageWorkload_exp_prod hJ).comp measurable_prodMk_left
    refine Measure.ext fun A hA ↦ ?_
    change ((storageExpKernel P J hJ ξ ^ ((m + 1) + 1)) x) A =
      (Measure.map (fun p : ℝ × Ω ↦ storageWorkload (max x 0) J (max p.1 0) p.2)
        (((expMeasure ξ).convolutionPower (m + 2)).prod P)) A
    have hih : ((storageExpKernel P J hJ ξ ^ (m + 1)) x) =
        (((expMeasure ξ).convolutionPower (m + 1)).prod P).map
          (fun p : ℝ × Ω ↦ storageWorkload (max x 0) J (max p.1 0) p.2) :=
      ih (Nat.succ_pos m)
    rw [Kernel.pow_add_apply_eq_lintegral _ (m + 1) 1 x hA, hih, pow_one,
      lintegral_map (Kernel.measurable_coe _ hA) hm1, Measure.map_apply hm1 hA]
    have hinner (s : ℝ) : ∫⁻ ω₁, (storageExpKernel P J hJ ξ
          (storageWorkload (max x 0) J (max s 0) ω₁)) A ∂P =
        ∫⁻ t, ∫⁻ ω₁, P {ω₂ | storageWorkload
          (max (storageWorkload (max x 0) J (max s 0) ω₁) 0) J (max t 0) ω₂ ∈ A} ∂P
          ∂expMeasure ξ := by
      have hq : Measurable (fun q : (Ω × ℝ) × Ω ↦
          storageWorkload (max (storageWorkload (max x 0) J (max s 0) q.1.1) 0) J
            (max q.1.2 0) q.2) :=
        (measurable_storageWorkload_exp_prod hJ).comp
          (((hJ.measurable_storageWorkload (max x 0) (le_max_right s 0)).comp
            measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
      calc ∫⁻ ω₁, (storageExpKernel P J hJ ξ (storageWorkload (max x 0) J (max s 0) ω₁)) A ∂P
        = ∫⁻ ω₁, ∫⁻ t, P {ω₂ | storageWorkload
            (max (storageWorkload (max x 0) J (max s 0) ω₁) 0) J (max t 0) ω₂ ∈ A}
            ∂expMeasure ξ ∂P := lintegral_congr fun ω₁ ↦ by
            let hm_ω : Measurable (fun p : ℝ × Ω ↦
                storageWorkload (max (storageWorkload (max x 0) J (max s 0) ω₁) 0) J
                  (max p.1 0) p.2) :=
              (measurable_storageWorkload_exp_prod hJ).comp measurable_prodMk_left
            rw [storageExpKernel_apply, Measure.map_apply hm_ω hA, Measure.prod_apply (hm_ω hA)]
            rfl
        _ = ∫⁻ t, ∫⁻ ω₁, P {ω₂ | storageWorkload
              (max (storageWorkload (max x 0) J (max s 0) ω₁) 0) J (max t 0) ω₂ ∈ A} ∂P
              ∂expMeasure ξ :=
            lintegral_lintegral_swap (measurable_measure_prodMk_left (hq hA)).aemeasurable
    have hsemi (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
        ∫⁻ ω₁, P {ω₂ | storageWorkload (max (storageWorkload (max x 0) J (max s 0) ω₁) 0) J
            (max t 0) ω₂ ∈ A} ∂P =
          P {ω | storageWorkload (max x 0) J (max (s + t) 0) ω ∈ A} := by
      have hlhs : ((storageKernel P J hJ t ∘ₖ storageKernel P J hJ s) x) A =
          ∫⁻ ω₁, P {ω₂ | storageWorkload (max (storageWorkload (max x 0) J (max s 0) ω₁) 0) J
            (max t 0) ω₂ ∈ A} ∂P := by
        rw [Kernel.comp_apply' _ _ _ hA, storageKernel_apply,
          lintegral_map ((storageKernel P J hJ t).measurable_coe hA)
            (hJ.measurable_storageWorkload (max x 0) (le_max_right s 0))]
        refine lintegral_congr fun ω₁ ↦ ?_
        rw [storageKernel_apply, Measure.map_apply
          (hJ.measurable_storageWorkload _ (le_max_right t 0)) hA]
        rfl
      rw [← hlhs, storageKernel_comp_eq_add hJ hs ht, storageKernel_apply,
        Measure.map_apply (hJ.measurable_storageWorkload (max x 0) (le_max_right (s + t) 0)) hA]
      rfl
    have hstep_ae : ∀ᵐ s ∂((expMeasure ξ).convolutionPower (m + 1)),
        ∫⁻ ω₁, (storageExpKernel P J hJ ξ (storageWorkload (max x 0) J (max s 0) ω₁)) A ∂P =
          ∫⁻ t, P {ω | storageWorkload (max x 0) J (max (s + t) 0) ω ∈ A} ∂expMeasure ξ := by
      filter_upwards [ae_nonneg_convolutionPower_expMeasure ξ (m + 1)] with s hs
      rw [hinner s]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_pos_expMeasure ξ] with t ht
      exact hsemi s t hs ht.le
    calc ∫⁻ p : ℝ × Ω, (storageExpKernel P J hJ ξ
            (storageWorkload (max x 0) J (max p.1 0) p.2)) A
            ∂((expMeasure ξ).convolutionPower (m + 1)).prod P
        = ∫⁻ s, ∫⁻ ω₁, (storageExpKernel P J hJ ξ
            (storageWorkload (max x 0) J (max s 0) ω₁)) A ∂P
            ∂((expMeasure ξ).convolutionPower (m + 1)) :=
          MeasureTheory.lintegral_prod _ ((Kernel.measurable_coe _ hA).comp hm1).aemeasurable
      _ = ∫⁻ s, ∫⁻ t, P {ω | storageWorkload (max x 0) J (max (s + t) 0) ω ∈ A}
            ∂expMeasure ξ ∂((expMeasure ξ).convolutionPower (m + 1)) :=
          lintegral_congr_ae hstep_ae
      _ = ∫⁻ u, P {ω | storageWorkload (max x 0) J (max u 0) ω ∈ A}
            ∂((expMeasure ξ).convolutionPower (m + 1) ∗ expMeasure ξ) :=
          (Measure.lintegral_conv (measurable_measure_prodMk_left (hm1 hA))).symm
      _ = (((expMeasure ξ).convolutionPower (m + 2)).prod P)
            ((fun p : ℝ × Ω ↦ storageWorkload (max x 0) J (max p.1 0) p.2) ⁻¹' A) := by
          conv_rhs => rw [Measure.prod_apply (hm1 hA), Measure.convolutionPower_succ]
          rfl

/-- Everywhere pointwise total-variation convergence of
`(storageExpKernel P J h.isLevyProcess ξ) ^ n` to `stationaryStorageLaw P J` when `0 < ξ`. -/
theorem tendsto_tvDist_storageExpKernel_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) :
    Tendsto (fun n : ℕ ↦
        tvDist (((storageExpKernel P J h.isLevyProcess ξ) ^ n) x) (stationaryStorageLaw P J))
      atTop (𝓝 0) := by
  have := isProbabilityMeasure_expMeasure hξ
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  have := isMarkovKernel_storageExpKernel P J h.isLevyProcess hξ
  let stat := stationaryStorageLaw P J
  let ρ (n : ℕ) : Measure ℝ := (expMeasure ξ).convolutionPower n
  have hmgf (n : ℕ) : mgf (AddMonoidHom.id ℝ) (ρ n) (-1 : ℝ) = (ξ / (ξ + 1)) ^ n := by
    rw [Measure.mgf_addMonoidHom_convolutionPower (expMeasure ξ) (AddMonoidHom.id ℝ)
      measurable_id n (-1)]
    change (mgf id (expMeasure ξ) (-1)) ^ n = _
    rw [mgf_id_expMeasure hξ (by linarith)]; ring_nf
  have hint_mgf (n : ℕ) : Integrable (fun y : ℝ ↦ Real.exp (-1 * y)) (ρ n) := by
    refine (mgf_pos_iff (X := AddMonoidHom.id ℝ) (μ := ρ n) (t := -1)).mp ?_
    rw [hmgf n]; positivity
  have hcher (M : ℝ) (n : ℕ) : (ρ n).real (Iic M) ≤ Real.exp M * (ξ / (ξ + 1)) ^ n := by
    have hle := measure_le_le_exp_mul_mgf (μ := ρ n) (X := AddMonoidHom.id ℝ)
      M (t := -1) (by norm_num) (hint_mgf n)
    rwa [hmgf n, neg_neg, one_mul] at hle
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((h.tendsto_tvDist_map_storageWorkload hmean hlt (le_max_right x 0)).eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  have hpow_lim : Tendsto (fun n : ℕ ↦ 2 * (Real.exp M * (ξ / (ξ + 1)) ^ n)) atTop (𝓝 0) := by
    have hlt1 : ξ / (ξ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).const_mul
      (Real.exp M)).const_mul 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg]
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hN₀n : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  have hm_prod : Measurable (fun p : ℝ × Ω ↦ storageWorkload (max x 0) J (max p.1 0) p.2) :=
    (measurable_storageWorkload_exp_prod h.isLevyProcess).comp measurable_prodMk_left
  have hetv_le : etvDist (((storageExpKernel P J h.isLevyProcess ξ) ^ n) x) stat ≤
      2 * (ENNReal.ofReal (ε / 4) + ρ n (Iic M)) := by
    rw [etvDist_le_two_mul_iff (by simp [measure_univ])]
    intro A hA
    rw [storageExpKernel_pow_apply P J h.isLevyProcess hξ hn1 x, Measure.map_apply hm_prod hA,
      Measure.prod_apply (hm_prod hA)]
    have hpt (t : ℝ) : P (Prod.mk t ⁻¹' ((fun p : ℝ × Ω ↦
          storageWorkload (max x 0) J (max p.1 0) p.2) ⁻¹' A)) ≤
        stat A + (ENNReal.ofReal (ε / 4) + (Iic M).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) := by
      let μt : Measure ℝ := P.map (fun ω ↦ storageWorkload (max x 0) J (max t 0) ω)
      have hμtA : P (Prod.mk t ⁻¹' ((fun p : ℝ × Ω ↦
          storageWorkload (max x 0) J (max p.1 0) p.2) ⁻¹' A)) = μt A := by
        rw [Measure.map_apply (h.isLevyProcess.measurable_storageWorkload
          (max x 0) (le_max_right t 0)) hA]
        rfl
      rw [hμtA]
      by_cases htM : t ∈ Iic M
      · rw [Set.indicator_of_mem htM]
        exact (prob_le_one (μ := μt) (s := A)).trans (le_add_self.trans le_add_self)
      · have hMt : M ≤ max t 0 := (not_le.mp (show ¬ t ≤ M from htM)).le.trans (le_max_left t 0)
        have htv_lt : tvDist μt stat < ε / 2 := hM (max t 0) hMt
        have hetv_μ : etvDist μt stat ≤ 2 * ENNReal.ofReal (ε / 4) := by
          have hfin : etvDist μt stat ≠ ⊤ :=
            ((etvDist_le_add.trans_eq (by rw [measure_univ, measure_univ]; norm_num)).trans_lt
              (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by change tvDist μt stat ≤ 2 * (ε / 4); linarith)
        have hA_le := (etvDist_le_two_mul_iff (by simp [measure_univ])).mp hetv_μ A hA
        rwa [Set.indicator_of_notMem htM, add_zero]
    calc ∫⁻ t, P (Prod.mk t ⁻¹' ((fun p : ℝ × Ω ↦
            storageWorkload (max x 0) J (max p.1 0) p.2) ⁻¹' A)) ∂ρ n
        ≤ ∫⁻ t, (stat A + (ENNReal.ofReal (ε / 4) +
            (Iic M).indicator (fun _ ↦ (1 : ℝ≥0∞)) t)) ∂ρ n := lintegral_mono hpt
      _ = stat A + (ENNReal.ofReal (ε / 4) + ρ n (Iic M)) := by
          rw [lintegral_add_left measurable_const, lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one, lintegral_const, measure_univ, mul_one,
            lintegral_indicator measurableSet_Iic, setLIntegral_one]
  have hreal : tvDist (((storageExpKernel P J h.isLevyProcess ξ) ^ n) x) stat ≤
      2 * (ε / 4 + (ρ n).real (Iic M)) := by
    have hrhs : 2 * (ENNReal.ofReal (ε / 4) + ρ n (Iic M)) ≠ ⊤ := by finiteness
    have hto := ENNReal.toReal_mono hrhs hetv_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (measure_ne_top _ _), ENNReal.toReal_ofReal (by positivity)] at hto
  have htail : 2 * (ρ n).real (Iic M) < ε / 2 :=
    (mul_le_mul_of_nonneg_left (hcher M n) (by norm_num)).trans_lt (hN₀ n hN₀n)
  linarith

/-- Global Harris recurrence of `storageExpKernel P J h.isLevyProcess ξ` with respect to
`stationaryStorageLaw P J` for every `0 < ξ`. -/
theorem isHarrisRecurrent_storageExpKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {ξ : ℝ} (hξ : 0 < ξ) :
    have := isMarkovKernel_storageExpKernel P J h.isLevyProcess hξ
    (storageExpKernel P J h.isLevyProcess ξ).IsHarrisRecurrent (stationaryStorageLaw P J) := by
  have := isMarkovKernel_storageExpKernel P J h.isLevyProcess hξ
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  exact Kernel.isHarrisRecurrent_of_tendsto_tvDist
    (storageExpKernel_invariant_stationaryStorageLaw h hmean hlt hξ)
    (tendsto_tvDist_storageExpKernel_pow h hmean hlt hξ)

end ExpKernel

/-! ### Section 3: Markov Chain Path Laws and Cesàro Ergodic Theorems -/
section MarkovChainCesaro

private theorem map_storageWorkload_prefix_step {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (n : ℕ) {τ : Fin (n + 1) → ℝ}
    (hτ0 : ∀ i, 0 ≤ τ i) (hτle : ∀ i, τ i ≤ τ (Fin.last n)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    let Xn (q : ℝ × Ω) (i : Fin (n + 1)) : ℝ :=
      storageWorkload (max q.1 0) J (τ i) q.2
    (μ₀.prod P).map (fun q ↦ (Xn q, storageWorkload (max q.1 0) J (τ (Fin.last n) + Δ) q.2)) =
      ((μ₀.prod P).map Xn) ⊗ₘ ((storageKernel P J hJ Δ).comap
        (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n)) (measurable_pi_apply (Fin.last n))) := by
  intro Xn
  let s : ℝ := τ (Fin.last n)
  have hs : 0 ≤ s := hτ0 (Fin.last n)
  let Z : Ω → ℝ≥0 → ℝ := fun ω r ↦ J (s + r) ω - J s ω
  let Jp : Ω → ℝ≥0 → ℝ := fun ω r ↦ J r ω
  have hZm : Measurable Z := measurable_shift_increments hJ hs
  have hJm : Measurable Jp := measurable_coord_nnreal hJ
  have hZm_snd : Measurable (fun q : ℝ × Ω ↦ Z q.2) := hZm.comp measurable_snd
  have hXnm : Measurable Xn := measurable_pi_iff.mpr fun i ↦ by
    convert measurable_storageWorkload_init_max hJ (τ i) using 2 with q
    rw [max_eq_left (hτ0 i)]
  have hfi : ∀ i : Fin (n + 1), ∃ f : ℝ × (Set.Iic (⟨s, hs⟩ : ℝ≥0) → ℝ) → ℝ,
      Measurable f ∧ ∀ x ω, f (x, fun u ↦ J u.val ω) = Xn (x, ω) i := fun i ↦ by
    obtain ⟨f, hf, hfeq⟩ := measurable_workload_eval_le (hτ0 i) (hτle i)
    exact ⟨f, hf, fun x ω ↦ hfeq x hJ.isCadlag hJ.zero_apply ω⟩
  choose fi hfim hfieq using hfi
  let Fp : ℝ × (Set.Iic (⟨s, hs⟩ : ℝ≥0) → ℝ) → (Fin (n + 1) → ℝ) := fun q i ↦ fi i q
  have hFpm : Measurable Fp := measurable_pi_iff.mpr fun i ↦ hfim i
  have hjoint : (μ₀.prod P).map (fun q : ℝ × Ω ↦ (Xn q, Z q.2)) =
      ((μ₀.prod P).map Xn).prod (P.map Jp) := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    have hpre1 : (fun q : ℝ × Ω ↦ (Xn q, Z q.2)) ⁻¹' (A ×ˢ B) =
        {q : ℝ × Ω | Xn q ∈ A ∧ Z q.2 ∈ B} := rfl
    rw [Measure.map_apply (hXnm.prodMk hZm_snd) (hA.prod hB),
      Measure.prod_apply ((hXnm.prodMk hZm_snd) (hA.prod hB)), hpre1,
      Measure.map_apply hXnm hA, Measure.prod_apply (hXnm hA)]
    have hinner (x₀ : ℝ) : P {ω | Xn (x₀, ω) ∈ A ∧ Z ω ∈ B} =
        P {ω | Xn (x₀, ω) ∈ A} * (P.map Jp) B := by
      have hind_x : IndepFun (fun ω ↦ Xn (x₀, ω)) Z P := by
        rw [show (fun ω ↦ Xn (x₀, ω)) = (fun g ↦ Fp (x₀, g)) ∘ (fun ω u ↦ J u.val ω) from
          funext fun ω ↦ funext fun i ↦ (hfieq i x₀ ω).symm]
        exact (hJ.indepFun_past_future_increments hs).symm.comp
          (hFpm.comp measurable_prodMk_left) measurable_id
      rw [← map_shift_increments_eq hJ hs, Measure.map_apply hZm hB]
      exact hind_x.measure_inter_preimage_eq_mul A B hA hB
    change ∫⁻ x₀, P {ω | Xn (x₀, ω) ∈ A ∧ Z ω ∈ B} ∂μ₀ =
      (∫⁻ x₀, P {ω | Xn (x₀, ω) ∈ A} ∂μ₀) * (P.map Jp) B
    rw [lintegral_congr hinner]
    exact lintegral_mul_const _ (measurable_measure_prodMk_left (hXnm hA))
  obtain ⟨Φ, hΦm, hΦeq⟩ := measurable_future_workload_eval hΔ
  let Ψ : (Fin (n + 1) → ℝ) × (ℝ≥0 → ℝ) → (Fin (n + 1) → ℝ) × ℝ :=
    fun p ↦ (p.1, Φ (p.1 (Fin.last n), p.2))
  have hΨm : Measurable Ψ :=
    measurable_fst.prodMk (hΦm.comp (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk
      measurable_snd))
  have hΨeq : (fun q : ℝ × Ω ↦ (Xn q, storageWorkload (max q.1 0) J (τ (Fin.last n) + Δ) q.2)) =
      Ψ ∘ (fun q : ℝ × Ω ↦ (Xn q, Z q.2)) := by
    funext q; refine Prod.ext rfl ?_
    change storageWorkload (max q.1 0) J (s + Δ) q.2 =
      Φ (Xn q (Fin.last n), fun r : ℝ≥0 ↦ (fun u ω' ↦ J (s + u) ω' - J s ω') r q.2)
    rw [hΦeq (K := fun u ω ↦ J (s + u) ω - J s ω) (Xn q (Fin.last n))
        (hJ.isLevyProcess_shift hs).isCadlag (hJ.isLevyProcess_shift hs).zero_apply q.2,
      max_eq_left (storageWorkload_nonneg (hJ.isCadlag q.2) hs)]
    exact (storageWorkload_add hs hΔ (hJ.isCadlag q.2)).trans
      (storageWorkload_apply (storageWorkload (max q.1 0) J s q.2)
        (fun u ω ↦ J (s + u) ω - J s ω) Δ q.2).symm
  calc (μ₀.prod P).map (fun q ↦ (Xn q, storageWorkload (max q.1 0) J (τ (Fin.last n) + Δ) q.2))
      = ((μ₀.prod P).map (fun q ↦ (Xn q, Z q.2))).map Ψ := by
        rw [hΨeq, Measure.map_map hΨm (hXnm.prodMk hZm_snd)]
    _ = (((μ₀.prod P).map Xn).prod (P.map Jp)).map Ψ := by rw [hjoint]
    _ = ((μ₀.prod P).map Xn) ⊗ₘ ((storageKernel P J hJ Δ).comap
          (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n)) (measurable_pi_apply (Fin.last n))) := by
        refine Measure.ext fun S hS ↦ ?_
        rw [Measure.map_apply hΨm hS, Measure.prod_apply (hΨm hS), Measure.compProd_apply hS]
        refine lintegral_congr fun w ↦ ?_
        rw [Kernel.comap_apply, storageKernel_apply, max_eq_left hΔ,
          Measure.map_apply (hJ.measurable_storageWorkload (max (w (Fin.last n)) 0) hΔ)
            (hS.preimage measurable_prodMk_left),
          ← Set.preimage_comp, Measure.map_apply hJm ((hΨm.comp measurable_prodMk_left) hS)]
        congr 1; ext ω; simp only [Function.comp_def, mem_preimage, Ψ]
        rw [hΦeq (w (Fin.last n)) hJ.isCadlag hJ.zero_apply ω]

/-- The grid-sampled storage workload process `(V_{max x 0}(n Δ))_{n ∈ ℕ}` under `μ₀.prod P`
has law `markovChainLaw μ₀ (storageKernel P J hJ Δ)` whenever `μ₀ (Iio 0) = 0` and `0 ≤ Δ`. -/
theorem hasLaw_storageWorkload_nat_markovChainLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} (hJ : IsLevyProcess P J)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iio 0) = 0) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    HasLaw (fun p : ℝ × Ω ↦ fun n : ℕ ↦ storageWorkload (max p.1 0) J ((n : ℝ) * Δ) p.2)
      (markovChainLaw μ₀ (storageKernel P J hJ Δ)) (μ₀.prod P) := by
  let X (n : ℕ) (p : ℝ × Ω) : ℝ := storageWorkload (max p.1 0) J ((n : ℝ) * Δ) p.2
  have hXm (n : ℕ) : Measurable (X n) := by
    rw [show X n = fun p : ℝ × Ω ↦
        storageWorkload (max p.1 0) J (max ((n : ℝ) * Δ) 0) p.2 from funext fun p ↦ by
      simp [X, max_eq_left (mul_nonneg (Nat.cast_nonneg n) hΔ)]]
    exact measurable_storageWorkload_init_max hJ ((n : ℝ) * Δ)
  rw [hasLaw_markovChainLaw_iff _ _ (fun n ↦ (hXm n).aemeasurable)]
  refine ⟨?_, fun n ↦ ?_⟩
  · have hX0 : X 0 = (fun x : ℝ ↦ max (id x) 0) ∘ Prod.fst := by
      ext p
      dsimp only [X, Function.comp_def, id_eq]
      rw [Nat.cast_zero, zero_mul, storageWorkload_zero (le_max_right p.1 0) (hJ.zero_apply p.2)]
    rw [hX0, ← Measure.map_map (measurable_id.max measurable_const) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
    have hae : (fun x : ℝ ↦ max (id x) 0) =ᵐ[μ₀] id :=
      (ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_le.mp hx) hμ₀)).mono fun x hx ↦
        max_eq_left hx
    exact (Measure.map_congr hae).trans Measure.map_id
  · have hpref := map_storageWorkload_prefix_step hJ μ₀ n
      (τ := fun i : Fin (n + 1) ↦ (i : ℝ) * Δ)
      (fun i ↦ mul_nonneg (Nat.cast_nonneg _) hΔ)
      (fun i ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hΔ) hΔ
    dsimp only at hpref
    simp only [Fin.val_last] at hpref
    have hsucc : (fun q : ℝ × Ω ↦ ((fun i : Fin (n + 1) ↦ X i q), X (n + 1) q)) =
        fun q ↦ ((fun i : Fin (n + 1) ↦ storageWorkload (max q.1 0) J ((i : ℝ) * Δ) q.2),
          storageWorkload (max q.1 0) J ((n : ℝ) * Δ + Δ) q.2) := by
      ext q <;> simp [X, Nat.cast_add, add_mul]
    rw [prefixLaw_def, blockLaw_def, hsucc]
    exact hpref

private theorem measurableSet_cesaro_tendsto {g : ℝ → ℝ} (hg : Measurable g) (c : ℝ) :
    MeasurableSet {ω : ℕ → ℝ |
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) atTop (𝓝 c)} := by
  have hm (N : ℕ) : Measurable fun ω : ℕ → ℝ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n) :=
    measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ hg.comp (measurable_pi_apply n))
  rw [show {ω : ℕ → ℝ |
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) atTop (𝓝 c)} =
      ⋂ k : ℕ, ⋃ M : ℕ, ⋂ N ≥ M,
        {ω : ℕ → ℝ | |((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) - c| < ((k : ℝ) + 1)⁻¹} by
    ext ω; simp only [mem_ofPred_eq, Metric.tendsto_atTop, Real.dist_eq, mem_iInter, mem_iUnion]
    refine ⟨fun h k ↦ h ((k + 1 : ℝ)⁻¹) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹; obtain ⟨M, hM⟩ := h k
    exact ⟨M, fun N hN ↦ (hM N hN).trans (by rw [inv_lt_comm₀ (by positivity) hε]; linarith)⟩]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun N ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt
      (continuous_abs.measurable.comp ((hm N).sub measurable_const)) measurable_const

private theorem cesaro_tendsto_shift_iff (g : ℝ → ℝ) (c : ℝ) (ω : ℕ → ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω (n + 1))) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) atTop (𝓝 c) := by
  have hinv0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]; have hinv1 := hinv0.comp (tendsto_add_atTop_nat 1)
    have hrat2 : Tendsto (fun N : ℕ ↦ (N : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) :=
      (by simpa using tendsto_const_nhds.sub hinv1 :
        Tendsto (fun N : ℕ ↦ 1 - ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1)).congr fun N ↦ by
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hN1]; ring
    have hlim := (hinv1.mul_const (g (ω 0))).add (hrat2.mul h1)
    simp only [zero_mul, one_mul, zero_add] at hlim
    refine hlim.congr fun N ↦ ?_; rw [Finset.sum_range_succ' (fun n ↦ g (ω n)) N]
    rcases eq_or_ne N 0 with rfl | hN
    · simp [add_comm]
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [Function.comp_def]; push_cast; field_simp [hN0, hN1]; ring
  · have hrat1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv0
    have hlim := (hrat1.mul ((tendsto_add_atTop_iff_nat 1).mpr h0)).sub (hinv0.mul_const (g (ω 0)))
    simp only [one_mul, zero_mul, sub_zero] at hlim
    refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1' : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.sum_range_succ' (fun n ↦ g (ω n)) N, Nat.cast_add, Nat.cast_one]
    field_simp [hN0, hN1']; ring

private theorem tendsto_cesaro_of_eventually_eq {f g : ℝ → ℝ} {c : ℝ} {ω : ℕ → ℝ}
    (hev : ∀ᶠ n in atTop, f (ω n) = g (ω n))
    (hg : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω n)) atTop (𝓝 c) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  let C : ℝ := ∑ n ∈ Finset.range M, (f (ω n) - g (ω n))
  have hsum := hg.add (show Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * C) atTop (𝓝 0) by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C)
  rw [add_zero] at hsum; refine hsum.congr' ?_; filter_upwards [eventually_ge_atTop M] with N hN
  rw [← mul_add, ← (show ∑ n ∈ Finset.range N, (f (ω n) - g (ω n)) = C by
      rw [← Finset.sum_range_add_sum_Ico _ hN,
        Finset.sum_eq_zero fun n hn ↦ sub_eq_zero.mpr (hM n (Finset.mem_Ico.mp hn).1), add_zero]),
    Finset.sum_sub_distrib, add_sub_cancel]

private theorem ae_tendsto_cesaro_of_hasLaw_markovChainLaw {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} {X : Ξ → ℕ → ℝ} {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {stat : Measure ℝ} [IsProbabilityMeasure stat] (hharris : κ.IsHarrisRecurrent stat)
    (hinv : κ.Invariant stat) {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hlaw : HasLaw X (markovChainLaw μ₀ κ) ρ) {f : ℝ → ℝ} (hf : Integrable f stat) :
    ∀ᵐ ξ ∂ρ, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (X ξ n)) atTop
      (𝓝 (∫ v, f v ∂stat)) := by
  let g : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg_ae : f =ᵐ[stat] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g stat := hf.congr hfg_ae
  have hg_eq : ∫ v, g v ∂stat = ∫ v, f v ∂stat := integral_congr_ae hfg_ae.symm
  let c : ℝ := ∫ v, f v ∂stat
  let S_g : Set (ℕ → ℝ) :=
    {ω : ℕ → ℝ | Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (ω n)) atTop (𝓝 c)}
  have hSg_meas : MeasurableSet S_g := measurableSet_cesaro_tendsto hg_meas c
  have hSg_ae : ∀ᵐ ω ∂markovChainLaw μ₀ κ, ω ∈ S_g :=
    (hharris.ae_tendsto_cesaro hinv hg_int μ₀).mono fun ω hω ↦ by
      simpa only [S_g, mem_ofPred_eq, c, ← hg_eq] using hω
  let N_null : Set ℝ := toMeasurable stat {x : ℝ | f x ≠ g x}
  have hN_meas : MeasurableSet N_null := measurableSet_toMeasurable stat _
  have hstatN : stat N_null = 0 := (measure_toMeasurable _).trans (ae_iff.mp hfg_ae)
  let E_ev : Set (ℕ → ℝ) := {ω : ℕ → ℝ | ∀ᶠ n in atTop, ω n ∉ N_null}
  have hEev_meas : MeasurableSet E_ev := by
    rw [show E_ev = ⋃ M : ℕ, ⋂ n ≥ M, (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' N_nullᶜ by
      ext ω; simp [E_ev, eventually_atTop]]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ hN_meas.compl.preimage (measurable_pi_apply n)
  have hEev_shift : shift ℝ ⁻¹' E_ev = E_ev := by
    ext ω; simp only [E_ev, mem_preimage, mem_ofPred_eq, shift_apply, eventually_atTop]
    exact ⟨fun ⟨M, hM⟩ ↦ ⟨M + 1, fun n hn ↦ by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hM (n - 1) (by omega)⟩,
      fun ⟨M, hM⟩ ↦ ⟨M, fun n hn ↦ hM (n + 1) (by omega)⟩⟩
  have hEev_stat : markovChainLaw stat κ E_ev = 1 := by
    have hall_null : markovChainLaw stat κ (⋃ n : ℕ, (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' N_null) = 0 :=
      measure_iUnion_null_iff.mpr fun n ↦ by
        rw [← Measure.map_apply (measurable_pi_apply n) hN_meas,
          Measure.markovChainLaw_map_eval, hinv.pow_comp n, hstatN]
    refine le_antisymm prob_le_one (((prob_compl_eq_zero_iff
      (MeasurableSet.iUnion fun n ↦ hN_meas.preimage (measurable_pi_apply n)).compl).mp
      (by rwa [compl_compl])).symm.trans_le (measure_mono fun ω hω ↦ ?_))
    rw [mem_compl_iff, mem_iUnion, not_exists] at hω; exact eventually_atTop.mpr ⟨0, fun n _ ↦ hω n⟩
  have hEev_ae : ∀ᵐ ω ∂markovChainLaw μ₀ κ, ω ∈ E_ev :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hEev_meas).mpr
      (hharris.markovChainLaw_eq_one_of_shift_invariant hEev_meas hEev_shift hEev_stat μ₀))
  have hcomb : ∀ᵐ ω ∂(ρ.map X), ω ∈ S_g ∩ E_ev := by
    rw [hlaw.map_eq]; exact hSg_ae.and hEev_ae
  filter_upwards [ae_of_ae_map hlaw.aemeasurable hcomb] with ξ ⟨hSgξ, hEvξ⟩
  exact tendsto_cesaro_of_eventually_eq
    (hEvξ.mono fun n hn ↦ Classical.byContradiction fun hne ↦
      hn (subset_toMeasurable stat {x : ℝ | f x ≠ g x} hne)) hSgξ

/-- Grid-sampled Cesàro ergodic theorem (`0`-indexed) for the storage workload driven by a
subcritical driftless subordinator. -/
theorem ae_tendsto_cesaro_storageWorkload_grid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {Δ : ℝ} (hΔ : 0 < Δ)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iio 0) = 0)
    {f : ℝ → ℝ} (hf : Integrable f (stationaryStorageLaw P J)) :
    ∀ᵐ p ∂(μ₀.prod P), Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, f (storageWorkload (max p.1 0) J ((n : ℝ) * Δ) p.2))
      atTop (𝓝 (∫ v, f v ∂stationaryStorageLaw P J)) := by
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  exact ae_tendsto_cesaro_of_hasLaw_markovChainLaw (isHarrisRecurrent_storageKernel h hmean hlt hΔ)
    (storageKernel_invariant_stationaryStorageLaw h hmean hlt hΔ.le)
    (hasLaw_storageWorkload_nat_markovChainLaw h.isLevyProcess hμ₀ hΔ.le) hf

/-- Grid-sampled Cesàro ergodic theorem (`1`-indexed) for the storage workload driven by a
subcritical driftless subordinator. -/
theorem ae_tendsto_cesaro_storageWorkload_grid_succ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {Δ : ℝ} (hΔ : 0 < Δ)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iio 0) = 0)
    {f : ℝ → ℝ} (hf : Integrable f (stationaryStorageLaw P J)) :
    ∀ᵐ p ∂(μ₀.prod P), Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, f (storageWorkload (max p.1 0) J (((n + 1 : ℕ) : ℝ) * Δ) p.2))
      atTop (𝓝 (∫ v, f v ∂stationaryStorageLaw P J)) := by
  filter_upwards [ae_tendsto_cesaro_storageWorkload_grid h hmean hlt hΔ hμ₀ hf] with p hp
  exact (cesaro_tendsto_shift_iff f (∫ v, f v ∂stationaryStorageLaw P J)
    (fun n ↦ storageWorkload (max p.1 0) J ((n : ℝ) * Δ) p.2)).mpr hp

/-- Sampling a storage workload process at cumulative sums `∑ j < n, max (T j) 0` of an
independent i.i.d. `expMeasure ξ` sequence yields a Markov chain with law
`markovChainLaw μ₀ (storageExpKernel P J hJ ξ)`. -/
theorem hasLaw_storageWorkload_exp_markovChainLaw {Ω Ω_T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_T] {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ}
    (hJ : IsLevyProcess P J) {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iio 0) = 0)
    {P_T : Measure Ω_T} [IsProbabilityMeasure P_T] {T : ℕ → Ω_T → ℝ} (hind : iIndepFun T P_T)
    {ξ : ℝ} (hT : ∀ j, HasLaw (T j) (expMeasure ξ) P_T) (hξ : 0 < ξ) :
    have := isMarkovKernel_storageExpKernel P J hJ hξ
    HasLaw (fun (p : (ℝ × Ω) × Ω_T) (n : ℕ) ↦
        storageWorkload (max p.1.1 0) J (∑ j ∈ Finset.range n, max (T j p.2) 0) p.1.2)
      (markovChainLaw μ₀ (storageExpKernel P J hJ ξ)) ((μ₀.prod P).prod P_T) := by
  have := isMarkovKernel_storageExpKernel P J hJ hξ
  have := isProbabilityMeasure_expMeasure hξ
  let T' : ℕ → Ω_T → ℝ := fun j ↦ (hT j).aemeasurable.mk (T j)
  have hT'_meas (j : ℕ) : Measurable (T' j) := (hT j).aemeasurable.measurable_mk
  have hT_ae : ∀ᵐ ω_T ∂P_T, ∀ j : ℕ, T j ω_T = T' j ω_T :=
    ae_all_iff.mpr fun j ↦ (hT j).aemeasurable.ae_eq_mk
  have hind' : iIndepFun T' P_T :=
    (iIndepFun_congr fun j ↦ (hT j).aemeasurable.ae_eq_mk).mp hind
  have hT' (j : ℕ) : HasLaw (T' j) (expMeasure ξ) P_T :=
    (hT j).congr (hT j).aemeasurable.ae_eq_mk.symm
  let X' (n : ℕ) (p : (ℝ × Ω) × Ω_T) : ℝ :=
    storageWorkload (max p.1.1 0) J (∑ j ∈ Finset.range n, max (T' j p.2) 0) p.1.2
  have hS'_meas (k : ℕ) : Measurable (fun ω_T : Ω_T ↦ ∑ j ∈ Finset.range k, max (T' j ω_T) 0) :=
    Finset.measurable_sum _ fun j _ ↦ (hT'_meas j).max measurable_const
  have hS'_nn (k : ℕ) (ω_T : Ω_T) : 0 ≤ ∑ j ∈ Finset.range k, max (T' j ω_T) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hX'm (n : ℕ) : Measurable (X' n) := by
    rw [show X' n = fun p : (ℝ × Ω) × Ω_T ↦
        storageWorkload (max p.1.1 0) J (max (∑ j ∈ Finset.range n, max (T' j p.2) 0) 0) p.1.2
        from funext fun p ↦ by simp [X', max_eq_left (hS'_nn n p.2)]]
    exact (measurable_storageWorkload_exp_prod hJ).comp
      ((measurable_fst.fst).prodMk (((hS'_meas n).comp measurable_snd).prodMk
        measurable_fst.snd))
  have hlaw' : HasLaw (fun p n ↦ X' n p) (markovChainLaw μ₀ (storageExpKernel P J hJ ξ))
      ((μ₀.prod P).prod P_T) := by
    rw [hasLaw_markovChainLaw_iff _ _ (fun n ↦ (hX'm n).aemeasurable)]
    refine ⟨?_, fun n ↦ ?_⟩
    · have hX0 : X' 0 = (fun x : ℝ ↦ max (id x) 0) ∘ Prod.fst ∘ Prod.fst := by
        ext p
        dsimp only [X', Function.comp_def, id_eq]
        rw [Finset.range_zero, Finset.sum_empty,
          storageWorkload_zero (le_max_right p.1.1 0) (hJ.zero_apply p.1.2)]
      rw [hX0, ← Measure.map_map (measurable_id.max measurable_const)
          (measurable_fst.comp measurable_fst),
        ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul, Measure.map_fst_prod, measure_univ, one_smul]
      have hae : (fun x : ℝ ↦ max (id x) 0) =ᵐ[μ₀] id :=
        (ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_le.mp hx) hμ₀)).mono fun x hx ↦
          max_eq_left hx
      exact (Measure.map_congr hae).trans Measure.map_id
    · let pref (p : (ℝ × Ω) × Ω_T) (i : Fin (n + 1)) : ℝ := X' i p
      let Tlt (ω_T : Ω_T) (j : Finset.range n) : ℝ := T' j.val ω_T
      have hTlt_meas : Measurable Tlt := measurable_pi_iff.mpr fun j ↦ hT'_meas j.val
      have hind_split : IndepFun Tlt (T' n) P_T := by
        have hdisj : Disjoint (Finset.range n) {n} :=
          Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
        exact (hind'.indepFun_finset (Finset.range n) {n} hdisj hT'_meas).comp
          measurable_id (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
      have hmap_split : P_T.map (fun ω_T ↦ (Tlt ω_T, T' n ω_T)) =
          (P_T.map Tlt).prod (expMeasure ξ) := by
        rw [hind_split.map_prod_eq_prod_map_map hTlt_meas.aemeasurable (hT'_meas n).aemeasurable,
          (hT' n).map_eq]
      let τFun (u : Finset.range n → ℝ) (i : Fin (n + 1)) : ℝ :=
        ∑ j ∈ (Finset.range n).attach, if j.val < i.val then max (u j) 0 else 0
      have hτ_eq (ω_T : Ω_T) (i : Fin (n + 1)) :
          τFun (Tlt ω_T) i = ∑ j ∈ Finset.range i.val, max (T' j ω_T) 0 := by
        dsimp only [τFun, Tlt]
        rw [Finset.sum_attach (Finset.range n)
          (fun j ↦ if j < i.val then max (T' j ω_T) 0 else 0),
          ← Finset.sum_filter,
          show (Finset.range n).filter (fun j ↦ j < i.val) = Finset.range i.val from by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt), h⟩⟩]
      have hτ0 (u : Finset.range n → ℝ) (i : Fin (n + 1)) : 0 ≤ τFun u i :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
      have hτle (u : Finset.range n → ℝ) (i : Fin (n + 1)) : τFun u i ≤ τFun u (Fin.last n) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hjn : j.val < (Fin.last n : ℕ) := by
            simpa [Fin.val_last] using Finset.mem_range.mp j.property
          by_cases h1 : j.val < i.val
          · simp only [h1, hjn, ↓reduceIte, le_rfl]
          · simp only [h1, ↓reduceIte]; split_ifs; exact le_max_right _ _
      have hτm (i : Fin (n + 1)) : Measurable fun u : Finset.range n → ℝ ↦ τFun u i :=
        Finset.measurable_sum _ fun j _ ↦ by
          by_cases h1 : j.val < i.val
          · simp only [h1, ↓reduceIte]; exact (measurable_pi_apply j).max measurable_const
          · simp only [h1, ↓reduceIte]; exact measurable_const
      have hprefm : Measurable pref := measurable_pi_iff.mpr fun i ↦ hX'm i.val
      refine Measure.ext fun E hE ↦ ?_
      rw [Measure.map_apply (hprefm.prodMk (hX'm (n + 1))) hE, Measure.compProd_apply hE,
        prefixLaw_def, blockLaw_def, lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hprefm]
      let stepPre (q : ℝ × Ω) (u : Finset.range n → ℝ) (i : Fin (n + 1)) : ℝ :=
        storageWorkload (max q.1 0) J (τFun u i) q.2
      let stepNext (q : ℝ × Ω) (u : Finset.range n → ℝ) (t : ℝ) (ω' : Ω) : ℝ :=
        storageWorkload (max (stepPre q u (Fin.last n)) 0) J (max t 0) ω'
      have hstepPre_m : Measurable (fun r : (ℝ × Ω) × (Finset.range n → ℝ) ↦ stepPre r.1 r.2) :=
        measurable_pi_iff.mpr fun i ↦ by
          rw [show (fun r : (ℝ × Ω) × (Finset.range n → ℝ) ↦ stepPre r.1 r.2 i) = fun r ↦
              storageWorkload (max r.1.1 0) J (max (τFun r.2 i) 0) r.1.2 from
            funext fun r ↦ by simp [stepPre, max_eq_left (hτ0 r.2 i)]]
          exact (measurable_storageWorkload_exp_prod hJ).comp
            ((measurable_fst.comp measurable_fst).prodMk
              (((hτm i).comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
      have hG_m : Measurable (fun r : ((ℝ × Ω) × (Finset.range n → ℝ)) × (ℝ × Ω) ↦
          E.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (stepPre r.1.1 r.1.2, stepNext r.1.1 r.1.2 r.2.1 r.2.2)) :=
        (measurable_const.indicator hE).comp ((hstepPre_m.comp measurable_fst).prodMk
          ((measurable_storageWorkload_exp_prod hJ).comp
            (((measurable_pi_apply (Fin.last n)).comp (hstepPre_m.comp measurable_fst)).prodMk
              measurable_snd)))
      let F_E (u : Finset.range n → ℝ) (t : ℝ) : ℝ≥0∞ :=
        (μ₀.prod P) {q : ℝ × Ω | (stepPre q u,
          storageWorkload (max q.1 0) J (τFun u (Fin.last n) + max t 0) q.2) ∈ E}
      have hFE_meas : Measurable (fun p : (Finset.range n → ℝ) × ℝ ↦ F_E p.1 p.2) := by
        have h2 : Measurable (fun r : ((Finset.range n → ℝ) × ℝ) × (ℝ × Ω) ↦
            storageWorkload (max r.2.1 0) J (τFun r.1.1 (Fin.last n) + max r.1.2 0) r.2.2) := by
          rw [show (fun r : ((Finset.range n → ℝ) × ℝ) × (ℝ × Ω) ↦
                storageWorkload (max r.2.1 0) J (τFun r.1.1 (Fin.last n) + max r.1.2 0) r.2.2) =
              fun r ↦ storageWorkload (max r.2.1 0) J
                (max (τFun r.1.1 (Fin.last n) + max r.1.2 0) 0) r.2.2 from funext fun r ↦ by
            rw [max_eq_left (add_nonneg (hτ0 r.1.1 (Fin.last n)) (le_max_right _ _))]]
          exact (measurable_storageWorkload_exp_prod hJ).comp
            ((measurable_fst.comp measurable_snd).prodMk
              ((((hτm (Fin.last n)).comp (measurable_fst.comp measurable_fst)).add
                ((measurable_snd.comp measurable_fst).max measurable_const)).prodMk
                (measurable_snd.comp measurable_snd)))
        exact measurable_measure_prodMk_left (((hstepPre_m.comp
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk h2) hE)
      have hFE_eq (u : Finset.range n → ℝ) (t : ℝ) :
          F_E u t = ∫⁻ q : ℝ × Ω, ∫⁻ ω' : Ω,
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (stepPre q u, stepNext q u t ω') ∂P ∂(μ₀.prod P) := by
        have hcore := map_storageWorkload_prefix_step hJ μ₀ n (hτ0 u) (hτle u) (le_max_right t 0)
        have heval := congrArg (fun M : Measure ((Fin (n + 1) → ℝ) × ℝ) ↦ M E) hcore
        have hm1 : Measurable (fun q : ℝ × Ω ↦ stepPre q u) :=
          hstepPre_m.comp (measurable_id.prodMk (measurable_const (a := u)))
        have hm2 : Measurable (fun q : ℝ × Ω ↦
            storageWorkload (max q.1 0) J (τFun u (Fin.last n) + max t 0) q.2) := by
          rw [show (fun q : ℝ × Ω ↦
                storageWorkload (max q.1 0) J (τFun u (Fin.last n) + max t 0) q.2) =
              fun q ↦ storageWorkload (max q.1 0) J
                (max (τFun u (Fin.last n) + max t 0) 0) q.2 from funext fun q ↦ by
            rw [max_eq_left (add_nonneg (hτ0 u (Fin.last n)) (le_max_right t 0))]]
          exact measurable_storageWorkload_init_max hJ (τFun u (Fin.last n) + max t 0)
        rw [Measure.map_apply (hm1.prodMk hm2) hE, Measure.compProd_apply hE,
          lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hm1] at heval
        refine heval.trans (lintegral_congr fun q ↦ ?_)
        rw [Kernel.comap_apply, storageKernel_apply, max_eq_left (le_max_right t 0),
          Measure.map_apply (hJ.measurable_storageWorkload _ (le_max_right t 0))
            (hE.preimage measurable_prodMk_left),
          ← lintegral_indicator_one ((hE.preimage measurable_prodMk_left).preimage
            (hJ.measurable_storageWorkload _ (le_max_right t 0)))]
        rfl
      have hstep_lhs : ((μ₀.prod P).prod P_T) ((fun p ↦ (pref p, X' (n + 1) p)) ⁻¹' E) =
          ∫⁻ u, ∫⁻ t, F_E u t ∂expMeasure ξ ∂(P_T.map Tlt) := by
        have hS_m := (hprefm.prodMk (hX'm (n + 1))) hE
        have hf_ind : Measurable (((fun p : (ℝ × Ω) × Ω_T ↦ (pref p, X' (n + 1) p)) ⁻¹' E).indicator
            (fun _ ↦ (1 : ℝ≥0∞))) :=
          measurable_const.indicator hS_m
        rw [← lintegral_indicator_one hS_m]
        change (∫⁻ a, ((fun p : (ℝ × Ω) × Ω_T ↦ (pref p, X' (n + 1) p)) ⁻¹' E).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) a ∂((μ₀.prod P).prod P_T)) = _
        rw [MeasureTheory.lintegral_prod_symm _ hf_ind.aemeasurable]
        have hswap_eq (ω_T : Ω_T) :
            (∫⁻ q : ℝ × Ω, ((fun p ↦ (pref p, X' (n + 1) p)) ⁻¹' E).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (q, ω_T) ∂(μ₀.prod P)) = F_E (Tlt ω_T) (T' n ω_T) := by
          have hpre : (fun q : ℝ × Ω ↦ (pref (q, ω_T), X' (n + 1) (q, ω_T))) ⁻¹' E =
              {q : ℝ × Ω | (stepPre q (Tlt ω_T),
                storageWorkload (max q.1 0) J (τFun (Tlt ω_T) (Fin.last n) + max (T' n ω_T) 0)
                  q.2) ∈ E} := by
            ext q; simp only [mem_preimage, mem_ofPred_eq, pref, stepPre, X', hτ_eq ω_T,
              Fin.val_last, Finset.sum_range_succ]
          have hpre_m : MeasurableSet {q : ℝ × Ω | (stepPre q (Tlt ω_T),
              storageWorkload (max q.1 0) J (τFun (Tlt ω_T) (Fin.last n) + max (T' n ω_T) 0)
                q.2) ∈ E} := by
            rw [← hpre]; exact hS_m.preimage (measurable_id.prodMk measurable_const)
          have hind_eq : (fun q : ℝ × Ω ↦
              ((fun p ↦ (pref p, X' (n + 1) p)) ⁻¹' E).indicator
                (fun _ ↦ (1 : ℝ≥0∞)) (q, ω_T)) =
              ({q : ℝ × Ω | (stepPre q (Tlt ω_T),
                storageWorkload (max q.1 0) J (τFun (Tlt ω_T) (Fin.last n) + max (T' n ω_T) 0)
                  q.2) ∈ E}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            ext q
            by_cases hq : (pref (q, ω_T), X' (n + 1) (q, ω_T)) ∈ E
            · have hq' : q ∈ {q : ℝ × Ω | (stepPre q (Tlt ω_T),
                  storageWorkload (max q.1 0) J (τFun (Tlt ω_T) (Fin.last n) + max (T' n ω_T) 0)
                    q.2) ∈ E} := hpre ▸ hq
              rw [Set.indicator_of_mem (show (q, ω_T) ∈ _ from hq), Set.indicator_of_mem hq']
            · have hq' : q ∉ {q : ℝ × Ω | (stepPre q (Tlt ω_T),
                  storageWorkload (max q.1 0) J (τFun (Tlt ω_T) (Fin.last n) + max (T' n ω_T) 0)
                    q.2) ∈ E} := hpre ▸ hq
              rw [Set.indicator_of_notMem (show (q, ω_T) ∉ _ from hq),
                Set.indicator_of_notMem hq']
          rw [lintegral_congr (fun q ↦ congrFun hind_eq q)]
          exact lintegral_indicator_one hpre_m
        calc ∫⁻ ω_T, ∫⁻ q, ((fun p ↦ (pref p, X' (n + 1) p)) ⁻¹' E).indicator
                (fun _ ↦ (1 : ℝ≥0∞)) (q, ω_T) ∂(μ₀.prod P) ∂P_T
            = ∫⁻ ω_T, F_E (Tlt ω_T) (T' n ω_T) ∂P_T := lintegral_congr hswap_eq
          _ = ∫⁻ z : (Finset.range n → ℝ) × ℝ, F_E z.1 z.2
                ∂(P_T.map (fun ω_T ↦ (Tlt ω_T, T' n ω_T))) :=
              (lintegral_map hFE_meas (hTlt_meas.prodMk (hT'_meas n))).symm
          _ = ∫⁻ u, ∫⁻ t, F_E u t ∂expMeasure ξ ∂(P_T.map Tlt) := by
              rw [hmap_split, MeasureTheory.lintegral_prod _ hFE_meas.aemeasurable]
      have hG_swap1 (u : Finset.range n → ℝ) :
          ∫⁻ t, (∫⁻ q : ℝ × Ω, ∫⁻ ω' : Ω,
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (stepPre q u, stepNext q u t ω') ∂P ∂(μ₀.prod P))
            ∂expMeasure ξ =
          ∫⁻ q : ℝ × Ω, ∫⁻ t, ∫⁻ ω' : Ω,
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (stepPre q u, stepNext q u t ω')
              ∂P ∂expMeasure ξ ∂(μ₀.prod P) := by
        refine lintegral_lintegral_swap ?_
        have h1 : Measurable (fun b : (ℝ × (ℝ × Ω)) × Ω ↦
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (stepPre b.1.2 u, stepNext b.1.2 u b.1.1 b.2)) :=
          hG_m.comp (((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        exact h1.lintegral_prod_right'.aemeasurable
      rw [hstep_lhs]
      calc ∫⁻ u, ∫⁻ t, F_E u t ∂expMeasure ξ ∂(P_T.map Tlt)
          = ∫⁻ u, ∫⁻ q : ℝ × Ω, ∫⁻ t, ∫⁻ ω' : Ω,
              E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (stepPre q u, stepNext q u t ω')
                ∂P ∂expMeasure ξ ∂(μ₀.prod P) ∂(P_T.map Tlt) := lintegral_congr fun u ↦ by
            simp_rw [hFE_eq u]; exact hG_swap1 u
        _ = ∫⁻ u, ∫⁻ q : ℝ × Ω,
              ((storageExpKernel P J hJ ξ (stepPre q u (Fin.last n))))
                (Prod.mk (stepPre q u) ⁻¹' E) ∂(μ₀.prod P) ∂(P_T.map Tlt) :=
            lintegral_congr fun u ↦ lintegral_congr fun q ↦ by
              have hprod_int : ∫⁻ p : ℝ × Ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞))
                  (stepPre q u, stepNext q u p.1 p.2) ∂((expMeasure ξ).prod P) =
                ((storageExpKernel P J hJ ξ (stepPre q u (Fin.last n))))
                  (Prod.mk (stepPre q u) ⁻¹' E) := by
                let hm_ω : Measurable (fun p : ℝ × Ω ↦
                    storageWorkload (max (stepPre q u (Fin.last n)) 0) J (max p.1 0) p.2) :=
                  (measurable_storageWorkload_exp_prod hJ).comp measurable_prodMk_left
                rw [storageExpKernel_apply,
                  Measure.map_apply hm_ω (hE.preimage measurable_prodMk_left),
                  ← lintegral_indicator_one (hm_ω (hE.preimage measurable_prodMk_left))]
                rfl
              have hm_prod_q : Measurable (fun p : ℝ × Ω ↦
                  E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (stepPre q u, stepNext q u p.1 p.2)) :=
                hG_m.comp ((measurable_const (a := (q, u))).prodMk measurable_id)
              rw [← hprod_int, MeasureTheory.lintegral_prod (fun p : ℝ × Ω ↦
                  E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (stepPre q u, stepNext q u p.1 p.2))
                hm_prod_q.aemeasurable]
        _ = ∫⁻ ω_T, ∫⁻ q : ℝ × Ω,
              ((storageExpKernel P J hJ ξ (X' n (q, ω_T)))) (Prod.mk (pref (q, ω_T)) ⁻¹' E)
              ∂(μ₀.prod P) ∂P_T := by
            let κc := (storageExpKernel P J hJ ξ).comap
              (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n)) (measurable_pi_apply (Fin.last n))
            have hm_u : Measurable fun u : Finset.range n → ℝ ↦ ∫⁻ q : ℝ × Ω,
                ((storageExpKernel P J hJ ξ (stepPre q u (Fin.last n))))
                  (Prod.mk (stepPre q u) ⁻¹' E) ∂(μ₀.prod P) := by
              have hm_pair : Measurable fun r : (Finset.range n → ℝ) × (ℝ × Ω) ↦
                  (κc (stepPre r.2 r.1)) (Prod.mk (stepPre r.2 r.1) ⁻¹' E) :=
                (Kernel.measurable_kernel_prodMk_left hE).comp (hstepPre_m.comp measurable_swap)
              simpa only [κc, Kernel.comap_apply] using hm_pair.lintegral_prod_right'
            rw [lintegral_map hm_u hTlt_meas]
            refine lintegral_congr fun ω_T ↦ lintegral_congr fun q ↦ ?_
            simp only [pref, X', stepPre, hτ_eq ω_T, Fin.val_last]
        _ = ∫⁻ p : (ℝ × Ω) × Ω_T,
              (((storageExpKernel P J hJ ξ).comap (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n))
                (measurable_pi_apply (Fin.last n))) (pref p)) (Prod.mk (pref p) ⁻¹' E)
              ∂((μ₀.prod P).prod P_T) := by
            have hm_p : Measurable fun p : (ℝ × Ω) × Ω_T ↦
                (((storageExpKernel P J hJ ξ).comap (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n))
                  (measurable_pi_apply (Fin.last n))) (pref p)) (Prod.mk (pref p) ⁻¹' E) :=
              (Kernel.measurable_kernel_prodMk_left hE).comp hprefm
            rw [MeasureTheory.lintegral_prod_symm _ hm_p.aemeasurable]
            refine lintegral_congr fun ω_T ↦ lintegral_congr fun q ↦ ?_
            rw [Kernel.comap_apply]; rfl
  have hae_path : (fun p : (ℝ × Ω) × Ω_T ↦ fun n : ℕ ↦
        storageWorkload (max p.1.1 0) J (∑ j ∈ Finset.range n, max (T j p.2) 0) p.1.2) =ᵐ[
        (μ₀.prod P).prod P_T] fun p n ↦ X' n p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hT_ae] with p hp
    ext n; simp [X', hp]
  exact hlaw'.congr hae_path

/-- Exponential-horizon Cesàro ergodic theorem (`0`-indexed) for the storage workload driven by a
subcritical driftless subordinator. -/
theorem ae_tendsto_cesaro_storageWorkload_exp {Ω Ω_T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_T] {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) {P_T : Measure Ω_T} [IsProbabilityMeasure P_T]
    {T : ℕ → Ω_T → ℝ} (hind : iIndepFun T P_T) {ξ : ℝ}
    (hT : ∀ j, HasLaw (T j) (expMeasure ξ) P_T) (hξ : 0 < ξ)
    {f : ℝ → ℝ} (hf : Integrable f (stationaryStorageLaw P J)) :
    ∀ᵐ p ∂((μ₀.prod P).prod P_T), Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        f (storageWorkload (max p.1.1 0) J (∑ j ∈ Finset.range n, T j p.2) p.1.2))
      atTop (𝓝 (∫ v, f v ∂stationaryStorageLaw P J)) := by
  have := isMarkovKernel_storageExpKernel P J h.isLevyProcess hξ
  have := h.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
  have hmax := ae_tendsto_cesaro_of_hasLaw_markovChainLaw
    (isHarrisRecurrent_storageExpKernel h hmean hlt hξ)
    (storageExpKernel_invariant_stationaryStorageLaw h hmean hlt hξ)
    (hasLaw_storageWorkload_exp_markovChainLaw h.isLevyProcess hμ₀ hind hT hξ) hf
  have hpos : ∀ᵐ p ∂((μ₀.prod P).prod P_T), ∀ j : ℕ, 0 < T j p.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_all_iff.mpr fun j ↦ ae_pos_of_hasLaw_expMeasure (hT j))
  filter_upwards [hmax, hpos] with p hp hTpos
  refine hp.congr fun N ↦ congrArg _ (Finset.sum_congr rfl fun n _ ↦ ?_)
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ max_eq_left (hTpos j).le

/-- Exponential-horizon Cesàro ergodic theorem (`1`-indexed) for the storage workload driven by a
subcritical driftless subordinator. -/
theorem ae_tendsto_cesaro_storageWorkload_exp_succ {Ω Ω_T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_T] {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q)
    (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1) {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iio 0) = 0) {P_T : Measure Ω_T} [IsProbabilityMeasure P_T]
    {T : ℕ → Ω_T → ℝ} (hind : iIndepFun T P_T) {ξ : ℝ}
    (hT : ∀ j, HasLaw (T j) (expMeasure ξ) P_T) (hξ : 0 < ξ)
    {f : ℝ → ℝ} (hf : Integrable f (stationaryStorageLaw P J)) :
    ∀ᵐ p ∂((μ₀.prod P).prod P_T), Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        f (storageWorkload (max p.1.1 0) J (∑ j ∈ Finset.range (n + 1), T j p.2) p.1.2))
      atTop (𝓝 (∫ v, f v ∂stationaryStorageLaw P J)) := by
  filter_upwards [ae_tendsto_cesaro_storageWorkload_exp h hmean hlt hμ₀ hind hT hξ hf] with p hp
  exact (cesaro_tendsto_shift_iff f (∫ v, f v ∂stationaryStorageLaw P J)
    (fun n ↦ storageWorkload (max p.1.1 0) J (∑ j ∈ Finset.range n, T j p.2) p.1.2)).mpr hp

end MarkovChainCesaro

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/
section Witnesses

/-- **Non-vacuity witness** for `gammaProcess 1 (1 / 2)` (mean jump rate `1 / 2 < 1`): verifies
invariance, global Harris recurrence, total-variation convergence of both `storageKernel` and
`storageExpKernel`, and almost-sure Cesàro convergence of the empirical emptiness frequency to
`1 / 2` along both grid and i.i.d. `expMeasure 1` observation horizons. -/
theorem gammaStorage_markovChain_witness :
    let Q := gammaLevyMeasure 1 (1 / 2)
    let J := gammaProcess 1 (1 / 2)
    let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
    let hlaw := hasZeroDriftSubordinatorLaw_gammaProcess (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2)
    let P_T : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
    let T : ℕ → (ℕ → ℝ) → ℝ := fun j ω_T ↦ ω_T j
    (storageKernel P J hlaw.isLevyProcess 1).Invariant (stationaryStorageLaw P J) ∧
      (storageKernel P J hlaw.isLevyProcess 1).IsHarrisRecurrent (stationaryStorageLaw P J) ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ ↦
        tvDist (((storageKernel P J hlaw.isLevyProcess 1) ^ n) x) (stationaryStorageLaw P J))
        atTop (𝓝 0)) ∧
      (have := isMarkovKernel_storageExpKernel P J hlaw.isLevyProcess one_pos;
        (storageExpKernel P J hlaw.isLevyProcess 1).Invariant (stationaryStorageLaw P J) ∧
        (storageExpKernel P J hlaw.isLevyProcess 1).IsHarrisRecurrent (stationaryStorageLaw P J)) ∧
      (∀ᵐ p ∂((Measure.dirac (0 : ℝ)).prod P), Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
          (storageWorkload (max p.1 0) J (n : ℝ) p.2)) atTop (𝓝 (1 / 2))) ∧
      (∀ᵐ p ∂(((Measure.dirac (0 : ℝ)).prod P).prod P_T), Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
          (storageWorkload (max p.1.1 0) J (∑ j ∈ Finset.range (n + 1), T j p.2) p.1.2))
        atTop (𝓝 (1 / 2))) := by
  intro Q J P hlaw P_T T
  have ha : (0 : ℝ) < 1 := one_pos; have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hmean := integrableOn_id_gammaLevyMeasure ha hb
  have hmv : ∫ x in Ioi (0 : ℝ), x ∂Q = 1 / 2 := by
    simpa [Q] using integral_Ioi_id_gammaLevyMeasure ha hb
  have hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1 := by linarith
  have hμ₀ : (Measure.dirac (0 : ℝ)) (Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]; simp
  let f : ℝ → ℝ := ({0} : Set ℝ).indicator (fun _ ↦ 1)
  have hf : Integrable f (stationaryStorageLaw P J) := by
    have := hlaw.isLevyProcess.isProbabilityMeasure_stationaryStorageLaw
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)
  have hcf : ∫ v, f v ∂stationaryStorageLaw P J = 1 / 2 := by
    rw [integral_indicator (measurableSet_singleton 0), setIntegral_const, smul_eq_mul, mul_one,
      hlaw.measureReal_stationaryStorageLaw_singleton_zero hmean hlt, hmv]
    norm_num
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have hind : iIndepFun T P_T := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hT : ∀ j, HasLaw (T j) (expMeasure 1) P_T :=
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw
  have hgrid := ae_tendsto_cesaro_storageWorkload_grid hlaw hmean hlt one_pos hμ₀ hf
  have hexp := ae_tendsto_cesaro_storageWorkload_exp_succ hlaw hmean hlt hμ₀ hind hT one_pos hf
  rw [hcf] at hgrid hexp
  refine ⟨storageKernel_invariant_stationaryStorageLaw hlaw hmean hlt zero_le_one,
    isHarrisRecurrent_storageKernel hlaw hmean hlt one_pos,
    tendsto_tvDist_storageKernel_pow hlaw hmean hlt one_pos,
    ⟨storageExpKernel_invariant_stationaryStorageLaw hlaw hmean hlt one_pos,
     isHarrisRecurrent_storageExpKernel hlaw hmean hlt one_pos⟩,
    ?_, hexp⟩
  filter_upwards [hgrid] with p hp
  simpa only [f, J, mul_one] using hp

/-- **Deterministic zero-jump witness** (`Q = 0`, `J ≡ 0` on `Measure.dirac true`): verifies
stationarity and Harris recurrence of `Measure.dirac 0` for both `storageKernel` and
`storageExpKernel`, together with finite-time absorption at `0`. -/
theorem zeroJumpStorage_markovChain_witness :
    let P : Measure Bool := Measure.dirac true
    let J : ℝ → Bool → ℝ := fun _ _ ↦ 0
    let hlaw := zeroJumpStorage_stationaryStorageLaw_witness.1
    (storageKernel P J hlaw.isLevyProcess 1).Invariant (Measure.dirac 0) ∧
      (storageKernel P J hlaw.isLevyProcess 1).IsHarrisRecurrent (Measure.dirac 0) ∧
      (have := isMarkovKernel_storageExpKernel P J hlaw.isLevyProcess one_pos;
        (storageExpKernel P J hlaw.isLevyProcess 1).Invariant (Measure.dirac 0) ∧
        (storageExpKernel P J hlaw.isLevyProcess 1).IsHarrisRecurrent (Measure.dirac 0)) ∧
      ∀ (x : ℝ) (n : ℕ), 1 ≤ n → x ≤ (n : ℝ) →
        ((storageKernel P J hlaw.isLevyProcess 1) ^ n) x = Measure.dirac 0 := by
  intro P J hlaw
  have hstat := zeroJumpStorage_stationaryStorageLaw_witness.2.1
  have hmean : IntegrableOn id (Ioi (0 : ℝ)) (0 : Measure ℝ) :=
    integrable_zero_measure.integrableOn
  have hlt : ∫ x in Ioi (0 : ℝ), x ∂(0 : Measure ℝ) < 1 := by simp
  refine ⟨?_, ?_, ⟨?_, ?_⟩, fun x n hn hxn ↦ ?_⟩
  · rw [← hstat]; exact storageKernel_invariant_stationaryStorageLaw hlaw hmean hlt zero_le_one
  · rw [← hstat]; exact isHarrisRecurrent_storageKernel hlaw hmean hlt one_pos
  · rw [← hstat]; exact storageExpKernel_invariant_stationaryStorageLaw hlaw hmean hlt one_pos
  · rw [← hstat]; exact isHarrisRecurrent_storageExpKernel hlaw hmean hlt one_pos
  · rw [storageKernel_pow_eq hlaw.isLevyProcess zero_le_one hn, storageKernel_apply,
      max_eq_left (mul_nonneg (Nat.cast_nonneg n) zero_le_one), mul_one]
    have hV (b : Bool) : storageWorkload (max x 0) J (n : ℝ) b = 0 := by
      have hsup : sInf ((fun s : ℝ ↦ -s) '' Icc 0 (n : ℝ)) = -(n : ℝ) := le_antisymm
        (csInf_le ⟨-(n : ℝ), fun _ ⟨_, hs, h⟩ ↦ h ▸ neg_le_neg hs.2⟩
          ⟨(n : ℝ), ⟨Nat.cast_nonneg n, le_rfl⟩, rfl⟩)
        (le_csInf ⟨0, ⟨0, ⟨le_rfl, Nat.cast_nonneg n⟩, neg_zero⟩⟩
          fun _ ⟨_, hs, h⟩ ↦ h ▸ neg_le_neg hs.2)
      rw [storageWorkload_apply, skorokhodReflect_eq_max_sub_sInf]
      simp_rw [J, zero_sub, hsup]
      rw [sub_neg_eq_add, neg_add_cancel]
      exact max_eq_right (by linarith [max_le hxn (Nat.cast_nonneg n)])
    rw [show (fun ω : Bool ↦ storageWorkload (max x 0) J (n : ℝ) ω) = fun _ ↦ 0 from funext hV,
      Measure.map_const, measure_univ, one_smul]

/-- **Boundary sharpness witness**: at `n = 0` and negative initial state `x = -1`,
`((storageKernel P J hJ 1) ^ 0) (-1) = Measure.dirac (-1)` whereas
`storageKernel P J hJ ((0 : ℕ) * 1) (-1) = Measure.dirac 0`, confirming why `1 ≤ n` is sharp in
the kernel power identities and why `μ₀ (Iio 0) = 0` is sharp in the path-law realizations. -/
theorem storageKernel_pow_zero_ne_witness :
    let P : Measure Bool := Measure.dirac true
    let J : ℝ → Bool → ℝ := fun _ _ ↦ 0
    let hJ := zeroJumpStorage_stationaryStorageLaw_witness.1.isLevyProcess
    ((storageKernel P J hJ 1) ^ 0) (-1) ≠ storageKernel P J hJ ((0 : ℕ) * 1) (-1) := by
  intro P J hJ heq
  have h1 : (((storageKernel P J hJ 1) ^ 0) (-1)) ({-1} : Set ℝ) = 1 := by
    simp [Kernel.one_def, Kernel.id_apply, Measure.dirac_apply']
  have h2 : (storageKernel P J hJ ((0 : ℕ) * 1) (-1)) ({-1} : Set ℝ) = 0 := by
    rw [Nat.cast_zero, zero_mul, storageKernel_apply, max_eq_left le_rfl,
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    have hV0 (b : Bool) : storageWorkload 0 J 0 b = 0 :=
      storageWorkload_zero le_rfl (hJ.zero_apply b)
    simp_rw [hV0]
    rw [Measure.map_const, measure_univ, one_smul,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [heq] at h1; exact one_ne_zero (h1.symm.trans h2)

end Witnesses

end ProbabilityTheory
