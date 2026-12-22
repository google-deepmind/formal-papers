module

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.StripInduction

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.Probability.RandomMeasure.Law

/-!
# Canonical, Scaled, and Diffuse Record-Value and Record-Time Point Processes

This module upgrades the downward strip induction from `StripInduction` via the generating
rational-interval cylinder π-system on locally finite measures to prove Resnick's (§4.1–4.4)
canonical, positively scaled, and general-diffuse record-value and record-time Poisson random
measure theorems, together with the Poisson–Gamma record-count tail identity and a finite-horizon
negative witness.

## Main declarations

- `ProbabilityTheory.isPoissonRandomMeasure_recordValueMeasureLoc_canonical`,
  `ProbabilityTheory.isPoissonRandomMeasure_recordValueMeasure_canonical`,
  `ProbabilityTheory.isPoissonRandomMeasure_recordValueMeasureLoc_smul`,
  `ProbabilityTheory.isPoissonRandomMeasure_recordValueMeasure_smul`: the record-value projection of
  a canonical or positively scaled (`c • canonicalRecordIntensity`, `0 < c < ∞`) planar Poisson
  random measure is a unit-rate Poisson random measure (`volume`).
- `ProbabilityTheory.isPoissonRandomMeasure_recordValueMeasureLoc_of_strictMono`,
  `ProbabilityTheory.isPoissonRandomMeasure_map_recordValueMeasureLoc_of_strictMono`: general
  diffuse value-intensity record-value Poisson theorems via strictly increasing transformations.
- `ProbabilityTheory.isPoissonRandomMeasure_recordTimeMeasureLoc_canonical`,
  `ProbabilityTheory.isPoissonRandomMeasure_recordTimeMeasure_canonical`,
  `ProbabilityTheory.isPoissonRandomMeasure_recordTimeMeasureLoc_smul`,
  `ProbabilityTheory.isPoissonRandomMeasure_recordTimeMeasure_smul`,
  `ProbabilityTheory.hasLaw_recordTimeMeasureLoc_Ioc_canonical`: Resnick's record-time Poisson
  theorems on `(0, ∞)` with intensity `invTimeMeasure` (`t⁻¹ dt`) and `log (b / a)` interval rates.
- `ProbabilityTheory.probReal_recordValueMeasureLoc_Ioc_gt_eq_gammaMeasure`,
  `ProbabilityTheory.not_isPoissonRandomMeasure_recordValueMeasureLoc_finiteHorizon`:
  Poisson–Gamma tail bridge for record counts and finite-horizon negative witness.

## References

* Boyuan Zhao, *On record behaviours of returns for interval maps*, arXiv:2610.39928 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

section CanonicalRecordValuePRM

/-! ### Upgrading grid PGFs to the full Poisson random measure theorem -/

private lemma hasLaw_recordValueMeasureLoc_Ioc_vec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity)
    (d : ℕ) (a : Fin (d + 1) → ℝ) (ha : StrictMono a) :
    P.map (fun ω (i : Fin d) ↦ recordValueMeasureLoc (N ω) (Ioc (a i.castSucc) (a i.succ))) =
      (volume : Measure ℝ).poissonLaw.map
        (fun μ (i : Fin d) ↦ μ (Ioc (a i.castSucc) (a i.succ))) := by
  let := hN.isProbabilityMeasure
  have hP_vol : IsPoissonRandomMeasure (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ) :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
      Measure.laplaceFunctional_poissonLaw (volume : Measure ℝ) hf
  let := hP_vol.isProbabilityMeasure
  have hm_vec : Measurable fun μ : Measure ℝ ↦ fun i : Fin d ↦ μ (Ioc (a i.castSucc) (a i.succ)) :=
    measurable_pi_iff.mpr fun i ↦ Measure.measurable_coe measurableSet_Ioc
  let : IsProbabilityMeasure (P.map fun ω (i : Fin d) ↦
      recordValueMeasureLoc (N ω) (Ioc (a i.castSucc) (a i.succ))) :=
    (Measure.isProbabilityMeasure_map_iff (hm_vec.comp
      (measurable_recordValueMeasureLoc.comp hN.measurable)).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((volume : Measure ℝ).poissonLaw.map fun μ (i : Fin d) ↦
      μ (Ioc (a i.castSucc) (a i.succ))) :=
    (Measure.isProbabilityMeasure_map_iff hm_vec.aemeasurable).mpr inferInstance
  refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun n ↦ ?_
  have hprod_meas : Measurable fun x : Fin d → ℝ≥0∞ ↦
      ∏ i : Fin d, EReal.exp (-(x i : EReal)) ^ n i := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have hm1 : Measurable fun x : Fin d → ℝ≥0∞ ↦ EReal.exp (-(x i : EReal)) := by fun_prop
    exact hm1.pow_const (n i)
  have hm_lhs : Measurable fun ω ↦ fun i : Fin d ↦
      recordValueMeasureLoc (N ω) (Ioc (a i.castSucc) (a i.succ)) :=
    hm_vec.comp (measurable_recordValueMeasureLoc.comp hN.measurable)
  rw [lintegral_map hprod_meas hm_lhs, lintegral_map hprod_meas hm_vec]
  -- Evaluate LHS via `lintegral_firstExceedTime_prod_Ioc_canonical` at `θ = 0`.
  have hLHS : (∫⁻ ω, ∏ i : Fin d, EReal.exp
        (-((recordValueMeasureLoc (N ω) (Ioc (a i.castSucc) (a i.succ))) : EReal)) ^ n i ∂P) =
      ∏ i : Fin d, ENNReal.ofReal (Real.exp (-(1 - Real.exp (-(n i : ℝ))) *
        (a i.succ - a i.castSucc))) := by
    have hnat_all : ∀ᵐ ω ∂P, ∀ i : Fin d,
        recordValueMeasureLoc (N ω) (Ioc (a i.castSucc) (a i.succ)) =
          (⌊(recordValueMeasureLoc (N ω)
            (Ioc (a i.castSucc) (a i.succ))).toNNReal⌋₊ : ℝ≥0∞) :=
      ae_all_iff.mpr fun i ↦
        recordValueMeasureLoc_Ioc_ae_natCast hN (ha (Fin.castSucc_lt_succ (i := i)))
    have hcongr : ∀ᵐ ω ∂P,
        (∏ i : Fin d, EReal.exp
          (-((recordValueMeasureLoc (N ω) (Ioc (a i.castSucc) (a i.succ))) : EReal)) ^ n i) =
        ENNReal.ofReal (Real.exp (-(0 * (firstExceedTime (a 0) (N ω)).toReal))) *
          ∏ i : Fin d, ENNReal.ofReal ((Real.exp (-(n i : ℝ))) ^
            ⌊(recordValueMeasureLoc (N ω) (Ioc (a i.castSucc) (a i.succ))).toNNReal⌋₊) := by
      filter_upwards [hnat_all] with ω hnat
      simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [hnat i]
      exact EReal_exp_neg_natCast_pow _ _
    rw [lintegral_congr_ae hcongr,
      lintegral_firstExceedTime_prod_Ioc_canonical hN d a ha le_rfl
        (u := fun i ↦ Real.exp (-(n i : ℝ)))
        (fun i ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩)]
    have hdiv : Real.exp (-a 0) / (0 + Real.exp (-a 0)) = 1 := by
      rw [zero_add, div_self (Real.exp_pos _).ne']
    rw [hdiv, ENNReal.ofReal_one, one_mul]
  -- Evaluate RHS via `hP_vol.iIndepFun` and `hP_vol.hasLaw` on disjoint `Ioc (a i) (a (i+1))`.
  have hdisj_Ioc : Pairwise (Disjoint on fun i : Fin d ↦ Ioc (a i.castSucc) (a i.succ)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : a i.succ ≤ a j.castSucc := ha.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith [hxi.2, hxj.1]
    · have hle : a j.succ ≤ a i.castSucc := ha.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      linarith [hxj.2, hxi.1]
  have hvol_lt (i : Fin d) : (volume : Measure ℝ) (Ioc (a i.castSucc) (a i.succ)) < ∞ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hind_vol := hP_vol.iIndepFun (A := fun i : Fin d ↦ Ioc (a i.castSucc) (a i.succ))
    (fun _ ↦ measurableSet_Ioc) hvol_lt hdisj_Ioc
  have hlaw_vol (i : Fin d) := hP_vol.hasLaw (A := Ioc (a i.castSucc) (a i.succ))
    measurableSet_Ioc (hvol_lt i)
  have hpi_vol := iIndepFun.hasLaw_pi hlaw_vol hind_vol
  have hRHS : (∫⁻ μ, ∏ i : Fin d, EReal.exp (-(μ (Ioc (a i.castSucc) (a i.succ)) : EReal)) ^ n i
        ∂(volume : Measure ℝ).poissonLaw) =
      ∏ i : Fin d, ENNReal.ofReal (Real.exp (-(1 - Real.exp (-(n i : ℝ))) *
        (a i.succ - a i.castSucc))) := by
    have hmap_pi : (volume : Measure ℝ).poissonLaw.map
        (fun μ (i : Fin d) ↦ μ (Ioc (a i.castSucc) (a i.succ))) =
      Measure.pi fun i : Fin d ↦
        (poissonMeasure ((volume : Measure ℝ) (Ioc (a i.castSucc) (a i.succ))).toNNReal).map
          (Nat.cast : ℕ → ℝ≥0∞) := hpi_vol.map_eq
    rw [← lintegral_map hprod_meas hm_vec, hmap_pi,
      TauCeti.lintegral_fintype_prod_eq_prod _ (fun i ↦
        (by fun_prop : Measurable fun y : ℝ≥0∞ ↦ EReal.exp (-(y : EReal)) ^ n i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_expNeg_mul_poissonMeasure]
    have hrate : (((volume : Measure ℝ) (Ioc (a i.castSucc) (a i.succ))).toNNReal : ℝ) =
        a i.succ - a i.castSucc := by
      change ((volume : Measure ℝ) (Ioc (a i.castSucc) (a i.succ))).toReal = _
      rw [Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (ha (Fin.castSucc_lt_succ (i := i))).le)]
    rw [hrate]
  rw [hLHS, hRHS]

/-- **Canonical record-value Poisson theorem (`recordValueMeasureLoc`).** For any canonical planar
Poisson random measure `N` on `(0, ∞) × ℝ` with intensity `dt ⊗ e^{-z} dz`, the locally-finite
record-value projection `recordValueMeasureLoc ∘ N` is a unit-rate homogeneous Poisson random
measure on `ℝ` (intensity `volume`). -/
theorem isPoissonRandomMeasure_recordValueMeasureLoc_canonical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity) :
    IsPoissonRandomMeasure P (fun ω ↦ recordValueMeasureLoc (N ω)) volume := by
  let := hN.isProbabilityMeasure
  have hP_vol : IsPoissonRandomMeasure (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ) :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
      Measure.laplaceFunctional_poissonLaw (volume : Measure ℝ) hf
  let := hP_vol.isProbabilityMeasure
  have hm_V : Measurable fun ω ↦ recordValueMeasureLoc (N ω) :=
    measurable_recordValueMeasureLoc.comp hN.measurable
  -- Reduce to equality of random-measure laws
  -- `P.map (recordValueMeasureLoc ∘ N) = volume.poissonLaw`.
  suffices hlaw_all : P.map (fun ω ↦ recordValueMeasureLoc (N ω)) =
      (volume : Measure ℝ).poissonLaw by
    exact hP_vol.of_identDistrib hm_V ⟨measurable_id.aemeasurable, hm_V.aemeasurable, by
      rw [Measure.map_id, hlaw_all]⟩
  -- Step 1: Finite-dimensional distributions on arbitrary finite families of `Ioc cᵢ dᵢ`.
  have hIoc_fin : ∀ (m : ℕ) (c d : Fin m → ℝ),
      P.map (fun ω (i : Fin m) ↦ recordValueMeasureLoc (N ω) (Ioc (c i) (d i))) =
        (volume : Measure ℝ).poissonLaw.map (fun μ (i : Fin m) ↦ μ (Ioc (c i) (d i))) := by
    intro m c d
    let pts : Finset ℝ := (Finset.univ.image c) ∪ (Finset.univ.image d) ∪ {0}
    have hpts_ne : pts.Nonempty := ⟨0, by simp [pts]⟩
    let k : ℕ := pts.card - 1
    have hk : pts.card = k + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hpts_ne)).symm
    let e : Fin (k + 1) ≃o pts := pts.orderIsoOfFin hk
    let grid : Fin (k + 1) → ℝ := fun j ↦ (e j : ℝ)
    have hgrid : StrictMono grid := fun i j hij ↦ e.strictMono hij
    have hgrid_eq := hasLaw_recordValueMeasureLoc_Ioc_vec hN k grid hgrid
    -- Express each `Ioc (c i) (d i)` as a disjoint union of grid cells.
    let cellIdx (i : Fin m) : Finset (Fin k) :=
      Finset.univ.filter fun j : Fin k ↦ c i ≤ grid j.castSucc ∧ grid j.succ ≤ d i
    have hdecomp_Ioc (μ : Measure ℝ) (i : Fin m) :
        μ (Ioc (c i) (d i)) = ∑ j ∈ cellIdx i, μ (Ioc (grid j.castSucc) (grid j.succ)) := by
      have hset_eq : Ioc (c i) (d i) =
          ⋃ j ∈ cellIdx i, Ioc (grid j.castSucc) (grid j.succ) := by
        ext x
        simp only [mem_Ioc, mem_iUnion, cellIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hcx, hxd⟩
          have hc_mem : c i ∈ pts := by simp [pts]
          have hd_mem : d i ∈ pts := by simp [pts]
          -- Find the largest grid point `< x`; since `c i < x` and `c i ∈ pts`, it exists and
          -- its successor is `≥ x` and `≤ d i`.
          let below : Finset (Fin (k + 1)) := Finset.univ.filter fun r ↦ grid r < x
          have hbelow_ne : below.Nonempty :=
            ⟨e.symm ⟨c i, hc_mem⟩, by simp [below, grid, hcx]⟩
          let r_max : Fin (k + 1) := below.max' hbelow_ne
          have hr_lt : grid r_max < x := (Finset.mem_filter.mp (Finset.max'_mem _ hbelow_ne)).2
          have hr_le_d : r_max < e.symm ⟨d i, hd_mem⟩ := by
            by_contra hnot
            have hge : d i ≤ grid r_max := by
              have := hgrid.monotone (not_lt.mp hnot)
              simpa [grid] using this
            linarith
          have hr_lt_k : r_max.val < k := by
            have h1 : r_max.val < (e.symm ⟨d i, hd_mem⟩).val := hr_le_d
            have h2 : (e.symm ⟨d i, hd_mem⟩).val < k + 1 := (e.symm ⟨d i, hd_mem⟩).isLt
            omega
          let j : Fin k := ⟨r_max.val, hr_lt_k⟩
          have hj_cast : j.castSucc = r_max := Fin.ext rfl
          have hle_c : c i ≤ grid j.castSucc := by
            rw [hj_cast]
            have hmem_c : e.symm ⟨c i, hc_mem⟩ ∈ below := by simp [below, grid, hcx]
            have := hgrid.monotone (Finset.le_max' below _ hmem_c)
            simpa [grid] using this
          have hj_succ_le : j.succ ≤ e.symm ⟨d i, hd_mem⟩ := by
            change r_max.val + 1 ≤ (e.symm ⟨d i, hd_mem⟩).val
            exact hr_le_d
          have hle_d : grid j.succ ≤ d i := by
            have := hgrid.monotone hj_succ_le
            simpa [grid] using this
          have hx_le : x ≤ grid j.succ := by
            by_contra hnot
            have hmem_s : j.succ ∈ below := by simp [below, not_le.mp hnot]
            have hle_max := Finset.le_max' below j.succ hmem_s
            have : r_max.val + 1 ≤ r_max.val := hle_max
            omega
          exact ⟨j, ⟨hle_c, hle_d⟩, by rw [hj_cast]; exact hr_lt, hx_le⟩
        · rintro ⟨j, ⟨hcj, hjd⟩, hgj, hxj⟩
          exact ⟨lt_of_le_of_lt hcj hgj, le_trans hxj hjd⟩
      have hpw : Set.Pairwise (cellIdx i : Set (Fin k))
          (Disjoint on fun j : Fin k ↦ Ioc (grid j.castSucc) (grid j.succ)) := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro x hx1 hx2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : grid j₁.succ ≤ grid j₂.castSucc :=
            hgrid.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          linarith [hx1.2, hx2.1]
        · have hle : grid j₂.succ ≤ grid j₁.castSucc :=
            hgrid.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
          linarith [hx2.2, hx1.1]
      rw [hset_eq, measure_biUnion_finset hpw fun _ _ ↦ measurableSet_Ioc]
    let sumMap : (Fin k → ℝ≥0∞) → (Fin m → ℝ≥0∞) := fun v i ↦ ∑ j ∈ cellIdx i, v j
    have hsumMap_meas : Measurable sumMap :=
      measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    have hcomp_L : (fun ω (i : Fin m) ↦ recordValueMeasureLoc (N ω) (Ioc (c i) (d i))) =
        sumMap ∘ (fun ω (j : Fin k) ↦
          recordValueMeasureLoc (N ω) (Ioc (grid j.castSucc) (grid j.succ))) := by
      funext ω i; exact hdecomp_Ioc _ i
    have hcomp_R : (fun (μ : Measure ℝ) (i : Fin m) ↦ μ (Ioc (c i) (d i))) =
        sumMap ∘ (fun (μ : Measure ℝ) (j : Fin k) ↦
          μ (Ioc (grid j.castSucc) (grid j.succ))) := by
      funext μ i; exact hdecomp_Ioc _ i
    have hm_grid : Measurable fun μ : Measure ℝ ↦ fun j : Fin k ↦
        μ (Ioc (grid j.castSucc) (grid j.succ)) :=
      measurable_pi_iff.mpr fun j ↦ Measure.measurable_coe measurableSet_Ioc
    have hcomp_L' : (fun ω (j : Fin k) ↦
        recordValueMeasureLoc (N ω) (Ioc (grid j.castSucc) (grid j.succ))) =
      (fun μ (j : Fin k) ↦ μ (Ioc (grid j.castSucc) (grid j.succ))) ∘
        fun ω ↦ recordValueMeasureLoc (N ω) := rfl
    rw [hcomp_L, hcomp_R,
      ← Measure.map_map hsumMap_meas (by rw [hcomp_L']; exact hm_grid.comp hm_V),
      ← Measure.map_map hsumMap_meas hm_grid, hgrid_eq]
  -- Step 2: Upgrade from finite-dimensional rational-interval distributions to full equality of
  -- random-measure laws `μ₁ = μ₂` on `Measure ℝ` via the generating π-system on the locally-finite
  -- locus `L := {ξ : Measure ℝ | ∀ M : ℕ, ξ (Ioc (-M) M) < ∞}`.
  set μ₁ : Measure (Measure ℝ) := P.map (fun ω ↦ recordValueMeasureLoc (N ω))
  set μ₂ : Measure (Measure ℝ) := (volume : Measure ℝ).poissonLaw
  let : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hm_V.aemeasurable).mpr inferInstance
  have hIoc_eq : ∀ (m : ℕ) (c d : Fin m → ℝ),
      μ₁.map (fun ξ (i : Fin m) ↦ ξ (Ioc (c i) (d i))) =
        μ₂.map (fun ξ (i : Fin m) ↦ ξ (Ioc (c i) (d i))) := fun m c d ↦ by
    have hm : Measurable fun ξ : Measure ℝ ↦ fun i : Fin m ↦ ξ (Ioc (c i) (d i)) :=
      measurable_pi_iff.mpr fun i ↦ Measure.measurable_coe measurableSet_Ioc
    rw [Measure.map_map hm hm_V]
    exact hIoc_fin m c d
  let L : Set (Measure ℝ) := {ξ : Measure ℝ | ∀ M : ℕ, ξ (Ioc (-(M : ℝ)) M) < ∞}
  have hL_meas : MeasurableSet L := by
    have heq : L = ⋂ M : ℕ, {ξ : Measure ℝ | ξ (Ioc (-(M : ℝ)) M) < ∞} := by ext ξ; simp [L]
    rw [heq]
    exact MeasurableSet.iInter fun M ↦
      measurableSet_lt (Measure.measurable_coe measurableSet_Ioc) measurable_const
  have hL_ae₁ : ∀ᵐ ξ ∂μ₁, ξ ∈ L := by
    refine (ae_map_iff hm_V.aemeasurable hL_meas).mpr ?_
    refine ae_all_iff.mpr fun M ↦ ?_
    have hlt_M : (-(M : ℝ)) < (M : ℝ) + 1 := by linarith
    filter_upwards [recordValueMeasureLoc_Ioc_ae_natCast hN hlt_M] with ω hω
    have hsub : Ioc (-(M : ℝ)) (M : ℝ) ⊆ Ioc (-(M : ℝ)) ((M : ℝ) + 1) :=
      Ioc_subset_Ioc_right (by linarith)
    exact lt_of_le_of_lt (measure_mono hsub) (by rw [hω]; exact ENNReal.natCast_lt_top _)
  have hL_ae₂ : ∀ᵐ ξ ∂μ₂, ξ ∈ L := by
    refine ae_all_iff.mpr fun M ↦ hP_vol.ae_lt_top measurableSet_Ioc ?_
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  -- Factor out the σ-algebra identification on `L` so `m₀` never enters the typeclass cache!
  have hCyl_setup :
      let Cyl : Set (Set L) :=
        {E | ∃ (m : ℕ) (q₁ q₂ : Fin m → ℚ) (S : Fin m → Set ℝ≥0∞),
          (∀ i, MeasurableSet (S i)) ∧
          E = {ξ : L | ∀ i : Fin m, (ξ : Measure ℝ) (Ioc (q₁ i : ℝ) (q₂ i : ℝ)) ∈ S i}}
      IsPiSystem Cyl ∧ (inferInstance : MeasurableSpace L) = MeasurableSpace.generateFrom Cyl := by
    intro Cyl
    have hCyl_pi : IsPiSystem Cyl := by
      rintro _ ⟨m₁, q₁, q₂, S₁, hS₁, rfl⟩ _ ⟨m₂, r₁, r₂, S₂, hS₂, rfl⟩ _
      refine ⟨m₁ + m₂, Fin.append q₁ r₁, Fin.append q₂ r₂, Fin.append S₁ S₂,
        fun i ↦ Fin.addCases (fun j ↦ by simpa [Fin.append_left] using hS₁ j)
          (fun j ↦ by simpa [Fin.append_right] using hS₂ j) i, ?_⟩
      ext ξ
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa [Fin.append_left] using h1 j
        · simpa [Fin.append_right] using h2 j
      · intro h
        exact ⟨fun j ↦ by simpa [Fin.append_left] using h (Fin.castAdd m₂ j),
          fun j ↦ by simpa [Fin.append_right] using h (Fin.natAdd m₁ j)⟩
    let m₀ : MeasurableSpace L := MeasurableSpace.generateFrom Cyl
    have hm₀_eval_Ioc (q₁ q₂ : ℚ) :
        Measurable[m₀] (fun ξ : L ↦ (ξ : Measure ℝ) (Ioc (q₁ : ℝ) (q₂ : ℝ))) := by
      intro S hS
      refine MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨1, fun _ ↦ q₁, fun _ ↦ q₂, fun _ ↦ S, fun _ ↦ hS, ?_⟩
      ext ξ; simp
    have hm₀_eval_bound (M : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
        Measurable[m₀] (fun ξ : L ↦ (ξ : Measure ℝ) (B ∩ Ioc (-(M : ℝ)) M)) := by
      let W : Set ℝ := Ioc (-(M : ℝ)) M
      have hW_meas : MeasurableSet W := measurableSet_Ioc
      let C_rat : Set (Set ℝ) := {S | ∃ q₁ q₂ : ℚ, S = Ioc (q₁ : ℝ) (q₂ : ℝ)}
      have hgen_rat : (inferInstance : MeasurableSpace ℝ) =
          MeasurableSpace.generateFrom C_rat := by
        have hd := (Rat.denseRange_cast (𝕜 := ℝ)).borel_eq_generateFrom_Ioc_mem
        have hbeq : (inferInstance : MeasurableSpace ℝ) = borel ℝ :=
          (BorelSpace.measurable_eq (α := ℝ)).symm
        rw [hbeq, hd]
        apply le_antisymm
        · refine MeasurableSpace.generateFrom_le ?_
          rintro S ⟨_, ⟨q₁, rfl⟩, _, ⟨q₂, rfl⟩, _, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom ⟨q₁, q₂, rfl⟩
        · refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨q₁, q₂, rfl⟩
          by_cases hlt : (q₁ : ℝ) < (q₂ : ℝ)
          · exact MeasurableSpace.measurableSet_generateFrom
              ⟨(q₁ : ℝ), ⟨q₁, rfl⟩, (q₂ : ℝ), ⟨q₂, rfl⟩, hlt, rfl⟩
          · rw [Ioc_eq_empty hlt]
            exact @MeasurableSet.empty ℝ (MeasurableSpace.generateFrom _)
      have hpi_rat : IsPiSystem C_rat := by
        rintro _ ⟨q₁, q₂, rfl⟩ _ ⟨r₁, r₂, rfl⟩ _
        refine ⟨max q₁ r₁, min q₂ r₂, ?_⟩
        simp only [Rat.cast_max, Rat.cast_min, Ioc_inter_Ioc]
      refine MeasurableSpace.induction_on_inter hgen_rat hpi_rat ?_ ?_ ?_ ?_ B hB
      · simp only [empty_inter, measure_empty]
        exact @measurable_const ℝ≥0∞ L _ m₀ _
      · rintro _ ⟨q₁, q₂, rfl⟩
        have hinter : Ioc (q₁ : ℝ) (q₂ : ℝ) ∩ W =
            Ioc ((max q₁ (-(M : ℚ)) : ℚ) : ℝ) ((min q₂ (M : ℚ) : ℚ) : ℝ) := by
          ext x
          simp only [W, mem_inter_iff, mem_Ioc, Rat.cast_max, Rat.cast_min, Rat.cast_neg,
            Rat.cast_natCast, max_lt_iff, le_min_iff]
          tauto
        rw [hinter]
        exact hm₀_eval_Ioc (max q₁ (-(M : ℚ))) (min q₂ (M : ℚ))
      · intro S hS ihS
        have hrew : (fun ξ : L ↦ (ξ : Measure ℝ) (Sᶜ ∩ W)) =
            fun ξ : L ↦ (ξ : Measure ℝ) W - (ξ : Measure ℝ) (S ∩ W) := by
          funext ξ
          have hadd : (ξ : Measure ℝ) (Sᶜ ∩ W) + (ξ : Measure ℝ) (S ∩ W) = (ξ : Measure ℝ) W := by
            have hdisj_SW : Disjoint (Sᶜ ∩ W) (S ∩ W) :=
              Set.disjoint_left.mpr fun x (h1 : x ∈ Sᶜ ∧ x ∈ W) (h2 : x ∈ S ∧ x ∈ W) ↦ h1.1 h2.1
            rw [← measure_union hdisj_SW (hS.inter hW_meas), ← union_inter_distrib_right,
              compl_union_self, univ_inter]
          have hfinS : (ξ : Measure ℝ) (S ∩ W) ≠ ∞ :=
            ne_top_of_le_ne_top (ξ.property M).ne (measure_mono inter_subset_right)
          exact ENNReal.eq_sub_of_add_eq hfinS hadd
        rw [hrew]
        have hW_m : Measurable[m₀] (fun ξ : L ↦ (ξ : Measure ℝ) W) := by
          have hW_eq : W = Ioc (((-(M : ℚ)) : ℚ) : ℝ) ((M : ℚ) : ℝ) := by simp [W]
          rw [hW_eq]
          exact hm₀_eval_Ioc (-(M : ℚ)) (M : ℚ)
        let : MeasurableSpace L := m₀
        exact hW_m.sub ihS
      · intro f hpw hf ihf
        have hrew : (fun ξ : L ↦ (ξ : Measure ℝ) ((⋃ n, f n) ∩ W)) =
            fun ξ : L ↦ ∑' n : ℕ, (ξ : Measure ℝ) (f n ∩ W) := by
          funext ξ
          rw [iUnion_inter, measure_iUnion (fun i j hij ↦
            (hpw hij).mono inter_subset_left inter_subset_left) (fun n ↦ (hf n).inter hW_meas)]
        rw [hrew]
        let : MeasurableSpace L := m₀
        exact Measurable.tsum ihf
    have hm₀_eval (B : Set ℝ) (hB : MeasurableSet B) :
        Measurable[m₀] (fun ξ : L ↦ (ξ : Measure ℝ) B) := by
      have hrew : (fun ξ : L ↦ (ξ : Measure ℝ) B) =
          fun ξ : L ↦ ⨆ M : ℕ, (ξ : Measure ℝ) (B ∩ Ioc (-(M : ℝ)) M) := by
        funext ξ
        have hcov : B = ⋃ M : ℕ, B ∩ Ioc (-(M : ℝ)) M := by
          ext x
          simp only [mem_iUnion, mem_inter_iff, mem_Ioc]
          constructor
          · intro hx
            obtain ⟨M, hM⟩ := exists_nat_gt |x|
            exact ⟨M, hx, by linarith [(abs_lt.mp hM).1], by linarith [(abs_lt.mp hM).2]⟩
          · rintro ⟨_, hx, _⟩; exact hx
        conv_lhs => rw [hcov]
        exact Monotone.measure_iUnion fun m n hmn ↦
          Set.inter_subset_inter_right B (Ioc_subset_Ioc (by gcongr) (by gcongr))
      rw [hrew]
      let : MeasurableSpace L := m₀
      exact Measurable.iSup fun M ↦ hm₀_eval_bound M B hB
    refine ⟨hCyl_pi, le_antisymm ?_ ?_⟩
    · have hm_sub : Measurable[m₀] (Subtype.val : L → Measure ℝ) :=
        @Measure.measurable_of_measurable_coe ℝ L _ m₀ Subtype.val fun B hB ↦ hm₀_eval B hB
      exact MeasurableSpace.comap_le_iff_le_map.mpr hm_sub.le_map
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨m, q₁, q₂, S, hS, rfl⟩
      have heq : {ξ : L | ∀ i : Fin m, (ξ : Measure ℝ) (Ioc (q₁ i : ℝ) (q₂ i : ℝ)) ∈ S i} =
          ⋂ i : Fin m, (fun ξ : L ↦ (ξ : Measure ℝ) (Ioc (q₁ i : ℝ) (q₂ i : ℝ))) ⁻¹' (S i) := by
        ext ξ; simp
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ ?_
      exact ((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtypeVal) (hS i)
  -- Restrict `μ₁` and `μ₂` to `L` via `Measure.comap Subtype.val` and apply π-λ!
  let Cyl : Set (Set L) :=
    {E | ∃ (m : ℕ) (q₁ q₂ : Fin m → ℚ) (S : Fin m → Set ℝ≥0∞),
      (∀ i, MeasurableSet (S i)) ∧
      E = {ξ : L | ∀ i : Fin m, (ξ : Measure ℝ) (Ioc (q₁ i : ℝ) (q₂ i : ℝ)) ∈ S i}}
  obtain ⟨hCyl_pi, hCyl_gen⟩ := hCyl_setup
  let ν₁ : Measure L := Measure.comap (Subtype.val : L → Measure ℝ) μ₁
  let ν₂ : Measure L := Measure.comap (Subtype.val : L → Measure ℝ) μ₂
  have hν_map (μ : Measure (Measure ℝ)) (hL_ae : ∀ᵐ ξ ∂μ, ξ ∈ L) :
      (Measure.comap (Subtype.val : L → Measure ℝ) μ).map Subtype.val = μ := by
    have hmc := (MeasurableEmbedding.subtypeVal hL_meas).map_comap μ
    rw [Subtype.range_coe] at hmc
    exact hmc.trans (Measure.restrict_eq_self_of_ae_mem hL_ae)
  let : IsProbabilityMeasure ν₁ := ⟨by
    have h1 := congrArg (fun m : Measure (Measure ℝ) ↦ m univ) (hν_map μ₁ hL_ae₁)
    change (ν₁.map Subtype.val) univ = μ₁ univ at h1
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ] at h1
    exact h1.trans (measure_univ (μ := μ₁))⟩
  let : IsProbabilityMeasure ν₂ := ⟨by
    have h2 := congrArg (fun m : Measure (Measure ℝ) ↦ m univ) (hν_map μ₂ hL_ae₂)
    change (ν₂.map Subtype.val) univ = μ₂ univ at h2
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ] at h2
    exact h2.trans (measure_univ (μ := μ₂))⟩
  have hν_eq : ν₁ = ν₂ := by
    refine ext_of_generate_finite Cyl hCyl_gen hCyl_pi ?_ (by simp)
    rintro _ ⟨m, q₁, q₂, S, hS, rfl⟩
    let evalQ : Measure ℝ → (Fin m → ℝ≥0∞) :=
      fun ξ i ↦ ξ (Ioc (q₁ i : ℝ) (q₂ i : ℝ))
    have hevalQ_meas : Measurable evalQ :=
      measurable_pi_iff.mpr fun i ↦ Measure.measurable_coe measurableSet_Ioc
    let prodS : Set (Fin m → ℝ≥0∞) := Set.univ.pi S
    have hprodS_meas : MeasurableSet prodS := MeasurableSet.univ_pi hS
    have hpre (ν : Measure L) (μ : Measure (Measure ℝ)) (hmap : ν.map Subtype.val = μ) :
        ν {ξ : L | ∀ i : Fin m, (ξ : Measure ℝ) (Ioc (q₁ i : ℝ) (q₂ i : ℝ)) ∈ S i} =
          (μ.map evalQ) prodS := by
      rw [Measure.map_apply hevalQ_meas hprodS_meas, ← hmap,
        Measure.map_apply measurable_subtypeVal (hevalQ_meas hprodS_meas)]
      congr 1; ext ξ; simp [evalQ, prodS]
    rw [hpre ν₁ μ₁ (hν_map μ₁ hL_ae₁), hpre ν₂ μ₂ (hν_map μ₂ hL_ae₂),
      hIoc_eq m (fun i ↦ (q₁ i : ℝ)) (fun i ↦ (q₂ i : ℝ))]
  have hmap₁ : ν₁.map Subtype.val = μ₁ := hν_map μ₁ hL_ae₁
  have hmap₂ : ν₂.map Subtype.val = μ₂ := hν_map μ₂ hL_ae₂
  rw [← hmap₁, ← hmap₂, hν_eq]

/-- **Canonical record-value Poisson theorem (`recordValueMeasure`).** If `N` is an everywhere
locally finite canonical planar Poisson random measure on `(0, ∞) × ℝ` with intensity
`dt ⊗ e^{-z} dz`, then `recordValueMeasure ∘ N` is a unit-rate homogeneous Poisson random measure
on `ℝ`. -/
theorem isPoissonRandomMeasure_recordValueMeasure_canonical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity)
    (hlf : ∀ ω, IsLocallyFiniteMeasure (N ω)) :
    IsPoissonRandomMeasure P (fun ω ↦ recordValueMeasure (N ω)) volume := by
  refine (isPoissonRandomMeasure_recordValueMeasureLoc_canonical hN).congr
    (measurable_recordValueMeasure_of_isLocallyFiniteMeasure hN.measurable hlf) ?_
  refine ae_of_all _ fun ω ↦ ?_
  let := hlf ω
  exact recordValueMeasureLoc_of_isLocallyFiniteMeasure (N ω)

/-- **General diffuse record-value Poisson theorem (pushforward form).** If `ψ : ℝ → ℝ` is strictly
increasing with locally finite pushforward `expValueMeasure.map ψ = ν` and `N` is a planar Poisson
random measure on `(0, ∞) × ℝ` with intensity `timeLebesgue.prod ν`, then
`recordValueMeasureLoc ∘ N` is a Poisson random measure on `ℝ` with intensity `volume.map ψ`. -/
theorem isPoissonRandomMeasure_recordValueMeasureLoc_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} {ν : Measure ℝ}
    [IsLocallyFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (timeLebesgue.prod ν))
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (hmap : expValueMeasure.map ψ = ν) :
    IsPoissonRandomMeasure P (fun ω ↦ recordValueMeasureLoc (N ω)) (volume.map ψ) := by
  let := hN.isProbabilityMeasure
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  have hψ_meas : Measurable ψ := hψ.monotone.measurable
  -- Construct a canonical planar Poisson random measure `N₀ = id` on
  -- `canonicalRecordIntensity.poissonLaw` and push it forward along `Prod.map id ψ`.
  have hP₀ : IsPoissonRandomMeasure canonicalRecordIntensity.poissonLaw id
      canonicalRecordIntensity :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
      Measure.laplaceFunctional_poissonLaw canonicalRecordIntensity hf
  have hΛ_map : canonicalRecordIntensity.map (Prod.map id ψ) = timeLebesgue.prod ν := by
    rw [canonicalRecordIntensity_def, ← Measure.map_prod_map _ _ measurable_id hψ_meas,
      Measure.map_id, hmap]
  have hN_push : IsPoissonRandomMeasure canonicalRecordIntensity.poissonLaw
      (fun ξ ↦ ξ.map (Prod.map id ψ)) (timeLebesgue.prod ν) := by
    rw [← hΛ_map]
    exact hP₀.map (measurable_id.prodMap hψ_meas)
  have hlaw_N : canonicalRecordIntensity.poissonLaw.map (fun ξ ↦ ξ.map (Prod.map id ψ)) =
      P.map N := hN_push.map_eq hN
  -- Compute the record-value process via `recordValueMeasure_map_strictMono`.
  have hV_push : IsPoissonRandomMeasure canonicalRecordIntensity.poissonLaw
      (fun ξ ↦ (recordValueMeasureLoc ξ).map ψ) (volume.map ψ) :=
    (isPoissonRandomMeasure_recordValueMeasureLoc_canonical hP₀).map hψ_meas
  have hV_congr : IsPoissonRandomMeasure canonicalRecordIntensity.poissonLaw
      (fun ξ ↦ recordValueMeasureLoc (ξ.map (Prod.map id ψ))) (volume.map ψ) := by
    refine hV_push.congr
      (measurable_recordValueMeasureLoc.comp (Measure.measurable_map _
        (measurable_id.prodMap hψ_meas))) ?_
    filter_upwards [hP₀.ae_isLocallyFiniteMeasure, hN_push.ae_isLocallyFiniteMeasure]
      with ξ (hlf₁ : IsLocallyFiniteMeasure ξ)
        (hlf₂ : IsLocallyFiniteMeasure (ξ.map (Prod.map id ψ)))
    rw [@recordValueMeasureLoc_of_isLocallyFiniteMeasure ξ hlf₁,
      @recordValueMeasureLoc_of_isLocallyFiniteMeasure (ξ.map (Prod.map id ψ)) hlf₂,
      recordValueMeasure_map_strictMono ξ strictMono_id hψ]
  refine hV_congr.of_identDistrib (measurable_recordValueMeasureLoc.comp hN.measurable) ?_
  refine ⟨(measurable_recordValueMeasureLoc.comp (Measure.measurable_map _
    (measurable_id.prodMap hψ_meas))).aemeasurable,
    (measurable_recordValueMeasureLoc.comp hN.measurable).aemeasurable, ?_⟩
  change canonicalRecordIntensity.poissonLaw.map
      (recordValueMeasureLoc ∘ fun ξ ↦ ξ.map (Prod.map id ψ)) =
    P.map (recordValueMeasureLoc ∘ N)
  rw [← Measure.map_map measurable_recordValueMeasureLoc
      (Measure.measurable_map _ (measurable_id.prodMap hψ_meas)),
    ← Measure.map_map measurable_recordValueMeasureLoc hN.measurable, hlaw_N]

/-- **General diffuse record-value Poisson theorem (pullback form).** If `ψ : ℝ → ℝ` is strictly
increasing and maps a locally finite intensity `ν` to `expValueMeasure`, then for any planar Poisson
random measure `N` with intensity `timeLebesgue.prod ν`, the pushed-forward record-value process
`(recordValueMeasureLoc ∘ N).map ψ` is a unit-rate homogeneous Poisson random measure on `ℝ`. -/
theorem isPoissonRandomMeasure_map_recordValueMeasureLoc_of_strictMono {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} {ν : Measure ℝ}
    [IsLocallyFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (timeLebesgue.prod ν))
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (hmap : ν.map ψ = expValueMeasure) :
    IsPoissonRandomMeasure P (fun ω ↦ (recordValueMeasureLoc (N ω)).map ψ) volume := by
  let := hN.isProbabilityMeasure
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  have hψ_meas : Measurable ψ := hψ.monotone.measurable
  have hN_map : IsPoissonRandomMeasure P (fun ω ↦ (N ω).map (Prod.map id ψ))
      canonicalRecordIntensity := by
    have hΛ : (timeLebesgue.prod ν).map (Prod.map id ψ) = canonicalRecordIntensity := by
      rw [← Measure.map_prod_map _ _ measurable_id hψ_meas, Measure.map_id, hmap,
        canonicalRecordIntensity_def]
    rw [← hΛ]
    exact hN.map (measurable_id.prodMap hψ_meas)
  have hV_can := isPoissonRandomMeasure_recordValueMeasureLoc_canonical hN_map
  refine hV_can.congr ((Measure.measurable_map ψ hψ_meas).comp
    (measurable_recordValueMeasureLoc.comp hN.measurable)) ?_
  filter_upwards [hN_map.ae_isLocallyFiniteMeasure, hN.ae_isLocallyFiniteMeasure]
    with ω (hlf_map : IsLocallyFiniteMeasure ((N ω).map (Prod.map id ψ)))
      (hlf : IsLocallyFiniteMeasure (N ω))
  rw [@recordValueMeasureLoc_of_isLocallyFiniteMeasure ((N ω).map (Prod.map id ψ)) hlf_map,
    @recordValueMeasureLoc_of_isLocallyFiniteMeasure (N ω) hlf,
    recordValueMeasure_map_strictMono (N ω) strictMono_id hψ]

end CanonicalRecordValuePRM

/-! ### Record-time Poisson theorem and positive intensity scaling invariance -/

section RecordTimeAndScaling

private lemma isLocallyFiniteMeasure_map_flipExpLog {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)}
    [IsLocallyFiniteMeasure ξ] : IsLocallyFiniteMeasure (ξ.map flipExpLog) := by
  let := locallyCompactSpace_Ioi_zero
  let : IsFiniteMeasureOnCompacts (ξ.map flipExpLog) := ⟨fun K hK ↦ by
    rw [Measure.map_apply measurable_flipExpLog hK.measurableSet]
    have hpre : flipExpLog ⁻¹' K = flipExpLog '' K := by
      ext p
      simp only [mem_preimage, mem_image]
      exact ⟨fun hp ↦ ⟨flipExpLog p, hp, flipExpLog_involutive p⟩,
        fun ⟨q, hq, hqp⟩ ↦ hqp ▸ (flipExpLog_involutive q).symm ▸ hq⟩
    rw [hpre]
    exact (hK.image continuous_flipExpLog).measure_lt_top⟩
  infer_instance

/-- **`invTimeMeasure` is finite on compacts on `(0, ∞)`.** -/
instance instIsFiniteMeasureOnCompactsInvTimeMeasure : IsFiniteMeasureOnCompacts invTimeMeasure :=
  ⟨fun K hK ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨a, _, ha_min⟩ := hK.exists_isLeast hKne
      obtain ⟨b, _, hb_max⟩ := hK.exists_isGreatest hKne
      have hsub : K ⊆ Ioc (⟨(a : ℝ) / 2, half_pos a.property⟩ : Set.Ioi (0 : ℝ)) b := fun t ht ↦ by
        have ha_pos : 0 < (a : ℝ) := a.property
        have hat : (a : ℝ) ≤ (t : ℝ) := ha_min ht
        exact ⟨show (a : ℝ) / 2 < (t : ℝ) by linarith, hb_max ht⟩
      refine (measure_mono hsub).trans_lt ?_
      rw [invTimeMeasure_Ioc]
      exact ENNReal.ofReal_lt_top⟩

/-- **`invTimeMeasure` is locally finite on `(0, ∞)`.** -/
instance instIsLocallyFiniteMeasureInvTimeMeasure : IsLocallyFiniteMeasure invTimeMeasure := by
  let := locallyCompactSpace_Ioi_zero
  infer_instance

/-- **`invTimeMeasure` is σ-finite on `(0, ∞)`.** -/
instance instSigmaFiniteInvTimeMeasure : SigmaFinite invTimeMeasure := by
  let := sigmaCompactSpace_Ioi_zero
  infer_instance

/-- **Canonical record-time Poisson theorem (`recordTimeMeasureLoc`).** For any canonical planar
Poisson random measure `N` on `(0, ∞) × ℝ` with intensity `dt ⊗ e^{-z} dz`, the locally-finite
record-time projection `recordTimeMeasureLoc ∘ N` is a Poisson random measure on `(0, ∞)` with
logarithmic intensity `invTimeMeasure` (`t⁻¹ dt`). -/
theorem isPoissonRandomMeasure_recordTimeMeasureLoc_canonical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity) :
    IsPoissonRandomMeasure P (fun ω ↦ recordTimeMeasureLoc (N ω)) invTimeMeasure := by
  let := hN.isProbabilityMeasure
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  have hN_flip : IsPoissonRandomMeasure P (fun ω ↦ (N ω).map flipExpLog)
      canonicalRecordIntensity := by
    have h := hN.map measurable_flipExpLog
    rwa [map_flipExpLog_canonicalRecordIntensity] at h
  have hV_flip := isPoissonRandomMeasure_recordValueMeasureLoc_canonical hN_flip
  let ψ : ℝ → Set.Ioi (0 : ℝ) := fun w ↦ ⟨Real.exp (-w), Real.exp_pos (-w)⟩
  have hψ_meas : Measurable ψ := (Real.continuous_exp.comp continuous_neg).measurable.subtype_mk
  have hpush : IsPoissonRandomMeasure P
      (fun ω ↦ (recordValueMeasureLoc ((N ω).map flipExpLog)).map ψ) invTimeMeasure := by
    have h := hV_flip.map hψ_meas
    rwa [map_exp_neg_volume] at h
  refine hpush.congr (measurable_recordTimeMeasureLoc.comp hN.measurable) ?_
  filter_upwards [hN.ae_isLocallyFiniteMeasure, ae_no_ties_canonicalRecordIntensity hN]
    with ω (hlf : IsLocallyFiniteMeasure (N ω)) ⟨hhor, hvert⟩
  let : IsLocallyFiniteMeasure ((N ω).map flipExpLog) := isLocallyFiniteMeasure_map_flipExpLog
  rw [recordValueMeasureLoc_of_isLocallyFiniteMeasure ((N ω).map flipExpLog),
    recordTimeMeasureLoc_of_isLocallyFiniteMeasure (N ω),
    recordValueMeasure_def, recordTimeMeasure_def,
    recordSubmeasure_map_flipExpLog (N ω) hhor hvert,
    Measure.map_map hψ_meas measurable_snd, Measure.map_map (hψ_meas.comp measurable_snd)
      measurable_flipExpLog]
  have hcomp : (ψ ∘ Prod.snd) ∘ flipExpLog = Prod.fst := by
    funext ⟨⟨t, ht⟩, z⟩
    ext
    simp [ψ, flipExpLog_def, Real.exp_log ht]
  rw [hcomp]

/-- **Canonical record-time Poisson theorem (`recordTimeMeasure`).** If `N` is an everywhere locally
finite canonical planar Poisson random measure on `(0, ∞) × ℝ` with intensity `dt ⊗ e^{-z} dz`,
then `recordTimeMeasure ∘ N` is a Poisson random measure on `(0, ∞)` with intensity
`invTimeMeasure` (`t⁻¹ dt`). -/
theorem isPoissonRandomMeasure_recordTimeMeasure_canonical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity)
    (hlf : ∀ ω, IsLocallyFiniteMeasure (N ω)) :
    IsPoissonRandomMeasure P (fun ω ↦ recordTimeMeasure (N ω)) invTimeMeasure := by
  refine (isPoissonRandomMeasure_recordTimeMeasureLoc_canonical hN).congr
    (measurable_recordTimeMeasure_of_isLocallyFiniteMeasure hN.measurable hlf) ?_
  refine ae_of_all _ fun ω ↦ ?_
  let := hlf ω
  exact recordTimeMeasureLoc_of_isLocallyFiniteMeasure (N ω)

/-- **Interval marginal law for canonical record times.** On `(a, b] ⊆ (0, ∞)` with `a ≤ b`, the
record-time count `recordTimeMeasureLoc (N ω) (Ioc a b)` has the Poisson law of rate
`Real.log (b / a)`. -/
theorem hasLaw_recordTimeMeasureLoc_Ioc_canonical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity)
    {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    HasLaw (fun ω ↦ recordTimeMeasureLoc (N ω) (Ioc a b))
      ((poissonMeasure ⟨Real.log ((b : ℝ) / (a : ℝ)),
        Real.log_nonneg ((one_le_div a.property).mpr hab)⟩).map (Nat.cast : ℕ → ℝ≥0∞)) P := by
  have hT := isPoissonRandomMeasure_recordTimeMeasureLoc_canonical hN
  have hfin : invTimeMeasure (Ioc a b) < ∞ := by
    rw [invTimeMeasure_Ioc]; exact ENNReal.ofReal_lt_top
  have hlaw := hT.hasLaw measurableSet_Ioc hfin
  have hrate : (invTimeMeasure (Ioc a b)).toNNReal =
      (⟨Real.log ((b : ℝ) / (a : ℝ)), Real.log_nonneg
          ((one_le_div a.property).mpr hab)⟩ : ℝ≥0) := by
    ext
    change (invTimeMeasure (Ioc a b)).toReal = Real.log ((b : ℝ) / (a : ℝ))
    rw [invTimeMeasure_Ioc, ENNReal.toReal_ofReal (Real.log_nonneg
        ((one_le_div a.property).mpr hab))]
  rwa [hrate] at hlaw

/-- For `c ≠ ∞`, `c • canonicalRecordIntensity` is finite on compacts. -/
theorem isFiniteMeasureOnCompacts_smul_canonicalRecordIntensity {c : ℝ≥0∞} (hctop : c ≠ ∞) :
    IsFiniteMeasureOnCompacts (c • canonicalRecordIntensity) := ⟨fun K hK ↦ by
  let := locallyCompactSpace_Ioi_zero
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top hctop.lt_top hK.measure_lt_top⟩

/-- For `c ≠ ∞`, `c • canonicalRecordIntensity` is locally finite. -/
theorem isLocallyFiniteMeasure_smul_canonicalRecordIntensity {c : ℝ≥0∞} (hctop : c ≠ ∞) :
    IsLocallyFiniteMeasure (c • canonicalRecordIntensity) := by
  let := locallyCompactSpace_Ioi_zero
  let := isFiniteMeasureOnCompacts_smul_canonicalRecordIntensity hctop
  infer_instance

/-- For `c ≠ ∞`, `c • canonicalRecordIntensity` is σ-finite. -/
theorem sigmaFinite_smul_canonicalRecordIntensity {c : ℝ≥0∞} (hctop : c ≠ ∞) :
    SigmaFinite (c • canonicalRecordIntensity) := by
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  let := isLocallyFiniteMeasure_smul_canonicalRecordIntensity hctop
  infer_instance

private lemma map_scale_time_smul_canonicalRecordIntensity {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hctop : c ≠ ∞) :
    (c • canonicalRecordIntensity).map
      (Prod.map (fun t : Set.Ioi (0 : ℝ) ↦
        (⟨c.toReal * (t : ℝ), mul_pos (ENNReal.toReal_pos hc0 hctop) t.property⟩ : Set.Ioi
            (0 : ℝ))) id) =
      canonicalRecordIntensity := by
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  let scaleT : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
    fun t ↦ ⟨c.toReal * (t : ℝ), mul_pos hc_pos t.property⟩
  have hscale_meas : Measurable scaleT := (measurable_const.mul measurable_subtypeVal).subtype_mk
  let : SigmaFinite (c • timeLebesgue) := by
    let := locallyCompactSpace_Ioi_zero
    let := sigmaCompactSpace_Ioi_zero
    let : IsFiniteMeasureOnCompacts (c • timeLebesgue) := ⟨fun K hK ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hctop.lt_top hK.measure_lt_top⟩
    infer_instance
  have hsmul_prod : c • canonicalRecordIntensity = (c • timeLebesgue).prod expValueMeasure := by
    ext s hs
    rw [smul_apply, canonicalRecordIntensity_def, Measure.prod_apply hs, Measure.prod_apply hs,
      lintegral_smul_measure, smul_eq_mul]
  rw [hsmul_prod, ← Measure.map_prod_map _ _ hscale_meas measurable_id, Measure.map_id,
    Measure.map_smul (hf := hscale_meas.aemeasurable), map_mul_timeLebesgue hc_pos, smul_smul,
    ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_toReal hctop,
    ENNReal.mul_inv_cancel hc0 hctop, one_smul, canonicalRecordIntensity_def]

/-- **Scale-invariant record-value Poisson theorem (`recordValueMeasureLoc`).** For any `0 < c < ∞`
and any planar Poisson random measure `N` on `(0, ∞) × ℝ` with scaled intensity
`c • canonicalRecordIntensity`, `recordValueMeasureLoc ∘ N` is a unit-rate homogeneous Poisson
random measure on `ℝ` (intensity `volume`), independent of `c`. -/
theorem isPoissonRandomMeasure_recordValueMeasureLoc_smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (hN : IsPoissonRandomMeasure P N (c • canonicalRecordIntensity)) :
    IsPoissonRandomMeasure P (fun ω ↦ recordValueMeasureLoc (N ω)) volume := by
  let := hN.isProbabilityMeasure
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  let := isLocallyFiniteMeasure_smul_canonicalRecordIntensity hctop
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  let scaleT : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
    fun t ↦ ⟨c.toReal * (t : ℝ), mul_pos hc_pos t.property⟩
  have hscale_strict : StrictMono scaleT := fun t₁ t₂ ht ↦ mul_lt_mul_of_pos_left ht hc_pos
  have hscale_meas : Measurable scaleT := (measurable_const.mul measurable_subtypeVal).subtype_mk
  have hN_can : IsPoissonRandomMeasure P (fun ω ↦ (N ω).map (Prod.map scaleT id))
      canonicalRecordIntensity := by
    have h := hN.map (hscale_meas.prodMap measurable_id)
    rwa [map_scale_time_smul_canonicalRecordIntensity hc0 hctop] at h
  have hV := isPoissonRandomMeasure_recordValueMeasureLoc_canonical hN_can
  refine hV.congr (measurable_recordValueMeasureLoc.comp hN.measurable) ?_
  filter_upwards [hN_can.ae_isLocallyFiniteMeasure, hN.ae_isLocallyFiniteMeasure]
    with ω (hlf_map : IsLocallyFiniteMeasure ((N ω).map (Prod.map scaleT id)))
      (hlf : IsLocallyFiniteMeasure (N ω))
  rw [@recordValueMeasureLoc_of_isLocallyFiniteMeasure ((N ω).map (Prod.map scaleT id)) hlf_map,
    @recordValueMeasureLoc_of_isLocallyFiniteMeasure (N ω) hlf,
    recordValueMeasure_map_strictMono (N ω) hscale_strict strictMono_id, Measure.map_id]

/-- **Scale-invariant record-value Poisson theorem (`recordValueMeasure`).** Everywhere locally
finite version of `isPoissonRandomMeasure_recordValueMeasureLoc_smul`. -/
theorem isPoissonRandomMeasure_recordValueMeasure_smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (hN : IsPoissonRandomMeasure P N (c • canonicalRecordIntensity))
    (hlf : ∀ ω, IsLocallyFiniteMeasure (N ω)) :
    IsPoissonRandomMeasure P (fun ω ↦ recordValueMeasure (N ω)) volume := by
  refine (isPoissonRandomMeasure_recordValueMeasureLoc_smul hc0 hctop hN).congr
    (measurable_recordValueMeasure_of_isLocallyFiniteMeasure hN.measurable hlf) ?_
  refine ae_of_all _ fun ω ↦ ?_
  let := hlf ω
  exact recordValueMeasureLoc_of_isLocallyFiniteMeasure (N ω)

/-- **Scale-invariant record-time Poisson theorem (`recordTimeMeasureLoc`).** For any `0 < c < ∞`
and any planar Poisson random measure `N` on `(0, ∞) × ℝ` with scaled intensity
`c • canonicalRecordIntensity`, `recordTimeMeasureLoc ∘ N` is a Poisson random measure on `(0, ∞)`
with intensity `invTimeMeasure` (`t⁻¹ dt`), independent of `c`. -/
theorem isPoissonRandomMeasure_recordTimeMeasureLoc_smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (hN : IsPoissonRandomMeasure P N (c • canonicalRecordIntensity)) :
    IsPoissonRandomMeasure P (fun ω ↦ recordTimeMeasureLoc (N ω)) invTimeMeasure := by
  let := hN.isProbabilityMeasure
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  let := isLocallyFiniteMeasure_smul_canonicalRecordIntensity hctop
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  let scaleT : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
    fun t ↦ ⟨c.toReal * (t : ℝ), mul_pos hc_pos t.property⟩
  let invScaleT : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
    fun t ↦ ⟨c.toReal⁻¹ * (t : ℝ), mul_pos (inv_pos.mpr hc_pos) t.property⟩
  have hscale_strict : StrictMono scaleT := fun t₁ t₂ ht ↦ mul_lt_mul_of_pos_left ht hc_pos
  have hscale_meas : Measurable scaleT := (measurable_const.mul measurable_subtypeVal).subtype_mk
  have hinvScale_meas : Measurable invScaleT :=
    (measurable_const.mul measurable_subtypeVal).subtype_mk
  have hN_can : IsPoissonRandomMeasure P (fun ω ↦ (N ω).map (Prod.map scaleT id))
      canonicalRecordIntensity := by
    have h := hN.map (hscale_meas.prodMap measurable_id)
    rwa [map_scale_time_smul_canonicalRecordIntensity hc0 hctop] at h
  have hT_can := isPoissonRandomMeasure_recordTimeMeasureLoc_canonical hN_can
  have hT_push : IsPoissonRandomMeasure P
      (fun ω ↦ (recordTimeMeasureLoc ((N ω).map (Prod.map scaleT id))).map invScaleT)
      invTimeMeasure := by
    have h := hT_can.map hinvScale_meas
    rwa [map_mul_invTimeMeasure (inv_pos.mpr hc_pos)] at h
  refine hT_push.congr (measurable_recordTimeMeasureLoc.comp hN.measurable) ?_
  filter_upwards [hN_can.ae_isLocallyFiniteMeasure, hN.ae_isLocallyFiniteMeasure]
    with ω (hlf_map : IsLocallyFiniteMeasure ((N ω).map (Prod.map scaleT id)))
      (hlf : IsLocallyFiniteMeasure (N ω))
  rw [@recordTimeMeasureLoc_of_isLocallyFiniteMeasure ((N ω).map (Prod.map scaleT id)) hlf_map,
    @recordTimeMeasureLoc_of_isLocallyFiniteMeasure (N ω) hlf,
    recordTimeMeasure_map_strictMono (N ω) hscale_strict strictMono_id,
    Measure.map_map hinvScale_meas hscale_meas]
  have hcomp : invScaleT ∘ scaleT = id := by
    funext ⟨t, ht⟩
    ext
    simp [scaleT, invScaleT, inv_mul_cancel_left₀ hc_pos.ne']
  rw [hcomp, Measure.map_id]

/-- **Scale-invariant record-time Poisson theorem (`recordTimeMeasure`).** Everywhere locally finite
version of `isPoissonRandomMeasure_recordTimeMeasureLoc_smul`. -/
theorem isPoissonRandomMeasure_recordTimeMeasure_smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (hN : IsPoissonRandomMeasure P N (c • canonicalRecordIntensity))
    (hlf : ∀ ω, IsLocallyFiniteMeasure (N ω)) :
    IsPoissonRandomMeasure P (fun ω ↦ recordTimeMeasure (N ω)) invTimeMeasure := by
  refine (isPoissonRandomMeasure_recordTimeMeasureLoc_smul hc0 hctop hN).congr
    (measurable_recordTimeMeasure_of_isLocallyFiniteMeasure hN.measurable hlf) ?_
  refine ae_of_all _ fun ω ↦ ?_
  let := hlf ω
  exact recordTimeMeasureLoc_of_isLocallyFiniteMeasure (N ω)

end RecordTimeAndScaling

/-! ### Poisson–Gamma record-count tail identity and finite-horizon negative witness -/

section GammaTailAndCounterexample

/-- **Poisson–Gamma record-count tail identity.** For a canonical planar Poisson random measure `N`,
`a < b`, and `n : ℕ`, the real probability that strictly more than `n` record values fall in
`(a, b]` equals the Gamma cumulative probability `gammaMeasure (n + 1) 1 (Iic (b - a)).toReal`
(equivalently `TauCeti.regularizedGamma (n + 1) (b - a)`). -/
theorem probReal_recordValueMeasureLoc_Ioc_gt_eq_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity)
    {a b : ℝ} (hab : a < b) (n : ℕ) :
    P.real {ω | (n : ℝ≥0∞) < recordValueMeasureLoc (N ω) (Ioc a b)} =
      (gammaMeasure (n + 1) 1).real (Iic (b - a)) := by
  let := hN.isProbabilityMeasure
  have hV := isPoissonRandomMeasure_recordValueMeasureLoc_canonical hN
  have hfin : (volume : Measure ℝ) (Ioc a b) < ∞ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hlaw := hV.hasLaw_natFloor measurableSet_Ioc hfin
  let r : ℝ≥0 := ⟨b - a, (sub_pos.mpr hab).le⟩
  have hrate : ((volume : Measure ℝ) (Ioc a b)).toNNReal = r := by
    ext
    change ((volume : Measure ℝ) (Ioc a b)).toReal = b - a
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  rw [hrate] at hlaw
  have hae_eq : {ω | (n : ℝ≥0∞) < recordValueMeasureLoc (N ω) (Ioc a b)} =ᵐ[P]
      {ω | n < ⌊(recordValueMeasureLoc (N ω) (Ioc a b)).toNNReal⌋₊} := by
    filter_upwards [hV.ae_exists_eq_natCast measurableSet_Ioc hfin] with ω ⟨k, hk⟩
    simp [hk]
  rw [measureReal_congr hae_eq,
    TauCeti.Probability.measureReal_lt_of_hasLaw_poissonMeasure hlaw n,
    TauCeti.Probability.measureReal_Iic_gammaMeasure (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      zero_lt_one,
    one_mul]
  rfl

/-- **Finite-horizon negative witness.** Restricting a canonical planar Poisson random measure on
`(0, ∞) × ℝ` to a finite time horizon `(0, T] × ℝ` destroys the unit-rate homogeneous Poisson
property of `recordValueMeasureLoc`: for every `T > 0`, choosing an interval `(a, a + 1]` with
`T * e^{-a} < 1` gives void probability `≥ exp (-T * e^{-a}) > e^{-1}`. -/
theorem not_isPoissonRandomMeasure_recordValueMeasureLoc_finiteHorizon
    (T : Set.Ioi (0 : ℝ)) :
    let Λ_T := canonicalRecordIntensity.restrict (Iic T ×ˢ univ)
    ¬ IsPoissonRandomMeasure Λ_T.poissonLaw
        (fun ξ ↦ recordValueMeasureLoc ξ) (volume : Measure ℝ) := by
  intro Λ_T hPRM
  have hP_T : IsPoissonRandomMeasure Λ_T.poissonLaw id Λ_T :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
      Measure.laplaceFunctional_poissonLaw Λ_T hf
  let := hP_T.isProbabilityMeasure
  -- Pick `a : ℝ` large enough so that `(T : ℝ) * Real.exp (-a) < 1`.
  let a : ℝ := Real.log ((T : ℝ) + 1)
  have hT_pos : 0 < (T : ℝ) := T.property
  have hTa_lt_one : (T : ℝ) * Real.exp (-a) < 1 := by
    have hpos : 0 < (T : ℝ) + 1 := by linarith
    rw [Real.exp_neg, Real.exp_log hpos, ← div_eq_mul_inv, div_lt_one hpos]
    linarith
  have hTa_pos : 0 ≤ (T : ℝ) * Real.exp (-a) := mul_nonneg hT_pos.le (Real.exp_pos _).le
  -- Under `hPRM`, `recordValueMeasureLoc ξ (Ioc a (a + 1))` has `Po(1)` law, so its void
  -- probability is `ENNReal.ofReal (Real.exp (-1))`.
  have hvol_Ioc : (volume : Measure ℝ) (Ioc a (a + 1)) = 1 := by
    rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one]
  have hlaw_V := hPRM.hasLaw (A := Ioc a (a + 1)) measurableSet_Ioc
    (by rw [hvol_Ioc]; exact ENNReal.one_lt_top)
  have hvoid_PRM : Λ_T.poissonLaw {ξ | recordValueMeasureLoc ξ (Ioc a (a + 1)) = 0} =
      ENNReal.ofReal (Real.exp (-1)) := by
    have h1 := hlaw_V.measure_eq (p := fun y : ℝ≥0∞ ↦ y = 0) (measurableSet_singleton 0)
    rw [show ({y : ℝ≥0∞ | y = 0} : Set ℝ≥0∞) = {0} from rfl,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)] at h1
    have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext k; simp
    rw [hpre, hvol_Ioc, ENNReal.toNNReal_one, poissonMeasure_singleton] at h1
    simpa using h1
  -- On the other hand, whenever `ξ (univ ×ˢ Ioc a (a + 1)) = 0`, we also have
  -- `recordValueMeasureLoc ξ (Ioc a (a + 1)) = 0`!
  have hsub_void : {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) |
        IsLocallyFiniteMeasure ξ ∧ ξ (univ ×ˢ Ioc a (a + 1)) = 0} ⊆
      {ξ | recordValueMeasureLoc ξ (Ioc a (a + 1)) = 0} := by
    rintro ξ ⟨hlf, hξ⟩
    let := hlf
    rw [mem_ofPred_eq, recordValueMeasureLoc_of_isLocallyFiniteMeasure, recordValueMeasure_def,
      Measure.map_apply measurable_snd measurableSet_Ioc]
    have hpre : Prod.snd ⁻¹' Ioc a (a + 1) = (univ : Set (Set.Ioi (0 : ℝ))) ×ˢ Ioc a (a + 1) := by
      ext ⟨t, z⟩; simp
    rw [hpre]
    exact le_antisymm ((recordSubmeasure_le ξ _).trans_eq hξ) zero_le
  -- Compute `Λ_T (univ ×ˢ Ioc a (a + 1)) ≤ ENNReal.ofReal (T * exp (-a))`!
  have hΛ_T_le : Λ_T (univ ×ˢ Ioc a (a + 1)) ≤ ENNReal.ofReal ((T : ℝ) * Real.exp (-a)) := by
    dsimp only [Λ_T]
    rw [Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_Ioc)]
    have hinter : (univ ×ˢ Ioc a (a + 1)) ∩ (Iic T ×ˢ univ) = Iic T ×ˢ Ioc a (a + 1) := by
      ext ⟨t, z⟩; simp [and_comm]
    rw [hinter, canonicalRecordIntensity_def, Measure.prod_prod, timeLebesgue_Iic,
      expValueMeasure_Ioc (by linarith)]
    have hle_exp : Real.exp (-a) - Real.exp (-(a + 1)) ≤ Real.exp (-a) :=
      sub_le_self _ (Real.exp_pos _).le
    calc
      ENNReal.ofReal (T : ℝ) * ENNReal.ofReal (Real.exp (-a) - Real.exp (-(a + 1)))
          ≤ ENNReal.ofReal (T : ℝ) * ENNReal.ofReal (Real.exp (-a)) := by gcongr
      _ = ENNReal.ofReal ((T : ℝ) * Real.exp (-a)) := (ENNReal.ofReal_mul hT_pos.le).symm
  have hΛ_T_fin : Λ_T (univ ×ˢ Ioc a (a + 1)) < ∞ :=
    hΛ_T_le.trans_lt ENNReal.ofReal_lt_top
  have hlaw_box := hP_T.hasLaw (A := univ ×ˢ Ioc a (a + 1))
    (MeasurableSet.univ.prod measurableSet_Ioc) hΛ_T_fin
  have hvoid_box : Λ_T.poissonLaw {ξ | ξ (univ ×ˢ Ioc a (a + 1)) = 0} =
      ENNReal.ofReal (Real.exp (-((Λ_T (univ ×ˢ Ioc a (a + 1))).toReal))) := by
    have h1 := hlaw_box.measure_eq (p := fun y : ℝ≥0∞ ↦ y = 0) (measurableSet_singleton 0)
    rw [show ({y : ℝ≥0∞ | y = 0} : Set ℝ≥0∞) = {0} from rfl,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)] at h1
    have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext k; simp
    rw [hpre, poissonMeasure_singleton] at h1
    simpa [ENNReal.coe_toNNReal_eq_toReal] using h1
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  let : IsFiniteMeasureOnCompacts Λ_T := ⟨fun K hK ↦
    (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top⟩
  have hae_inter : ({ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) |
        IsLocallyFiniteMeasure ξ ∧ ξ (univ ×ˢ Ioc a (a + 1)) = 0} : Set _) =ᵐ[Λ_T.poissonLaw]
      {ξ | ξ (univ ×ˢ Ioc a (a + 1)) = 0} := by
    filter_upwards [hP_T.ae_isLocallyFiniteMeasure] with ξ hlf
    exact ⟨And.right, fun h ↦ ⟨hlf, h⟩⟩
  have hle_prob : Λ_T.poissonLaw {ξ | ξ (univ ×ˢ Ioc a (a + 1)) = 0} ≤
      Λ_T.poissonLaw {ξ | recordValueMeasureLoc ξ (Ioc a (a + 1)) = 0} := by
    rw [← measure_congr hae_inter]
    exact measure_mono hsub_void
  rw [hvoid_box, hvoid_PRM] at hle_prob
  have hrate_lt_one : (Λ_T (univ ×ˢ Ioc a (a + 1))).toReal < 1 := by
    have h1 : (Λ_T (univ ×ˢ Ioc a (a + 1))).toReal ≤ (T : ℝ) * Real.exp (-a) := by
      simpa [ENNReal.toReal_ofReal hTa_pos] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hΛ_T_le
    linarith
  have hexp_gt : Real.exp (-1) < Real.exp (-((Λ_T (univ ×ˢ Ioc a (a + 1))).toReal)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hrate_lt_one)
  have hofReal_gt : ENNReal.ofReal (Real.exp (-1)) <
      ENNReal.ofReal (Real.exp (-((Λ_T (univ ×ˢ Ioc a (a + 1))).toReal))) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hexp_gt
  exact hofReal_gt.not_ge hle_prob

end GammaTailAndCounterexample

end ProbabilityTheory
