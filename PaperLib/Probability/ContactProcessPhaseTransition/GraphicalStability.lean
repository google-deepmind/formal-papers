module

public import PaperLib.Probability.ContactProcessPhaseTransition.GraphicalMarkov

import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Conditional Borel–Cantelli, Local Survival Stability, and Rate Continuity

This module derives an abstract conditional Borel–Cantelli principle for `contactGraphicalMeasure`,
yielding discrete-time equivalence and vertex independence of `localSurvivalEvent` as well as
almost-sure divergence of `|ξ_n^A|` on `globalSurvivalEvent`, and proves rate continuity of
finite-graph `contactSemigroup` and lower semicontinuity of hitting probabilities in the infection
rate.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set Topology SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma isRecoveryFree_buffer {V : Type*} {rate : ℝ} {ω : ContactGraphicalSample V}
    (hlim : ∀ i : ContactStreamIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop)
    {u : V} {a b : ℝ} (hfree : (canonicalHarrisEnv rate ω).IsRecoveryFree u a b) :
    ∃ ε > 0, (canonicalHarrisEnv rate ω).IsRecoveryFree u (a - ε) (b + ε) := by
  have hlim_u := hlim (.inl u)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_atTop.mp hlim_u) (max b 0 + 1).toNNReal)
  let distFin (n : ℕ) : ℝ :=
    if recoveryArrival u n ω < a then a - recoveryArrival u n ω
    else recoveryArrival u n ω - b
  have hdist_pos (n : ℕ) : 0 < distFin n := by
    dsimp only [distFin]
    split_ifs with hlt
    · linarith
    · have hge : a ≤ recoveryArrival u n ω := not_lt.mp hlt
      have hgt : b < recoveryArrival u n ω := lt_of_not_ge fun hle ↦
        (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree (recoveryArrival u n ω) ⟨hge, hle⟩ ⟨n, rfl⟩
      linarith
  let ε : ℝ := if hK0 : (Finset.range K).Nonempty then
      min (1 / 2) (((Finset.range K).inf' hK0 distFin) / 2) else 1 / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hK0
    · exact lt_min (by norm_num) (half_pos ((Finset.lt_inf'_iff hK0).mpr fun n _ ↦ hdist_pos n))
    · norm_num
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp only [ε]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  refine ⟨ε, hε_pos, (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ ⟨h1, h2⟩ ⟨n, hn⟩ ↦ ?_⟩
  by_cases hnK : n < K
  · have hK0 : (Finset.range K).Nonempty := ⟨n, Finset.mem_range.mpr hnK⟩
    have hinf : (Finset.range K).inf' hK0 distFin ≤ distFin n :=
      Finset.inf'_le _ (Finset.mem_range.mpr hnK)
    have hε_le : ε ≤ distFin n / 2 := by
      have : ε ≤ ((Finset.range K).inf' hK0 distFin) / 2 := by
        simp only [ε, hK0, ↓reduceDIte]; exact min_le_right _ _
      linarith
    dsimp only [distFin] at hε_le
    split_ifs at hε_le with hlt
    · linarith
    · have hge : a ≤ recoveryArrival u n ω := not_lt.mp hlt
      have hgt : b < recoveryArrival u n ω := lt_of_not_ge fun hle ↦
        (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree (recoveryArrival u n ω) ⟨hge, hle⟩ ⟨n, rfl⟩
      linarith
  · have hge := hK (n + 1) (by omega)
    have harr_ge : max b 0 + 1 ≤ recoveryArrival u n ω := by
      rw [recoveryArrival_def, streamArrival_def, ite_eq_left one_pos, div_one,
        ← coe_arrival_streamCoord]
      have : ((max b 0 + 1).toNNReal : ℝ) ≤ (arrival streamCoord (n + 1) (ω (.inl u)) : ℝ) := by
        exact_mod_cast hge
      rwa [Real.coe_toNNReal _ (by positivity)] at this
    linarith [le_max_left b 0]


/-! ### Abstract conditional Borel–Cantelli and survival consequences -/

section ConditionalBorelCantelli

private lemma measurableSet_comap_sampleBefore_mono {V : Type*} {rate s₁ s₂ : ℝ}
    (hr : 0 ≤ rate) (hs : s₁ ≤ s₂) {A : Set (ContactGraphicalSample V)}
    (hA : MeasurableSet[MeasurableSpace.comap (sampleBefore rate s₁) inferInstance] A) :
    MeasurableSet[MeasurableSpace.comap (sampleBefore rate s₂) inferInstance] A := by
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨sampleBefore rate s₁ ⁻¹' B, measurable_sampleBefore rate s₁ hB, ?_⟩
  ext ω
  simp [sampleBefore_sampleBefore_of_le hr hs]

private def hitWithoutFail {V : Type*} (D F : ℕ → Set (ContactGraphicalSample V)) :
    ℕ → ℕ → Set (ContactGraphicalSample V)
  | _, 0 => Set.univ
  | m₀, k + 1 =>
    ⋃ (m : ℕ) (_ : m₀ ≤ m),
      (⋂ j ∈ Set.Ico m₀ m, (D j)ᶜ) ∩ D m ∩ (F m)ᶜ ∩ hitWithoutFail D F (m + 1) k

private lemma mem_hitWithoutFail_of_frequently {V : Type*}
    {D F : ℕ → Set (ContactGraphicalSample V)} {ω : ContactGraphicalSample V}
    (hfreq : ∀ N : ℕ, ∃ m ≥ N, ω ∈ D m) :
    ∀ (k m₀ : ℕ), (∀ m ≥ m₀, ω ∉ F m) → ω ∈ hitWithoutFail D F m₀ k := by
  intro k
  induction k with
  | zero => intro _ _; trivial
  | succ k ih =>
    intro m₀ hnoF
    classical
    have hex : ∃ m, m₀ ≤ m ∧ ω ∈ D m := hfreq m₀
    let m := Nat.find hex
    have hm : m₀ ≤ m ∧ ω ∈ D m := Nat.find_spec hex
    simp only [hitWithoutFail, mem_iUnion]
    refine ⟨m, hm.1, ⟨⟨⟨?_, hm.2⟩, hnoF m hm.1⟩,
      ih (m + 1) fun n hn ↦ hnoF n (le_trans hm.1 (Nat.le_of_succ_le hn))⟩⟩
    simp only [mem_iInter, mem_compl_iff]
    intro j hj hDj
    exact Nat.find_min hex hj.2 ⟨hj.1, hDj⟩

/-- Abstract conditional Borel–Cantelli on integer times along the `sampleBefore` filtration:
if `D m` and `F m` are determined by `sampleBefore rate (m + 1)` and on every prior event `H`
determined by `sampleBefore rate m` the failure probability satisfies
`P (H ∩ D m ∩ (F m)ᶜ) ≤ q * P (H ∩ D m)` with `q < 1`, then almost surely
`D m` occurring infinitely often implies `F m` occurring infinitely often. -/
theorem ae_frequently_of_cond_fail_le {V : Type*} {rate q : ℝ} (hr : 0 ≤ rate)
    (hq1 : q < 1) {D F : ℕ → Set (ContactGraphicalSample V)}
    (hD : ∀ m, MeasurableSet[MeasurableSpace.comap (sampleBefore rate ((m + 1 : ℕ) : ℝ))
      inferInstance] (D m))
    (hF : ∀ m, MeasurableSet[MeasurableSpace.comap (sampleBefore rate ((m + 1 : ℕ) : ℝ))
      inferInstance] (F m))
    (hstep : ∀ (m : ℕ) (H : Set (ContactGraphicalSample V)),
      MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m : ℝ)) inferInstance] H →
        (contactGraphicalMeasure V) (H ∩ D m ∩ (F m)ᶜ) ≤
          ENNReal.ofReal q * (contactGraphicalMeasure V) (H ∩ D m)) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      (∀ N : ℕ, ∃ m ≥ N, ω ∈ D m) → (∀ N : ℕ, ∃ m ≥ N, ω ∈ F m) := by
  have hDm_meas (m : ℕ) : MeasurableSet (D m) := by
    obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp (hD m)
    rw [← hEq]; exact measurable_sampleBefore rate _ hB
  have hbound : ∀ (k m₀ : ℕ) (H : Set (ContactGraphicalSample V)),
      MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m₀ : ℝ)) inferInstance] H →
        (contactGraphicalMeasure V) (H ∩ hitWithoutFail D F m₀ k) ≤
          (ENNReal.ofReal q) ^ k * (contactGraphicalMeasure V) H := by
    intro k
    induction k with
    | zero =>
      intro m₀ H _
      simp [hitWithoutFail]
    | succ k ih =>
      intro m₀ H hH
      let Hm (m : ℕ) : Set (ContactGraphicalSample V) := H ∩ ⋂ j ∈ Set.Ico m₀ m, (D j)ᶜ
      have hHm_comap (m : ℕ) (hm : m₀ ≤ m) :
          MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m : ℝ)) inferInstance]
            (Hm m) := by
        refine (measurableSet_comap_sampleBefore_mono hr (Nat.cast_le.mpr hm) hH).inter ?_
        refine MeasurableSet.biInter (Set.to_countable _) fun j hj ↦ ?_
        exact (measurableSet_comap_sampleBefore_mono hr
          (Nat.cast_le.mpr (Nat.succ_le_of_lt hj.2)) (hD j)).compl
      have hH'_comap (m : ℕ) (hm : m₀ ≤ m) :
          MeasurableSet[MeasurableSpace.comap (sampleBefore rate ((m + 1 : ℕ) : ℝ)) inferInstance]
            (Hm m ∩ D m ∩ (F m)ᶜ) :=
        ((measurableSet_comap_sampleBefore_mono hr (Nat.cast_le.mpr (Nat.le_succ m))
          (hHm_comap m hm)).inter (hD m)).inter (hF m).compl
      have hHm_meas (m : ℕ) (hm : m₀ ≤ m) : MeasurableSet (Hm m ∩ D m) := by
        obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp
          ((measurableSet_comap_sampleBefore_mono hr (Nat.cast_le.mpr (Nat.le_succ m))
            (hHm_comap m hm)).inter (hD m))
        rw [← hEq]; exact measurable_sampleBefore rate _ hB
      have hdisj : Pairwise (Disjoint on fun m : {m : ℕ // m₀ ≤ m} ↦ Hm m.val ∩ D m.val) := by
        rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hne
        refine disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
        rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
        · exact (mem_iInter₂.mp h₂.1.2 m₁ ⟨hm₁, hlt⟩) h₁.2
        · exact (mem_iInter₂.mp h₁.1.2 m₂ ⟨hm₂, hgt⟩) h₂.2
      have hsub : H ∩ hitWithoutFail D F m₀ (k + 1) =
          ⋃ m : {m : ℕ // m₀ ≤ m},
            (Hm m.val ∩ D m.val ∩ (F m.val)ᶜ) ∩ hitWithoutFail D F (m.val + 1) k := by
        ext ω
        simp only [hitWithoutFail, mem_inter_iff, mem_iUnion, Subtype.exists, Hm]
        constructor
        · rintro ⟨hωH, m, hm, ⟨⟨⟨hI, hDm⟩, hnF⟩, hhit⟩⟩
          exact ⟨m, hm, ⟨⟨⟨hωH, hI⟩, hDm⟩, hnF⟩, hhit⟩
        · rintro ⟨m, hm, ⟨⟨⟨hωH, hI⟩, hDm⟩, hnF⟩, hhit⟩
          exact ⟨hωH, m, hm, ⟨⟨⟨hI, hDm⟩, hnF⟩, hhit⟩⟩
      calc (contactGraphicalMeasure V) (H ∩ hitWithoutFail D F m₀ (k + 1))
          ≤ ∑' m : {m : ℕ // m₀ ≤ m}, (contactGraphicalMeasure V)
              ((Hm m.val ∩ D m.val ∩ (F m.val)ᶜ) ∩ hitWithoutFail D F (m.val + 1) k) := by
            rw [hsub]; exact measure_iUnion_le _
        _ ≤ ∑' m : {m : ℕ // m₀ ≤ m}, (ENNReal.ofReal q) ^ k *
              (contactGraphicalMeasure V) (Hm m.val ∩ D m.val ∩ (F m.val)ᶜ) :=
            tsum_le_tsum fun m ↦ ih (m.val + 1) _ (hH'_comap m.val m.property)
        _ ≤ ∑' m : {m : ℕ // m₀ ≤ m}, (ENNReal.ofReal q) ^ k *
              (ENNReal.ofReal q * (contactGraphicalMeasure V) (Hm m.val ∩ D m.val)) :=
            tsum_le_tsum fun m ↦
              mul_le_mul_right (hstep m.val (Hm m.val) (hHm_comap m.val m.property)) _
        _ = (ENNReal.ofReal q) ^ (k + 1) *
              ∑' m : {m : ℕ // m₀ ≤ m}, (contactGraphicalMeasure V) (Hm m.val ∩ D m.val) := by
            simp_rw [← mul_assoc, pow_succ, ENNReal.tsum_mul_left]
        _ = (ENNReal.ofReal q) ^ (k + 1) *
              (contactGraphicalMeasure V) (⋃ m : {m : ℕ // m₀ ≤ m}, Hm m.val ∩ D m.val) := by
            rw [measure_iUnion hdisj fun m ↦ hHm_meas m.val m.property]
        _ ≤ (ENNReal.ofReal q) ^ (k + 1) * (contactGraphicalMeasure V) H :=
            mul_le_mul_right (measure_mono (iUnion_subset fun _ ↦
              Set.inter_subset_left.trans Set.inter_subset_left)) _
  have hnull (m₀ : ℕ) : (contactGraphicalMeasure V) (⋂ k, hitWithoutFail D F m₀ k) = 0 := by
    refine le_antisymm ?_ bot_le
    have htend : Tendsto (fun k ↦ (ENNReal.ofReal q) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hq1)
    refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have hb := hbound k m₀ Set.univ MeasurableSet.univ
    simp only [univ_inter, measure_univ, mul_one] at hb
    exact (measure_mono (iInter_subset _ k)).trans hb
  have hall : ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ m₀ : ℕ, ω ∉ ⋂ k, hitWithoutFail D F m₀ k :=
    ae_all_iff.mpr fun m₀ ↦ by
      rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hnull m₀
  filter_upwards [hall] with ω hω hfreq
  by_contra hnotF
  push Not at hnotF
  obtain ⟨m₀, hm₀⟩ := hnotF
  exact hω m₀ (mem_iInter.mpr fun k ↦ mem_hitWithoutFail_of_frequently hfreq k m₀ hm₀)

/-- Discrete-time equivalence of `localSurvivalEvent`: on any countable graph at `rate > 0`,
local survival at `x` coincides almost surely with `{x ∈ ξ_n^A for infinitely many n : ℕ}`. -/
theorem ae_localSurvivalEvent_iff_frequently_nat {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate : ℝ} (hr : 0 < rate) (A : Set V) (x : V) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ω ∈ localSurvivalEvent G rate A x ↔
        ∀ N : ℕ, ∃ n ≥ N, x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A (n : ℝ) := by
  let D_r (m r : ℕ) : Set (ContactGraphicalSample V) :=
    {ω | ∃ (j : ℕ), j < 2 ^ r ∧ x ∈ (canonicalHarrisEnv rate
      (sampleBefore rate ((m + 1 : ℕ) : ℝ) ω)).infectedSet G rate A
      ((m : ℝ) + (j : ℝ) / (2 : ℝ) ^ r)}
  let D (m : ℕ) : Set (ContactGraphicalSample V) := ⋃ r, D_r m r
  let F (m : ℕ) : Set (ContactGraphicalSample V) :=
    {ω | x ∈ (canonicalHarrisEnv rate
      (sampleBefore rate ((m + 1 : ℕ) : ℝ) ω)).infectedSet G rate A ((m + 1 : ℕ) : ℝ)}
  have hD_comap (m : ℕ) :
      MeasurableSet[MeasurableSpace.comap (sampleBefore rate ((m + 1 : ℕ) : ℝ)) inferInstance]
        (D m) := by
    refine MeasurableSet.iUnion fun r ↦ ?_
    let B := ⋃ (j : ℕ) (_ : j < 2 ^ r),
      {ω' : ContactGraphicalSample V |
        x ∈ (canonicalHarrisEnv rate ω').infectedSet G rate A ((m : ℝ) + (j : ℝ) / (2 : ℝ) ^ r)}
    have hB : MeasurableSet B := MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_mem_infectedSet G rate A x (ft := fun _ ↦ (m : ℝ) + (j : ℝ) / (2 : ℝ) ^ r)
        measurable_const
    refine MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, ?_⟩
    ext ω; simp [D_r, B]
  have hF_comap (m : ℕ) :
      MeasurableSet[MeasurableSpace.comap (sampleBefore rate ((m + 1 : ℕ) : ℝ)) inferInstance]
        (F m) :=
    MeasurableSpace.measurableSet_comap.mpr
      ⟨_, measurableSet_mem_infectedSet G rate A x (ft := fun _ ↦ ((m + 1 : ℕ) : ℝ))
        measurable_const, rfl⟩
  have hstep : ∀ (m : ℕ) (H : Set (ContactGraphicalSample V)),
      MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m : ℝ)) inferInstance] H →
        (contactGraphicalMeasure V) (H ∩ D m ∩ (F m)ᶜ) ≤
          ENNReal.ofReal (1 - Real.exp (-1)) * (contactGraphicalMeasure V) (H ∩ D m) := by
    intro m H hH
    have hDr_mono : Monotone (D_r m) := by
      intro r₁ r₂ hr₁₂ ω ⟨j, hj, hmem⟩
      refine ⟨j * 2 ^ (r₂ - r₁), ?_, ?_⟩
      · calc j * 2 ^ (r₂ - r₁) < 2 ^ r₁ * 2 ^ (r₂ - r₁) :=
              Nat.mul_lt_mul_of_pos_right hj (by positivity)
          _ = 2 ^ r₂ := by rw [← pow_add, Nat.add_sub_of_le hr₁₂]
      · have hdiv : ((j * 2 ^ (r₂ - r₁) : ℕ) : ℝ) / (2 : ℝ) ^ r₂ = (j : ℝ) / (2 : ℝ) ^ r₁ := by
          push_cast
          rw [show (2 : ℝ) ^ r₂ = (2 : ℝ) ^ r₁ * (2 : ℝ) ^ (r₂ - r₁) by
            rw [← pow_add, Nat.add_sub_of_le hr₁₂]]
          field_simp
        rwa [hdiv]
    have hDr_bound (r : ℕ) :
        (contactGraphicalMeasure V) (H ∩ D_r m r ∩ (F m)ᶜ) ≤
          ENNReal.ofReal (1 - Real.exp (-1)) * (contactGraphicalMeasure V) (H ∩ D_r m r) := by
      let t_j (j : ℕ) : ℝ := (m : ℝ) + (j : ℝ) / (2 : ℝ) ^ r
      have ht_j_le (j : ℕ) (hj : j < 2 ^ r) : t_j j ≤ ((m + 1 : ℕ) : ℝ) := by
        have hlt : (j : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast hj
        have hdiv : (j : ℝ) / (2 : ℝ) ^ r ≤ 1 := (div_le_one (by positivity)).mpr hlt.le
        simp only [t_j, Nat.cast_add, Nat.cast_one]; linarith
      have ht_j_ge (j : ℕ) : (m : ℝ) ≤ t_j j := by
        simp only [t_j, le_add_iff_nonneg_right]; positivity
      let E_j (j : ℕ) : Set (ContactGraphicalSample V) :=
        {ω | x ∈ (canonicalHarrisEnv rate (sampleBefore rate (t_j j) ω)).infectedSet G rate A
          (t_j j)}
      let First (j : ℕ) : Set (ContactGraphicalSample V) :=
        H ∩ (⋂ i < j, (E_j i)ᶜ) ∩ E_j j
      have hEj_comap (j : ℕ) :
          MeasurableSet[MeasurableSpace.comap (sampleBefore rate (t_j j)) inferInstance] (E_j j) :=
        MeasurableSpace.measurableSet_comap.mpr
          ⟨_, measurableSet_mem_infectedSet G rate A x (ft := fun _ ↦ t_j j) measurable_const, rfl⟩
      have hFirst_comap (j : ℕ) :
          MeasurableSet[MeasurableSpace.comap (sampleBefore rate (t_j j)) inferInstance]
            (First j) := by
        refine ((measurableSet_comap_sampleBefore_mono hr.le (ht_j_ge j) hH).inter ?_).inter
          (hEj_comap j)
        refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ ?_
        have hti : t_j i ≤ t_j j := by
          simp only [t_j]
          exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.le)
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r))
        exact (measurableSet_comap_sampleBefore_mono hr.le hti (hEj_comap i)).compl
      have hFirst_meas (j : ℕ) : MeasurableSet (First j) := by
        obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp (hFirst_comap j)
        rw [← hEq]; exact measurable_sampleBefore rate (t_j j) hB
      have hFirst_disj : Pairwise (Disjoint on First) := fun i j hij ↦
        disjoint_left.mpr fun ω hi hj ↦ by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact (mem_iInter₂.mp hj.1.2 i hlt) hi.2
          · exact (mem_iInter₂.mp hi.1.2 j hgt) hj.2
      have hEj_ae (j : ℕ) (hj : j < 2 ^ r) :
          ∀ᵐ ω ∂(contactGraphicalMeasure V),
            ω ∈ E_j j ↔
              x ∈ (canonicalHarrisEnv rate
                (sampleBefore rate ((m + 1 : ℕ) : ℝ) ω)).infectedSet G rate A (t_j j) := by
        filter_upwards [ae_nonexplosive_contactGraphicalMeasure] with ω hlim
        simp only [E_j, mem_ofPred_eq, HarrisEnv.mem_infectedSet]
        exact exists_congr fun u ↦ and_congr_right fun _ ↦
          (hasOpenPath_sampleBefore_iff hr (le_trans (Nat.cast_nonneg m) (ht_j_ge j))
            le_rfl le_rfl hlim).trans
          (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg (m + 1)) le_rfl (ht_j_le j hj)
            hlim).symm
      have hunion_ae : H ∩ D_r m r =ᵐ[contactGraphicalMeasure V]
          ⋃ j ∈ Finset.range (2 ^ r), First j := by
        have hall : ∀ᵐ ω ∂(contactGraphicalMeasure V),
            ∀ j < 2 ^ r, ω ∈ E_j j ↔
              x ∈ (canonicalHarrisEnv rate
                (sampleBefore rate ((m + 1 : ℕ) : ℝ) ω)).infectedSet G rate A (t_j j) :=
          ae_all_iff.mpr fun j ↦ by
            by_cases hj : j < 2 ^ r
            · filter_upwards [hEj_ae j hj] with ω hω _; exact hω
            · exact ae_of_all _ fun _ h ↦ absurd h hj
        filter_upwards [hall] with ω hω
        simp only [mem_inter_iff, D_r, mem_ofPred_eq, mem_iUnion, Finset.mem_range, First]
        constructor
        · rintro ⟨hωH, j, hj, hmem⟩
          classical
          have hex : ∃ j, j < 2 ^ r ∧ ω ∈ E_j j := ⟨j, hj, (hω j hj).mpr hmem⟩
          let j₀ := Nat.find hex
          have hj₀ := Nat.find_spec hex
          refine ⟨j₀, hj₀.1, ⟨hωH, ?_⟩, hj₀.2⟩
          simp only [mem_iInter, mem_compl_iff]
          intro i hi hEi
          exact Nat.find_min hex hi ⟨hi.trans hj₀.1, hEi⟩
        · rintro ⟨j, hj, ⟨hωH, _⟩, hEj⟩
          exact ⟨hωH, j, hj, (hω j hj).mp hEj⟩
      have hj_bound (j : ℕ) (hj : j < 2 ^ r) :
          (contactGraphicalMeasure V) (First j ∩ (F m)ᶜ) ≤
            ENNReal.ofReal (1 - Real.exp (-1)) * (contactGraphicalMeasure V) (First j) := by
        let G_noRec : Set (ContactGraphicalSample V) :=
          {ω' | 1 < max (ω' (.inl x) 0) 0}
        have hG_meas : MeasurableSet G_noRec :=
          measurableSet_lt measurable_const
            (((measurable_pi_apply (0 : ℕ)).comp (measurable_pi_apply (Sum.inl x))).max
              measurable_const)
        have hG_prob : (contactGraphicalMeasure V) G_noRec = ENNReal.ofReal (Real.exp (-1)) := by
          have h1 := poissonStreamMeasure_real_noMark (rate := 1) (t := 1) one_pos zero_le_one
          simp only [one_mul, neg_mul, measureReal_def] at h1
          have hpre : G_noRec = (fun ω' : ContactGraphicalSample V ↦ ω' (.inl x)) ⁻¹'
              {w : ℕ → ℝ | 1 < max (w 0) 0} := rfl
          rw [hpre, contactGraphicalMeasure_def, (measurePreserving_eval_infinitePi
              (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) (.inl x)).measure_preimage
              (measurableSet_lt measurable_const
                ((measurable_pi_apply 0).max measurable_const)).nullMeasurableSet]
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h1]
        have hsub_ae : First j ∩ (F m)ᶜ ≤ᵐ[contactGraphicalMeasure V]
            First j ∩ sampleRestart rate (t_j j) ⁻¹' G_noRecᶜ := by
          filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
            ae_noArrival_at_contactGraphicalMeasure hr (t_j j)] with ω hlim ⟨hno_rec, hno_arr⟩
          rintro ⟨hωF, hnotFm⟩
          refine ⟨hωF, fun hno ↦ hnotFm ?_⟩
          have hmem_orig : x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A (t_j j) := by
            obtain ⟨u, huA, hp⟩ := hωF.2
            exact ⟨u, huA, (hasOpenPath_sampleBefore_iff hr
              (le_trans (Nat.cast_nonneg m) (ht_j_ge j)) le_rfl le_rfl hlim).mp hp⟩
          have hfree_rest : (canonicalHarrisEnv rate (sampleRestart rate (t_j j) ω)).IsRecoveryFree
              x 0 (((m + 1 : ℕ) : ℝ) - t_j j) := by
            rw [HarrisEnv.isRecoveryFree_iff]
            intro τ ⟨_, hτ2⟩ ⟨n, hn⟩
            have hle1 : ((m + 1 : ℕ) : ℝ) - t_j j ≤ 1 := by
              have := ht_j_ge j
              simp only [Nat.cast_add, Nat.cast_one]; linarith
            have hmono : streamArrival 1 0 (sampleRestart rate (t_j j) ω (.inl x)) ≤
                streamArrival 1 n (sampleRestart rate (t_j j) ω (.inl x)) :=
              monotone_streamArrival 1 _ (Nat.zero_le n)
            dsimp only at hn
            rw [recoveryArrival_def] at hn
            have h0 : streamArrival 1 0 (sampleRestart rate (t_j j) ω (.inl x)) =
                max (sampleRestart rate (t_j j) ω (.inl x) 0) 0 := by
              simp [streamArrival_def]
            have hgt : 1 < max (sampleRestart rate (t_j j) ω (.inl x) 0) 0 := hno
            linarith
          have hpath_rest : (canonicalHarrisEnv rate (sampleRestart rate (t_j j) ω)).HasOpenPath
              G rate 0 x (((m + 1 : ℕ) : ℝ) - t_j j) x :=
            .residence (sub_nonneg.mpr (ht_j_le j hj)) hfree_rest
          have hpath_shift : (canonicalHarrisEnv rate ω).HasOpenPath G rate
              (t_j j) x ((m + 1 : ℕ) : ℝ) x := by
            have := (hasOpenPath_sampleRestart_iff hr
              (le_trans (Nat.cast_nonneg m) (ht_j_ge j)) le_rfl hlim hno_rec hno_arr).mp hpath_rest
            simpa only [add_zero, add_sub_cancel] using this
          obtain ⟨u, huA, hp⟩ := hmem_orig
          exact ⟨u, huA, (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg (m + 1))
            le_rfl le_rfl hlim).mpr (hp.trans hpath_shift)⟩
        obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp (hFirst_comap j)
        calc (contactGraphicalMeasure V) (First j ∩ (F m)ᶜ)
            ≤ (contactGraphicalMeasure V)
                (First j ∩ sampleRestart rate (t_j j) ⁻¹' G_noRecᶜ) := measure_mono_ae hsub_ae
          _ = (contactGraphicalMeasure V) (First j) *
                (contactGraphicalMeasure V) (sampleRestart rate (t_j j) ⁻¹' G_noRecᶜ) := by
              rw [← hEq]
              exact (indepFun_sampleBefore_sampleRestart rate (t_j j)).measure_inter_preimage_eq_mul
                B G_noRecᶜ hB hG_meas.compl
          _ = (contactGraphicalMeasure V) (First j) * (contactGraphicalMeasure V) G_noRecᶜ := by
              rw [(measurePreserving_sampleRestart rate (t_j j)).measure_preimage
                hG_meas.compl.nullMeasurableSet]
          _ = ENNReal.ofReal (1 - Real.exp (-1)) * (contactGraphicalMeasure V) (First j) := by
              rw [mul_comm, measure_compl hG_meas (measure_ne_top _ _), measure_univ, hG_prob,
                ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]
      have hLHS : (contactGraphicalMeasure V) (H ∩ D_r m r ∩ (F m)ᶜ) =
          ∑ j ∈ Finset.range (2 ^ r), (contactGraphicalMeasure V) (First j ∩ (F m)ᶜ) := by
        have hae' : H ∩ D_r m r ∩ (F m)ᶜ =ᵐ[contactGraphicalMeasure V]
            ⋃ j ∈ Finset.range (2 ^ r), First j ∩ (F m)ᶜ := by
          filter_upwards [hunion_ae] with ω hω
          simp only [mem_inter_iff, mem_iUnion]
          exact ⟨fun ⟨h1, h2⟩ ↦ by
              obtain ⟨j, hj, hFj⟩ := by simpa only [mem_iUnion] using hω.mp h1
              exact ⟨j, hj, hFj, h2⟩,
            fun ⟨j, hj, hFj, h2⟩ ↦ ⟨hω.mpr (mem_iUnion₂.mpr ⟨j, hj, hFj⟩), h2⟩⟩
        rw [measure_congr hae', measure_biUnion_finset
          (fun i _ j _ hij ↦ (hFirst_disj hij).mono inter_subset_left inter_subset_left)
          (fun j _ ↦ (hFirst_meas j).inter
            (by obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp (hF_comap m)
                rw [← hEq]; exact (measurable_sampleBefore rate _ hB).compl))]
      have hRHS : (contactGraphicalMeasure V) (H ∩ D_r m r) =
          ∑ j ∈ Finset.range (2 ^ r), (contactGraphicalMeasure V) (First j) := by
        rw [measure_congr hunion_ae, measure_biUnion_finset
          (fun i _ j _ hij ↦ hFirst_disj hij) (fun j _ ↦ hFirst_meas j)]
      rw [hLHS, hRHS, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ hj_bound j (Finset.mem_range.mp hj)
    have hL_tend : Tendsto (fun r ↦ (contactGraphicalMeasure V) (H ∩ D_r m r ∩ (F m)ᶜ)) atTop
        (𝓝 ((contactGraphicalMeasure V) (H ∩ D m ∩ (F m)ᶜ))) := by
      rw [show H ∩ D m ∩ (F m)ᶜ = ⋃ r, H ∩ D_r m r ∩ (F m)ᶜ by ext ω; simp [D]]
      exact tendsto_measure_iUnion_atTop fun r₁ r₂ h ↦
        inter_subset_inter_left _ (inter_subset_inter_right _ (hDr_mono h))
    have hR_tend : Tendsto (fun r ↦ ENNReal.ofReal (1 - Real.exp (-1)) *
        (contactGraphicalMeasure V) (H ∩ D_r m r)) atTop
        (𝓝 (ENNReal.ofReal (1 - Real.exp (-1)) * (contactGraphicalMeasure V) (H ∩ D m))) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
      rw [show H ∩ D m = ⋃ r, H ∩ D_r m r by ext ω; simp [D]]
      exact tendsto_measure_iUnion_atTop fun r₁ r₂ h ↦ inter_subset_inter_right _ (hDr_mono h)
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall hDr_bound)
  have hbc := ae_frequently_of_cond_fail_le hr.le
    (by linarith [Real.exp_pos (-1)]) hD_comap hF_comap hstep
  filter_upwards [hbc, ae_nonexplosive_contactGraphicalMeasure] with ω hω_bc hlim
  constructor
  · intro hloc
    have hfreqD : ∀ N : ℕ, ∃ m ≥ N, ω ∈ D m := by
      intro N
      obtain ⟨t, ht, u, huA, hp⟩ := hloc (N : ℝ)
      have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg N) ht.le
      let m : ℕ := ⌊t⌋₊
      have hNm : N ≤ m := Nat.le_floor ht.le
      have hmt : (m : ℝ) ≤ t := Nat.floor_le ht0
      have htm1 : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
      have hfree_t : (canonicalHarrisEnv rate ω).IsRecoveryFree x t t :=
        (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦
          hp.not_mem_recoveries_right (le_antisymm hτ.2 hτ.1 ▸ hmem)
      obtain ⟨ε, hε, hfree_buf⟩ := isRecoveryFree_buffer hlim hfree_t
      have hfree_eps : (canonicalHarrisEnv rate ω).IsRecoveryFree x t (t + ε) :=
        (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦
          (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree_buf τ ⟨by linarith [hτ.1], hτ.2⟩
      let δ := min (ε / 2) (((m : ℝ) + 1 - t) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (by linarith))
      obtain ⟨r, hr_lt⟩ : ∃ r : ℕ, (1 : ℝ) / (2 : ℝ) ^ r < δ := by
        obtain ⟨r, hr'⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨r, by simpa [one_div, inv_pow] using hr'⟩
      let j : ℕ := ⌊(t - (m : ℝ)) * (2 : ℝ) ^ r⌋₊ + 1
      have hj_ge : t ≤ (m : ℝ) + (j : ℝ) / (2 : ℝ) ^ r := by
        have h1 : (t - (m : ℝ)) * (2 : ℝ) ^ r < (j : ℝ) := by
          simp only [j, Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one _
        have h2 : t - (m : ℝ) < (j : ℝ) / (2 : ℝ) ^ r := (lt_div_iff₀ (by positivity)).mpr h1
        linarith
      have hj_le : (m : ℝ) + (j : ℝ) / (2 : ℝ) ^ r ≤ t + 1 / (2 : ℝ) ^ r := by
        have h1 : ((⌊(t - (m : ℝ)) * (2 : ℝ) ^ r⌋₊ : ℕ) : ℝ) ≤ (t - (m : ℝ)) * (2 : ℝ) ^ r :=
          Nat.floor_le (mul_nonneg (by linarith) (by positivity))
        have h2 : (j : ℝ) ≤ (t - (m : ℝ)) * (2 : ℝ) ^ r + 1 := by
          simp only [j, Nat.cast_add, Nat.cast_one]; linarith
        have h3 : (j : ℝ) / (2 : ℝ) ^ r ≤ t - (m : ℝ) + 1 / (2 : ℝ) ^ r := by
          rw [div_le_iff₀ (by positivity)]
          linarith [show (t - (m : ℝ) + 1 / (2 : ℝ) ^ r) * (2 : ℝ) ^ r =
            (t - (m : ℝ)) * (2 : ℝ) ^ r + 1 by field_simp]
        linarith
      have hj_lt_pow : j < 2 ^ r := by
        have h1 : (m : ℝ) + (j : ℝ) / (2 : ℝ) ^ r < (m : ℝ) + 1 := by
          have : δ ≤ ((m : ℝ) + 1 - t) / 2 := min_le_right _ _
          linarith
        have h2 : (j : ℝ) / (2 : ℝ) ^ r < 1 := by linarith
        have h3 : (j : ℝ) < (2 : ℝ) ^ r := (div_lt_one (by positivity)).mp h2
        exact_mod_cast h3
      have hfree_seg : (canonicalHarrisEnv rate ω).IsRecoveryFree x t
          ((m : ℝ) + (j : ℝ) / (2 : ℝ) ^ r) :=
        (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦
          (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree_eps τ
            ⟨hτ.1, hτ.2.trans (by linarith [min_le_left (ε / 2) (((m : ℝ) + 1 - t) / 2)])⟩
      have hpath_j : (canonicalHarrisEnv rate ω).HasOpenPath G rate 0 u
          ((m : ℝ) + (j : ℝ) / (2 : ℝ) ^ r) x :=
        hp.trans (.residence hj_ge hfree_seg)
      refine ⟨m, hNm, mem_iUnion.mpr ⟨r, j, hj_lt_pow, u, huA, ?_⟩⟩
      have hle_m1 : (m : ℝ) + (j : ℝ) / (2 : ℝ) ^ r ≤ ((m + 1 : ℕ) : ℝ) := by
        have h1 : (j : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast hj_lt_pow
        have h2 : (j : ℝ) / (2 : ℝ) ^ r ≤ 1 := (div_le_one (by positivity)).mpr h1.le
        simp only [Nat.cast_add, Nat.cast_one]; linarith
      exact (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg (m + 1)) le_rfl hle_m1 hlim).mpr
        hpath_j
    intro N
    obtain ⟨m, hm, hFm⟩ := hω_bc hfreqD N
    refine ⟨m + 1, Nat.le_succ_of_le hm, ?_⟩
    obtain ⟨u, huA, hp⟩ := hFm
    exact ⟨u, huA, (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg (m + 1))
      le_rfl le_rfl hlim).mp hp⟩
  · intro hnat T
    obtain ⟨N, hN⟩ := exists_nat_gt T
    obtain ⟨n, hNn, hmem⟩ := hnat N
    exact ⟨(n : ℝ), hN.trans_le (Nat.cast_le.mpr hNn), hmem⟩

/-- Adjacency invariance of `localSurvivalEvent`: if `G.Adj x y` and `rate > 0`, then
`localSurvivalEvent G rate A x` and `localSurvivalEvent G rate A y` agree almost surely. -/
theorem ae_localSurvivalEvent_eq_of_adj {V : Type*} [Countable V] {G : SimpleGraph V}
    {rate : ℝ} (hr : 0 < rate) (A : Set V) {x y : V} (hadj : G.Adj x y) :
    localSurvivalEvent G rate A x =ᵐ[contactGraphicalMeasure V]
      localSurvivalEvent G rate A y := by
  have hone_dir : ∀ {u v : V}, G.Adj u v →
      ∀ᵐ ω ∂(contactGraphicalMeasure V),
        ω ∈ localSurvivalEvent G rate A u → ω ∈ localSurvivalEvent G rate A v := by
    intro u v huv
    let D (m : ℕ) : Set (ContactGraphicalSample V) :=
      {ω | u ∈ (canonicalHarrisEnv rate (sampleBefore rate (m : ℝ) ω)).infectedSet G rate A
        (m : ℝ)}
    let F (m : ℕ) : Set (ContactGraphicalSample V) :=
      {ω | v ∈ (canonicalHarrisEnv rate (sampleBefore rate ((m + 1 : ℕ) : ℝ) ω)).infectedSet
        G rate A ((m + 1 : ℕ) : ℝ)}
    have hD_m (m : ℕ) :
        MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m : ℝ)) inferInstance] (D m) :=
      MeasurableSpace.measurableSet_comap.mpr
        ⟨_, measurableSet_mem_infectedSet G rate A u (ft := fun _ ↦ (m : ℝ)) measurable_const, rfl⟩
    have hD_comap (m : ℕ) :
        MeasurableSet[MeasurableSpace.comap (sampleBefore rate ((m + 1 : ℕ) : ℝ)) inferInstance]
          (D m) :=
      measurableSet_comap_sampleBefore_mono hr.le (Nat.cast_le.mpr (Nat.le_succ m)) (hD_m m)
    have hF_comap (m : ℕ) :
        MeasurableSet[MeasurableSpace.comap (sampleBefore rate ((m + 1 : ℕ) : ℝ)) inferInstance]
          (F m) :=
      MeasurableSpace.measurableSet_comap.mpr
        ⟨_, measurableSet_mem_infectedSet G rate A v
          (ft := fun _ ↦ ((m + 1 : ℕ) : ℝ)) measurable_const, rfl⟩
    let p_jump : ℝ := Real.exp (-1) * Real.exp (-1) * (1 - Real.exp (-rate))
    have hp_pos : 0 < p_jump := by
      refine mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) ?_
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)]
    let Good : Set (ContactGraphicalSample V) :=
      {ω' | 1 < max (ω' (.inl u) 0) 0 ∧ 1 < max (ω' (.inl v) 0) 0 ∧
        max (ω' (.inr (u, v)) 0) 0 ≤ rate}
    have hGood_meas : MeasurableSet Good := by
      have hm (i : ContactStreamIndex V) :
          Measurable (fun ω' : ContactGraphicalSample V ↦ max (ω' i 0) 0) :=
        ((measurable_pi_apply (0 : ℕ)).comp (measurable_pi_apply i)).max measurable_const
      exact (measurableSet_lt measurable_const (hm (Sum.inl u))).inter
        ((measurableSet_lt measurable_const (hm (Sum.inl v))).inter
          (measurableSet_le (hm (Sum.inr (u, v))) measurable_const))
    have hGood_prob : (contactGraphicalMeasure V) Good = ENNReal.ofReal p_jump := by
      have hne_uv : u ≠ v := huv.ne
      let idx : Fin 3 → ContactStreamIndex V
        | ⟨0, _⟩ => .inl u
        | ⟨1, _⟩ => .inl v
        | ⟨2, _⟩ => .inr (u, v)
      have hidx_inj : Function.Injective idx := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [idx, hne_uv, hne_uv.symm] at hab ⊢
      have hind := (iIndepFun_infinitePi
        (P := fun _ : ContactStreamIndex V ↦ poissonStreamMeasure)
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).precomp hidx_inj
      let E3 : Fin 3 → Set (ℕ → ℝ)
        | ⟨0, _⟩ => {w | 1 < max (w 0) 0}
        | ⟨1, _⟩ => {w | 1 < max (w 0) 0}
        | ⟨2, _⟩ => {w | max (w 0) 0 ≤ rate}
      have hE3_meas (i : Fin 3) : MeasurableSet (E3 i) := by
        fin_cases i
        · exact measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const)
        · exact measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const)
        · exact measurableSet_le ((measurable_pi_apply 0).max measurable_const) measurable_const
      have hGood_eq : Good = ⋂ i ∈ (Finset.univ : Finset (Fin 3)),
          (fun ω' : ContactGraphicalSample V ↦ ω' (idx i)) ⁻¹' E3 i := by
        ext ω'
        simp only [Good, mem_ofPred_eq, mem_iInter, Finset.mem_univ, forall_const, mem_preimage]
        constructor
        · rintro ⟨h0, h1, h2⟩ i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        · intro h
          exact ⟨h 0, h 1, h 2⟩
      rw [hGood_eq, contactGraphicalMeasure_def,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
          (fun i _ ↦ hE3_meas i), Fin.prod_univ_three]
      have heval (i : Fin 3) : (Measure.infinitePi fun _ : ContactStreamIndex V ↦
          poissonStreamMeasure) ((fun ω' ↦ ω' (idx i)) ⁻¹' E3 i) = poissonStreamMeasure (E3 i) :=
        (measurePreserving_eval_infinitePi _ (idx i)).measure_preimage
          (hE3_meas i).nullMeasurableSet
      simp_rw [heval]
      have hno1 : poissonStreamMeasure {w : ℕ → ℝ | 1 < max (w 0) 0} =
          ENNReal.ofReal (Real.exp (-1)) := by
        have h := poissonStreamMeasure_real_noMark (rate := 1) (t := 1) one_pos zero_le_one
        simp only [one_mul, neg_mul, measureReal_def] at h
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h]
      have harr1 : poissonStreamMeasure {w : ℕ → ℝ | max (w 0) 0 ≤ rate} =
          ENNReal.ofReal (1 - Real.exp (-rate)) := by
        have h := poissonStreamMeasure_real_noMark (rate := rate) (t := 1) hr zero_le_one
        simp only [mul_one, measureReal_def] at h
        have hcompl : {w : ℕ → ℝ | max (w 0) 0 ≤ rate} = {w : ℕ → ℝ | rate < max (w 0) 0}ᶜ := by
          ext w; simp [not_lt]
        rw [hcompl, measure_compl
          (measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const))
          (measure_ne_top _ _), measure_univ,
          ← ENNReal.ofReal_toReal (measure_ne_top poissonStreamMeasure _), h,
          ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]
      simp only [E3, hno1, harr1, p_jump]
      rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hstep : ∀ (m : ℕ) (H : Set (ContactGraphicalSample V)),
        MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m : ℝ)) inferInstance] H →
          (contactGraphicalMeasure V) (H ∩ D m ∩ (F m)ᶜ) ≤
            ENNReal.ofReal (1 - p_jump) * (contactGraphicalMeasure V) (H ∩ D m) := by
      intro m H hH
      have hHD_comap : MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m : ℝ))
          inferInstance] (H ∩ D m) := hH.inter (hD_m m)
      have hsub_ae : H ∩ D m ∩ (F m)ᶜ ≤ᵐ[contactGraphicalMeasure V]
          (H ∩ D m) ∩ sampleRestart rate (m : ℝ) ⁻¹' Goodᶜ := by
        filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
          ae_noArrival_at_contactGraphicalMeasure hr (m : ℝ)] with ω hlim ⟨hno_rec, hno_arr⟩
        rintro ⟨⟨hωH, hωD⟩, hnotF⟩
        refine ⟨⟨hωH, hωD⟩, fun hGood ↦ hnotF ?_⟩
        obtain ⟨hrec_u, hrec_v, harr_uv⟩ := hGood
        let ω' := sampleRestart rate (m : ℝ) ω
        let τ := streamArrival rate 0 (ω' (.inr (u, v)))
        have hτ0 : 0 ≤ τ := by
          rw [show τ = max (ω' (.inr (u, v)) 0) 0 / rate by
            simp [τ, streamArrival_def, hr]]
          exact div_nonneg (le_max_right _ _) hr.le
        have hτ1 : τ ≤ 1 := by
          rw [show τ = max (ω' (.inr (u, v)) 0) 0 / rate by
            simp [τ, streamArrival_def, hr], div_le_one hr]
          exact harr_uv
        have hfree_u : (canonicalHarrisEnv rate ω').IsRecoveryFree u 0 τ := by
          rw [HarrisEnv.isRecoveryFree_iff]
          intro s ⟨_, hsτ⟩ ⟨n, hn⟩
          have hmono := monotone_streamArrival 1 (ω' (.inl u)) (Nat.zero_le n)
          dsimp only at hn
          rw [recoveryArrival_def] at hn
          have h0 : streamArrival 1 0 (ω' (.inl u)) = max (ω' (.inl u) 0) 0 := by
            simp [streamArrival_def]
          linarith
        have hfree_v : (canonicalHarrisEnv rate ω').IsRecoveryFree v τ 1 := by
          rw [HarrisEnv.isRecoveryFree_iff]
          intro s ⟨_, hs1⟩ ⟨n, hn⟩
          have hmono := monotone_streamArrival 1 (ω' (.inl v)) (Nat.zero_le n)
          dsimp only at hn
          rw [recoveryArrival_def] at hn
          have h0 : streamArrival 1 0 (ω' (.inl v)) = max (ω' (.inl v) 0) 0 := by
            simp [streamArrival_def]
          linarith
        have harrow : (canonicalHarrisEnv rate ω').HasActiveArrow G rate u v τ :=
          (hasActiveArrow_canonicalHarrisEnv_iff G rate ω' u v τ).mpr ⟨huv, hr, 0, rfl⟩
        have hp_rest : (canonicalHarrisEnv rate ω').HasOpenPath G rate 0 u 1 v :=
          .arrowStep hτ0 hτ1 hfree_u harrow (.residence hτ1 hfree_v)
        have hp_shift : (canonicalHarrisEnv rate ω).HasOpenPath G rate (m : ℝ) u
            ((m + 1 : ℕ) : ℝ) v := by
          have := (hasOpenPath_sampleRestart_iff hr (Nat.cast_nonneg m) le_rfl hlim
            hno_rec hno_arr).mp hp_rest
          simpa only [add_zero, Nat.cast_add, Nat.cast_one] using this
        obtain ⟨a, haA, hpa⟩ := hωD
        have hpa' := (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg m) le_rfl le_rfl hlim).mp
          hpa
        exact ⟨a, haA, (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg (m + 1)) le_rfl le_rfl
          hlim).mpr (hpa'.trans hp_shift)⟩
      obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp hHD_comap
      calc (contactGraphicalMeasure V) (H ∩ D m ∩ (F m)ᶜ)
          ≤ (contactGraphicalMeasure V)
              ((H ∩ D m) ∩ sampleRestart rate (m : ℝ) ⁻¹' Goodᶜ) := measure_mono_ae hsub_ae
        _ = (contactGraphicalMeasure V) (H ∩ D m) *
              (contactGraphicalMeasure V) (sampleRestart rate (m : ℝ) ⁻¹' Goodᶜ) := by
            rw [← hEq]
            exact (indepFun_sampleBefore_sampleRestart rate (m : ℝ)).measure_inter_preimage_eq_mul
              B Goodᶜ hB hGood_meas.compl
        _ = (contactGraphicalMeasure V) (H ∩ D m) * (contactGraphicalMeasure V) Goodᶜ := by
            rw [(measurePreserving_sampleRestart rate (m : ℝ)).measure_preimage
              hGood_meas.compl.nullMeasurableSet]
        _ = ENNReal.ofReal (1 - p_jump) * (contactGraphicalMeasure V) (H ∩ D m) := by
            rw [mul_comm, measure_compl hGood_meas (measure_ne_top _ _), measure_univ, hGood_prob,
              ENNReal.ofReal_sub 1 hp_pos.le, ENNReal.ofReal_one]
    have hbc := ae_frequently_of_cond_fail_le hr.le (by linarith)
      hD_comap hF_comap hstep
    filter_upwards [hbc, ae_localSurvivalEvent_iff_frequently_nat G hr A u,
      ae_localSurvivalEvent_iff_frequently_nat G hr A v,
      ae_nonexplosive_contactGraphicalMeasure] with ω hω_bc hu_nat hv_nat hlim hu_loc
    rw [hv_nat]
    have hfreqD : ∀ N : ℕ, ∃ m ≥ N, ω ∈ D m := by
      intro N
      obtain ⟨m, hm, hmem⟩ := hu_nat.mp hu_loc N
      refine ⟨m, hm, ?_⟩
      obtain ⟨a, haA, hp⟩ := hmem
      exact ⟨a, haA, (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg m) le_rfl le_rfl hlim).mpr
        hp⟩
    intro N
    obtain ⟨m, hm, hFm⟩ := hω_bc hfreqD N
    refine ⟨m + 1, Nat.le_succ_of_le hm, ?_⟩
    obtain ⟨a, haA, hp⟩ := hFm
    exact ⟨a, haA, (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg (m + 1)) le_rfl le_rfl
      hlim).mp hp⟩
  filter_upwards [hone_dir hadj, hone_dir hadj.symm] with ω h1 h2
  exact ⟨h1, h2⟩

/-- Walk invariance of `localSurvivalEvent` at `rate > 0`. -/
theorem ae_localSurvivalEvent_eq_of_reachable {V : Type*} [Countable V] {G : SimpleGraph V}
    {rate : ℝ} (hr : 0 < rate) (A : Set V) {x y : V} (hxy : G.Reachable x y) :
    localSurvivalEvent G rate A x =ᵐ[contactGraphicalMeasure V]
      localSurvivalEvent G rate A y := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (ae_localSurvivalEvent_eq_of_adj hr A hadj).trans ih

/-- On a connected countable graph at `rate > 0`, `contactLocalTheta G rate A x` is independent of
the target vertex `x`. -/
theorem contactLocalTheta_eq_of_connected {V : Type*} [Countable V] {G : SimpleGraph V}
    (hG : G.Connected) {rate : ℝ} (hr : 0 < rate) (A : Set V) (x y : V) :
    contactLocalTheta G rate A x = contactLocalTheta G rate A y := by
  rw [contactLocalTheta_def, contactLocalTheta_def, measureReal_def, measureReal_def,
    measure_congr (ae_localSurvivalEvent_eq_of_reachable hr A (hG x y))]

/-- On any locally finite countable graph with uniformly bounded degrees at `rate > 0`, almost
surely on `globalSurvivalEvent G rate A` (for finite `A`), the infected set cardinality
`((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) n).encard` diverges to `∞`. -/
theorem ae_tendsto_encard_infectedSet_atTop_of_globalSurvival {V : Type*} [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] {rate : ℝ} (hr : 0 < rate) {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (A : Finset V) (N : ℕ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ω ∈ globalSurvivalEvent G rate (A : Set V) →
        ∀ᶠ n : ℕ in atTop,
          (N : ℝ≥0∞) < ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) (n : ℝ)).encard
    := by
  classical
  let D (m : ℕ) : Set (ContactGraphicalSample V) :=
    ⋃ (S : Finset V) (_ : S.Nonempty ∧ S.card ≤ N),
      {ω | (canonicalHarrisEnv rate (sampleBefore rate (m : ℝ) ω)).infectedSet G rate
        (A : Set V) (m : ℝ) = (S : Set V)}
  let F (m : ℕ) : Set (ContactGraphicalSample V) :=
    {ω | (canonicalHarrisEnv rate (sampleBefore rate ((m + 1 : ℕ) : ℝ) ω)).infectedSet G rate
      (A : Set V) ((m + 1 : ℕ) : ℝ) = ∅}
  have hS_comap (m : ℕ) (S : Finset V) :
      MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m : ℝ)) inferInstance]
        {ω | (canonicalHarrisEnv rate (sampleBefore rate (m : ℝ) ω)).infectedSet G rate
          (A : Set V) (m : ℝ) = (S : Set V)} := by
    let B : Set (ContactGraphicalSample V) :=
      (⋂ x ∈ S, {ω' | x ∈ (canonicalHarrisEnv rate ω').infectedSet G rate (A : Set V) (m : ℝ)}) ∩
      (⋂ x : V, ⋂ (_ : x ∉ S),
        {ω' | x ∈ (canonicalHarrisEnv rate ω').infectedSet G rate (A : Set V) (m : ℝ)}ᶜ)
    have hB : MeasurableSet B :=
      (MeasurableSet.biInter S.countable_toSet fun x _ ↦
        measurableSet_mem_infectedSet G rate (A : Set V) x (ft := fun _ ↦ (m : ℝ))
          measurable_const).inter
      (MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_mem_infectedSet G rate (A : Set V) x (ft := fun _ ↦ (m : ℝ))
          measurable_const).compl)
    refine MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, ?_⟩
    ext ω
    simp only [mem_preimage, B, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq,
      Set.ext_iff, Finset.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩ x
      refine ⟨fun hx ↦ ?_, fun hx ↦ h1 x hx⟩
      by_contra hnx
      exact h2 x hnx hx
    · intro h
      exact ⟨fun x hx ↦ (h x).mpr hx, fun x hnx hx ↦ hnx ((h x).mp hx)⟩
  have hD_m (m : ℕ) :
      MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m : ℝ)) inferInstance] (D m) :=
    MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ hS_comap m S
  have hD_comap (m : ℕ) :
      MeasurableSet[MeasurableSpace.comap (sampleBefore rate ((m + 1 : ℕ) : ℝ)) inferInstance]
        (D m) :=
    measurableSet_comap_sampleBefore_mono hr.le (Nat.cast_le.mpr (Nat.le_succ m)) (hD_m m)
  have hF_comap (m : ℕ) :
      MeasurableSet[MeasurableSpace.comap (sampleBefore rate ((m + 1 : ℕ) : ℝ)) inferInstance]
        (F m) := by
    have := hS_comap (m + 1) ∅
    simpa only [Finset.coe_empty] using this
  let p₀ : ℝ := (1 - Real.exp (-1)) * Real.exp (-rate * (Δ : ℝ))
  have hp₀_pos : 0 < p₀ :=
    mul_pos (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]) (Real.exp_pos _)
  have hp₀_le1 : p₀ ≤ 1 := by
    have h1 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_nonneg (-1)]
    have h2 : Real.exp (-rate * (Δ : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) Δ])
    nlinarith [Real.exp_nonneg (-rate * (Δ : ℝ))]
  let cN : ℝ := p₀ ^ N
  have hcN_pos : 0 < cN := pow_pos hp₀_pos N
  have hstep : ∀ (m : ℕ) (H : Set (ContactGraphicalSample V)),
      MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m : ℝ)) inferInstance] H →
        (contactGraphicalMeasure V) (H ∩ D m ∩ (F m)ᶜ) ≤
          ENNReal.ofReal (1 - cN) * (contactGraphicalMeasure V) (H ∩ D m) := by
    intro m H hH
    let Piece (S : Finset V) : Set (ContactGraphicalSample V) :=
      H ∩ {ω | (canonicalHarrisEnv rate (sampleBefore rate (m : ℝ) ω)).infectedSet G rate
        (A : Set V) (m : ℝ) = (S : Set V)}
    have hPiece_comap (S : Finset V) :
        MeasurableSet[MeasurableSpace.comap (sampleBefore rate (m : ℝ)) inferInstance]
          (Piece S) := hH.inter (hS_comap m S)
    have hPiece_meas (S : Finset V) : MeasurableSet (Piece S) := by
      obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp (hPiece_comap S)
      rw [← hEq]; exact measurable_sampleBefore rate (m : ℝ) hB
    have hF_meas : MeasurableSet (F m) := by
      obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp (hF_comap m)
      rw [← hEq]; exact measurable_sampleBefore rate _ hB
    let idxType := {S : Finset V // S.Nonempty ∧ S.card ≤ N}
    have hPiece_disj : Pairwise (Disjoint on fun S : idxType ↦ Piece S.val) := fun S₁ S₂ hne ↦
      disjoint_left.mpr fun ω h₁ h₂ ↦
        hne (Subtype.ext (Finset.coe_injective (h₁.2.symm.trans h₂.2)))
    have hHD_eq : H ∩ D m = ⋃ S : idxType, Piece S.val := by
      ext ω; simp [D, Piece, idxType]
    have hPiece_bound (S : idxType) :
        (contactGraphicalMeasure V) (Piece S.val ∩ (F m)ᶜ) ≤
          ENNReal.ofReal (1 - cN) * (contactGraphicalMeasure V) (Piece S.val) := by
      -- Event that every `u ∈ S.1` recovers in `[0, 1]` and has no outgoing arrow in `[0, 1]`
      let I_rec : Finset (ContactStreamIndex V) := S.val.image Sum.inl
      let I_arr : Finset (ContactStreamIndex V) :=
        S.val.biUnion fun u ↦ (G.neighborFinset u).image fun v ↦ Sum.inr (u, v)
      have hdisj_IA : Disjoint I_rec I_arr := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [I_rec, I_arr, Finset.mem_image, Finset.mem_biUnion] at hi1 hi2
        obtain ⟨u, _, rfl⟩ := hi1
        obtain ⟨_, _, _, _, h⟩ := hi2
        cases h
      let I_all : Finset (ContactStreamIndex V) := I_rec ∪ I_arr
      let Ev : ContactStreamIndex V → Set (ℕ → ℝ)
        | .inl _ => {w | max (w 0) 0 ≤ 1}
        | .inr _ => {w | rate < max (w 0) 0}
      have hEv_meas (i : ContactStreamIndex V) : MeasurableSet (Ev i) := by
        rcases i with _ | ⟨_, _⟩
        · exact measurableSet_le ((measurable_pi_apply 0).max measurable_const) measurable_const
        · exact measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const)
      let ExtEv : Set (ContactGraphicalSample V) :=
        ⋂ i ∈ I_all, (fun ω' : ContactGraphicalSample V ↦ ω' i) ⁻¹' Ev i
      have hExtEv_meas : MeasurableSet ExtEv :=
        MeasurableSet.biInter I_all.countable_toSet fun i _ ↦
          measurable_pi_apply i (hEv_meas i)
      have hExtEv_prob : ENNReal.ofReal cN ≤ (contactGraphicalMeasure V) ExtEv := by
        have hind := iIndepFun_infinitePi
          (P := fun _ : ContactStreamIndex V ↦ poissonStreamMeasure)
          (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
        rw [contactGraphicalMeasure_def,
          (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) I_all
            (fun i _ ↦ hEv_meas i),
          Finset.prod_union hdisj_IA]
        have heval (i : ContactStreamIndex V) :
            (Measure.infinitePi fun _ : ContactStreamIndex V ↦ poissonStreamMeasure)
              ((fun ω' ↦ ω' i) ⁻¹' Ev i) = poissonStreamMeasure (Ev i) :=
          (measurePreserving_eval_infinitePi _ i).measure_preimage (hEv_meas i).nullMeasurableSet
        simp_rw [heval]
        have hrec_val (u : V) : poissonStreamMeasure (Ev (.inl u)) =
            ENNReal.ofReal (1 - Real.exp (-1)) := by
          have h := poissonStreamMeasure_real_noMark (rate := 1) (t := 1) one_pos zero_le_one
          simp only [one_mul, neg_mul, measureReal_def] at h
          have hcompl : Ev (.inl u) = {w : ℕ → ℝ | 1 < max (w 0) 0}ᶜ := by
            ext w; simp [Ev, not_lt]
          rw [hcompl, measure_compl
            (measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const))
            (measure_ne_top _ _), measure_univ,
            ← ENNReal.ofReal_toReal (measure_ne_top poissonStreamMeasure _), h,
            ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]
        have harr_val (u v : V) : poissonStreamMeasure (Ev (.inr (u, v))) =
            ENNReal.ofReal (Real.exp (-rate)) := by
          have h := poissonStreamMeasure_real_noMark (rate := rate) (t := 1) hr zero_le_one
          simp only [mul_one, measureReal_def] at h
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h]
        have hprod_rec : ∏ i ∈ I_rec, poissonStreamMeasure (Ev i) =
            (ENNReal.ofReal (1 - Real.exp (-1))) ^ S.val.card := by
          rw [Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
          simp [hrec_val]
        have hcard_arr : I_arr.card ≤ S.val.card * Δ := by
          calc I_arr.card ≤ ∑ u ∈ S.val, ((G.neighborFinset u).image fun v ↦
                  (Sum.inr (u, v) : ContactStreamIndex V)).card := Finset.card_biUnion_le
            _ ≤ ∑ u ∈ S.val, Δ := Finset.sum_le_sum fun u _ ↦
                Finset.card_image_le.trans (by rw [G.card_neighborFinset_eq_degree]; exact hdeg u)
            _ = S.val.card * Δ := by simp
        have hprod_arr : (ENNReal.ofReal (Real.exp (-rate * (Δ : ℝ)))) ^ S.val.card ≤
            ∏ i ∈ I_arr, poissonStreamMeasure (Ev i) := by
          have hall_arr : ∀ i ∈ I_arr, poissonStreamMeasure (Ev i) =
              ENNReal.ofReal (Real.exp (-rate)) := by
            intro i hi
            simp only [I_arr, Finset.mem_biUnion, Finset.mem_image] at hi
            obtain ⟨u, _, v, _, rfl⟩ := hi
            exact harr_val u v
          rw [Finset.prod_congr rfl hall_arr, Finset.prod_const]
          have h1 : (ENNReal.ofReal (Real.exp (-rate * (Δ : ℝ)))) ^ S.val.card =
              (ENNReal.ofReal (Real.exp (-rate))) ^ (S.val.card * Δ) := by
            rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),
              ← ENNReal.ofReal_pow
                  (Real.exp_nonneg _), ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
            congr 2; push_cast; ring
          rw [h1]
          exact pow_le_pow_of_le_one bot_le
            (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith))) hcard_arr
        rw [hprod_rec]
        have h1e : 0 ≤ 1 - Real.exp (-1) := by
          linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
        calc ENNReal.ofReal cN = (ENNReal.ofReal p₀) ^ N := by
              rw [ENNReal.ofReal_pow hp₀_pos.le]
          _ ≤ (ENNReal.ofReal p₀) ^ S.val.card :=
              pow_le_pow_of_le_one bot_le (ENNReal.ofReal_le_one.mpr hp₀_le1) S.property.2
          _ = (ENNReal.ofReal (1 - Real.exp (-1))) ^ S.val.card *
                (ENNReal.ofReal (Real.exp (-rate * (Δ : ℝ)))) ^ S.val.card := by
              rw [← mul_pow, ← ENNReal.ofReal_mul h1e]
          _ ≤ (ENNReal.ofReal (1 - Real.exp (-1))) ^ S.val.card *
                ∏ i ∈ I_arr, poissonStreamMeasure (Ev i) := mul_le_mul_right hprod_arr _
      have hsub_ae : Piece S.val ∩ (F m)ᶜ ≤ᵐ[contactGraphicalMeasure V]
          Piece S.val ∩ sampleRestart rate (m : ℝ) ⁻¹' ExtEvᶜ := by
        filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
          ae_noArrival_at_contactGraphicalMeasure hr (m : ℝ)] with ω hlim ⟨hno_rec, hno_arr⟩
        rintro ⟨hωP, hnotF⟩
        refine ⟨hωP, fun hExt ↦ hnotF ?_⟩
        rw [mem_ofPred_eq, Set.eq_empty_iff_forall_notMem]
        intro y ⟨a, haA, hpa⟩
        have hpa' := (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg (m + 1)) le_rfl le_rfl
          hlim).mp hpa
        obtain ⟨u, hpu, huy⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid (Nat.cast_nonneg m)
          (by exact_mod_cast Nat.le_succ m)).mp hpa'
        have huS : u ∈ S.val := by
          have hmem : u ∈ (canonicalHarrisEnv rate (sampleBefore rate (m : ℝ) ω)).infectedSet
              G rate (A : Set V) (m : ℝ) :=
            ⟨a, haA, (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg m) le_rfl le_rfl hlim).mpr
              hpu⟩
          rw [hωP.2] at hmem
          exact hmem
        have huy' : (canonicalHarrisEnv rate (sampleRestart rate (m : ℝ) ω)).HasOpenPath
            G rate 0 u 1 y := by
          rw [hasOpenPath_sampleRestart_iff hr (Nat.cast_nonneg m) le_rfl hlim hno_rec hno_arr]
          simpa only [add_zero, Nat.cast_add, Nat.cast_one] using huy
        cases huy' with
        | residence _ hfree =>
          have hrec_le : max (sampleRestart rate (m : ℝ) ω (.inl y) 0) 0 ≤ 1 := by
            have hi : (Sum.inl y : ContactStreamIndex V) ∈ I_all :=
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, huS, rfl⟩)
            exact mem_iInter₂.mp hExt (.inl y) hi
          have harr0 : recoveryArrival y 0 (sampleRestart rate (m : ℝ) ω) =
              max (sampleRestart rate (m : ℝ) ω (.inl y) 0) 0 := by
            simp [recoveryArrival_def, streamArrival_def]
          exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree
            (recoveryArrival y 0 (sampleRestart rate (m : ℝ) ω))
            ⟨harr0 ▸ le_max_right _ _, harr0 ▸ hrec_le⟩ ⟨0, rfl⟩
        | @arrowStep _ τ _ _ v _ h0τ hτ1 _ harr _ =>
          obtain ⟨huv, _, n, hn⟩ := (hasActiveArrow_canonicalHarrisEnv_iff G rate _ u v τ).mp harr
          have hi : (Sum.inr (u, v) : ContactStreamIndex V) ∈ I_all :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨u, huS, Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv, rfl⟩⟩)
          have hgt : rate < max (sampleRestart rate (m : ℝ) ω (.inr (u, v)) 0) 0 :=
            mem_iInter₂.mp hExt (.inr (u, v)) hi
          have hmono := monotone_streamArrival rate (sampleRestart rate (m : ℝ) ω (.inr (u, v)))
            (Nat.zero_le n)
          have h0 : streamArrival rate 0 (sampleRestart rate (m : ℝ) ω (.inr (u, v))) =
              max (sampleRestart rate (m : ℝ) ω (.inr (u, v)) 0) 0 / rate := by
            simp [streamArrival_def, hr]
          have h1lt : 1 < streamArrival rate 0 (sampleRestart rate (m : ℝ) ω (.inr (u, v))) := by
            rw [h0, one_lt_div hr]; exact hgt
          linarith
      obtain ⟨B, hB, hEq⟩ := MeasurableSpace.measurableSet_comap.mp (hPiece_comap S.val)
      calc (contactGraphicalMeasure V) (Piece S.val ∩ (F m)ᶜ)
          ≤ (contactGraphicalMeasure V)
              (Piece S.val ∩ sampleRestart rate (m : ℝ) ⁻¹' ExtEvᶜ) := measure_mono_ae hsub_ae
        _ = (contactGraphicalMeasure V) (Piece S.val) *
              (contactGraphicalMeasure V) (sampleRestart rate (m : ℝ) ⁻¹' ExtEvᶜ) := by
            rw [← hEq]
            exact (indepFun_sampleBefore_sampleRestart rate (m : ℝ)).measure_inter_preimage_eq_mul
              B ExtEvᶜ hB hExtEv_meas.compl
        _ = (contactGraphicalMeasure V) (Piece S.val) * (contactGraphicalMeasure V) ExtEvᶜ := by
            rw [(measurePreserving_sampleRestart rate (m : ℝ)).measure_preimage
              hExtEv_meas.compl.nullMeasurableSet]
        _ ≤ (contactGraphicalMeasure V) (Piece S.val) * ENNReal.ofReal (1 - cN) := by
            refine mul_le_mul_right ?_ _
            rw [measure_compl hExtEv_meas (measure_ne_top _ _), measure_univ,
              ENNReal.ofReal_sub 1 hcN_pos.le, ENNReal.ofReal_one]
            exact tsub_le_tsub_left hExtEv_prob 1
        _ = ENNReal.ofReal (1 - cN) * (contactGraphicalMeasure V) (Piece S.val) := mul_comm _ _
    rw [hHD_eq, iUnion_inter,
      measure_iUnion (fun i j hij ↦ (hPiece_disj hij).mono inter_subset_left inter_subset_left)
        (fun S ↦ (hPiece_meas S.val).inter hF_meas.compl),
      measure_iUnion hPiece_disj (fun S ↦ hPiece_meas S.val), ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hPiece_bound
  have hbc := ae_frequently_of_cond_fail_le hr.le (by linarith)
    hD_comap hF_comap hstep
  have hfin_all : ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ m : ℕ, ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) (m : ℝ)).Finite :=
    ae_all_iff.mpr fun m ↦ ae_finite_infectedSet_of_degree_le G rate hdeg (Nat.cast_nonneg m) A
  filter_upwards [hbc, hfin_all, ae_nonexplosive_contactGraphicalMeasure] with
      ω hω_bc hfin hlim hglob
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  push Not at hnot
  have hfreqD : ∀ K : ℕ, ∃ m ≥ K, ω ∈ D m := by
    intro K
    obtain ⟨m, hm, hcard⟩ := hnot K
    have hne : ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) (m : ℝ)).Nonempty :=
      hglob (m : ℝ) (Nat.cast_nonneg m)
    let S : Finset V := (hfin m).toFinset
    have hS_coe :
        (S : Set V) = (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) (m : ℝ) :=
      (hfin m).coe_toFinset
    have hS_ne : S.Nonempty := by rwa [← Finset.coe_nonempty, hS_coe]
    have hS_le : S.card ≤ N := by
      have h1 : (((S : Set V).encard : ℕ∞) : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by rwa [hS_coe]
      rw [Set.encard_coe_eq_coe_finsetCard] at h1
      exact_mod_cast h1
    refine ⟨m, hm, mem_iUnion.mpr ⟨S, mem_iUnion.mpr ⟨⟨hS_ne, hS_le⟩, ?_⟩⟩⟩
    rw [hS_coe]
    ext x
    exact exists_congr fun u ↦ and_congr_right fun _ ↦
      hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg m) le_rfl le_rfl hlim
  obtain ⟨m, _, hFm⟩ := hω_bc hfreqD 0
  have hne := hglob ((m + 1 : ℕ) : ℝ) (Nat.cast_nonneg (m + 1))
  obtain ⟨x, u, huA, hp⟩ := hne
  have hmem : x ∈ (canonicalHarrisEnv rate (sampleBefore rate ((m + 1 : ℕ) : ℝ) ω)).infectedSet
      G rate (A : Set V) ((m + 1 : ℕ) : ℝ) :=
    ⟨u, huA, (hasOpenPath_sampleBefore_iff hr (Nat.cast_nonneg (m + 1)) le_rfl le_rfl hlim).mpr hp⟩
  rw [hFm] at hmem
  exact hmem

end ConditionalBorelCantelli

/-! ### Rate continuity of finite semigroups and lower semicontinuity of hitting probabilities -/

section RateContinuity

/-- On a finite graph `G`, `rate ↦ contactSemigroup G rate t f ξ` is continuous on `ℝ`. -/
theorem continuous_contactSemigroup_rate {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℝ)
    (f : Finset V → ℝ) (ξ : Finset V) :
    Continuous fun rate : ℝ ↦ contactSemigroup G rate t f ξ := by
  classical
  let q₀ : Finset V → Finset V → ℝ := contactJumpRate G 0
  let q₁ : Finset V → Finset V → ℝ := fun η₁ η₂ ↦
    contactJumpRate G 1 η₁ η₂ - contactJumpRate G 0 η₁ η₂
  have hL_eq (rate : ℝ) :
      jumpGeneratorCLM (contactJumpRate G rate) =
        jumpGeneratorCLM q₀ + max rate 0 • jumpGeneratorCLM q₁ := by
    ext g η
    simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      jumpGeneratorCLM_apply]
    have hsub : jumpGenerator q₁ g η =
        jumpGenerator (contactJumpRate G 1) g η - jumpGenerator (contactJumpRate G 0) g η := by
      simp only [q₁, jumpGenerator_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, ← contactGenerator_def, ← contactGenerator_def, ← contactGenerator_def,
      contactGenerator_apply, contactGenerator_apply, contactGenerator_apply]
    simp only [max_eq_right (le_refl (0 : ℝ)), zero_mul, add_zero, max_eq_left zero_le_one,
      one_mul, add_sub_cancel_left]
  have hcont_op : Continuous fun rate : ℝ ↦
      NormedSpace.exp (t • jumpGeneratorCLM (contactJumpRate G rate)) := by
    let +nondep : NormedAlgebra ℚ ((Finset V → ℝ) →L[ℝ] Finset V → ℝ) :=
      .restrictScalars ℚ ℝ _
    simp_rw [hL_eq]
    have hmax : Continuous fun rate : ℝ ↦ max rate (0 : ℝ) :=
      continuous_id.max continuous_const
    have h1 : Continuous fun rate : ℝ ↦
        t • (jumpGeneratorCLM q₀ + max rate 0 • jumpGeneratorCLM q₁) :=
      (continuous_const.add (hmax.smul continuous_const)).const_smul t
    exact NormedSpace.exp_continuous.comp h1
  have hcont_apply : Continuous fun rate : ℝ ↦ contactSemigroup G rate t f :=
    hcont_op.clm_apply continuous_const
  exact (continuous_apply ξ).comp hcont_apply

/-- Pathwise rescaling stability: on any nonexplosive sample `ω`, an open path from `(a, u)` to
`(b, v)` at `rate₀ > 0` persists (with rescaled endpoints `a * (rate₀ / rate)` and
`b * (rate₀ / rate)`) for all `rate` in a neighborhood of `rate₀`. -/
theorem hasOpenPath_rescale_eventually {V : Type*} {G : SimpleGraph V} {rate₀ a b : ℝ}
    (hr₀ : 0 < rate₀) {u v : V} {ω : ContactGraphicalSample V}
    (hlim : ∀ i : ContactStreamIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop)
    (hp : (canonicalHarrisEnv rate₀ ω).HasOpenPath G rate₀ a u b v) :
    ∀ᶠ rate in 𝓝 rate₀,
      (canonicalHarrisEnv rate ω).HasOpenPath G rate
        (a * (rate₀ / rate)) u (b * (rate₀ / rate)) v := by
  have hcont (c : ℝ) : Tendsto (fun rate : ℝ ↦ c * (rate₀ / rate)) (𝓝 rate₀) (𝓝 c) := by
    have h1 : Tendsto (fun rate : ℝ ↦ rate₀ / rate) (𝓝 rate₀) (𝓝 (rate₀ / rate₀)) :=
      tendsto_const_nhds.div tendsto_id hr₀.ne'
    rw [div_self hr₀.ne'] at h1
    simpa only [mul_one] using h1.const_mul c
  have hpos_ev : ∀ᶠ rate in 𝓝 rate₀, 0 < rate := eventually_gt_nhds hr₀
  induction hp with
  | @residence t₁ t₂ z h12 hfree =>
    obtain ⟨ε, hε, hbuf⟩ := isRecoveryFree_buffer hlim hfree
    have hev1 : ∀ᶠ rate in 𝓝 rate₀, t₁ - ε < t₁ * (rate₀ / rate) :=
      (hcont t₁).eventually (eventually_gt_nhds (by linarith))
    have hev2 : ∀ᶠ rate in 𝓝 rate₀, t₂ * (rate₀ / rate) < t₂ + ε :=
      (hcont t₂).eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hpos_ev, hev1, hev2] with rate hrate h1 h2
    refine .residence (mul_le_mul_of_nonneg_right h12 (div_nonneg hr₀.le hrate.le)) ?_
    exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ ⟨hτ1, hτ2⟩ hmem ↦
      (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hbuf τ ⟨h1.le.trans hτ1, hτ2.trans h2.le⟩ hmem
  | @arrowStep t₁ τ t₂ x y z h1τ hτ2 hfree harr hrest ih =>
    obtain ⟨ε, hε, hbuf⟩ := isRecoveryFree_buffer hlim hfree
    have hev1 : ∀ᶠ rate in 𝓝 rate₀, t₁ - ε < t₁ * (rate₀ / rate) :=
      (hcont t₁).eventually (eventually_gt_nhds (by linarith))
    have hev2 : ∀ᶠ rate in 𝓝 rate₀, τ * (rate₀ / rate) < τ + ε :=
      (hcont τ).eventually (eventually_lt_nhds (by linarith))
    obtain ⟨hxy, _, n, hn⟩ := (hasActiveArrow_canonicalHarrisEnv_iff G rate₀ ω x y τ).mp harr
    filter_upwards [hpos_ev, hev1, hev2, ih] with rate hrate h1 h2 hrest'
    refine .arrowStep (mul_le_mul_of_nonneg_right h1τ (div_nonneg hr₀.le hrate.le))
      (mul_le_mul_of_nonneg_right hτ2 (div_nonneg hr₀.le hrate.le))
      ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun s ⟨hs1, hs2⟩ hmem ↦
        (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hbuf s ⟨h1.le.trans hs1, hs2.trans h2.le⟩ hmem)
      ?_ hrest'
    rw [hasActiveArrow_canonicalHarrisEnv_iff]
    refine ⟨hxy, hrate, n, ?_⟩
    rw [streamArrival_def, ite_eq_left hr₀] at hn
    rw [streamArrival_def, ite_eq_left hrate, ← hn]
    field_simp

/-- Measurability of the hitting event `{ω | ∃ t ≥ 0, x ∈ ξ_t^{G, rate, A}}` on any countable
vertex type `V`. -/
theorem measurableSet_hitEvent {V : Type*} [Countable V] (G : SimpleGraph V) (rate : ℝ)
    (A : Set V) (x : V) :
    MeasurableSet {ω | ∃ t ≥ 0, x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A t} := by
  have heq : {ω | ∃ t ≥ 0, x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A t} =
      ⋃ q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ)},
        {ω | x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A (q.val : ℝ)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨t, ht0, u, huA, hp⟩
      have hnot_rec : ∀ n : ℕ, recoveryArrival x n ω ≠ t := fun n hn ↦
        hp.not_mem_recoveries_right ⟨n, hn⟩
      by_cases hex : ∃ n : ℕ, t < recoveryArrival x n ω
      · classical
        let k : ℕ := Nat.find hex
        have hk_gt : t < recoveryArrival x k ω := Nat.find_spec hex
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hk_gt
        refine ⟨q, ht0.trans hq₁.le, u, huA,
          hp.trans (.residence hq₁.le ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
            fun τ hmem hτ ↦ ?_))⟩
        obtain ⟨m, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω x τ).mp hτ
        rcases lt_or_ge m k with hmk | hkm
        · have hle : recoveryArrival x m ω ≤ t := not_lt.mp (Nat.find_min hex hmk)
          exact hnot_rec m (le_antisymm hle hmem.1)
        · have hge : recoveryArrival x k ω ≤ recoveryArrival x m ω :=
            monotone_streamArrival 1 (ω (.inl x)) hkm
          linarith [hmem.2]
      · push Not at hex
        obtain ⟨q, hq₁, _⟩ := exists_rat_btwn (lt_add_one t)
        refine ⟨q, ht0.trans hq₁.le, u, huA,
          hp.trans (.residence hq₁.le ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
            fun τ hmem hτ ↦ ?_))⟩
        obtain ⟨m, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω x τ).mp hτ
        exact hnot_rec m (le_antisymm (hex m) hmem.1)
    · rintro ⟨q, hq0, hx⟩
      exact ⟨(q : ℝ), hq0, hx⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦
    measurableSet_mem_infectedSet G rate A x (ft := fun _ ↦ (q.val : ℝ)) measurable_const

/-- Lower semicontinuity of the hitting probability `P(∃ t ≥ 0, x ∈ ξ_t^{G, rate, A})` along any
sequence `rateSeq n → rate₀ > 0` (proven via pathwise rescaling + Fatou's lemma). -/
theorem hitProb_le_liminf {V : Type*} [Countable V] (G : SimpleGraph V) (A : Set V) (x : V)
    {rate₀ : ℝ} (hr₀ : 0 < rate₀) {rateSeq : ℕ → ℝ} (htend : Tendsto rateSeq atTop (𝓝 rate₀)) :
    (contactGraphicalMeasure V)
        {ω | ∃ t ≥ 0, x ∈ (canonicalHarrisEnv rate₀ ω).infectedSet G rate₀ A t} ≤
      liminf (fun n ↦ (contactGraphicalMeasure V)
        {ω | ∃ t ≥ 0, x ∈ (canonicalHarrisEnv (rateSeq n) ω).infectedSet G (rateSeq n) A t})
        atTop := by
  let Hit (r : ℝ) : Set (ContactGraphicalSample V) :=
    {ω | ∃ t ≥ 0, x ∈ (canonicalHarrisEnv r ω).infectedSet G r A t}
  let f (n : ℕ) : ContactGraphicalSample V → ℝ≥0∞ :=
    (Hit (rateSeq n)).indicator (fun _ ↦ 1)
  have hf_meas (n : ℕ) : Measurable (f n) :=
    measurable_const.indicator (measurableSet_hitEvent G (rateSeq n) A x)
  have hle_ae : ∀ᵐ ω ∂(contactGraphicalMeasure V),
      (Hit rate₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤ liminf (fun n ↦ f n ω) atTop := by
    filter_upwards [ae_nonexplosive_contactGraphicalMeasure] with ω hlim
    by_cases hω : ω ∈ Hit rate₀
    · rw [Set.indicator_of_mem hω]
      obtain ⟨t, ht0, u, huA, hp⟩ := hω
      have hev := htend.eventually (hasOpenPath_rescale_eventually hr₀ hlim hp)
      have hpos := htend.eventually (eventually_gt_nhds hr₀)
      have h1 : ∀ᶠ n in atTop, (1 : ℝ≥0∞) ≤ f n ω := by
        filter_upwards [hev, hpos] with n hn hpn
        have hmem : ω ∈ Hit (rateSeq n) := by
          refine ⟨t * (rate₀ / rateSeq n), mul_nonneg ht0 (div_nonneg hr₀.le hpn.le), u, huA, ?_⟩
          simpa only [zero_mul] using hn
        simp [f, hmem]
      exact le_liminf_of_le (by isBoundedDefault) h1
    · rw [Set.indicator_of_notMem hω]; exact bot_le
  have hterm (r : ℝ) :
      ∫⁻ ω, (Hit r).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂(contactGraphicalMeasure V) =
        (contactGraphicalMeasure V) (Hit r) := by
    rw [lintegral_indicator_const (measurableSet_hitEvent G r A x), one_mul]
  calc (contactGraphicalMeasure V) (Hit rate₀)
      = ∫⁻ ω, (Hit rate₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂(contactGraphicalMeasure V) :=
        (hterm rate₀).symm
    _ ≤ ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂(contactGraphicalMeasure V) :=
        lintegral_mono_ae hle_ae
    _ ≤ liminf (fun n ↦ ∫⁻ ω, f n ω ∂(contactGraphicalMeasure V)) atTop :=
        lintegral_liminf_le hf_meas
    _ = liminf (fun n ↦ (contactGraphicalMeasure V) (Hit (rateSeq n))) atTop := by
        simp_rw [f, hterm]

end RateContinuity

end ProbabilityTheory

