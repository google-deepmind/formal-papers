module

public import PaperLib.Probability.ContactProcessPhaseTransition.SurvivalEvents
public import TauCeti.Probability.Renewal.Exponential.Independence
public import TauCeti.Probability.Renewal.Restart.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Deterministic-Time Markov Restart and Slab Independence

This module establishes coordinatewise and spatial independence on infinite product spaces,
deterministic-time Markov splitting (`sampleBefore`, `sampleRestart`) and multi-slab independence
for `contactGraphicalMeasure`, pathwise restart identities, and almost-sure finiteness /
expected-size bounds for the infected set on bounded-degree graphs.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set Topology SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Coordinatewise and spatial independence on infinite product spaces -/

section InfinitePiIndependence

private lemma iIndepFun_bool_of_indepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → α}
    (hfg : IndepFun f g μ) :
    iIndepFun (fun b : Bool ↦ if b then g else f) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S E hE
  by_cases ht : true ∈ S <;> by_cases hf' : false ∈ S
  · have hS : S = {false, true} := by ext b; cases b <;> simp [ht, hf']
    subst hS
    simp only [Finset.prod_pair (by decide : false ≠ true), Finset.mem_insert,
      Finset.mem_singleton, iInter_iInter_eq_or_left, iInter_iInter_eq_left,
      Bool.false_eq_true, ↓reduceIte]
    exact hfg.measure_inter_preimage_eq_mul (E false) (E true)
      (by simpa using hE false (by simp)) (by simpa using hE true (by simp))
  · have hS : S = {true} := by ext b; cases b <;> simp [ht, hf']
    subst hS; simp
  · have hS : S = {false} := by ext b; cases b <;> simp [ht, hf']
    subst hS; simp
  · have hS : S = ∅ := by ext b; cases b <;> simp [ht, hf']
    subst hS; simp

/-- Coordinatewise `IndepFun` pairs lift to `IndepFun` of product maps under `Measure.infinitePi`.
-/
theorem indepFun_pi_of_coordwise {ι : Type*} {Ω : ι → Type*} {γ : Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace γ]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f g : (i : ι) → Ω i → γ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i, IndepFun (f i) (g i) (μ i)) :
    IndepFun (fun (ω : ∀ i, Ω i) i ↦ f i (ω i)) (fun (ω : ∀ i, Ω i) i ↦ g i (ω i))
      (Measure.infinitePi μ) := by
  let X : (i : ι) → Bool → (∀ i, Ω i) → γ := fun i b ω ↦ if b then g i (ω i) else f i (ω i)
  have hXm : ∀ i b, Measurable (X i b) := fun i b ↦ by
    cases b
    · exact (hf i).comp (measurable_pi_apply i)
    · exact (hg i).comp (measurable_pi_apply i)
  have h1 : iIndepFun (fun i ω ↦ (X i · ω)) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ)
      (X := fun i x (b : Bool) ↦ if b then g i x else f i x)
      (fun i ↦ measurable_pi_iff.mpr fun b ↦ by cases b <;> [exact hf i; exact hg i])
  have h2 : ∀ i, iIndepFun (X i) (Measure.infinitePi μ) := fun i ↦ by
    have hi := iIndepFun_bool_of_indepFun (hfg i)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S E hE
    have hpre (b : Bool) : X i b ⁻¹' E b = (fun ω : ∀ j, Ω j ↦ ω i) ⁻¹'
        ((fun x : Ω i ↦ if b then g i x else f i x) ⁻¹' E b) := rfl
    simp_rw [hpre, ← Set.preimage_iInter₂]
    have hmeas : MeasurableSet
        (⋂ b ∈ S, (fun x : Ω i ↦ if b then g i x else f i x) ⁻¹' E b) :=
      MeasurableSet.biInter S.countable_toSet fun b hb ↦ by
        cases b
        · exact hf i (hE false hb)
        · exact hg i (hE true hb)
    have hmp := measurePreserving_eval_infinitePi μ i
    rw [hmp.measure_preimage hmeas.nullMeasurableSet]
    have hprod : ∏ b ∈ S, Measure.infinitePi μ ((fun ω ↦ ω i) ⁻¹'
        ((fun x ↦ if b then g i x else f i x) ⁻¹' E b)) =
        ∏ b ∈ S, μ i ((fun x ↦ if b then g i x else f i x) ⁻¹' E b) := by
      refine Finset.prod_congr rfl fun b hb ↦ hmp.measure_preimage ?_
      cases b
      · exact (hf i (hE false hb)).nullMeasurableSet
      · exact (hg i (hE true hb)).nullMeasurableSet
    rw [hprod]
    convert hi S hE using 2
    · refine iInter₂_congr fun b _ ↦ ?_
      cases b <;> rfl
    · cases ‹Bool› <;> rfl
  have h3 : iIndepFun (fun (p : ι × Bool) ω ↦ X p.1 p.2 ω) (Measure.infinitePi μ) :=
    iIndepFun_uncurry' hXm h1 h2
  let S : Set (ι × Bool) := {p | p.2 = false}
  let T : Set (ι × Bool) := {p | p.2 = true}
  have hST : Disjoint S T := disjoint_left.mpr fun p hpS hpT ↦ by
    simp only [S, T, mem_ofPred_eq] at hpS hpT
    exact Bool.false_ne_true (hpS.symm.trans hpT)
  have hind := h3.indepFun_set S T hST (fun p ↦ hXm p.1 p.2)
  have hφ : Measurable (fun (u : S → γ) (i : ι) ↦ u ⟨(i, false), rfl⟩) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨(i, false), rfl⟩ : S)
  have hψ : Measurable (fun (u : T → γ) (i : ι) ↦ u ⟨(i, true), rfl⟩) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨(i, true), rfl⟩ : T)
  exact hind.comp hφ hψ

private lemma iIndepFun_restrict_of_pairwise_disjoint {ι κ α : Type*} [MeasurableSpace α]
    {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)]
    {S : κ → Set ι} (hS : Pairwise (Disjoint on S)) :
    iIndepFun (fun (k : κ) (ω : ι → α) (i : S k) ↦ ω i.val) (Measure.infinitePi μ) := by
  classical
  have hcoord : iIndepFun (fun (i : ι) (ω : ι → α) ↦ ω i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _ _; simp
  | @insert a F ha ih =>
    intro E hE
    rw [Finset.prod_insert ha, ← ih (fun k hk ↦ hE k (Finset.mem_insert_of_mem hk))]
    have hdisj : Disjoint (S a) (⋃ k ∈ F, S k) := by
      rw [Set.disjoint_iUnion₂_right]
      intro k hk
      exact hS (fun h ↦ ha (h ▸ hk))
    have hind := hcoord.indepFun_set (S a) (⋃ k ∈ F, S k) hdisj
      (fun i ↦ measurable_pi_apply i)
    let U : Set ι := ⋃ k ∈ F, S k
    let projF (k : κ) (hk : k ∈ F) : (U → α) → (S k → α) :=
      fun u i ↦ u ⟨i.val, Set.mem_biUnion hk i.property⟩
    have hprojF (k : κ) (hk : k ∈ F) : Measurable (projF k hk) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.val, Set.mem_biUnion hk i.property⟩ : U)
    let B : Set (U → α) := ⋂ k ∈ F, projF k ‹_› ⁻¹' E k
    have hB_meas : MeasurableSet B := by
      have : B = ⋂ k : F, projF k.val k.property ⁻¹' E k.val := by
        ext u; simp [B]
      rw [this]
      exact MeasurableSet.iInter fun k ↦ hprojF k.val k.property (hE k.val
          (Finset.mem_insert_of_mem k.property))
    have hpreB : (fun (ω : ι → α) (i : U) ↦ ω i.val) ⁻¹' B =
        ⋂ k ∈ F, (fun (ω : ι → α) (i : S k) ↦ ω i.val) ⁻¹' E k := by
      ext ω; simp [B, projF]
    have hset : (⋂ k ∈ insert a F, (fun (ω : ι → α) (i : S k) ↦ ω i.val) ⁻¹' E k) =
        ((fun (ω : ι → α) (i : S a) ↦ ω i.val) ⁻¹' E a) ∩
        ((fun (ω : ι → α) (i : U) ↦ ω i.val) ⁻¹' B) := by
      rw [hpreB]
      ext ω; simp
    rw [hset, hind.measure_inter_preimage_eq_mul (E a) B
        (hE a (Finset.mem_insert_self a F)) hB_meas, hpreB]

/-- Pullbacks of `contactGraphicalMeasure V` to pairwise disjoint vertex subsets `S k ⊆ V` are
mutually independent. -/
theorem iIndepFun_comapGraphicalSample_of_pairwise_disjoint {V κ : Type*}
    {S : κ → Set V} (hS : Pairwise (Disjoint on S)) :
    iIndepFun (fun (k : κ) (ω : ContactGraphicalSample V) ↦
      comapGraphicalSample (Subtype.val : S k → V) ω) (contactGraphicalMeasure V) := by
  let I : κ → Set (ContactStreamIndex V) := fun k ↦
    {i | match i with | .inl u => u ∈ S k | .inr (u, v) => u ∈ S k ∧ v ∈ S k}
  have hI : Pairwise (Disjoint on I) := fun j k hjk ↦ disjoint_left.mpr fun i hij hik ↦ by
    rcases i with u | ⟨u, v⟩
    · exact (hS hjk).le_bot ⟨hij, hik⟩
    · exact (hS hjk).le_bot ⟨hij.1, hik.1⟩
  have hbase := iIndepFun_restrict_of_pairwise_disjoint
    (μ := fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) hI
  let φ (k : κ) (u : I k → ℕ → ℝ) : ContactGraphicalSample (S k)
    | .inl x => u ⟨.inl x.val, x.property⟩
    | .inr (x, y) => u ⟨.inr (x.val, y.val), ⟨x.property, y.property⟩⟩
  have hφ (k : κ) : Measurable (φ k) := measurable_pi_iff.mpr fun i ↦ by
    rcases i with x | ⟨x, y⟩
    · exact measurable_pi_apply (⟨.inl x.val, x.property⟩ : I k)
    · exact measurable_pi_apply (⟨.inr (x.val, y.val), ⟨x.property, y.property⟩⟩ : I k)
  have hcomp := hbase.comp φ hφ
  have heq : (fun (k : κ) ↦ φ k ∘ fun (ω : ContactGraphicalSample V) (i : I k) ↦ ω i.val) =
      (fun (k : κ) (ω : ContactGraphicalSample V) ↦
        comapGraphicalSample (Subtype.val : S k → V) ω) := by
    funext k ω i
    rcases i with x | ⟨x, y⟩ <;> rfl
  rwa [heq, ← contactGraphicalMeasure_def] at hcomp

/-- Pullbacks of `contactGraphicalMeasure V` to two disjoint vertex subsets `S₁, S₂ ⊆ V` are
independent. -/
theorem indepFun_comapGraphicalSample_of_disjoint {V : Type*} {S₁ S₂ : Set V}
    (hS : Disjoint S₁ S₂) :
    IndepFun (comapGraphicalSample (Subtype.val : S₁ → V))
      (comapGraphicalSample (Subtype.val : S₂ → V)) (contactGraphicalMeasure V) := by
  let fam : Bool → Set V := fun b ↦ if b then S₂ else S₁
  have hfam : Pairwise (Disjoint on fam) := fun b₁ b₂ hne ↦ by
    cases b₁ <;> cases b₂ <;> simp_all [fam, Disjoint.symm]
  exact (iIndepFun_comapGraphicalSample_of_pairwise_disjoint hfam).indepFun
    (by decide : false ≠ true)

end InfinitePiIndependence

/-! ### Single-stream and graphical deterministic-time restart -/

section DeterministicRestart

/-- Nonnegative clamped increment `k` of a clock stream `w : ℕ → ℝ`. -/
def streamCoord (k : ℕ) (w : ℕ → ℝ) : ℝ≥0 := (w k).toNNReal

/-- Definitional unfolding of `streamCoord`. -/
@[simp]
theorem streamCoord_apply (k : ℕ) (w : ℕ → ℝ) : streamCoord k w = (w k).toNNReal := rfl

/-- Measurability of `streamCoord k`. -/
theorem measurable_streamCoord (k : ℕ) : Measurable (streamCoord k) :=
  measurable_real_toNNReal.comp (measurable_pi_apply k)

private lemma streamPartialSum_eq_sum (n : ℕ) (w : ℕ → ℝ) :
    streamPartialSum n w = ∑ k ∈ Finset.range n, max (w k) 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

/-- The partial sum `streamPartialSum n w` is the real coercion of `arrival streamCoord n w`. -/
@[simp]
theorem coe_arrival_streamCoord (n : ℕ) (w : ℕ → ℝ) :
    (arrival streamCoord n w : ℝ) = streamPartialSum n w := by
  rw [streamPartialSum_eq_sum]
  simp only [arrival_def, NNReal.coe_sum, streamCoord_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal' (w k)

private lemma iIndepFun_streamCoord : iIndepFun streamCoord poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  rw [poissonStreamMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)

private lemma hasLaw_streamCoord (k : ℕ) :
    HasLaw (fun w ↦ (streamCoord k w : ℝ)) (expMeasure (1 : ℝ≥0)) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hev : HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure 1) poissonStreamMeasure :=
    ⟨(measurable_pi_apply k).aemeasurable, by
      rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]⟩
  exact hev.congr <|
    (ae_pos_of_hasLaw_expMeasure hev).mono fun w hw ↦ Real.coe_toNNReal (w k) hw.le

/-- Truncated stream preserving all arrivals up to time `t : ℝ≥0` and pushing subsequent arrivals
strictly past `t`. -/
def streamBefore (t : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < renewalCountNat streamCoord t w then (streamCoord k w : ℝ) else (t : ℝ) + 1

/-- Evaluation of `streamBefore`. -/
@[simp]
theorem streamBefore_apply (t : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) :
    streamBefore t w k =
      if k < renewalCountNat streamCoord t w then (streamCoord k w : ℝ) else (t : ℝ) + 1 := rfl

/-- Restarted stream of residual and unused increments after deterministic time `t : ℝ≥0`. -/
def streamRestart (t : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  (renewalRestart streamCoord t k w : ℝ)

/-- Evaluation of `streamRestart`. -/
@[simp]
theorem streamRestart_apply (t : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) :
    streamRestart t w k = (renewalRestart streamCoord t k w : ℝ) := rfl

/-- `streamBefore t` is measurable. -/
theorem measurable_streamBefore (t : ℝ≥0) : Measurable (streamBefore t) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  refine Measurable.ite ?_ (measurable_streamCoord k).coe_nnreal_real measurable_const
  exact measurableSet_lt measurable_const (measurable_renewalCountNat measurable_streamCoord t)

/-- `streamRestart t` is measurable. -/
theorem measurable_streamRestart (t : ℝ≥0) : Measurable (streamRestart t) :=
  measurable_pi_iff.mpr fun k ↦
    (measurable_renewalRestart measurable_streamCoord t k).coe_nnreal_real

/-- `streamBefore` is projective: truncating to `t₂` then to `t₁ ≤ t₂` equals truncating directly
to `t₁`. -/
theorem streamBefore_streamBefore_of_le {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) (w : ℕ → ℝ) :
    streamBefore t₁ (streamBefore t₂ w) = streamBefore t₁ w := by
  have hnonneg (k : ℕ) : 0 ≤ streamBefore t₂ w k := by
    simp only [streamBefore_apply]
    split_ifs
    · exact NNReal.coe_nonneg _
    · positivity
  have hcoord (k : ℕ) : streamCoord k (streamBefore t₂ w) =
      if k < renewalCountNat streamCoord t₂ w then streamCoord k w else t₂ + 1 := by
    ext
    simp only [streamCoord_apply, streamBefore_apply]
    split_ifs <;> simp
  have hlim' : Tendsto (fun n ↦ arrival streamCoord n (streamBefore t₂ w)) atTop atTop := by
    let N₂ := renewalCountNat streamCoord t₂ w
    refine tendsto_atTop.2 fun b ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (b : ℝ)
    refine eventually_atTop.2 ⟨N₂ + m, fun n hn ↦ ?_⟩
    have hge : (m : ℝ) ≤ (arrival streamCoord n (streamBefore t₂ w) : ℝ) := by
      rw [coe_arrival_streamCoord]
      have hsub : Finset.Ico N₂ (N₂ + m) ⊆ Finset.range n := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]; omega
      calc (m : ℝ) = ∑ _k ∈ Finset.Ico N₂ (N₂ + m), (1 : ℝ) := by
            simp [Nat.card_Ico]
        _ ≤ ∑ k ∈ Finset.Ico N₂ (N₂ + m), max (streamBefore t₂ w k) 0 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Ico] at hk
            have hnot : ¬ k < N₂ := not_lt.mpr hk.1
            simp only [streamBefore_apply, N₂, hnot, ↓reduceIte]
            exact le_max_of_le_left (by linarith [NNReal.coe_nonneg t₂])
        _ ≤ ∑ k ∈ Finset.range n, max (streamBefore t₂ w k) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ le_max_right _ 0
    exact_mod_cast hm.le.trans hge
  by_cases hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop
  · let N₁ := renewalCountNat streamCoord t₁ w
    let N₂ := renewalCountNat streamCoord t₂ w
    have hNle : N₁ ≤ N₂ := monotone_renewalCountNat streamCoord w ht
    have harr_le (n : ℕ) (hn : n ≤ N₂) :
        arrival streamCoord n (streamBefore t₂ w) = arrival streamCoord n w := by
      simp only [arrival_def]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hcoord, ite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp hk) hn)]
    have hcount : renewalCountNat streamCoord t₁ (streamBefore t₂ w) = N₁ := by
      rw [renewalCountNat_eq_iff hlim']
      refine ⟨?_, ?_⟩
      · rw [harr_le N₁ hNle]
        exact arrival_renewalCountNat_le hlim t₁
      · by_cases hlt : N₁ < N₂
        · rw [harr_le (N₁ + 1) hlt]
          exact lt_arrival_renewalCountNat_succ hlim t₁
        · have heq : N₁ = N₂ := le_antisymm hNle (not_lt.mp hlt)
          rw [arrival_succ, harr_le N₁ hNle, hcoord, ite_eq_right (by omega : ¬ N₁ < N₂)]
          have hlt' : (t₁ : ℝ) < (arrival streamCoord N₁ w : ℝ) + ((t₂ : ℝ) + 1) := by
            have := NNReal.coe_nonneg (arrival streamCoord N₁ w)
            have ht' : (t₁ : ℝ) ≤ (t₂ : ℝ) := ht
            linarith
          exact_mod_cast hlt'
    funext k
    simp only [streamBefore_apply, hcount, N₁]
    split_ifs with hk
    · rw [hcoord, ite_eq_left (lt_of_lt_of_le hk hNle)]
    · rfl
  · have hN₁ : renewalCountNat streamCoord t₁ w = 0 :=
      renewalCountNat_eq_zero_of_not_tendsto streamCoord hlim t₁
    have hN₂ : renewalCountNat streamCoord t₂ w = 0 :=
      renewalCountNat_eq_zero_of_not_tendsto streamCoord hlim t₂
    have hcount : renewalCountNat streamCoord t₁ (streamBefore t₂ w) = 0 := by
      rw [renewalCountNat_eq_iff hlim']
      refine ⟨by simp, ?_⟩
      rw [arrival_succ, arrival_zero, zero_add, hcoord, hN₂, ite_eq_right (Nat.not_lt_zero 0)]
      exact lt_of_le_of_lt ht (lt_add_one t₂)
    funext k
    simp [streamBefore_apply, hcount, hN₁]

/-- `streamRestart t` preserves `poissonStreamMeasure`. -/
theorem measurePreserving_streamRestart (t : ℝ≥0) :
    MeasurePreserving (streamRestart t) poissonStreamMeasure poissonStreamMeasure where
  measurable := measurable_streamRestart t
  map_eq := by
    have hrest := identDistrib_renewalRestart_of_expMeasure
      measurable_streamCoord iIndepFun_streamCoord hasLaw_streamCoord t
    have hcoe : Measurable (fun (u : ℕ → ℝ≥0) (k : ℕ) ↦ (u k : ℝ)) :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).coe_nnreal_real
    have hcomp := hrest.comp hcoe
    have hae : (fun (w : ℕ → ℝ) (k : ℕ) ↦ (streamCoord k w : ℝ)) =ᵐ[poissonStreamMeasure] id := by
      have hall : ∀ᵐ w ∂poissonStreamMeasure, ∀ k : ℕ, 0 < w k :=
        ae_all_iff.mpr fun k ↦ by
          let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
          have hev : HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure 1) poissonStreamMeasure :=
            ⟨(measurable_pi_apply k).aemeasurable, by
              rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]⟩
          exact ae_pos_of_hasLaw_expMeasure hev
      filter_upwards [hall] with w hw
      funext k
      exact Real.coe_toNNReal (w k) (hw k).le
    have hmap_id : poissonStreamMeasure.map (fun (w : ℕ → ℝ) (k : ℕ) ↦ (streamCoord k w : ℝ)) =
        poissonStreamMeasure := by
      rw [Measure.map_congr hae, Measure.map_id]
    exact hcomp.map_eq.trans hmap_id

/-- For any deterministic time `t : ℝ≥0`, `streamBefore t` and `streamRestart t` are independent
under `poissonStreamMeasure`. -/
theorem indepFun_streamBefore_streamRestart (t : ℝ≥0) :
    IndepFun (streamBefore t) (streamRestart t) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ≥0)) := isProbabilityMeasure_expMeasure one_pos
  let L : Measure (ℝ × (ℕ → ℝ≥0)) :=
    (expMeasure (1 : ℝ≥0)).prod (Measure.infinitePi fun _ : ℕ ↦
      poissonStreamMeasure.map (streamCoord 0))
  let join : ℝ × (ℕ → ℝ≥0) → ℕ → ℝ := fun p k ↦
    match k with
    | 0 => p.1
    | n + 1 => (p.2 n : ℝ)
  have hjoin : Measurable join := measurable_pi_iff.mpr fun k ↦ by
    cases k with
    | zero => exact measurable_fst
    | succ n => exact ((measurable_pi_apply n).comp measurable_snd).coe_nnreal_real
  have hrest_eq : streamRestart t =
      join ∘ fun w ↦ ((renewalExcess streamCoord t w : ℝ), renewalUnusedTail streamCoord t w) := by
    funext w k
    cases k with
    | zero => simp [join, streamRestart, renewalRestart_zero]
    | succ n =>
      simp [join, streamRestart, renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm]
  let extPref (n : ℕ) (u : Fin n → ℝ≥0) (k : ℕ) : ℝ :=
    if h : k < n then (u ⟨k, h⟩ : ℝ) else (t : ℝ) + 1
  have hextPref (n : ℕ) : Measurable (extPref n) := measurable_pi_iff.mpr fun k ↦ by
    by_cases h : k < n
    · simp only [extPref, h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k, h⟩ : Fin n)).coe_nnreal_real
    · simp only [extPref, h, ↓reduceDIte]; exact measurable_const
  have hfactor : ∀ {A C : Set (ℕ → ℝ)}, MeasurableSet A → MeasurableSet C →
      poissonStreamMeasure (streamBefore t ⁻¹' A ∩ streamRestart t ⁻¹' C) =
        poissonStreamMeasure (streamBefore t ⁻¹' A) * L (join ⁻¹' C) := by
    intro A C hA hC
    let D (n : ℕ) : Set (ℕ → ℝ) :=
      {w | (fun i : Fin n ↦ streamCoord i w) ∈ extPref n ⁻¹' A ∧
        renewalCountNat streamCoord t w = n}
    have hD_meas (n : ℕ) : MeasurableSet (D n) :=
      ((measurable_pi_iff.mpr fun i : Fin n ↦ measurable_streamCoord i) (hextPref n hA)).inter
        ((measurable_renewalCountNat measurable_streamCoord t) (measurableSet_singleton n))
    have hD_disj : Pairwise (Disjoint on D) := fun i j hij ↦
      disjoint_left.mpr fun w hi hj ↦ hij (hi.2.symm.trans hj.2)
    have hpreA : streamBefore t ⁻¹' A = ⋃ n, D n := by
      ext w
      simp only [mem_preimage, mem_iUnion, D, mem_ofPred_eq]
      constructor
      · intro hw
        refine ⟨renewalCountNat streamCoord t w, ?_, rfl⟩
        have heq : extPref (renewalCountNat streamCoord t w)
            (fun i ↦ streamCoord i w) = streamBefore t w := by
          funext k; simp only [extPref, streamBefore_apply]; split_ifs <;> rfl
        rwa [heq]
      · rintro ⟨n, hw, hn⟩
        have heq : extPref n (fun i ↦ streamCoord i w) = streamBefore t w := by
          funext k; simp only [extPref, streamBefore_apply, hn]; split_ifs <;> rfl
        rwa [← heq]
    have hslice (n : ℕ) : poissonStreamMeasure (D n ∩ streamRestart t ⁻¹' C) =
        poissonStreamMeasure (D n) * L (join ⁻¹' C) := by
      have hmap := map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
        measurable_streamCoord iIndepFun_streamCoord hasLaw_streamCoord n (hextPref n hA) t
      have hY : Measurable (fun w ↦
          ((renewalExcess streamCoord t w : ℝ), renewalUnusedTail streamCoord t w)) :=
        ((measurable_renewalExcess measurable_streamCoord t).coe_nnreal_real).prodMk
          (measurable_renewalUnusedTail measurable_streamCoord t)
      have hset : D n ∩ streamRestart t ⁻¹' C =
          (fun w ↦ ((renewalExcess streamCoord t w : ℝ),
            renewalUnusedTail streamCoord t w)) ⁻¹' (join ⁻¹' C) ∩ D n := by
        rw [inter_comm, hrest_eq, preimage_comp]
      rw [hset, ← Measure.restrict_apply (hY (hjoin hC)),
        ← Measure.map_apply hY (hjoin hC), hmap, smul_apply, smul_eq_mul]
    rw [hpreA, iUnion_inter,
      measure_iUnion (fun i j hij ↦ (hD_disj hij).mono inter_subset_left inter_subset_left)
        (fun n ↦ (hD_meas n).inter (measurable_streamRestart t hC)),
      tsum_congr hslice, ENNReal.tsum_mul_right, measure_iUnion hD_disj hD_meas]
  have hmarg {C : Set (ℕ → ℝ)} (hC : MeasurableSet C) :
      poissonStreamMeasure (streamRestart t ⁻¹' C) = L (join ⁻¹' C) := by
    simpa using hfactor MeasurableSet.univ hC
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A C hA hC
  rw [hfactor hA hC, hmarg hC]

/-- Graphical sample truncated to time `[0, s]` at infection rate `rate`. -/
def sampleBefore {V : Type*} (rate s : ℝ) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V
  | .inl u => streamBefore s.toNNReal (ω (.inl u))
  | .inr (u, v) => streamBefore (rate * s).toNNReal (ω (.inr (u, v)))

/-- Evaluation of `sampleBefore` on recovery stream `.inl u`. -/
@[simp]
theorem sampleBefore_inl {V : Type*} (rate s : ℝ) (ω : ContactGraphicalSample V) (u : V) :
    sampleBefore rate s ω (.inl u) = streamBefore s.toNNReal (ω (.inl u)) := rfl

/-- Evaluation of `sampleBefore` on arrow stream `.inr (u, v)`. -/
@[simp]
theorem sampleBefore_inr {V : Type*} (rate s : ℝ) (ω : ContactGraphicalSample V) (u v : V) :
    sampleBefore rate s ω (.inr (u, v)) = streamBefore (rate * s).toNNReal (ω (.inr (u, v))) := rfl

/-- Graphical sample restarted at deterministic time `s` at infection rate `rate`. -/
def sampleRestart {V : Type*} (rate s : ℝ) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V
  | .inl u => streamRestart s.toNNReal (ω (.inl u))
  | .inr (u, v) => streamRestart (rate * s).toNNReal (ω (.inr (u, v)))

/-- Evaluation of `sampleRestart` on recovery stream `.inl u`. -/
@[simp]
theorem sampleRestart_inl {V : Type*} (rate s : ℝ) (ω : ContactGraphicalSample V) (u : V) :
    sampleRestart rate s ω (.inl u) = streamRestart s.toNNReal (ω (.inl u)) := rfl

/-- Evaluation of `sampleRestart` on arrow stream `.inr (u, v)`. -/
@[simp]
theorem sampleRestart_inr {V : Type*} (rate s : ℝ) (ω : ContactGraphicalSample V) (u v : V) :
    sampleRestart rate s ω (.inr (u, v)) = streamRestart (rate * s).toNNReal (ω (.inr (u, v))) :=
  rfl

/-- `sampleBefore rate s` is measurable. -/
theorem measurable_sampleBefore {V : Type*} (rate s : ℝ) :
    Measurable (sampleBefore (V := V) rate s) :=
  measurable_pi_iff.mpr fun i ↦ by
    rcases i with u | ⟨u, v⟩
    · exact (measurable_streamBefore s.toNNReal).comp (measurable_pi_apply (Sum.inl u))
    · exact (measurable_streamBefore (rate * s).toNNReal).comp
        (measurable_pi_apply (Sum.inr (u, v)))

/-- `sampleRestart rate s` is measurable. -/
theorem measurable_sampleRestart {V : Type*} (rate s : ℝ) :
    Measurable (sampleRestart (V := V) rate s) :=
  measurable_pi_iff.mpr fun i ↦ by
    rcases i with u | ⟨u, v⟩
    · exact (measurable_streamRestart s.toNNReal).comp (measurable_pi_apply (Sum.inl u))
    · exact (measurable_streamRestart (rate * s).toNNReal).comp
        (measurable_pi_apply (Sum.inr (u, v)))

/-- Projectivity of `sampleBefore`: truncating to `s₂` then `s₁ ≤ s₂` equals truncating to `s₁`
whenever `0 ≤ rate`. -/
theorem sampleBefore_sampleBefore_of_le {V : Type*} {rate s₁ s₂ : ℝ} (hr : 0 ≤ rate)
    (hs : s₁ ≤ s₂) (ω : ContactGraphicalSample V) :
    sampleBefore rate s₁ (sampleBefore rate s₂ ω) = sampleBefore rate s₁ ω := by
  funext i
  rcases i with u | ⟨u, v⟩
  · exact streamBefore_streamBefore_of_le (Real.toNNReal_le_toNNReal hs) (ω (.inl u))
  · exact streamBefore_streamBefore_of_le
      (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hs hr)) (ω (.inr (u, v)))

/-- `sampleRestart rate s` preserves `contactGraphicalMeasure V`. -/
theorem measurePreserving_sampleRestart {V : Type*} (rate s : ℝ) :
    MeasurePreserving (sampleRestart (V := V) rate s)
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) where
  measurable := measurable_sampleRestart rate s
  map_eq := by
    let g : ContactStreamIndex V → (ℕ → ℝ) → ℕ → ℝ
      | .inl _ => streamRestart s.toNNReal
      | .inr _ => streamRestart (rate * s).toNNReal
    have heq : sampleRestart (V := V) rate s = fun ω i ↦ g i (ω i) := by
      funext ω i; rcases i with u | ⟨u, v⟩ <;> rfl
    have hgm : ∀ i, Measurable (g i) := fun i ↦ by
      rcases i with u | ⟨u, v⟩
      · exact measurable_streamRestart s.toNNReal
      · exact measurable_streamRestart (rate * s).toNNReal
    have hmp : ∀ i, poissonStreamMeasure.map (g i) = poissonStreamMeasure := fun i ↦ by
      rcases i with u | ⟨u, v⟩
      · exact (measurePreserving_streamRestart s.toNNReal).map_eq
      · exact (measurePreserving_streamRestart (rate * s).toNNReal).map_eq
    rw [heq, contactGraphicalMeasure_def, Measure.infinitePi_map_pi _ hgm]
    simp_rw [hmp]

/-- Deterministic-time Markov independence: `sampleBefore rate s` and `sampleRestart rate s` are
independent under `contactGraphicalMeasure V`. -/
theorem indepFun_sampleBefore_sampleRestart {V : Type*} (rate s : ℝ) :
    IndepFun (sampleBefore (V := V) rate s) (sampleRestart (V := V) rate s)
      (contactGraphicalMeasure V) := by
  let f : ContactStreamIndex V → (ℕ → ℝ) → ℕ → ℝ
    | .inl _ => streamBefore s.toNNReal
    | .inr _ => streamBefore (rate * s).toNNReal
  let g : ContactStreamIndex V → (ℕ → ℝ) → ℕ → ℝ
    | .inl _ => streamRestart s.toNNReal
    | .inr _ => streamRestart (rate * s).toNNReal
  have hf : sampleBefore (V := V) rate s = fun ω i ↦ f i (ω i) := by
    funext ω i; rcases i with u | ⟨u, v⟩ <;> rfl
  have hg : sampleRestart (V := V) rate s = fun ω i ↦ g i (ω i) := by
    funext ω i; rcases i with u | ⟨u, v⟩ <;> rfl
  rw [hf, hg, contactGraphicalMeasure_def]
  exact indepFun_pi_of_coordwise
    (fun i ↦ by rcases i with u | ⟨u, v⟩ <;> exact measurable_streamBefore _)
    (fun i ↦ by rcases i with u | ⟨u, v⟩ <;> exact measurable_streamRestart _)
    (fun i ↦ by rcases i with u | ⟨u, v⟩ <;> exact indepFun_streamBefore_streamRestart _)

/-- Iterated restart along a sequence of slab lengths `Δ : ℕ → ℝ`. -/
def iterRestart {V : Type*} (rate : ℝ) (Δ : ℕ → ℝ) :
    ℕ → ContactGraphicalSample V → ContactGraphicalSample V
  | 0, ω => ω
  | k + 1, ω => sampleRestart rate (Δ k) (iterRestart rate Δ k ω)

/-- Base case of `iterRestart`. -/
@[simp]
theorem iterRestart_zero {V : Type*} (rate : ℝ) (Δ : ℕ → ℝ) (ω : ContactGraphicalSample V) :
    iterRestart rate Δ 0 ω = ω := rfl

/-- Step equation of `iterRestart`. -/
@[simp]
theorem iterRestart_succ {V : Type*} (rate : ℝ) (Δ : ℕ → ℝ) (k : ℕ)
    (ω : ContactGraphicalSample V) :
    iterRestart rate Δ (k + 1) ω = sampleRestart rate (Δ k) (iterRestart rate Δ k ω) := rfl

/-- Shifting the slab-length sequence moves the first restart inside `iterRestart`. -/
theorem iterRestart_succ_eq_comp {V : Type*} (rate : ℝ) (Δ : ℕ → ℝ) (k : ℕ)
    (ω : ContactGraphicalSample V) :
    iterRestart rate Δ (k + 1) ω =
      iterRestart rate (fun j ↦ Δ (j + 1)) k (sampleRestart rate (Δ 0) ω) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterRestart_succ, ih, iterRestart_succ]

/-- Every iterated restart preserves `contactGraphicalMeasure V`. -/
theorem measurePreserving_iterRestart {V : Type*} (rate : ℝ) (Δ : ℕ → ℝ) (k : ℕ) :
    MeasurePreserving (iterRestart (V := V) rate Δ k)
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih => exact (measurePreserving_sampleRestart rate (Δ k)).comp ih

/-- The `k`-th time-slab graphical sample `sampleBefore rate (Δ k) (iterRestart rate Δ k ω)`. -/
def slabSample {V : Type*} (rate : ℝ) (Δ : ℕ → ℝ) (k : ℕ) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V :=
  sampleBefore rate (Δ k) (iterRestart rate Δ k ω)

/-- Definitional expansion of `slabSample`. -/
@[simp]
theorem slabSample_apply {V : Type*} (rate : ℝ) (Δ : ℕ → ℝ) (k : ℕ)
    (ω : ContactGraphicalSample V) :
    slabSample rate Δ k ω = sampleBefore rate (Δ k) (iterRestart rate Δ k ω) := rfl

/-- Measurability of `slabSample`. -/
theorem measurable_slabSample {V : Type*} (rate : ℝ) (Δ : ℕ → ℝ) (k : ℕ) :
    Measurable (slabSample (V := V) rate Δ k) :=
  (measurable_sampleBefore rate (Δ k)).comp (measurePreserving_iterRestart rate Δ k).measurable

/-- Each `slabSample` has the same distribution as `sampleBefore rate (Δ k)`. -/
theorem identDistrib_slabSample {V : Type*} (rate : ℝ) (Δ : ℕ → ℝ) (k : ℕ) :
    IdentDistrib (slabSample (V := V) rate Δ k) (sampleBefore (V := V) rate (Δ k))
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) where
  aemeasurable_fst := (measurable_slabSample rate Δ k).aemeasurable
  aemeasurable_snd := (measurable_sampleBefore rate (Δ k)).aemeasurable
  map_eq := by
    change (contactGraphicalMeasure V).map
        (sampleBefore rate (Δ k) ∘ iterRestart rate Δ k) = _
    rw [← Measure.map_map (measurable_sampleBefore rate (Δ k))
        (measurePreserving_iterRestart rate Δ k).measurable,
      (measurePreserving_iterRestart rate Δ k).map_eq]

/-- Successive time slabs `slabSample rate Δ k` (`k : Fin M`) are mutually independent under
`contactGraphicalMeasure V`. -/
theorem iIndepFun_slabSample {V : Type*} (rate : ℝ) (Δ : ℕ → ℝ) (M : ℕ) :
    iIndepFun (fun k : Fin M ↦ slabSample (V := V) rate Δ k.val) (contactGraphicalMeasure V) := by
  induction M generalizing Δ with
  | zero =>
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S _ _
    have hS : S = ∅ := by ext x; exact Fin.elim0 x
    subst hS; simp
  | succ M ih =>
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S E hE
    let S' : Finset (Fin M) := S.preimage Fin.succ (Fin.succ_injective M).injOn
    have hmemS' (j : Fin M) : j ∈ S' ↔ j.succ ∈ S := Finset.mem_preimage
    have htail_indep := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (ih (fun j ↦ Δ (j + 1)))) S' (sets := fun j ↦ E j.succ)
      (fun j hj ↦ hE j.succ ((hmemS' j).mp hj))
    let B : Set (ContactGraphicalSample V) :=
      ⋂ j ∈ S', slabSample rate (fun i ↦ Δ (i + 1)) j.val ⁻¹' E j.succ
    have hB_meas : MeasurableSet B :=
      MeasurableSet.biInter S'.countable_toSet fun j hj ↦
        measurable_slabSample rate (fun i ↦ Δ (i + 1)) j.val (hE j.succ ((hmemS' j).mp hj))
    have hpreB : sampleRestart rate (Δ 0) ⁻¹' B =
        ⋂ j ∈ S', slabSample rate Δ j.succ.val ⁻¹' E j.succ := by
      ext ω
      simp only [B, mem_preimage, mem_iInter, slabSample_apply, Fin.val_succ,
        iterRestart_succ_eq_comp]
    have hprod_tail : ∏ j ∈ S', contactGraphicalMeasure V
        (slabSample rate Δ j.succ.val ⁻¹' E j.succ) = contactGraphicalMeasure V B := by
      rw [htail_indep]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hid := (identDistrib_slabSample (V := V) rate Δ j.succ.val).trans
        (identDistrib_slabSample (V := V) rate (fun i ↦ Δ (i + 1)) j.val).symm
      exact hid.measure_mem_eq (hE j.succ ((hmemS' j).mp hj))
    by_cases h0 : (0 : Fin (M + 1)) ∈ S
    · have hS_eq : S = insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective M⟩) := by
        ext x
        refine Fin.cases ?_ (fun j ↦ ?_) x
        · simp [h0]
        · simp [hmemS']
      have h0not : (0 : Fin (M + 1)) ∉ S'.map ⟨Fin.succ, Fin.succ_injective M⟩ := by simp
      have hinter : (⋂ k ∈ S, slabSample rate Δ k.val ⁻¹' E k) =
          (sampleBefore rate (Δ 0) ⁻¹' E 0) ∩ (sampleRestart rate (Δ 0) ⁻¹' B) := by
        rw [hS_eq, hpreB]
        ext ω; simp [slabSample_apply]
      rw [hinter, (indepFun_sampleBefore_sampleRestart rate (Δ 0)).measure_inter_preimage_eq_mul
          (E 0) B (hE 0 h0) hB_meas,
        (measurePreserving_sampleRestart rate (Δ 0)).measure_preimage hB_meas.nullMeasurableSet,
        hS_eq, Finset.prod_insert h0not, Finset.prod_map, ← hprod_tail]
      rfl
    · have hS_eq : S = S'.map ⟨Fin.succ, Fin.succ_injective M⟩ := by
        ext x
        refine Fin.cases ?_ (fun j ↦ ?_) x
        · simp [h0]
        · simp [hmemS']
      have hinter : (⋂ k ∈ S, slabSample rate Δ k.val ⁻¹' E k) =
          sampleRestart rate (Δ 0) ⁻¹' B := by
        rw [hS_eq, hpreB]
        ext ω; simp
      rw [hinter,
        (measurePreserving_sampleRestart rate (Δ 0)).measure_preimage hB_meas.nullMeasurableSet,
        hS_eq, Finset.prod_map, ← hprod_tail]
      rfl

end DeterministicRestart

/-! ### Pathwise restart identities, slabs, and a.s. finiteness on bounded-degree graphs -/

section PathwiseRestart

/-- A single clock stream `w : ℕ → ℝ` is almost surely nonexplosive under `poissonStreamMeasure`.
-/
theorem ae_tendsto_arrival_streamCoord_atTop :
    ∀ᵐ w ∂poissonStreamMeasure, Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop :=
  ae_tendsto_arrival_atTop_of_expMeasure iIndepFun_streamCoord hasLaw_streamCoord

/-- Almost surely under `contactGraphicalMeasure V` (for countable `V`), every clock stream is
nonexplosive. -/
theorem ae_nonexplosive_contactGraphicalMeasure {V : Type*} [Countable V] :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ i : ContactStreamIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hmp := measurePreserving_eval_infinitePi
    (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) i
  exact hmp.quasiMeasurePreserving.ae ae_tendsto_arrival_streamCoord_atTop

/-- Almost surely under `contactGraphicalMeasure V` (for countable `V`), no recovery or active
arrow arrives at a fixed time `s : ℝ`. -/
theorem ae_noArrival_at_contactGraphicalMeasure {V : Type*} [Countable V]
    {rate : ℝ} (hrate : 0 < rate) (s : ℝ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      (∀ (u : V) (n : ℕ), recoveryArrival u n ω ≠ s) ∧
      (∀ (u v : V) (n : ℕ), streamArrival rate n (ω (.inr (u, v))) ≠ s) := by
  have hrec : ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ (u : V) (n : ℕ), recoveryArrival u n ω ≠ s :=
    ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun n ↦ by
      have hmp := measurePreserving_eval_infinitePi
        (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) (.inl u)
      have hmeas : MeasurableSet {w : ℕ → ℝ | streamArrival 1 n w = s} :=
        (measurable_streamArrival 1 n) (measurableSet_singleton s)
      rw [ae_iff, show {ω : ContactGraphicalSample V | ¬ recoveryArrival u n ω ≠ s} =
          (fun ω ↦ ω (.inl u)) ⁻¹' {w | streamArrival 1 n w = s} from by
            ext ω; simp [recoveryArrival_def],
        contactGraphicalMeasure_def, hmp.measure_preimage hmeas.nullMeasurableSet]
      exact poissonStreamMeasure_streamArrival_eq_zero one_pos n s
  have harr : ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ (u v : V) (n : ℕ), streamArrival rate n (ω (.inr (u, v))) ≠ s :=
    ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ ae_all_iff.mpr fun n ↦ by
      have hmp := measurePreserving_eval_infinitePi
        (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) (.inr (u, v))
      have hmeas : MeasurableSet {w : ℕ → ℝ | streamArrival rate n w = s} :=
        (measurable_streamArrival rate n) (measurableSet_singleton s)
      rw [ae_iff, show {ω : ContactGraphicalSample V |
          ¬ streamArrival rate n (ω (.inr (u, v))) ≠ s} =
          (fun ω ↦ ω (.inr (u, v))) ⁻¹' {w | streamArrival rate n w = s} from by ext ω; simp,
        contactGraphicalMeasure_def, hmp.measure_preimage hmeas.nullMeasurableSet]
      exact poissonStreamMeasure_streamArrival_eq_zero hrate n s
  exact hrec.and harr

private lemma exists_streamArrival_streamBefore_iff {r s τ : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hτ : τ ≤ s) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    (∃ n : ℕ, streamArrival r n (streamBefore (r * s).toNNReal w) = τ) ↔
      (∃ n : ℕ, streamArrival r n w = τ) := by
  let t : ℝ≥0 := (r * s).toNNReal
  have ht_coe : (t : ℝ) = r * s := Real.coe_toNNReal (r * s) (mul_nonneg hr.le hs)
  let N := renewalCountNat streamCoord t w
  have hpart_lt (n : ℕ) (hn : n < N) :
      streamPartialSum (n + 1) (streamBefore t w) = streamPartialSum (n + 1) w := by
    rw [streamPartialSum_eq_sum, streamPartialSum_eq_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := lt_of_lt_of_le (Finset.mem_range.mp hk) hn
    simp [streamBefore_apply, N, hkN, streamCoord_apply, Real.coe_toNNReal']
  have hpart_ge (n : ℕ) (hn : N ≤ n) :
      (t : ℝ) + 1 ≤ streamPartialSum (n + 1) (streamBefore t w) := by
    rw [streamPartialSum_eq_sum]
    have hmem : N ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle : max (streamBefore t w N) 0 ≤
        ∑ k ∈ Finset.range (n + 1), max (streamBefore t w k) 0 :=
      Finset.single_le_sum (fun _ _ ↦ le_max_right _ 0) hmem
    have hval : streamBefore t w N = (t : ℝ) + 1 := by simp [streamBefore_apply, N]
    rw [hval] at hle
    exact (le_max_left _ _).trans hle
  constructor
  · rintro ⟨n, hn⟩
    rw [streamArrival_def, ite_eq_left hr, div_eq_iff hr.ne'] at hn
    by_cases hlt : n < N
    · refine ⟨n, ?_⟩
      rw [streamArrival_def, ite_eq_left hr, div_eq_iff hr.ne', ← hpart_lt n hlt]
      exact hn
    · have hge := hpart_ge n (not_lt.mp hlt)
      have hτr : τ * r ≤ r * s := by nlinarith
      linarith [ht_coe]
  · rintro ⟨n, hn⟩
    rw [streamArrival_def, ite_eq_left hr, div_eq_iff hr.ne'] at hn
    have hle : arrival streamCoord (n + 1) w ≤ t := by
      have : (arrival streamCoord (n + 1) w : ℝ) ≤ (t : ℝ) := by
        rw [coe_arrival_streamCoord, ht_coe, hn]; nlinarith
      exact_mod_cast this
    have hnN : n < N := Nat.lt_of_succ_le ((le_renewalCountNat_iff hlim).mpr hle)
    refine ⟨n, ?_⟩
    rw [streamArrival_def, ite_eq_left hr, div_eq_iff hr.ne', hpart_lt n hnN]
    exact hn

private lemma exists_streamArrival_streamRestart_iff {r s τ : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hτ : 0 ≤ τ) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop)
    (hno : ∀ n : ℕ, streamArrival r n w ≠ s) :
    (∃ n : ℕ, streamArrival r n (streamRestart (r * s).toNNReal w) = τ) ↔
      (∃ m : ℕ, streamArrival r m w = s + τ) := by
  let t : ℝ≥0 := (r * s).toNNReal
  have ht_coe : (t : ℝ) = r * s := Real.coe_toNNReal (r * s) (mul_nonneg hr.le hs)
  let N := renewalCountNat streamCoord t w
  have hpart (n : ℕ) : streamPartialSum (n + 1) (streamRestart t w) =
      (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ) := by
    rw [streamPartialSum_eq_sum]
    simp only [arrival_def, NNReal.coe_sum, streamRestart_apply]
    exact Finset.sum_congr rfl fun k _ ↦ max_eq_left (NNReal.coe_nonneg _)
  have hshift (n : ℕ) :
      s + streamArrival r n (streamRestart t w) = streamArrival r (N + n) w := by
    rw [streamArrival_def, ite_eq_left hr, streamArrival_def, ite_eq_left hr, hpart]
    have hadd := congrArg NNReal.toReal (add_arrival_renewalRestart hlim t n)
    simp only [NNReal.coe_add, ht_coe, coe_arrival_streamCoord] at hadd
    rw [show s + (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ) / r =
        (r * s + (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ)) / r by field_simp,
      hadd]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨N + n, by rw [← hshift n, hn]⟩
  · rintro ⟨m, hm⟩
    have hm_ge : N ≤ m := by
      by_contra hlt
      have hmle : m + 1 ≤ N := not_le.mp hlt
      have harr_le : arrival streamCoord (m + 1) w ≤ t :=
        (le_renewalCountNat_iff hlim).mp hmle
      have h1 : streamArrival r m w ≤ s := by
        rw [streamArrival_def, ite_eq_left hr, div_le_iff₀ hr, ← coe_arrival_streamCoord]
        have : (arrival streamCoord (m + 1) w : ℝ) ≤ (t : ℝ) := by exact_mod_cast harr_le
        linarith [ht_coe]
      have h2 : s ≤ streamArrival r m w := by linarith
      exact hno m (le_antisymm h1 h2)
    refine ⟨m - N, ?_⟩
    have hEq := hshift (m - N)
    rw [Nat.add_sub_of_le hm_ge, hm] at hEq
    linarith

/-- On a nonexplosive sample, open paths within `[0, s]` agree in `ω` and `sampleBefore rate s ω`.
-/
theorem hasOpenPath_sampleBefore_iff {V : Type*} {G : SimpleGraph V} {rate s a b : ℝ}
    (hr : 0 < rate) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : b ≤ s) {u v : V}
    {ω : ContactGraphicalSample V}
    (hlim : ∀ i : ContactStreamIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop) :
    (canonicalHarrisEnv rate (sampleBefore rate s ω)).HasOpenPath G rate a u b v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath G rate a u b v := by
  have hrec (x : V) (τ : ℝ) (hτ : τ ≤ s) :
      τ ∈ (canonicalHarrisEnv rate (sampleBefore rate s ω)).recoveries x ↔
        τ ∈ (canonicalHarrisEnv rate ω).recoveries x := by
    simp only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, sampleBefore_inl]
    simpa only [one_mul] using
      exists_streamArrival_streamBefore_iff one_pos hs hτ (hlim (.inl x))
  have hfree_iff (x : V) (t₁ t₂ : ℝ) (ht₂ : t₂ ≤ s) :
      (canonicalHarrisEnv rate (sampleBefore rate s ω)).IsRecoveryFree x t₁ t₂ ↔
        (canonicalHarrisEnv rate ω).IsRecoveryFree x t₁ t₂ := by
    simp only [HarrisEnv.isRecoveryFree_iff]
    exact ⟨fun h τ hτ hm ↦ h τ hτ ((hrec x τ (hτ.2.trans ht₂)).mpr hm),
      fun h τ hτ hm ↦ h τ hτ ((hrec x τ (hτ.2.trans ht₂)).mp hm)⟩
  have harr_iff (x y : V) (τ : ℝ) (hτ : τ ≤ s) :
      (canonicalHarrisEnv rate (sampleBefore rate s ω)).HasActiveArrow G rate x y τ ↔
        (canonicalHarrisEnv rate ω).HasActiveArrow G rate x y τ := by
    simp only [hasActiveArrow_canonicalHarrisEnv_iff, sampleBefore_inr]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_streamArrival_streamBefore_iff hr hs hτ (hlim (.inr (x, y)))
  constructor
  · intro hp
    induction hp with
    | @residence t₁ t₂ x h12 hf =>
      exact .residence h12 ((hfree_iff x t₁ t₂ hb).mp hf)
    | @arrowStep t₁ τ t₂ x y z h1τ hτ2 hf harr hrest ih =>
      exact .arrowStep h1τ hτ2 ((hfree_iff x t₁ τ (hτ2.trans hb)).mp hf)
        ((harr_iff x y τ (hτ2.trans hb)).mp harr) (ih (ha.trans h1τ) hb)
  · intro hp
    induction hp with
    | @residence t₁ t₂ x h12 hf =>
      exact .residence h12 ((hfree_iff x t₁ t₂ hb).mpr hf)
    | @arrowStep t₁ τ t₂ x y z h1τ hτ2 hf harr hrest ih =>
      exact .arrowStep h1τ hτ2 ((hfree_iff x t₁ τ (hτ2.trans hb)).mpr hf)
        ((harr_iff x y τ (hτ2.trans hb)).mpr harr) (ih (ha.trans h1τ) hb)

/-- On a nonexplosive sample with no arrival at `s`, open paths on `[a, b]` (`0 ≤ a`) in
`sampleRestart rate s ω` correspond exactly to open paths on `[s + a, s + b]` in `ω`. -/
theorem hasOpenPath_sampleRestart_iff {V : Type*} {G : SimpleGraph V} {rate s a b : ℝ}
    (hr : 0 < rate) (hs : 0 ≤ s) (ha : 0 ≤ a) {u v : V}
    {ω : ContactGraphicalSample V}
    (hlim : ∀ i : ContactStreamIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop)
    (hno_rec : ∀ (x : V) (n : ℕ), recoveryArrival x n ω ≠ s)
    (hno_arr : ∀ (x y : V) (n : ℕ), streamArrival rate n (ω (.inr (x, y))) ≠ s) :
    (canonicalHarrisEnv rate (sampleRestart rate s ω)).HasOpenPath G rate a u b v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath G rate (s + a) u (s + b) v := by
  have hrec (x : V) (τ : ℝ) (hτ : 0 ≤ τ) :
      τ ∈ (canonicalHarrisEnv rate (sampleRestart rate s ω)).recoveries x ↔
        s + τ ∈ (canonicalHarrisEnv rate ω).recoveries x := by
    simp only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, sampleRestart_inl]
    simpa only [one_mul] using
      exists_streamArrival_streamRestart_iff one_pos hs hτ (hlim (.inl x)) (hno_rec x)
  have hfree_iff (x : V) (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) :
      (canonicalHarrisEnv rate (sampleRestart rate s ω)).IsRecoveryFree x t₁ t₂ ↔
        (canonicalHarrisEnv rate ω).IsRecoveryFree x (s + t₁) (s + t₂) := by
    simp only [HarrisEnv.isRecoveryFree_iff, Set.mem_Icc]
    constructor
    · intro h τ ⟨h1, h2⟩ hmem
      have hτ0 : 0 ≤ τ - s := by linarith
      have hmem' : τ - s ∈ (canonicalHarrisEnv rate (sampleRestart rate s ω)).recoveries x :=
        (hrec x (τ - s) hτ0).mpr (by simpa [add_sub_cancel] using hmem)
      exact h (τ - s) ⟨by linarith, by linarith⟩ hmem'
    · intro h τ ⟨h1, h2⟩ hmem
      exact h (s + τ) ⟨by linarith, by linarith⟩ ((hrec x τ (ht₁.trans h1)).mp hmem)
  have harr_iff (x y : V) (τ : ℝ) (hτ : 0 ≤ τ) :
      (canonicalHarrisEnv rate (sampleRestart rate s ω)).HasActiveArrow G rate x y τ ↔
        (canonicalHarrisEnv rate ω).HasActiveArrow G rate x y (s + τ) := by
    simp only [hasActiveArrow_canonicalHarrisEnv_iff, sampleRestart_inr]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_streamArrival_streamRestart_iff hr hs hτ (hlim (.inr (x, y))) (hno_arr x y)
  constructor
  · intro hp
    induction hp with
    | @residence t₁ t₂ x h12 hf =>
      exact .residence (add_le_add le_rfl h12) ((hfree_iff x t₁ t₂ ha).mp hf)
    | @arrowStep t₁ τ t₂ x y z h1τ hτ2 hf harr hrest ih =>
      exact .arrowStep (add_le_add le_rfl h1τ) (add_le_add le_rfl hτ2)
        ((hfree_iff x t₁ τ ha).mp hf) ((harr_iff x y τ (ha.trans h1τ)).mp harr) (ih (ha.trans h1τ))
  · rw [← HarrisEnv.hasOpenPath_timeShift_iff]
    intro hp
    induction hp with
    | @residence t₁ t₂ x h12 hf =>
      rw [HarrisEnv.isRecoveryFree_timeShift_iff] at hf
      exact .residence h12 ((hfree_iff x t₁ t₂ ha).mpr hf)
    | @arrowStep t₁ τ t₂ x y z h1τ hτ2 hf harr hrest ih =>
      rw [HarrisEnv.isRecoveryFree_timeShift_iff] at hf
      rw [HarrisEnv.hasActiveArrow_timeShift_iff] at harr
      exact .arrowStep h1τ hτ2 ((hfree_iff x t₁ τ ha).mpr hf)
        ((harr_iff x y τ (ha.trans h1τ)).mpr harr) (ih (ha.trans h1τ))

/-- Almost surely, `infectedSet` at time `t ∈ [0, s]` agrees in `ω` and `sampleBefore rate s ω`. -/
theorem ae_infectedSet_sampleBefore {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate s t : ℝ} (hr : 0 < rate) (ht0 : 0 ≤ t) (hts : t ≤ s) (A : Set V) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      (canonicalHarrisEnv rate (sampleBefore rate s ω)).infectedSet G rate A t =
        (canonicalHarrisEnv rate ω).infectedSet G rate A t := by
  filter_upwards [ae_nonexplosive_contactGraphicalMeasure] with ω hlim
  ext x
  exact exists_congr fun u ↦ and_congr_right fun _ ↦
    hasOpenPath_sampleBefore_iff hr (ht0.trans hts) le_rfl hts hlim

/-- Almost surely, `infectedSet` satisfies the Markov composition identity at time `s + t`. -/
theorem ae_infectedSet_add_eq_sampleRestart {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate s t : ℝ} (hr : 0 < rate) (hs : 0 ≤ s) (ht : 0 ≤ t) (A : Set V) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      (canonicalHarrisEnv rate ω).infectedSet G rate A (s + t) =
        (canonicalHarrisEnv rate (sampleRestart rate s ω)).infectedSet G rate
          ((canonicalHarrisEnv rate ω).infectedSet G rate A s) t := by
  filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
    ae_noArrival_at_contactGraphicalMeasure hr s] with ω hlim ⟨hno_rec, hno_arr⟩
  rw [HarrisEnv.infectedSet_eq_infectedSet_timeShift hs (le_add_of_nonneg_right ht)]
  ext x
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
    rw [HarrisEnv.hasOpenPath_timeShift_iff, add_sub_cancel_left,
      ← hasOpenPath_sampleRestart_iff hr hs le_rfl hlim hno_rec hno_arr]

/-- Almost surely, `globalSurvivalEvent` at `A` splits at deterministic time `s ≥ 0`. -/
theorem ae_mem_globalSurvivalEvent_iff_sampleRestart {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate s : ℝ} (hr : 0 < rate) (hs : 0 ≤ s) (A : Set V) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ω ∈ globalSurvivalEvent G rate A ↔
        sampleRestart rate s ω ∈ globalSurvivalEvent G rate
          ((canonicalHarrisEnv rate ω).infectedSet G rate A s) := by
  filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
    ae_noArrival_at_contactGraphicalMeasure hr s] with ω hlim ⟨hno_rec, hno_arr⟩
  have hshift (t : ℝ) (ht : 0 ≤ t) :
      (canonicalHarrisEnv rate ω).infectedSet G rate A (s + t) =
        (canonicalHarrisEnv rate (sampleRestart rate s ω)).infectedSet G rate
          ((canonicalHarrisEnv rate ω).infectedSet G rate A s) t := by
    rw [HarrisEnv.infectedSet_eq_infectedSet_timeShift hs (le_add_of_nonneg_right ht)]
    ext x
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
      rw [HarrisEnv.hasOpenPath_timeShift_iff, add_sub_cancel_left,
        ← hasOpenPath_sampleRestart_iff hr hs le_rfl hlim hno_rec hno_arr]
  constructor
  · intro h t ht
    rw [← hshift t ht]
    exact h (s + t) (add_nonneg hs ht)
  · intro h t ht
    by_cases hts : t ≤ s
    · obtain ⟨v, hv⟩ := h 0 le_rfl
      rw [← hshift 0 le_rfl, add_zero] at hv
      obtain ⟨u, huA, hp⟩ := hv
      obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht hts).mp hp
      exact ⟨w, u, huA, hpw⟩
    · have ht' : 0 ≤ t - s := by linarith
      have := h (t - s) ht'
      rwa [← hshift (t - s) ht', add_sub_cancel] at this

/-- Almost surely, `localSurvivalEvent` splits at deterministic time `s ≥ 0`. -/
theorem ae_mem_localSurvivalEvent_iff_sampleRestart {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate s : ℝ} (hr : 0 < rate) (hs : 0 ≤ s) (A : Set V) (x : V) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ω ∈ localSurvivalEvent G rate A x ↔
        sampleRestart rate s ω ∈ localSurvivalEvent G rate
          ((canonicalHarrisEnv rate ω).infectedSet G rate A s) x := by
  filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
    ae_noArrival_at_contactGraphicalMeasure hr s] with ω hlim ⟨hno_rec, hno_arr⟩
  have hshift (t : ℝ) (ht : 0 ≤ t) :
      (canonicalHarrisEnv rate ω).infectedSet G rate A (s + t) =
        (canonicalHarrisEnv rate (sampleRestart rate s ω)).infectedSet G rate
          ((canonicalHarrisEnv rate ω).infectedSet G rate A s) t := by
    rw [HarrisEnv.infectedSet_eq_infectedSet_timeShift hs (le_add_of_nonneg_right ht)]
    ext y
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
      rw [HarrisEnv.hasOpenPath_timeShift_iff, add_sub_cancel_left,
        ← hasOpenPath_sampleRestart_iff hr hs le_rfl hlim hno_rec hno_arr]
  constructor
  · intro h T
    obtain ⟨t, ht, hmem⟩ := h (max (s + T) s)
    have hts : s < t := lt_of_le_of_lt (le_max_right _ _) ht
    have hT' : T < t - s := by linarith [le_max_left (s + T) s]
    refine ⟨t - s, hT', ?_⟩
    rw [← hshift (t - s) (by linarith), add_sub_cancel]
    exact hmem
  · intro h T
    obtain ⟨t, ht, hmem⟩ := h (max (T - s) 0)
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht.le
    refine ⟨s + t, by linarith [le_max_left (T - s) 0], ?_⟩
    rw [hshift t ht0]
    exact hmem

/-- Almost surely, open paths in `slabSample rate Δ k ω` on `[a, b] ⊆ [0, Δ k]` correspond to
open paths in `ω` on `[∑_{j < k} Δ j + a, ∑_{j < k} Δ j + b]`. -/
theorem ae_slabSample_hasOpenPath_iff {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate : ℝ} (hr : 0 < rate) {Δ : ℕ → ℝ} (hΔ : ∀ k, 0 ≤ Δ k) (k : ℕ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ (a b : ℝ) (u v : V), 0 ≤ a → b ≤ Δ k →
        ((canonicalHarrisEnv rate (slabSample rate Δ k ω)).HasOpenPath G rate a u b v ↔
          (canonicalHarrisEnv rate ω).HasOpenPath G rate
            ((∑ j ∈ Finset.range k, Δ j) + a) u ((∑ j ∈ Finset.range k, Δ j) + b) v) := by
  have hiter : ∀ m : ℕ, ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ (a b : ℝ) (u v : V), 0 ≤ a →
        ((canonicalHarrisEnv rate (iterRestart rate Δ m ω)).HasOpenPath G rate a u b v ↔
          (canonicalHarrisEnv rate ω).HasOpenPath G rate
            ((∑ j ∈ Finset.range m, Δ j) + a) u ((∑ j ∈ Finset.range m, Δ j) + b) v) := by
    intro m
    induction m with
    | zero =>
      exact ae_of_all _ fun ω a b u v _ ↦ by simp
    | succ m ih =>
      have hmp := measurePreserving_iterRestart (V := V) rate Δ m
      have hlim_m : ∀ᵐ ω ∂(contactGraphicalMeasure V),
          ∀ i : ContactStreamIndex V,
            Tendsto (fun n ↦ arrival streamCoord n (iterRestart rate Δ m ω i)) atTop atTop :=
        hmp.quasiMeasurePreserving.ae ae_nonexplosive_contactGraphicalMeasure
      have hno_m : ∀ᵐ ω ∂(contactGraphicalMeasure V),
          (∀ (x : V) (n : ℕ), recoveryArrival x n (iterRestart rate Δ m ω) ≠ Δ m) ∧
          (∀ (x y : V) (n : ℕ),
            streamArrival rate n (iterRestart rate Δ m ω (.inr (x, y))) ≠ Δ m) :=
        hmp.quasiMeasurePreserving.ae (ae_noArrival_at_contactGraphicalMeasure hr (Δ m))
      filter_upwards [ih, hlim_m, hno_m] with ω hω hlim ⟨hno_rec, hno_arr⟩ a b u v ha
      rw [iterRestart_succ, hasOpenPath_sampleRestart_iff hr (hΔ m) ha hlim hno_rec hno_arr,
        hω (Δ m + a) (Δ m + b) u v (add_nonneg (hΔ m) ha), Finset.sum_range_succ,
        add_assoc, add_assoc]
  have hlim_k : ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ i : ContactStreamIndex V,
        Tendsto (fun n ↦ arrival streamCoord n (iterRestart rate Δ k ω i)) atTop atTop :=
    (measurePreserving_iterRestart (V := V) rate Δ k).quasiMeasurePreserving.ae
      ae_nonexplosive_contactGraphicalMeasure
  filter_upwards [hiter k, hlim_k] with ω hω hlim a b u v ha hb
  rw [slabSample_apply, hasOpenPath_sampleBefore_iff hr (hΔ k) ha hb hlim, hω a b u v ha]

/-- Expected infected mass bound on any locally finite countable graph with degrees bounded by `Δ`:
`∑'_x P(x ∈ ξ_t^A) ≤ |A| * exp (-(1 - max rate 0 * Δ) * t)`. -/
theorem tsum_prob_mem_infectedSet_le {V : Type*} [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (rate : ℝ) {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {t : ℝ} (ht : 0 ≤ t) (A : Finset V) :
    ∑' x : V, (contactGraphicalMeasure V)
        {ω | x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) t} ≤
      ENNReal.ofReal ((A.card : ℝ) * Real.exp (-(1 - max rate 0 * (Δ : ℝ)) * t)) := by
  classical
  have hbound_fin (F : Finset V) :
      ∑ x ∈ F, (contactGraphicalMeasure V)
          {ω | x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) t} ≤
        ENNReal.ofReal ((A.card : ℝ) * Real.exp (-(1 - max rate 0 * (Δ : ℝ)) * t)) := by
    obtain ⟨U, hU⟩ : ∃ U : ℕ → Finset V, Monotone U ∧ ∀ v : V, ∃ n, v ∈ U n := by
      let e := Encodable.ofCountable V
      refine ⟨fun n ↦ (Finset.range (n + 1)).biUnion fun k ↦ (e.decode k).toFinset, ?_,
        fun v ↦ ⟨e.encode v, ?_⟩⟩
      · intro m n hmn v hv
        rw [Finset.mem_biUnion] at hv ⊢
        obtain ⟨k, hk, hvk⟩ := hv
        exact ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk)
          (Nat.add_le_add_right hmn 1)), hvk⟩
      · rw [Finset.mem_biUnion]
        exact ⟨e.encode v, Finset.mem_range.mpr (Nat.lt_succ_self _), by simp⟩
    let W (n : ℕ) : Finset V := A ∪ F ∪ U n
    have hW_mono : Monotone W := fun m n hmn ↦ Finset.union_subset_union_right (hU.1 hmn)
    have hW_cov (v : V) : ∃ n, v ∈ W n := by
      obtain ⟨n, hn⟩ := hU.2 v
      exact ⟨n, Finset.mem_union_right _ hn⟩
    let An (n : ℕ) : Finset (W n : Set V) :=
      A.attach.image fun a ↦ ⟨a.val, Finset.mem_union_left _ (Finset.mem_union_left _ a.property)⟩
    let E (n : ℕ) (x : V) : Set (ContactGraphicalSample V) :=
      {ω | ∃ hx : x ∈ W n,
        (⟨x, hx⟩ : ↥(W n : Set V)) ∈ (canonicalHarrisEnv rate
          (comapGraphicalSample (Subtype.val : ↥(W n : Set V) → V) ω)).infectedSet
          (G.induce (W n : Set V)) rate (An n : Set (W n : Set V)) t}
    have hE_mono (x : V) : Monotone (fun n ↦ E n x) := by
      intro m n hmn ω ⟨hx, u, hu, hp⟩
      refine ⟨hW_mono hmn hx, ⟨u.val, hW_mono hmn u.property⟩, ?_, ?_⟩
      · simp only [An, Finset.coe_image, Finset.coe_attach, Set.mem_image, Set.mem_univ, true_and,
          Subtype.exists] at hu ⊢
        obtain ⟨a, ha, heq⟩ := hu
        have hv : a = u.val := congrArg Subtype.val heq
        exact ⟨a, ha, Subtype.ext hv⟩
      · let f : G.induce (W m : Set V) →g G.induce (W n : Set V) :=
          ⟨fun z ↦ ⟨z.val, hW_mono hmn z.property⟩, fun h ↦ h⟩
        rw [canonicalHarrisEnv_comapGraphicalSample] at hp ⊢
        exact HarrisEnv.HasOpenPath.map_hom
          (ω := HarrisEnv.comap (Subtype.val : ↥(W n : Set V) → V) (canonicalHarrisEnv rate ω))
          f hp
    have hE_union (x : V) :
        {ω | x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) t} =
          ⋃ n, E n x := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨u, huA, hp⟩
        have hlift : ∀ {t₁ t₂ : ℝ} {u₁ v₁ : V}
            (_ : (canonicalHarrisEnv rate ω).HasOpenPath G rate t₁ u₁ t₂ v₁),
            ∃ n, ∃ hu₁ : u₁ ∈ W n, ∃ hv₁ : v₁ ∈ W n,
              (canonicalHarrisEnv rate
                (comapGraphicalSample (Subtype.val : ↥(W n : Set V) → V) ω)).HasOpenPath
                (G.induce (W n : Set V)) rate t₁ ⟨u₁, hu₁⟩ t₂ ⟨v₁, hv₁⟩ := by
          intro t₁ t₂ u₁ v₁ p
          induction p with
          | @residence t₁ t₂ z h12 hf =>
            obtain ⟨n, hn⟩ := hW_cov z
            refine ⟨n, hn, hn, .residence h12 ?_⟩
            rw [canonicalHarrisEnv_comapGraphicalSample]
            exact hf
          | @arrowStep t₁ τ t₂ x₁ y₁ z₁ h1τ hτ2 hf harr hrest ih =>
            obtain ⟨n₁, hn₁⟩ := hW_cov x₁
            obtain ⟨n₂, hy₂, hz₂, hp₂⟩ := ih
            let n := max n₁ n₂
            have hx' : x₁ ∈ W n := hW_mono (le_max_left _ _) hn₁
            have hy' : y₁ ∈ W n := hW_mono (le_max_right _ _) hy₂
            have hz' : z₁ ∈ W n := hW_mono (le_max_right _ _) hz₂
            let f : G.induce (W n₂ : Set V) →g G.induce (W n : Set V) :=
              ⟨fun q ↦ ⟨q.val, hW_mono (le_max_right _ _) q.property⟩, fun h ↦ h⟩
            refine ⟨n, hx', hz', .arrowStep (w := ⟨y₁, hy'⟩) h1τ hτ2 ?_ ?_ ?_⟩
            · rw [canonicalHarrisEnv_comapGraphicalSample]; exact hf
            · rw [canonicalHarrisEnv_comapGraphicalSample]
              exact harr
            · rw [canonicalHarrisEnv_comapGraphicalSample] at hp₂ ⊢
              exact HarrisEnv.HasOpenPath.map_hom
                (ω := HarrisEnv.comap (Subtype.val : ↥(W n : Set V) → V)
                  (canonicalHarrisEnv rate ω))
                f hp₂
        obtain ⟨n, huW, hxW, hp'⟩ := hlift hp
        refine ⟨n, hxW, ⟨u, huW⟩, ?_, hp'⟩
        simp only [An, Finset.coe_image, Finset.coe_attach, Set.mem_image, Set.mem_univ, true_and,
          Subtype.exists]
        exact ⟨u, huA, rfl⟩
      · rintro ⟨n, _, u, hu, hp⟩
        simp only [An, Finset.coe_image, Finset.coe_attach, Set.mem_image, Set.mem_univ, true_and,
          Subtype.exists] at hu
        obtain ⟨a, ha, rfl⟩ := hu
        rw [canonicalHarrisEnv_comapGraphicalSample] at hp
        exact ⟨a, ha, hp.map_hom (SimpleGraph.Hom.comap Subtype.val G)⟩
    have hE_sum_le (n : ℕ) :
        ∑ x ∈ F, (contactGraphicalMeasure V) (E n x) ≤
          ENNReal.ofReal ((A.card : ℝ) * Real.exp (-(1 - max rate 0 * (Δ : ℝ)) * t)) := by
      let H := G.induce (W n : Set V)
      have hAn_card : (An n).card = A.card := by
        have hinj : Function.Injective (fun a : {x // x ∈ A} ↦
            (⟨a.val, Finset.mem_union_left _
                (Finset.mem_union_left _ a.property)⟩ : ↥(W n : Set V))) :=
          fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ↥(W n : Set V) → V) h)
        dsimp only [An]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      have hdegH : ∀ v : ↥(W n : Set V), (H.neighborSet v).ncard ≤ Δ := fun v ↦ by
        let ιn : ↥(W n : Set V) → V := Subtype.val
        have hsub : ιn '' H.neighborSet v ⊆ G.neighborSet v.val := by
          rintro _ ⟨w, hw, rfl⟩; exact hw
        have hfinG : (G.neighborSet v.val).Finite := by
          rw [← G.coe_neighborFinset v.val]; exact (G.neighborFinset v.val).finite_toSet
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        calc (ιn '' H.neighborSet v).ncard ≤ (G.neighborSet v.val).ncard :=
              Set.ncard_le_ncard hsub hfinG
          _ = G.degree v.val := by
              rw [← G.card_neighborFinset_eq_degree, ← G.coe_neighborFinset v.val,
                Set.ncard_coe_finset]
          _ ≤ Δ := hdeg v.val
      have hsem := contactSemigroup_infectedMassObs_le H rate hdegH ht (An n)
      rw [hAn_card] at hsem
      have hint := integral_canonicalHarrisEnv_eq_contactSemigroup H rate infectedMassObs (An n) ht
      have hreal_sum :
          ∑ x ∈ F, (contactGraphicalMeasure V).real (E n x) ≤
            contactSemigroup H rate t infectedMassObs (An n) := by
        rw [← hint]
        have hterm (x : V) (hxF : x ∈ F) :
            (contactGraphicalMeasure V).real (E n x) =
              (contactGraphicalMeasure (W n : Set V)).real
                {ω' | ⟨x, Finset.mem_union_left _ (Finset.mem_union_right _ hxF)⟩ ∈
                  (canonicalHarrisEnv rate ω').infectedSet H rate
                    (An n : Set (W n : Set V)) t} := by
          have hxW : x ∈ W n := Finset.mem_union_left _ (Finset.mem_union_right _ hxF)
          let Sx := {ω' : ContactGraphicalSample (W n : Set V) |
            ⟨x, hxW⟩ ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
              (An n : Set (W n : Set V)) t}
          have hpre : E n x = comapGraphicalSample (Subtype.val : ↥(W n : Set V) → V) ⁻¹' Sx := by
            ext ω; simp [E, Sx, hxW, H]
          have hSx_meas : MeasurableSet Sx :=
            measurableSet_mem_infectedSet H rate (An n : Set (W n : Set V)) ⟨x, hxW⟩
              (ft := fun _ ↦ t) measurable_const
          rw [hpre, measureReal_def, measureReal_def,
            (measurePreserving_comapGraphicalSample
              (Subtype.val_injective (p := (· ∈ (W n : Set V))))).measure_preimage
              hSx_meas.nullMeasurableSet]
        let Fn : Finset (W n : Set V) :=
          F.attach.image fun x ↦ ⟨x.val, Finset.mem_union_left _
              (Finset.mem_union_right _ x.property)⟩
        have hsum_eq :
            ∑ x ∈ F, (contactGraphicalMeasure V).real (E n x) =
              ∑ z ∈ Fn, (contactGraphicalMeasure (W n : Set V)).real
                {ω' | z ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                  (An n : Set (W n : Set V)) t} := by
          have hinj : Function.Injective (fun x : {v // v ∈ F} ↦
              (⟨x.val, Finset.mem_union_left _
                  (Finset.mem_union_right _ x.property)⟩ : ↥(W n : Set V))) :=
            fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ↥(W n : Set V) → V) h)
          rw [← Finset.sum_attach F, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
          exact Finset.sum_congr rfl fun x _ ↦ hterm x.val x.property
        have hsum_le_univ :
            ∑ z ∈ Fn, (contactGraphicalMeasure (W n : Set V)).real
                {ω' | z ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                  (An n : Set (W n : Set V)) t} ≤
              ∑ z : (W n : Set V), (contactGraphicalMeasure (W n : Set V)).real
                {ω' | z ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                  (An n : Set (W n : Set V)) t} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
        have huniv_eq :
            ∑ z : (W n : Set V), (contactGraphicalMeasure (W n : Set V)).real
                {ω' | z ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                  (An n : Set (W n : Set V)) t} =
              ∫ ω', infectedMassObs (Finset.univ.filter fun v ↦
                @decide (v ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                  (An n : Set (W n : Set V)) t) (Classical.propDecidable _))
                ∂(contactGraphicalMeasure (W n : Set V)) := by
          have hmeas_z (z : (W n : Set V)) : MeasurableSet
              {ω' : ContactGraphicalSample (W n : Set V) |
                z ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                  (An n : Set (W n : Set V)) t} :=
            measurableSet_mem_infectedSet H rate (An n : Set (W n : Set V)) z
              (ft := fun _ ↦ t) measurable_const
          have hind (z : (W n : Set V)) :
              (contactGraphicalMeasure (W n : Set V)).real
                  {ω' | z ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                    (An n : Set (W n : Set V)) t} =
                ∫ ω', Set.indicator
                  {ω' | z ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                    (An n : Set (W n : Set V)) t} (fun _ ↦ (1 : ℝ)) ω'
                  ∂(contactGraphicalMeasure (W n : Set V)) := by
            rw [integral_indicator (hmeas_z z), setIntegral_const, smul_eq_mul, mul_one]
          simp_rw [hind]
          have hfin_int : ∀ s : Finset (W n : Set V),
              Integrable (fun ω' ↦ ∑ z ∈ s, Set.indicator
                  {ω' | z ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                    (An n : Set (W n : Set V)) t} (fun _ ↦ (1 : ℝ)) ω')
                  (contactGraphicalMeasure (W n : Set V)) ∧
              ∑ z ∈ s, ∫ ω', Set.indicator
                  {ω' | z ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                    (An n : Set (W n : Set V)) t} (fun _ ↦ (1 : ℝ)) ω'
                  ∂(contactGraphicalMeasure (W n : Set V)) =
                ∫ ω', ∑ z ∈ s, Set.indicator
                  {ω' | z ∈ (canonicalHarrisEnv rate ω').infectedSet H rate
                    (An n : Set (W n : Set V)) t} (fun _ ↦ (1 : ℝ)) ω'
                  ∂(contactGraphicalMeasure (W n : Set V)) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              exact ⟨by simp, by simp⟩
            | @insert a s ha ih =>
              refine ⟨?_, ?_⟩
              · exact (((integrable_const (1 : ℝ)).indicator (hmeas_z a)).add ih.1).congr
                  (ae_of_all _ fun _ ↦ by simp [Pi.add_apply, Finset.sum_insert ha])
              · simp only [Finset.sum_insert ha]
                rw [ih.2, ← integral_add ((integrable_const (1 : ℝ)).indicator (hmeas_z a)) ih.1]
          rw [(hfin_int Finset.univ).2]
          refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
          dsimp only
          rw [infectedMassObs_apply, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, decide_eq_true_eq,
            Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact (hsum_eq.trans_le (hsum_le_univ.trans_eq huniv_eq))
      have hreal_bd : ∑ x ∈ F, (contactGraphicalMeasure V).real (E n x) ≤
          (A.card : ℝ) * Real.exp (-(1 - max rate 0 * (Δ : ℝ)) * t) := hreal_sum.trans hsem
      have htoReal : (∑ x ∈ F, (contactGraphicalMeasure V) (E n x)).toReal =
          ∑ x ∈ F, (contactGraphicalMeasure V).real (E n x) := by
        rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
        rfl
      rw [← ENNReal.ofReal_toReal (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne,
        htoReal]
      exact ENNReal.ofReal_le_ofReal hreal_bd
    have htend : Tendsto (fun n ↦ ∑ x ∈ F, (contactGraphicalMeasure V) (E n x)) atTop
        (𝓝 (∑ x ∈ F, (contactGraphicalMeasure V)
          {ω | x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) t})) := by
      have hx_tend (x : V) : Tendsto (fun n ↦ (contactGraphicalMeasure V) (E n x)) atTop
          (𝓝 ((contactGraphicalMeasure V)
            {ω | x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) t})) := by
        rw [hE_union x]
        exact tendsto_measure_iUnion_atTop (hE_mono x)
      have hsum_tend : ∀ s : Finset V,
          Tendsto (fun n ↦ ∑ x ∈ s, (contactGraphicalMeasure V) (E n x)) atTop
            (𝓝 (∑ x ∈ s, (contactGraphicalMeasure V)
              {ω | x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) t})) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hx_tend a).add ih
      exact hsum_tend F
    exact le_of_tendsto htend (Eventually.of_forall hE_sum_le)
  rw [tsum_eq_iSup_sum]
  exact iSup_le hbound_fin

/-- On any locally finite countable graph with uniformly bounded vertex degrees, the infected set
at time `t ≥ 0` from a finite initial set `A` is almost surely finite. -/
theorem ae_finite_infectedSet_of_degree_le {V : Type*} [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (rate : ℝ) {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {t : ℝ} (ht : 0 ≤ t) (A : Finset V) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) t).Finite := by
  let f : ContactGraphicalSample V → ℝ≥0∞ := fun ω ↦
    ∑' x : V, ({ω' | x ∈ (canonicalHarrisEnv rate ω').infectedSet G rate (A : Set V) t}).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) ω
  have hmeas_x (x : V) : MeasurableSet
      {ω' : ContactGraphicalSample V |
        x ∈ (canonicalHarrisEnv rate ω').infectedSet G rate (A : Set V) t} :=
    measurableSet_mem_infectedSet G rate (A : Set V) x (ft := fun _ ↦ t) measurable_const
  have hlint : ∫⁻ ω, f ω ∂(contactGraphicalMeasure V) < ⊤ := by
    rw [lintegral_tsum fun x ↦ (measurable_const.indicator (hmeas_x x)).aemeasurable]
    have hterm (x : V) :
        ∫⁻ ω, ({ω' | x ∈ (canonicalHarrisEnv rate ω').infectedSet G rate (A : Set V) t}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ω ∂(contactGraphicalMeasure V) =
          (contactGraphicalMeasure V)
            {ω' | x ∈ (canonicalHarrisEnv rate ω').infectedSet G rate (A : Set V) t} := by
      rw [lintegral_indicator (hmeas_x x), lintegral_const, one_mul, Measure.restrict_apply_univ]
    simp_rw [hterm]
    exact (tsum_prob_mem_infectedSet_le G rate hdeg ht A).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (Measurable.tsum fun x ↦
    measurable_const.indicator (hmeas_x x)).aemeasurable hlint.ne] with ω hω
  by_contra hinf
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hω.ne
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf k
  have hle : (k : ℝ≥0∞) ≤ f ω := by
    calc (k : ℝ≥0∞) = ∑ _x ∈ F, (1 : ℝ≥0∞) := by simp [hFcard]
      _ = ∑ x ∈ F,
            ({ω' | x ∈ (canonicalHarrisEnv rate ω').infectedSet G rate (A : Set V) t}).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) ω := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hmem : ω ∈ {ω' |
              x ∈ (canonicalHarrisEnv rate ω').infectedSet G rate (A : Set V) t} :=
            hFsub hx
          exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ≥0∞))).symm
      _ ≤ f ω := by
          dsimp only [f]
          rw [tsum_eq_iSup_sum]
          exact le_iSup (fun s : Finset V ↦ ∑ x ∈ s,
            ({ω' | x ∈ (canonicalHarrisEnv rate ω').infectedSet G rate (A : Set V) t}).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) ω) F
  exact not_lt_of_ge hle hk

end PathwiseRestart

end ProbabilityTheory
