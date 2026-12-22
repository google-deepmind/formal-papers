module

public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonGraphical
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global and Local Survival Events, Strong Critical Thresholds, and Expected Extinction Time

This module under standard Lean axioms develops the global and local survival events on the
canonical Poisson
graphical space `ProbabilityTheory.ContactGraphicalSample`, the local survival probability
`ProbabilityTheory.contactLocalTheta`, the strong critical infection rate
`ProbabilityTheory.contactStrongCritRate`, and the finite-graph expected extinction time
`ProbabilityTheory.contactExpectedExtinctionTime`.

It establishes measurability and exact equality between graphical global survival probabilities and
the exhaustion survival probability `ProbabilityTheory.contactTheta`, isomorphism transport of
global/local survival events and expected extinction times, nontrivial sample-path witnesses, and
(under standard Lean axioms) base-case and sharpness theorems for the lattice, regular-tree,
Mourrat–Valesin, and
Kuczek–Liggett phase-transition theorems.

## Main declarations

* `ProbabilityTheory.globalSurvivalEvent`, `ProbabilityTheory.localSurvivalEvent`,
  `ProbabilityTheory.contactLocalTheta`, `ProbabilityTheory.contactStrongCritRate`,
  `ProbabilityTheory.contactExpectedExtinctionTime`.
* `ProbabilityTheory.localSurvivalEvent_subset_globalSurvivalEvent`,
  `ProbabilityTheory.preimage_globalSurvivalEvent_comapGraphicalSample_iso`,
  `ProbabilityTheory.preimage_localSurvivalEvent_comapGraphicalSample_iso`,
  `ProbabilityTheory.measurableSet_globalSurvivalEvent`,
  `ProbabilityTheory.measurableSet_localSurvivalEvent`,
  `ProbabilityTheory.contactGraphicalMeasure_real_globalSurvivalEvent_eq_contactTheta`,
  `ProbabilityTheory.contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq`.
* `ProbabilityTheory.contactLocalTheta_le_contactTheta`,
  `ProbabilityTheory.contactLocalTheta_eq_zero_of_finite`,
  `ProbabilityTheory.contactLocalTheta_eq_zero_of_nonpos`,
  `ProbabilityTheory.contactCritRate_le_contactStrongCritRate`,
  `ProbabilityTheory.contactLocalTheta_eq_zero_of_lt_contactStrongCritRate`,
  `ProbabilityTheory.contactStrongCritRate_eq_top_of_finite`,
  `SimpleGraph.Iso.contactStrongCritRate_eq`,
  `ProbabilityTheory.ofReal_lt_contactCritRate_regularTreeGraph_iff`.
* `ProbabilityTheory.contactExpectedExtinctionTime_nonneg`,
  `SimpleGraph.Iso.contactExpectedExtinctionTime_eq`,
  `ProbabilityTheory.contactExpectedExtinctionTime_eq_integral_graphical`,
  `ProbabilityTheory.integrableOn_contactSemigroup_univ_of_mul_lt_one`,
  `ProbabilityTheory.contactExpectedExtinctionTime_le_log_of_mul_lt_one`,
  `ProbabilityTheory.contactExpectedExtinctionTime_eq_one_of_unique`,
  `ProbabilityTheory.not_exists_exp_le_contactExpectedExtinctionTime_pathGraph_of_lt_half`.
* `ProbabilityTheory.exists_mem_localSurvivalEvent`,
  `ProbabilityTheory.exists_not_mem_globalSurvivalEvent`,
  `ProbabilityTheory.contactStrongCritRate_intLatticeGraph_zero`,
  `ProbabilityTheory.contactStrongCritRate_regularTreeGraph_eq_top_of_le_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory SimpleGraph
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Global and local survival events -/

section SurvivalEvents

variable {V W : Type*}

/-- Global survival event $S_{\mathrm{global}}(G, \lambda, A)$ on the canonical Poisson graphical
space: the infected set from $A$ remains nonempty at every time $t \ge 0$. -/
def globalSurvivalEvent (G : SimpleGraph V) (rate : ℝ) (A : Set V) :
    Set (ContactGraphicalSample V) :=
  {ω | ∀ t : ℝ, 0 ≤ t → ((canonicalHarrisEnv rate ω).infectedSet G rate A t).Nonempty}

/-- Definitional set formula for `globalSurvivalEvent G rate A`. -/
theorem globalSurvivalEvent_def (G : SimpleGraph V) (rate : ℝ) (A : Set V) :
    globalSurvivalEvent G rate A =
      {ω | ∀ t : ℝ, 0 ≤ t → ((canonicalHarrisEnv rate ω).infectedSet G rate A t).Nonempty} := rfl

/-- Membership characterization of `globalSurvivalEvent G rate A`: the infected set from `A`
remains nonempty at every time $t \ge 0$. -/
@[simp, grind =]
theorem mem_globalSurvivalEvent_iff {G : SimpleGraph V} {rate : ℝ} {A : Set V}
    {ω : ContactGraphicalSample V} :
    ω ∈ globalSurvivalEvent G rate A ↔
      ∀ t : ℝ, 0 ≤ t → ((canonicalHarrisEnv rate ω).infectedSet G rate A t).Nonempty := Iff.rfl

/-- Local survival event $S_{\mathrm{local}}(G, \lambda, A, x)$ on the canonical Poisson graphical
space: vertex $x$ is infected at arbitrarily large times $t_1 > t_0$. -/
def localSurvivalEvent (G : SimpleGraph V) (rate : ℝ) (A : Set V) (x : V) :
    Set (ContactGraphicalSample V) :=
  {ω | ∀ t₀ : ℝ, ∃ t₁ : ℝ, t₀ < t₁ ∧ x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A t₁}

/-- Definitional set formula for `localSurvivalEvent G rate A x`. -/
theorem localSurvivalEvent_def (G : SimpleGraph V) (rate : ℝ) (A : Set V) (x : V) :
    localSurvivalEvent G rate A x =
      {ω | ∀ t₀ : ℝ, ∃ t₁ : ℝ, t₀ < t₁ ∧
        x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A t₁} := rfl

/-- Membership characterization of `localSurvivalEvent G rate A x`: vertex `x` is infected at
arbitrarily large times $t_1 > t_0$. -/
@[simp, grind =]
theorem mem_localSurvivalEvent_iff {G : SimpleGraph V} {rate : ℝ} {A : Set V} {x : V}
    {ω : ContactGraphicalSample V} :
    ω ∈ localSurvivalEvent G rate A x ↔
      ∀ t₀ : ℝ, ∃ t₁ : ℝ, t₀ < t₁ ∧
        x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A t₁ := Iff.rfl

/-- Local survival probability $\theta_G^{\mathrm{loc}}(\lambda, A, x) =
\mathbb{P}_V(S_{\mathrm{local}}(G, \lambda, A, x))$. -/
def contactLocalTheta (G : SimpleGraph V) (rate : ℝ) (A : Set V) (x : V) : ℝ :=
  (contactGraphicalMeasure V).real (localSurvivalEvent G rate A x)

/-- Definitional probability formula for `contactLocalTheta G rate A x`. -/
theorem contactLocalTheta_def (G : SimpleGraph V) (rate : ℝ) (A : Set V) (x : V) :
    contactLocalTheta G rate A x =
      (contactGraphicalMeasure V).real (localSurvivalEvent G rate A x) := rfl

/-- Strong (local) critical infection rate $\lambda_c^{(2)}(G, v) \in [0, \infty]$. -/
def contactStrongCritRate (G : SimpleGraph V) (v : V) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {rate : ℝ | 0 ≤ rate ∧ 0 < contactLocalTheta G rate {v} v})

/-- Definitional infimum formula for `contactStrongCritRate G v`. -/
theorem contactStrongCritRate_def (G : SimpleGraph V) (v : V) :
    contactStrongCritRate G v =
      sInf (ENNReal.ofReal '' {rate : ℝ | 0 ≤ rate ∧ 0 < contactLocalTheta G rate {v} v}) := rfl

/-- Local survival implies global survival: $S_{\mathrm{local}}(G, \lambda, A, x) \subseteq
S_{\mathrm{global}}(G, \lambda, A)$. -/
theorem localSurvivalEvent_subset_globalSurvivalEvent (G : SimpleGraph V) (rate : ℝ) (A : Set V)
    (x : V) : localSurvivalEvent G rate A x ⊆ globalSurvivalEvent G rate A := by
  intro ω hω t ht
  obtain ⟨t₁, ht₁, hx⟩ := hω t
  obtain ⟨u, huA, hp⟩ := (HarrisEnv.mem_infectedSet).mp hx
  obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht ht₁.le).mp hp
  exact ⟨w, u, huA, hpw⟩

/-- Monotonicity of `globalSurvivalEvent` in the initial infected set. -/
theorem globalSurvivalEvent_mono_set (G : SimpleGraph V) (rate : ℝ) {A B : Set V} (hAB : A ⊆ B) :
    globalSurvivalEvent G rate A ⊆ globalSurvivalEvent G rate B := fun _ hω t ht ↦
  (hω t ht).mono (HarrisEnv.infectedSet_mono le_rfl le_rfl hAB)

/-- Monotonicity of `globalSurvivalEvent` in the underlying simple graph. -/
theorem globalSurvivalEvent_mono_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (rate : ℝ)
    (A : Set V) : globalSurvivalEvent G₁ rate A ⊆ globalSurvivalEvent G₂ rate A := fun _ hω t ht ↦
  (hω t ht).mono (HarrisEnv.infectedSet_mono hG le_rfl Set.Subset.rfl)

/-- Monotonicity of `localSurvivalEvent` in the initial infected set. -/
theorem localSurvivalEvent_mono_set (G : SimpleGraph V) (rate : ℝ) {A B : Set V} (hAB : A ⊆ B)
    (x : V) : localSurvivalEvent G rate A x ⊆ localSurvivalEvent G rate B x := fun _ hω t₀ ↦ by
  obtain ⟨t₁, ht₁, hx⟩ := hω t₀
  exact ⟨t₁, ht₁, HarrisEnv.infectedSet_mono le_rfl le_rfl hAB hx⟩

/-- Monotonicity of `localSurvivalEvent` in the underlying simple graph. -/
theorem localSurvivalEvent_mono_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (rate : ℝ)
    (A : Set V) (x : V) : localSurvivalEvent G₁ rate A x ⊆ localSurvivalEvent G₂ rate A x :=
  fun _ hω t₀ ↦ by
    obtain ⟨t₁, ht₁, hx⟩ := hω t₀
    exact ⟨t₁, ht₁, HarrisEnv.infectedSet_mono hG le_rfl Set.Subset.rfl hx⟩

/-- Graph-isomorphism pullback of `globalSurvivalEvent` along `comapGraphicalSample`. -/
theorem preimage_globalSurvivalEvent_comapGraphicalSample_iso {H : SimpleGraph W}
    {G : SimpleGraph V} (e : H ≃g G) (rate : ℝ) (A : Set W) :
    comapGraphicalSample e ⁻¹' globalSurvivalEvent H rate A =
      globalSurvivalEvent G rate (e '' A) := by
  ext ω
  simp only [Set.mem_preimage, mem_globalSurvivalEvent_iff, canonicalHarrisEnv_comapGraphicalSample]
  refine forall₂_congr fun t _ ↦ ?_
  rw [← HarrisEnv.image_infectedSet_comap_iso e]
  exact Set.image_nonempty.symm

/-- Graph-isomorphism pullback of `localSurvivalEvent` along `comapGraphicalSample`. -/
theorem preimage_localSurvivalEvent_comapGraphicalSample_iso {H : SimpleGraph W}
    {G : SimpleGraph V} (e : H ≃g G) (rate : ℝ) (A : Set W) (x : W) :
    comapGraphicalSample e ⁻¹' localSurvivalEvent H rate A x =
      localSurvivalEvent G rate (e '' A) (e x) := by
  ext ω
  simp only [Set.mem_preimage, mem_localSurvivalEvent_iff, canonicalHarrisEnv_comapGraphicalSample]
  refine forall_congr' fun t₀ ↦ exists_congr fun t₁ ↦ and_congr_right fun _ ↦ ?_
  rw [← HarrisEnv.image_infectedSet_comap_iso e]
  exact e.injective.mem_set_image.symm

/-- Measurability of `globalSurvivalEvent` on any countable vertex type. -/
theorem measurableSet_globalSurvivalEvent [Countable V] (G : SimpleGraph V) (rate : ℝ)
    (A : Set V) : MeasurableSet (globalSurvivalEvent G rate A) := by
  have heq : globalSurvivalEvent G rate A = ⋂ n : ℕ,
      {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate A (n : ℝ)).Nonempty} := by
    ext ω
    simp only [mem_globalSurvivalEvent_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h n ↦ h n (Nat.cast_nonneg n), fun h t ht ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    obtain ⟨v, u, huA, hp⟩ := h n
    obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht hn).mp hp
    exact ⟨w, u, huA, hpw⟩
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_nonempty_infectedSet G rate A (ft := fun _ ↦ (n : ℝ)) measurable_const

/-- Measurability of `localSurvivalEvent` on any countable vertex type. -/
theorem measurableSet_localSurvivalEvent [Countable V] (G : SimpleGraph V) (rate : ℝ) (A : Set V)
    (x : V) : MeasurableSet (localSurvivalEvent G rate A x) := by
  have heq : localSurvivalEvent G rate A x = ⋂ N : ℕ, ⋃ q : {q : ℚ // (N : ℝ) < (q : ℝ)},
      {ω | x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A (q.val : ℝ)} := by
    ext ω
    simp only [mem_localSurvivalEvent_iff, Set.mem_iInter, Set.mem_iUnion, Subtype.exists,
      Set.mem_ofPred_eq]
    refine ⟨fun h N ↦ ?_, fun h t₀ ↦ ?_⟩
    · obtain ⟨t₁, ht₁, u, huA, hp⟩ := h (N : ℝ)
      have hnot_rec : ∀ n : ℕ, recoveryArrival x n ω ≠ t₁ := fun n hn ↦
        hp.not_mem_recoveries_right ⟨n, hn⟩
      by_cases hex : ∃ n : ℕ, t₁ < recoveryArrival x n ω
      · classical
        let k : ℕ := Nat.find hex
        have hk_gt : t₁ < recoveryArrival x k ω := Nat.find_spec hex
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hk_gt
        refine ⟨q, ht₁.trans hq₁, u, huA,
          hp.trans (.residence hq₁.le ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
            fun τ hmem hτ ↦ ?_))⟩
        obtain ⟨m, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω x τ).mp hτ
        rcases lt_or_ge m k with hmk | hkm
        · have hle : recoveryArrival x m ω ≤ t₁ := not_lt.mp (Nat.find_min hex hmk)
          exact hnot_rec m (le_antisymm hle hmem.1)
        · have hge : recoveryArrival x k ω ≤ recoveryArrival x m ω :=
            monotone_streamArrival 1 (ω (.inl x)) hkm
          linarith [hmem.2]
      · push Not at hex
        obtain ⟨q, hq₁, _⟩ := exists_rat_btwn (lt_add_one t₁)
        refine ⟨q, ht₁.trans hq₁, u, huA,
          hp.trans (.residence hq₁.le ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
            fun τ hmem hτ ↦ ?_))⟩
        obtain ⟨m, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω x τ).mp hτ
        exact hnot_rec m (le_antisymm (hex m) hmem.1)
    · obtain ⟨N, hN⟩ := exists_nat_ge t₀
      obtain ⟨q, hNq, hx⟩ := h N
      exact ⟨(q : ℝ), hN.trans_lt hNq, hx⟩
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun q ↦
    measurableSet_mem_infectedSet G rate A x (ft := fun _ ↦ (q.val : ℝ)) measurable_const

/-- Exact identification of `(contactGraphicalMeasure V).real (globalSurvivalEvent G rate A)` with
`contactTheta G rate A` for any finite initial set `A : Finset V` on a countable graph `G`. -/
theorem contactGraphicalMeasure_real_globalSurvivalEvent_eq_contactTheta [Countable V]
    (G : SimpleGraph V) (rate : ℝ) (A : Finset V) :
    (contactGraphicalMeasure V).real (globalSurvivalEvent G rate (A : Set V)) =
      contactTheta G rate A := by
  let E : ℕ → Set (ContactGraphicalSample V) := fun n ↦
    {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) (n : ℝ)).Nonempty}
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_nonempty_infectedSet G rate (A : Set V) (ft := fun _ ↦ (n : ℝ)) measurable_const
  have hE_anti : Antitone E := fun m n hmn ω ⟨v, u, huA, hp⟩ ↦ by
    obtain ⟨w, hpw, _⟩ :=
      (HarrisEnv.hasOpenPath_iff_exists_mid (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn)).mp hp
    exact ⟨w, u, huA, hpw⟩
  have hInter : globalSurvivalEvent G rate (A : Set V) = ⋂ n : ℕ, E n := by
    ext ω
    simp only [mem_globalSurvivalEvent_iff, Set.mem_iInter, E, Set.mem_ofPred_eq]
    refine ⟨fun h n ↦ h n (Nat.cast_nonneg n), fun h t ht ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    obtain ⟨v, u, huA, hp⟩ := h n
    obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht hn).mp hp
    exact ⟨w, u, huA, hpw⟩
  have htend_meas : Tendsto (fun n ↦ contactGraphicalMeasure V (E n)) atTop
      (𝓝 (contactGraphicalMeasure V (⋂ n : ℕ, E n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top _ _⟩
  have htend_lhs : Tendsto (fun n ↦ (contactGraphicalMeasure V).real (E n)) atTop
      (𝓝 ((contactGraphicalMeasure V).real (globalSurvivalEvent G rate (A : Set V)))) := by
    rw [hInter]
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend_meas
  have hEq (n : ℕ) : (contactGraphicalMeasure V).real (E n) =
      exhaustionSurvProb G rate (n : ℝ) A :=
    contactGraphicalMeasure_real_nonempty_infectedSet_eq_exhaustionSurvProb G rate A
      (Nat.cast_nonneg n)
  have htend_rhs : Tendsto (fun n : ℕ ↦ exhaustionSurvProb G rate (n : ℝ) A) atTop
      (𝓝 (contactTheta G rate A)) :=
    (tendsto_exhaustionSurvProb_atTop G rate A).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_nhds_unique (htend_lhs.congr hEq) htend_rhs

/-- Single-vertex identification `(contactGraphicalMeasure V).real (globalSurvivalEvent G rate {x})
= contactThetaVert G rate x` on any countable vertex type `V`. -/
theorem contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq [Countable V]
    (G : SimpleGraph V) (rate : ℝ) (x : V) :
    (contactGraphicalMeasure V).real (globalSurvivalEvent G rate {x}) =
      contactThetaVert G rate x := by
  simpa only [Finset.coe_singleton, contactThetaVert_apply] using
    contactGraphicalMeasure_real_globalSurvivalEvent_eq_contactTheta G rate {x}

/-- Nonnegativity `0 ≤ contactLocalTheta G rate A x`. -/
theorem contactLocalTheta_nonneg (G : SimpleGraph V) (rate : ℝ) (A : Set V) (x : V) :
    0 ≤ contactLocalTheta G rate A x := measureReal_nonneg

/-- Local survival probability never exceeds global survival probability. -/
theorem contactLocalTheta_le_contactTheta [Countable V] (G : SimpleGraph V) (rate : ℝ)
    (A : Finset V) (x : V) : contactLocalTheta G rate (A : Set V) x ≤ contactTheta G rate A := by
  rw [contactLocalTheta_def, ← contactGraphicalMeasure_real_globalSurvivalEvent_eq_contactTheta]
  exact measureReal_mono (localSurvivalEvent_subset_globalSurvivalEvent G rate (A : Set V) x)

/-- Upper bound `contactLocalTheta G rate A x ≤ 1`. -/
theorem contactLocalTheta_le_one (G : SimpleGraph V) (rate : ℝ) (A : Set V) (x : V) :
    contactLocalTheta G rate A x ≤ 1 := by
  rw [contactLocalTheta_def, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Local survival probability vanishes identically on any finite graph. -/
theorem contactLocalTheta_eq_zero_of_finite [Finite V] (G : SimpleGraph V) (rate : ℝ)
    (A : Finset V) (x : V) : contactLocalTheta G rate (A : Set V) x = 0 :=
  le_antisymm
    ((contactLocalTheta_le_contactTheta G rate A x).trans_eq
      (contactTheta_eq_zero_of_finite G rate A))
    (contactLocalTheta_nonneg G rate (A : Set V) x)

/-- Local survival probability vanishes at non-positive infection rates for any finite initial
set. -/
theorem contactLocalTheta_eq_zero_of_nonpos [Countable V] (G : SimpleGraph V) {rate : ℝ}
    (hrate : rate ≤ 0) (A : Finset V) (x : V) : contactLocalTheta G rate (A : Set V) x = 0 := by
  refine le_antisymm ((contactLocalTheta_le_contactTheta G rate A x).trans ?_)
    (contactLocalTheta_nonneg G rate (A : Set V) x)
  have h0 : contactTheta G rate A = 0 := by
    classical
    induction A using Finset.induction_on with
    | empty => exact contactTheta_empty G rate
    | insert a s ha ih =>
      refine le_antisymm ?_ (contactTheta_nonneg G rate _)
      calc contactTheta G rate (insert a s)
          = contactTheta G rate ({a} ∪ s) := by rw [Finset.singleton_union]
        _ ≤ contactTheta G rate {a} + contactTheta G rate s := contactTheta_union_le G rate {a} s
        _ = 0 := by rw [← contactThetaVert_apply, contactThetaVert_eq_zero_of_nonpos G hrate a, ih,
            add_zero]
  exact h0.le

/-- Graph-isomorphism invariance of `contactLocalTheta`. -/
theorem _root_.SimpleGraph.Iso.contactLocalTheta_eq [Countable W]
    {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) (rate : ℝ) (A : Set W) (x : W) :
    contactLocalTheta H rate A x = contactLocalTheta G rate (e '' A) (e x) := by
  rw [contactLocalTheta_def, contactLocalTheta_def, measureReal_def, measureReal_def,
    ← preimage_localSurvivalEvent_comapGraphicalSample_iso e rate A x,
    (measurePreserving_comapGraphicalSample e.injective).measure_preimage
      (measurableSet_localSurvivalEvent H rate A x).nullMeasurableSet]

/-- Weak critical rate never exceeds strong critical rate on any countable graph:
$\lambda_c^{\mathrm{cp}}(G, v) \le \lambda_c^{(2)}(G, v)$. -/
theorem contactCritRate_le_contactStrongCritRate [Countable V] (G : SimpleGraph V) (v : V) :
    contactCritRate G v ≤ contactStrongCritRate G v := by
  rw [contactCritRate_def, contactStrongCritRate_def]
  refine sInf_le_sInf fun _ ⟨rate, ⟨h0, hpos⟩, hr⟩ ↦ ⟨rate, ⟨h0, ?_⟩, hr⟩
  have hle : contactLocalTheta G rate {v} v ≤ contactThetaVert G rate v := by
    simpa only [Finset.coe_singleton, contactThetaVert_apply] using
      contactLocalTheta_le_contactTheta G rate {v} v
  exact hpos.trans_le hle

/-- Below $\lambda_c^{(2)}(G, v)$, local survival probability from $\{v\}$ vanishes. -/
theorem contactLocalTheta_eq_zero_of_lt_contactStrongCritRate [Countable V] (G : SimpleGraph V)
    {rate : ℝ} {v : V} (hlt : ENNReal.ofReal rate < contactStrongCritRate G v) :
    contactLocalTheta G rate {v} v = 0 := by
  by_cases hrate : rate ≤ 0
  · simpa only [Finset.coe_singleton] using contactLocalTheta_eq_zero_of_nonpos G hrate {v} v
  · push Not at hrate
    refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (contactLocalTheta_nonneg G rate {v} v)
    have hle : contactStrongCritRate G v ≤ ENNReal.ofReal rate :=
      sInf_le ⟨rate, ⟨hrate.le, hpos⟩, rfl⟩
    exact not_le_of_gt hlt hle

/-- On any finite graph, $\lambda_c^{(2)}(G, v) = \infty$. -/
theorem contactStrongCritRate_eq_top_of_finite [Finite V] (G : SimpleGraph V) (v : V) :
    contactStrongCritRate G v = ⊤ :=
  top_unique <| (contactCritRate_eq_top_of_finite G v) ▸
    contactCritRate_le_contactStrongCritRate G v

/-- Graph-isomorphism invariance of `contactStrongCritRate`. -/
theorem _root_.SimpleGraph.Iso.contactStrongCritRate_eq [Countable W]
    {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) (v : W) :
    contactStrongCritRate H v = contactStrongCritRate G (e v) := by
  simp only [contactStrongCritRate_def]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun rate ↦ and_congr_left fun _ ↦ and_congr_right fun _ ↦ ?_
  have h := e.contactLocalTheta_eq rate {v} v
  rw [Set.image_singleton] at h
  rw [h]

/-- Equivalence between `ENNReal.ofReal rate < contactCritRate (regularTreeGraph d) v` and
`rate < (contactCritRate (regularTreeGraph d) v).toReal` for every $d \ge 2$ and real `rate`. -/
theorem ofReal_lt_contactCritRate_regularTreeGraph_iff {d : ℕ} (hd : 2 ≤ d)
    (v : RegularTreeVertex d) (rate : ℝ) :
    ENNReal.ofReal rate < contactCritRate (regularTreeGraph d) v ↔
      rate < (contactCritRate (regularTreeGraph d) v).toReal := by
  have hpos := contactCritRate_regularTreeGraph_pos (by omega : 1 ≤ d) v
  have hfin := contactCritRate_regularTreeGraph_lt_top hd v
  by_cases hrate : 0 ≤ rate
  · exact ENNReal.ofReal_lt_iff_lt_toReal hrate hfin.ne
  · push Not at hrate
    have htr_pos : 0 < (contactCritRate (regularTreeGraph d) v).toReal :=
      ENNReal.toReal_pos hpos.ne' hfin.ne
    rw [ENNReal.ofReal_of_nonpos hrate.le]
    exact ⟨fun _ ↦ hrate.trans htr_pos, fun _ ↦ hpos⟩

/-- Equivalence between `ENNReal.ofReal rate < contactCritRate (intLatticeGraph d) x` and
`rate < (contactCritRate (intLatticeGraph d) x).toReal` for every $d \ge 1$ and real `rate`. -/
theorem ofReal_lt_contactCritRate_intLatticeGraph_iff {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → ℤ) (rate : ℝ) :
    ENNReal.ofReal rate < contactCritRate (intLatticeGraph d) x ↔
      rate < (contactCritRate (intLatticeGraph d) x).toReal := by
  have hbounds := intLatticeGraph_contactCritRate_bounds hd x
  have hpos : 0 < contactCritRate (intLatticeGraph d) x := hbounds.1.trans_le hbounds.2.1
  have hfin : contactCritRate (intLatticeGraph d) x < ⊤ :=
    contactCritRate_intLatticeGraph_lt_top hd x
  by_cases hrate : 0 ≤ rate
  · exact ENNReal.ofReal_lt_iff_lt_toReal hrate hfin.ne
  · push Not at hrate
    have htr_pos : 0 < (contactCritRate (intLatticeGraph d) x).toReal :=
      ENNReal.toReal_pos hpos.ne' hfin.ne
    rw [ENNReal.ofReal_of_nonpos hrate.le]
    exact ⟨fun _ ↦ hrate.trans htr_pos, fun _ ↦ hpos⟩

/-- Equivalence between `ENNReal.ofReal rate < contactCritRate intLineGraph z` and
`rate < (contactCritRate intLineGraph z).toReal` for every `z : ℤ` and real `rate`. -/
theorem ofReal_lt_contactCritRate_intLineGraph_iff (z : ℤ) (rate : ℝ) :
    ENNReal.ofReal rate < contactCritRate intLineGraph z ↔
      rate < (contactCritRate intLineGraph z).toReal := by
  have hpos : 0 < contactCritRate intLineGraph z :=
    (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top).trans_le
      (half_le_contactCritRate_intLineGraph z)
  have hfin : contactCritRate intLineGraph z < ⊤ := contactCritRate_intLineGraph_lt_top z
  by_cases hrate : 0 ≤ rate
  · exact ENNReal.ofReal_lt_iff_lt_toReal hrate hfin.ne
  · push Not at hrate
    have htr_pos : 0 < (contactCritRate intLineGraph z).toReal :=
      ENNReal.toReal_pos hpos.ne' hfin.ne
    rw [ENNReal.ofReal_of_nonpos hrate.le]
    exact ⟨fun _ ↦ hrate.trans htr_pos, fun _ ↦ hpos⟩

end SurvivalEvents

/-! ### Expected extinction time, subcritical logarithmic base case, and sharpness witnesses -/

section ExpectedExtinctionTime

variable {V W : Type*}

/-- Expected extinction time $\mathbb{E}_{G, \lambda}[\tau_G] = \int_0^\infty
(P_t^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(V)\,\mathrm{d}t$ on a finite simple graph $G$. -/
def contactExpectedExtinctionTime [Fintype V] (G : SimpleGraph V) (rate : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), contactSemigroup G rate t contactSurvObs Finset.univ

/-- Definitional improper-integral formula for `contactExpectedExtinctionTime G rate`. -/
theorem contactExpectedExtinctionTime_def [Fintype V] (G : SimpleGraph V) (rate : ℝ) :
    contactExpectedExtinctionTime G rate =
      ∫ t in Set.Ioi (0 : ℝ), contactSemigroup G rate t contactSurvObs Finset.univ := rfl

/-- Nonnegativity `0 ≤ contactExpectedExtinctionTime G rate` on any finite graph. -/
theorem contactExpectedExtinctionTime_nonneg [Fintype V] (G : SimpleGraph V) (rate : ℝ) :
    0 ≤ contactExpectedExtinctionTime G rate :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
    contactSemigroup_contactSurvObs_nonneg G rate (le_of_lt ht) Finset.univ

/-- Equivalence between `contactExpectedExtinctionTime` and the integral of the canonical Poisson
graphical full-occupancy survival probability. -/
theorem contactExpectedExtinctionTime_eq_integral_graphical [Fintype V] (G : SimpleGraph V)
    (rate : ℝ) :
    contactExpectedExtinctionTime G rate =
      ∫ t in Set.Ioi (0 : ℝ), (contactGraphicalMeasure V).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t).Nonempty} := by
  rw [contactExpectedExtinctionTime_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simpa only [Finset.coe_univ] using
    (contactGraphicalMeasure_real_nonempty_infectedSet_eq_contactSemigroup G rate Finset.univ
      (le_of_lt ht)).symm

/-- Graph-isomorphism invariance of `contactExpectedExtinctionTime`. -/
theorem _root_.SimpleGraph.Iso.contactExpectedExtinctionTime_eq [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) (rate : ℝ) :
    contactExpectedExtinctionTime H rate = contactExpectedExtinctionTime G rate := by
  rw [contactExpectedExtinctionTime_def, contactExpectedExtinctionTime_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hmap : Finset.univ.map e.toEquiv.toEmbedding = (Finset.univ : Finset V) := by
    ext v; simp
  have hobs : ∀ ξ : Finset W, contactSurvObs (ξ.map e.toEquiv.toEmbedding) = contactSurvObs ξ :=
    fun ξ ↦ by
      by_cases hξ : ξ.Nonempty
      · rw [contactSurvObs_of_nonempty hξ, contactSurvObs_of_nonempty hξ.map]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hξ, Finset.map_empty, contactSurvObs_empty,
          contactSurvObs_empty]
  have heq := e.contactSemigroup_eq rate t contactSurvObs Finset.univ
  rw [hmap] at heq
  rw [← heq]
  exact (congrFun (congrArg (contactSemigroup H rate t) (funext hobs)) Finset.univ).symm

/-- Under standard Lean axioms, integrability of full-occupancy contact survival on $(0, \infty)$
whenever
$\max(\lambda, 0) \cdot \Delta < 1$ on a finite graph of maximum degree at most $\Delta$. -/
theorem integrableOn_contactSemigroup_univ_of_mul_lt_one [Fintype V] (G : SimpleGraph V)
    (rate : ℝ) {Δ : ℕ} (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ Δ)
    (hsub : max rate 0 * (Δ : ℝ) < 1) :
    IntegrableOn (fun t ↦ contactSemigroup G rate t contactSurvObs Finset.univ)
      (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_contactSemigroup_infectedMassObs_Ioi G rate hdeg hsub
    Finset.univ).mono' ?_ ?_
  · exact (continuous_jumpSemigroup_eval (contactJumpRate G rate) contactSurvObs
      Finset.univ).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (contactSemigroup_contactSurvObs_nonneg G rate ht.le _)]
    exact contactSemigroup_mono_fun G rate ht.le contactSurvObs_le_infectedMassObs Finset.univ

/-- Base-case (under standard Lean axioms) witness for Mourrat–Valesin: whenever $\max(\lambda, 0)
\cdot \Delta < 1$,
every finite graph $G = (V, E)$ with $|V| \ge 2$ and vertex degrees at most $\Delta$ satisfies the
uniform logarithmic expected extinction bound
$\mathbb{E}_{G, \lambda}[\tau_G] \le \frac{1 + (\log 2)^{-1}}{1 - \max(\lambda, 0)\Delta}
\log |V|$. -/
theorem contactExpectedExtinctionTime_le_log_of_mul_lt_one [Fintype V] (G : SimpleGraph V)
    (rate : ℝ) {Δ : ℕ} (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ Δ) (hsub : max rate 0 * (Δ : ℝ) < 1) :
    contactExpectedExtinctionTime G rate ≤
      (1 / (1 - max rate 0 * (Δ : ℝ)) +
        1 / ((1 - max rate 0 * (Δ : ℝ)) * Real.log 2)) * Real.log (Fintype.card V : ℝ) := by
  let α : ℝ := 1 - max rate 0 * (Δ : ℝ)
  have hα : 0 < α := sub_pos.mpr hsub
  have hN_ge : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN_ge : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_le_log zero_lt_two hN_ge
  let t₀ : ℝ := Real.log (Fintype.card V : ℝ) / α
  have ht₀_pos : 0 < t₀ := div_pos (hlog2_pos.trans_le hlogN_ge) hα
  let f : ℝ → ℝ := fun t ↦ contactSemigroup G rate t contactSurvObs Finset.univ
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_contactSemigroup_univ_of_mul_lt_one G rate hdeg hsub
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t₀ ∪ Set.Ioi t₀ :=
    (Set.Ioc_union_Ioi_eq_Ioi ht₀_pos.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) t₀) (Set.Ioi t₀) :=
    Set.Ioc_disjoint_Ioi le_rfl
  have hf_int1 : IntegrableOn f (Set.Ioc 0 t₀) volume :=
    hf_int.mono_set Set.Ioc_subset_Ioi_self
  have hf_int2 : IntegrableOn f (Set.Ioi t₀) volume :=
    hf_int.mono_set (Set.Ioi_subset_Ioi ht₀_pos.le)
  have hpart1 : ∫ t in Set.Ioc 0 t₀, f t ≤ t₀ := by
    have h1 : ∫ t in Set.Ioc 0 t₀, f t ≤ ∫ _ in Set.Ioc 0 t₀, (1 : ℝ) := by
      refine setIntegral_mono_on hf_int1 (integrableOn_const (by simp)) measurableSet_Ioc
        fun t ht ↦ contactSemigroup_contactSurvObs_le_one G rate ht.1.le Finset.univ
    have hconst : ∫ _ in Set.Ioc 0 t₀, (1 : ℝ) = t₀ := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht₀_pos.le]
    exact h1.trans_eq hconst
  have htail_int : IntegrableOn (fun t : ℝ ↦ (Fintype.card V : ℝ) * Real.exp (-α * t))
      (Set.Ioi t₀) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) t₀).const_mul (Fintype.card V : ℝ)
  have hpart2 : ∫ t in Set.Ioi t₀, f t ≤ 1 / α := by
    have hle : ∫ t in Set.Ioi t₀, f t ≤
        ∫ t in Set.Ioi t₀, (Fintype.card V : ℝ) * Real.exp (-α * t) := by
      refine setIntegral_mono_on hf_int2 htail_int measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (ht₀_pos.trans ht).le
      have hcard_univ : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
      have hbd := contactSemigroup_contactSurvObs_le_card_mul_exp G rate hdeg ht0 Finset.univ
      simpa only [f, hcard_univ, α, neg_mul] using hbd.1.trans hbd.2
    have heval : ∫ t in Set.Ioi t₀, (Fintype.card V : ℝ) * Real.exp (-α * t) = 1 / α := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hα) t₀]
      have hexp : Real.exp (-α * t₀) = (Fintype.card V : ℝ)⁻¹ := by
        have harg : -α * t₀ = -Real.log (Fintype.card V : ℝ) := by
          dsimp only [t₀]; field_simp [hα.ne']
        rw [harg, Real.exp_neg, Real.exp_log hN_pos]
      rw [hexp]; field_simp [hα.ne', hN_pos.ne']
    exact hle.trans_eq heval
  have hsum : contactExpectedExtinctionTime G rate ≤ t₀ + 1 / α := by
    rw [contactExpectedExtinctionTime_def, show (fun t ↦ contactSemigroup G rate t contactSurvObs
        Finset.univ) = f from rfl, hsplit,
      setIntegral_union hdisj measurableSet_Ioi hf_int1 hf_int2]
    exact add_le_add hpart1 hpart2
  refine hsum.trans ?_
  have h1 : 1 / α ≤ 1 / (α * Real.log 2) * Real.log (Fintype.card V : ℝ) := by
    rw [show 1 / (α * Real.log 2) * Real.log (Fintype.card V : ℝ) =
        (1 / α) * (Real.log (Fintype.card V : ℝ) / Real.log 2) by
      field_simp [hα.ne', hlog2_pos.ne']]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hlog2_pos).mpr hlogN_ge)
  have h2 : t₀ = (1 / α) * Real.log (Fintype.card V : ℝ) := by
    dsimp only [t₀]; ring
  calc t₀ + 1 / α
      ≤ (1 / α) * Real.log (Fintype.card V : ℝ) +
          1 / (α * Real.log 2) * Real.log (Fintype.card V : ℝ) := by linarith [h1, h2]
    _ = (1 / α + 1 / (α * Real.log 2)) * Real.log (Fintype.card V : ℝ) := by ring

/-- Sharpness (under standard Lean axioms) counterexample for Mourrat–Valesin's `2 ≤ Fintype.card V`
hypothesis: on
any 1-vertex graph (`Unique V`), the expected extinction time equals $1$ for every infection rate
$\lambda \in \mathbb{R}$, whereas $C \log |V| = 0 < 1$. -/
theorem contactExpectedExtinctionTime_eq_one_of_unique [Unique V] (G : SimpleGraph V) (rate : ℝ) :
    contactExpectedExtinctionTime G rate = 1 := by
  have hbot : G = ⊥ := by
    ext u v
    rw [Subsingleton.elim u v]
    simp
  subst hbot
  have huniv : (Finset.univ : Finset V) = {default} := by
    ext x; simp [Subsingleton.elim x default]
  rw [contactExpectedExtinctionTime_def]
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      contactSemigroup (⊥ : SimpleGraph V) rate t contactSurvObs Finset.univ = Real.exp (-t) := by
    intro t ht
    have hq : contactJumpRate (⊥ : SimpleGraph V) rate = contactJumpRate (⊥ : SimpleGraph V) 0 := by
      classical
      ext ξ η
      simp [contactJumpRate_def]
    have hsem : contactSemigroup (⊥ : SimpleGraph V) rate t contactSurvObs Finset.univ =
        contactSemigroup (⊥ : SimpleGraph V) 0 t contactSurvObs Finset.univ := by
      simp only [contactSemigroup_def, hq]
    rw [hsem, ← exhaustionSurvProb_eq_contactSemigroup (⊥ : SimpleGraph V) 0 ht.le Finset.univ,
      huniv, ← exhaustionSurvProbVert_apply]
    exact exhaustionSurvProbVert_eq_exp_neg_of_nonpos (⊥ : SimpleGraph V) le_rfl ht.le default
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  simpa using integral_exp_neg_Ioi_zero

/-- Under standard Lean axioms, failure of `contactExpectedExtinctionTime G rate ≤ C * Real.log
(Fintype.card V)`
when `Fintype.card V = 1`, witnessing sharpness of `2 ≤ Fintype.card V` in Mourrat–Valesin. -/
theorem not_contactExpectedExtinctionTime_le_log_of_unique [Unique V] (G : SimpleGraph V)
    (rate C : ℝ) : ¬ contactExpectedExtinctionTime G rate ≤ C * Real.log (Fintype.card V : ℝ) := by
  rw [contactExpectedExtinctionTime_eq_one_of_unique, Fintype.card_unique, Nat.cast_one,
    Real.log_one, mul_zero]
  norm_num

/-- Sharpness (under standard Lean axioms) counterexample for Kuczek–Liggett supercriticality: for
every subcritical
rate $\lambda < 1 / 2$ on `pathGraph (n + 1)`, expected extinction time grows at most
logarithmically and therefore cannot satisfy $\exp(c n) \le \mathbb{E}_{P_{n+1}, \lambda}[\tau]$
for any $c > 0$. -/
theorem not_exists_exp_le_contactExpectedExtinctionTime_pathGraph_of_lt_half {rate : ℝ}
    (hrate : rate < 1 / 2) :
    ¬ ∃ c > 0, ∀ n : ℕ, Real.exp (c * (n : ℝ)) ≤
      contactExpectedExtinctionTime (pathGraph (n + 1)) rate := by
  rintro ⟨c, hc, hexp⟩
  have hsub : max rate 0 * (2 : ℕ) < 1 := by
    push_cast
    rcases le_total rate 0 with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
  let C : ℝ := 1 / (1 - max rate 0 * (2 : ℕ)) +
    1 / ((1 - max rate 0 * (2 : ℕ)) * Real.log 2)
  have hdeg (n : ℕ) (u : Fin (n + 1)) : ((pathGraph (n + 1)).neighborSet u).ncard ≤ 2 := by
    let emb := pathGraphIntEmbedding n
    have hsub_img : emb '' (pathGraph (n + 1)).neighborSet u ⊆
        intLineGraph.neighborSet (emb u) := by
      rintro _ ⟨v, hv, rfl⟩
      exact emb.map_rel_iff.mpr hv
    calc ((pathGraph (n + 1)).neighborSet u).ncard
        = (emb '' (pathGraph (n + 1)).neighborSet u).ncard :=
          (Set.ncard_image_of_injective _ emb.injective).symm
      _ ≤ (intLineGraph.neighborSet (emb u)).ncard :=
          Set.ncard_le_ncard hsub_img (Set.toFinite _)
      _ = 2 := by
          rw [← intLineGraph.coe_neighborFinset (emb u), Set.ncard_coe_finset,
            intLineGraph.card_neighborFinset_eq_degree, intLineGraph_degree]
  have hC_pos : 0 < C := by
    have h1 : 0 < 1 - max rate 0 * ((2 : ℕ) : ℝ) := sub_pos.mpr hsub
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp only [C]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (4 * (C + 1) / c ^ 2))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN
    exact_mod_cast this.le
  have hN_big : 4 * (C + 1) / c ^ 2 < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hcard : 2 ≤ Fintype.card (Fin (N + 1)) := by rw [Fintype.card_fin]; omega
  have hlog_bd := contactExpectedExtinctionTime_le_log_of_mul_lt_one (pathGraph (N + 1)) rate
    hcard (hdeg N) hsub
  have hexp_N := hexp N
  have hlog_le : Real.log (Fintype.card (Fin (N + 1)) : ℝ) ≤ (N : ℝ) + 1 := by
    rw [Fintype.card_fin]; push_cast
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hquad : (c * (N : ℝ)) ^ 2 / 2 ≤ Real.exp (c * (N : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ c * (N : ℝ) by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, zero_add, pow_one, Nat.cast_mul] at hsum
    have h1 : 0 ≤ c * (N : ℝ) := by positivity
    linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hmul_c : 4 * (C + 1) < c ^ 2 * (N : ℝ) := by
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hN_big
    linarith
  have hstrict : C * ((N : ℝ) + 1) < (c * (N : ℝ)) ^ 2 / 2 := by
    have h2N : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    have hC1 : C * ((N : ℝ) + 1) ≤ 2 * C * (N : ℝ) := by nlinarith
    have hC2 : 2 * C * (N : ℝ) < (c ^ 2 * (N : ℝ)) * (N : ℝ) / 2 := by nlinarith
    calc C * ((N : ℝ) + 1) ≤ 2 * C * (N : ℝ) := hC1
      _ < (c ^ 2 * (N : ℝ)) * (N : ℝ) / 2 := hC2
      _ = (c * (N : ℝ)) ^ 2 / 2 := by ring
  have hClog : contactExpectedExtinctionTime (pathGraph (N + 1)) rate ≤ C * ((N : ℝ) + 1) :=
    hlog_bd.trans (mul_le_mul_of_nonneg_left hlog_le hC_pos.le)
  linarith

end ExpectedExtinctionTime

/-! ### Non-vacuity and boundary sharpness witnesses -/

section Witnesses

variable {V : Type*}

private theorem streamPartialSum_const {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    streamPartialSum k (fun _ ↦ c) = (k : ℝ) * c := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [streamPartialSum_succ, ih, max_eq_left hc]
    push_cast; ring

private theorem streamPartialSum_one_two :
    ∀ k : ℕ, streamPartialSum (k + 1) (fun m ↦ if m = 0 then (1 : ℝ) else 2) = 2 * (k : ℝ) + 1
  | 0 => by rw [streamPartialSum_succ, streamPartialSum_zero]; norm_num
  | n + 1 => by
    rw [streamPartialSum_succ, streamPartialSum_one_two n]
    simp; ring

/-- Positive non-vacuity witness: on any `Nontrivial` vertex type `V`, there exist adjacent
vertices `u ≠ v` and a graphical sample `ω` realizing `localSurvivalEvent ⊤ 2 {u} u`. -/
theorem exists_mem_localSurvivalEvent [Nontrivial V] :
    ∃ (G : SimpleGraph V) (u v : V) (ω : ContactGraphicalSample V),
      u ≠ v ∧ G.Adj u v ∧ ω ∈ localSurvivalEvent G 2 {u} u := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let ω : ContactGraphicalSample V := fun idx m ↦
    match idx with
    | .inl z => if z = u then 2 else (if m = 0 then 1 else 2)
    | .inr _ => 1
  have hrec_u (a b : ℝ) (k : ℕ) (ha : 2 * (k : ℝ) < a) (hb : b < 2 * (k : ℝ) + 2) :
      (canonicalHarrisEnv 2 ω).IsRecoveryFree u a b :=
    (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ ⟨h1, h2⟩ hτ ↦ by
      obtain ⟨n, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff 2 ω u τ).mp hτ
      have hval : recoveryArrival u n ω = 2 * ((n : ℝ) + 1) := by
        have hs : streamPartialSum (n + 1) (ω (.inl u)) = ((n + 1 : ℕ) : ℝ) * 2 := by
          simpa [ω] using streamPartialSum_const (by norm_num : (0 : ℝ) ≤ 2) (n + 1)
        simp only [recoveryArrival_def, streamArrival_def, zero_lt_one, ↓reduceIte, hs, div_one]
        push_cast; ring
      rw [hval] at h1 h2
      have hk1 : k < n + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (n : ℝ) + 1)
      have hk2 : n + 1 < k + 1 := by exact_mod_cast (by linarith : (n : ℝ) + 1 < (k : ℝ) + 1)
      omega
  have hrec_v (a b : ℝ) (k : ℕ) (ha : 2 * (k : ℝ) + 1 < a) (hb : b < 2 * (k : ℝ) + 3) :
      (canonicalHarrisEnv 2 ω).IsRecoveryFree v a b :=
    (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ ⟨h1, h2⟩ hτ ↦ by
      obtain ⟨n, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff 2 ω v τ).mp hτ
      have hval : recoveryArrival v n ω = 2 * (n : ℝ) + 1 := by
        have hs : streamPartialSum (n + 1) (ω (.inl v)) = 2 * (n : ℝ) + 1 := by
          simpa [ω, huv.symm] using streamPartialSum_one_two n
        simp only [recoveryArrival_def, streamArrival_def, zero_lt_one, ↓reduceIte, hs, div_one]
      rw [hval] at h1 h2
      have hk1 : k < n := by exact_mod_cast (by linarith : (k : ℝ) < (n : ℝ))
      have hk2 : n < k + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (k : ℝ) + 1)
      omega
  have harr (x y : V) (hxy : x ≠ y) (n : ℕ) :
      (canonicalHarrisEnv 2 ω).HasActiveArrow (⊤ : SimpleGraph V) 2 x y (((n : ℝ) + 1) / 2) := by
    rw [hasActiveArrow_canonicalHarrisEnv_iff]
    refine ⟨hxy, zero_lt_two, n, ?_⟩
    have hs : streamPartialSum (n + 1) (ω (.inr (x, y))) = ((n + 1 : ℕ) : ℝ) * 1 :=
      streamPartialSum_const zero_le_one (n + 1)
    simp only [streamArrival_def, zero_lt_two, ↓reduceIte, hs, mul_one]; push_cast; rfl
  have hping (k : ℕ) : (canonicalHarrisEnv 2 ω).HasOpenPath (⊤ : SimpleGraph V) 2 0 u
      (2 * (k : ℝ) + 1 / 2) u := by
    induction k with
    | zero =>
      refine .residence (by norm_num) ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
        fun τ ⟨_, h2⟩ hτ ↦ ?_)
      obtain ⟨n, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff 2 ω u τ).mp hτ
      have hs : streamPartialSum (n + 1) (ω (.inl u)) = ((n + 1 : ℕ) : ℝ) * 2 := by
        simpa [ω] using streamPartialSum_const (by norm_num : (0 : ℝ) ≤ 2) (n + 1)
      have hval : recoveryArrival u n ω = 2 * ((n : ℝ) + 1) := by
        simp only [recoveryArrival_def, streamArrival_def, zero_lt_one, ↓reduceIte, hs, div_one]
        push_cast; ring
      rw [hval] at h2
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      norm_num at h2; linarith
    | succ k ih =>
      let t₀ : ℝ := 2 * (k : ℝ) + 1 / 2
      let t₁ : ℝ := 2 * (k : ℝ) + 3 / 2
      let t₂ : ℝ := 2 * ((k + 1 : ℕ) : ℝ) + 1 / 2
      have ha1 : (canonicalHarrisEnv 2 ω).HasActiveArrow (⊤ : SimpleGraph V) 2 u v t₁ := by
        have heq : (((4 * k + 2 : ℕ) : ℝ) + 1) / 2 = t₁ := by dsimp [t₁]; push_cast; ring
        rw [← heq]; exact harr u v huv (4 * k + 2)
      have ha2 : (canonicalHarrisEnv 2 ω).HasActiveArrow (⊤ : SimpleGraph V) 2 v u t₂ := by
        have heq : (((4 * k + 4 : ℕ) : ℝ) + 1) / 2 = t₂ := by dsimp [t₂]; push_cast; ring
        rw [← heq]; exact harr v u huv.symm (4 * k + 4)
      exact ih.trans (.arrowStep (by dsimp [t₀, t₁]; linarith)
        (by dsimp [t₁, t₂]; push_cast; linarith)
        (hrec_u t₀ t₁ k (by dsimp [t₀]; linarith) (by dsimp [t₁]; linarith)) ha1
        (.arrowStep (by dsimp [t₁, t₂]; push_cast; linarith) le_rfl
          (hrec_v t₁ t₂ k (by dsimp [t₁]; linarith) (by dsimp [t₂]; push_cast; linarith)) ha2
          (.residence le_rfl (hrec_u t₂ t₂ (k + 1)
            (by dsimp [t₂]; push_cast; linarith) (by dsimp [t₂]; push_cast; linarith)))))
  refine ⟨⊤, u, v, ω, huv, huv, fun r ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt r
  refine ⟨2 * (k : ℝ) + 1 / 2, ?_, u, Set.mem_singleton u, hping k⟩
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith

/-- Negative non-vacuity witness: on any `Nontrivial` vertex type `V`, there exist a vertex `u`
and a graphical sample `ω` failing `globalSurvivalEvent ⊤ 1 {u}`. -/
theorem exists_not_mem_globalSurvivalEvent [Nontrivial V] :
    ∃ (u : V) (ω : ContactGraphicalSample V),
      ω ∉ globalSurvivalEvent (⊤ : SimpleGraph V) 1 {u} := by
  obtain ⟨u, _⟩ := exists_pair_ne V
  let ω : ContactGraphicalSample V := fun idx _ ↦
    match idx with
    | .inl _ => 1 / 2
    | .inr _ => 2
  refine ⟨u, ω, fun hsurv ↦ ?_⟩
  obtain ⟨y, x, hx, hp⟩ := hsurv 1 zero_le_one
  rw [Set.mem_singleton_iff] at hx; subst hx
  cases hp with
  | residence _ hrec =>
    refine (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hrec (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
    refine (mem_recoveries_canonicalHarrisEnv_iff 1 ω y _).mpr ⟨0, ?_⟩
    simp [recoveryArrival_def, streamArrival_def, ω]
  | @arrowStep _ m _ _ w _ _ hm1 _ harrow _ =>
    rcases (hasActiveArrow_canonicalHarrisEnv_iff (⊤ : SimpleGraph V) 1 ω x w m).mp harrow with
      ⟨_, _, n, hn⟩
    have hs := streamPartialSum_const (by norm_num : (0 : ℝ) ≤ 2) (n + 1)
    have hval : streamArrival 1 n (ω (.inr (x, w))) = 2 * ((n : ℝ) + 1) := by
      simp only [streamArrival_def, zero_lt_one, ↓reduceIte, div_one]
      have : streamPartialSum (n + 1) (ω (.inr (x, w))) = ((n + 1 : ℕ) : ℝ) * 2 := hs
      rw [this]; push_cast; ring
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- Sharpness witness for `1 ≤ d` in Bezuidenhout–Grimmett: at `d = 0`, the strong critical rate
of `intLatticeGraph 0` is infinite. -/
theorem contactStrongCritRate_intLatticeGraph_zero (x : Fin 0 → ℤ) :
    contactStrongCritRate (intLatticeGraph 0) x = ⊤ :=
  contactStrongCritRate_eq_top_of_finite (intLatticeGraph 0) x

/-- Sharpness witness for `3 ≤ d` (and `2 ≤ d`) in the regular-tree phase transition: for every
`d ≤ 1`, the strong critical rate of `regularTreeGraph d` is infinite. -/
theorem contactStrongCritRate_regularTreeGraph_eq_top_of_le_one {d : ℕ} (hd : d ≤ 1)
    (v : RegularTreeVertex d) : contactStrongCritRate (regularTreeGraph d) v = ⊤ := by
  have : Finite (RegularTreeVertex d) := finite_regularTreeVertex_of_le_one hd
  exact contactStrongCritRate_eq_top_of_finite (regularTreeGraph d) v

end Witnesses

end ProbabilityTheory
