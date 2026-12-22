module

public import PaperLib.Probability.ContactProcessPhaseTransition.TreeHitSlab

/-!
# Macro-Tree Second-Moment Survival on Half-Trees

This module establishes the second-moment Paley–Zygmund mechanism on `regularHalfTreeGraph k`
($k \ge 2$):

1. **Finite-subgraph rate monotonicity and reachability persistence**:
   `ProbabilityTheory.mem_infectedSet_subgraphOn_mono_rate`,
   `ProbabilityTheory.exists_mem_infectedSet_pos_of_reachable`, and
   `ProbabilityTheory.contactLocalTheta_pos_of_reachable`.
2. **Separated $K$-ary macro-tree construction**:
   `ProbabilityTheory.macroTreeNode`, `ProbabilityTheory.macroFirstDiff`,
   `ProbabilityTheory.disjoint_macroTreeNode_tubes`, and single-slab disjoint independence
   `ProbabilityTheory.slabSample_inter_tube_measure_eq_mul`.
3. **Supercritical half-tree local survival**:
   `ProbabilityTheory.contactLocalTheta_regularHalfTreeGraph_pos_of_tube_slab` and
   `ProbabilityTheory.contactLocalTheta_regularHalfTreeGraph_pos_of_hitProb_gt` (**Claim (*)**).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory

/-! ### Finite-subgraph monotonicity in rate and reachability persistence of local survival -/

section RateMonotonicityAndReachability

/-- Monotonicity in `rate` of the fixed-time hitting probability inside a finite vertex-restricted
subgraph `G.subgraphOn S`. -/
theorem mem_infectedSet_subgraphOn_mono_rate {V : Type*} (G : SimpleGraph V) (S : Finset V)
    {rate₁ rate₂ t : ℝ} (hrate : rate₁ ≤ rate₂) (ht : 0 ≤ t) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (contactGraphicalMeasure V).real
        {ω | v ∈ (canonicalHarrisEnv rate₁ ω).infectedSet (G.subgraphOn (S : Set V)) rate₁ {u} t} ≤
      (contactGraphicalMeasure V).real
        {ω | v ∈ (canonicalHarrisEnv rate₂ ω).infectedSet
          (G.subgraphOn (S : Set V)) rate₂ {u} t} := by
  classical
  let H : SimpleGraph ↥(S : Set V) := G.induce (S : Set V)
  let u' : ↥(S : Set V) := ⟨u, hu⟩
  let v' : ↥(S : Set V) := ⟨v, hv⟩
  let f : Finset ↥(S : Set V) → ℝ := fun η ↦ if v' ∈ η then 1 else 0
  have hf_mono : Monotone f := by
    intro η₁ η₂ hη
    dsimp only [f]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hη h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hEq : ∀ r : ℝ,
      (contactGraphicalMeasure V).real
          {ω | v ∈ (canonicalHarrisEnv r ω).infectedSet (G.subgraphOn (S : Set V)) r {u} t} =
        contactSemigroup H r t f {u'} := by
    intro r
    have hpre : comapGraphicalSample (Subtype.val : ↥(S : Set V) → V) ⁻¹'
        {ω' | v' ∈ (canonicalHarrisEnv r ω').infectedSet H r {u'} t} =
        {ω | v ∈ (canonicalHarrisEnv r ω).infectedSet (G.subgraphOn (S : Set V)) r {u} t} := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, HarrisEnv.mem_infectedSet, Set.mem_singleton_iff,
        exists_eq_left]
      exact (hasOpenPath_subgraphOn_iff_induce G (S : Set V) r 0 t hu hv ω).symm
    rw [← hpre,
      (measurePreserving_comapGraphicalSample Subtype.val_injective).measureReal_preimage
        (measurableSet_mem_infectedSet H r {u'} v' measurable_const).nullMeasurableSet,
      ← integral_canonicalHarrisEnv_eq_contactSemigroup H r f {u'} ht]
    have hfun : (fun ω' ↦ f (Finset.univ.filter fun x ↦
        @decide (x ∈ (canonicalHarrisEnv r ω').infectedSet H r (({u'} : Finset _) : Set _) t)
          (Classical.propDecidable _))) =
        Set.indicator {ω' | v' ∈ (canonicalHarrisEnv r ω').infectedSet H r {u'} t}
          (1 : ContactGraphicalSample ↥(S : Set V) → ℝ) := by
      ext ω'
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.coe_singleton, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [hfun, integral_indicator_one
      (measurableSet_mem_infectedSet H r {u'} v' measurable_const)]
  rw [hEq rate₁, hEq rate₂]
  exact contactSemigroup_le_of_le hf_mono le_rfl hrate ht {u'}

/-- If `u` and `v` are reachable in `G` and `0 < rate`, then there is an integer time `m : ℕ`
with strictly positive probability that `v ∈ ξ_m^{G, rate, {u}}`. -/
theorem exists_mem_infectedSet_pos_of_reachable {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate : ℝ} (hr : 0 < rate) {u v : V} (huv : G.Reachable u v) :
    ∃ m : ℕ, 0 < (contactGraphicalMeasure V).real
      {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (m : ℝ)} := by
  obtain ⟨p⟩ := huv
  induction p with
  | @nil a =>
    refine ⟨0, ?_⟩
    have hae : {ω : ContactGraphicalSample V |
        a ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {a} ((0 : ℕ) : ℝ)}
        =ᵐ[contactGraphicalMeasure V] Set.univ := by
      filter_upwards [ae_noArrival_at_contactGraphicalMeasure (V := V) hr 0] with ω ⟨hno_rec, _⟩
      simp only [Nat.cast_zero, Set.mem_univ, iff_true, HarrisEnv.mem_infectedSet,
        Set.mem_singleton_iff, exists_eq_left]
      refine .residence le_rfl ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ ⟨h1, h2⟩ hτ ↦ ?_)
      have hτ0 : τ = 0 := le_antisymm h2 h1
      subst hτ0
      obtain ⟨n, hn⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω a 0).mp hτ
      exact hno_rec a n hn
    rw [measureReal_def, measure_congr hae, measure_univ, ENNReal.toReal_one]
    exact zero_lt_one
  | @cons a b c hab q ih =>
    obtain ⟨m, hm_pos⟩ := ih
    let E1 : Set (ContactGraphicalSample V) :=
      {ω | (canonicalHarrisEnv rate (sampleBefore rate 1 ω)).HasOpenPath
        (G.subgraphOn {a, b}) rate 0 a 1 b}
    let E2 : Set (ContactGraphicalSample V) :=
      {ω | c ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {b} (m : ℝ)}
    have hE1_meas : MeasurableSet
        {ω' : ContactGraphicalSample V |
          (canonicalHarrisEnv rate ω').HasOpenPath (G.subgraphOn {a, b}) rate 0 a 1 b} := by
      convert measurableSet_mem_infectedSet (G.subgraphOn {a, b}) rate {a} b
        (ft := fun _ ↦ (1 : ℝ)) measurable_const using 1
      ext ω'
      simp [HarrisEnv.mem_infectedSet]
    have hE2_meas : MeasurableSet E2 := measurableSet_mem_infectedSet G rate {b} c measurable_const
    have hE1_ae : E1 =ᵐ[contactGraphicalMeasure V]
        {ω | (canonicalHarrisEnv rate ω).HasOpenPath (G.subgraphOn {a, b}) rate 0 a 1 b} := by
      filter_upwards [ae_nonexplosive_contactGraphicalMeasure] with ω hlim
      exact hasOpenPath_sampleBefore_iff hr zero_le_one le_rfl le_rfl hlim
    have hE1_pos : 0 < (contactGraphicalMeasure V).real E1 := by
      rw [measureReal_def, measure_congr hE1_ae, ← measureReal_def]
      have hge := singleEdgeJump_prob_ge G hr hab
      have hpos : 0 < Real.exp (-2) * (1 - Real.exp (-rate)) := by
        refine mul_pos (Real.exp_pos _) ?_
        linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)]
      exact hpos.trans_le hge
    have hsub : ∀ᵐ ω ∂(contactGraphicalMeasure V),
        ω ∈ E1 ∩ sampleRestart rate 1 ⁻¹' E2 →
          c ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {a} ((m + 1 : ℕ) : ℝ) := by
      filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
        ae_noArrival_at_contactGraphicalMeasure hr 1] with ω hlim ⟨hno_rec, hno_arr⟩ ⟨h1, h2⟩
      have hp1 : (canonicalHarrisEnv rate ω).HasOpenPath G rate 0 a 1 b :=
        ((hasOpenPath_sampleBefore_iff hr zero_le_one le_rfl le_rfl hlim).mp h1).mono
          (subgraphOn_le G _) le_rfl
      obtain ⟨w, hw, hp2⟩ := h2
      simp only [Set.mem_singleton_iff] at hw
      rw [hw] at hp2
      have hp2' : (canonicalHarrisEnv rate ω).HasOpenPath G rate 1 b (1 + (m : ℝ)) c := by
        have hiff := hasOpenPath_sampleRestart_iff (G := G) hr zero_le_one (a := 0) (b := (m : ℝ))
          le_rfl hlim hno_rec hno_arr (u := b) (v := c)
        simpa only [add_zero] using hiff.mp hp2
      refine ⟨a, rfl, ?_⟩
      have hcast : ((m + 1 : ℕ) : ℝ) = 1 + (m : ℝ) := by push_cast; ring
      rw [hcast]
      exact hp1.trans hp2'
    refine ⟨m + 1, ?_⟩
    have hprod : (contactGraphicalMeasure V).real (E1 ∩ sampleRestart rate 1 ⁻¹' E2) =
        (contactGraphicalMeasure V).real E1 * (contactGraphicalMeasure V).real E2 := by
      have hind := indepFun_sampleBefore_sampleRestart (V := V) rate 1
      have hE1_eq : E1 = sampleBefore rate 1 ⁻¹'
          {ω' | (canonicalHarrisEnv rate ω').HasOpenPath (G.subgraphOn {a, b}) rate 0 a 1 b} := rfl
      rw [hE1_eq, measureReal_def,
        hind.measure_inter_preimage_eq_mul _ _ hE1_meas hE2_meas,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← hE1_eq,
        (measurePreserving_sampleRestart rate 1).measureReal_preimage hE2_meas.nullMeasurableSet]
    have hle : (contactGraphicalMeasure V).real (E1 ∩ sampleRestart rate 1 ⁻¹' E2) ≤
        (contactGraphicalMeasure V).real
          {ω | c ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {a} ((m + 1 : ℕ) : ℝ)} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    exact (mul_pos hE1_pos hm_pos).trans_le (hprod ▸ hle)

/-- Reachability persistence of strictly positive local survival: if `G.Reachable u v`, `0 < rate`,
and `0 < contactLocalTheta G rate {v} v`, then `0 < contactLocalTheta G rate {u} u`. -/
theorem contactLocalTheta_pos_of_reachable {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate : ℝ} (hr : 0 < rate) {u v : V} (huv : G.Reachable u v)
    (hv : 0 < contactLocalTheta G rate {v} v) :
    0 < contactLocalTheta G rate {u} u := by
  obtain ⟨m, hm_pos⟩ := exists_mem_infectedSet_pos_of_reachable G hr huv
  let E1 : Set (ContactGraphicalSample V) :=
    {ω | v ∈ (canonicalHarrisEnv rate (sampleBefore rate (m : ℝ) ω)).infectedSet G rate {u} (m : ℝ)}
  let E2 : Set (ContactGraphicalSample V) := localSurvivalEvent G rate {v} v
  have hE1_ae : E1 =ᵐ[contactGraphicalMeasure V]
      {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {u} (m : ℝ)} := by
    filter_upwards [ae_infectedSet_sampleBefore G hr (Nat.cast_nonneg m) le_rfl {u}] with ω hω
    simp only [E1, mem_ofPred_eq, hω]
  have hE1_pos : 0 < (contactGraphicalMeasure V).real E1 := by
    rw [measureReal_def, measure_congr hE1_ae, ← measureReal_def]
    exact hm_pos
  have hsub : ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ω ∈ E1 ∩ sampleRestart rate (m : ℝ) ⁻¹' E2 → ω ∈ localSurvivalEvent G rate {u} v := by
    filter_upwards [ae_nonexplosive_contactGraphicalMeasure,
      ae_noArrival_at_contactGraphicalMeasure hr (m : ℝ),
      ae_infectedSet_sampleBefore G hr (Nat.cast_nonneg m) le_rfl {u}]
      with ω hlim ⟨hno_rec, hno_arr⟩ hbef ⟨h1, h2⟩ t
    dsimp only [E1, mem_ofPred_eq] at h1
    rw [hbef] at h1
    obtain ⟨u1, hu1, hp1⟩ := h1
    simp only [Set.mem_singleton_iff] at hu1
    rw [hu1] at hp1
    obtain ⟨s, hsgt, w, hw, hp2⟩ := h2 (max t 0)
    simp only [Set.mem_singleton_iff] at hw
    rw [hw] at hp2
    have hp2' : (canonicalHarrisEnv rate ω).HasOpenPath G rate (m : ℝ) v ((m : ℝ) + s) v := by
      have hiff := hasOpenPath_sampleRestart_iff (G := G) hr (Nat.cast_nonneg m) (a := 0) (b := s)
        le_rfl hlim hno_rec hno_arr (u := v) (v := v)
      simpa only [add_zero] using hiff.mp hp2
    refine ⟨(m : ℝ) + s, ?_, u, rfl, hp1.trans hp2'⟩
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hts : t < s := (le_max_left t 0).trans_lt hsgt
    linarith
  have hprod : (contactGraphicalMeasure V).real (E1 ∩ sampleRestart rate (m : ℝ) ⁻¹' E2) =
      (contactGraphicalMeasure V).real E1 * (contactGraphicalMeasure V).real E2 := by
    have hind := indepFun_sampleBefore_sampleRestart (V := V) rate (m : ℝ)
    have hE1_eq : E1 = sampleBefore rate (m : ℝ) ⁻¹'
        {ω' | v ∈ (canonicalHarrisEnv rate ω').infectedSet G rate {u} (m : ℝ)} := rfl
    rw [hE1_eq, measureReal_def,
      hind.measure_inter_preimage_eq_mul _ _
        (measurableSet_mem_infectedSet G rate {u} v measurable_const)
        (measurableSet_localSurvivalEvent G rate {v} v),
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← hE1_eq,
      (measurePreserving_sampleRestart rate (m : ℝ)).measureReal_preimage
        (measurableSet_localSurvivalEvent G rate {v} v).nullMeasurableSet]
  have hloc_v_pos : 0 < contactLocalTheta G rate {u} v := by
    rw [contactLocalTheta_def]
    have hle : (contactGraphicalMeasure V).real (E1 ∩ sampleRestart rate (m : ℝ) ⁻¹' E2) ≤
        (contactGraphicalMeasure V).real (localSurvivalEvent G rate {u} v) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    exact (mul_pos hE1_pos hv).trans_le (hprod ▸ hle)
  have heq : contactLocalTheta G rate {u} u = contactLocalTheta G rate {u} v := by
    rw [contactLocalTheta_def, contactLocalTheta_def, measureReal_def, measureReal_def,
      measure_congr (ae_localSurvivalEvent_eq_of_reachable hr {u} huv)]
  rwa [heq]

end RateMonotonicityAndReachability

/-! ### Separated macro-tree and Paley–Zygmund lower bound on `regularHalfTreeGraph` -/

section MacroTreeSecondMoment

/-- Vertex along a `d`-step macro-path in `regularHalfTreeGraph k`, parameterized by words
`z : Fin d → Fin B → Fin k`, with buffer `List.replicate (R₀ + 1) z₀` at every macro-step. -/
def macroTreeNode {k : ℕ} (hk : 1 ≤ k) (R₀ B d : ℕ) (z : Fin d → Fin B → Fin k) :
    ∀ r : ℕ, r ≤ d → List (Fin k)
  | 0, _ => List.replicate (R₀ + 1) ⟨0, hk⟩
  | r + 1, h =>
      List.replicate (R₀ + 1) ⟨0, hk⟩ ++ List.ofFn (z ⟨r, h⟩) ++
        macroTreeNode hk R₀ B d z r (Nat.le_of_succ_le h)

/-- Base case `r = 0` of `macroTreeNode`. -/
@[simp]
theorem macroTreeNode_zero {k : ℕ} (hk : 1 ≤ k) (R₀ B d : ℕ) (z : Fin d → Fin B → Fin k) :
    macroTreeNode hk R₀ B d z 0 (Nat.zero_le d) = List.replicate (R₀ + 1) ⟨0, hk⟩ := rfl

/-- Recursive step of `macroTreeNode`. -/
@[simp]
theorem macroTreeNode_succ {k : ℕ} (hk : 1 ≤ k) (R₀ B d : ℕ) (z : Fin d → Fin B → Fin k)
    (r : ℕ) (h : r + 1 ≤ d) :
    macroTreeNode hk R₀ B d z (r + 1) h =
      List.replicate (R₀ + 1) ⟨0, hk⟩ ++ List.ofFn (z ⟨r, h⟩) ++
        macroTreeNode hk R₀ B d z r (Nat.le_of_succ_le h) := rfl

/-- Exact length of `macroTreeNode hk R₀ B d z r hr`. -/
theorem length_macroTreeNode {k : ℕ} (hk : 1 ≤ k) (R₀ B d : ℕ) (z : Fin d → Fin B → Fin k)
    (r : ℕ) (h : r ≤ d) :
    (macroTreeNode hk R₀ B d z r h).length = (R₀ + 1) + r * (R₀ + 1 + B) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [macroTreeNode_succ, List.length_append, List.length_replicate, List.length_ofFn,
      ih (Nat.le_of_succ_le h)]
    ring

/-- Suffix monotonicity along `macroTreeNode`. -/
theorem macroTreeNode_suffix_of_le {k : ℕ} (hk : 1 ≤ k) (R₀ B d : ℕ) (z : Fin d → Fin B → Fin k)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ d) :
    macroTreeNode hk R₀ B d z r₁ (h12.trans h2) <:+ macroTreeNode hk R₀ B d z r₂ h2 := by
  induction r₂ with
  | zero =>
    have hr1 : r₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst hr1
    exact List.suffix_refl _
  | succ r₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact List.suffix_refl _
    · have hle : r₁ ≤ r₂ := Nat.lt_succ_iff.mp hlt
      exact (ih hle (Nat.le_of_succ_le h2)).trans
        ⟨List.replicate (R₀ + 1) ⟨0, hk⟩ ++ List.ofFn (z ⟨r₂, h2⟩), rfl⟩

/-- If two macro-words agree on all indices `< r`, then their `macroTreeNode` at depth `r` agree. -/
theorem macroTreeNode_eq_of_prefix_eq {k : ℕ} (hk : 1 ≤ k) (R₀ B d : ℕ)
    {z₁ z₂ : Fin d → Fin B → Fin k} {r : ℕ} (hr : r ≤ d)
    (heq : ∀ i : Fin d, i.val < r → z₁ i = z₂ i) :
    macroTreeNode hk R₀ B d z₁ r hr = macroTreeNode hk R₀ B d z₂ r hr := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [macroTreeNode_succ]
    rw [heq ⟨r, hr⟩ (Nat.lt_succ_self r),
      ih (Nat.le_of_succ_le hr) (fun i hi ↦ heq i (hi.trans (Nat.lt_succ_self r)))]

/-- Each macro-step in branch `0` has graph distance `R₀ + 1 + B`. -/
theorem dist_macroTreeNode_step {k : ℕ} (hk : 1 ≤ k) (R₀ B d : ℕ) (z : Fin d → Fin B → Fin k)
    (r : ℕ) (h : r + 1 ≤ d) :
    (regularTreeBranchGraph k).dist
      (RegularTreeBranch.branch 0 (macroTreeNode hk R₀ B d z r (Nat.le_of_succ_le h)))
      (RegularTreeBranch.branch 0 (macroTreeNode hk R₀ B d z (r + 1) h)) = R₀ + 1 + B := by
  rw [(regularTreeBranchGraph k).dist_comm, macroTreeNode_succ, dist_branch_append_eq]
  simp

/-- Two suffixes of the same list having equal length must be equal. -/
theorem eq_of_isSuffix_of_length_eq {α : Type*} {s₁ s₂ l : List α}
    (h1 : s₁ <:+ l) (h2 : s₂ <:+ l) (hlen : s₁.length = s₂.length) : s₁ = s₂ := by
  rcases h1 with ⟨p₁, hp₁⟩
  rcases h2 with ⟨p₂, hp₂⟩
  have hp_len : p₁.length = p₂.length := by
    have h1' := congr_arg List.length hp₁
    have h2' := congr_arg List.length hp₂
    simp only [List.length_append] at h1' h2'
    omega
  have heq : p₁ ++ s₁ = p₂ ++ s₂ := hp₁.trans hp₂.symm
  exact (List.append_inj heq hp_len).2

/-- First index where two macro-words `z₁, z₂ : Fin d → Fin B → Fin k` differ, or `d` if equal. -/
noncomputable def macroFirstDiff {k B d : ℕ} (z₁ z₂ : Fin d → Fin B → Fin k) : ℕ :=
  if h : ∃ m : ℕ, ∃ hm : m < d, z₁ ⟨m, hm⟩ ≠ z₂ ⟨m, hm⟩ then
    @Nat.find _ (Classical.decPred _) h
  else d

/-- `macroFirstDiff z₁ z₂ ≤ d`. -/
theorem macroFirstDiff_le {k B d : ℕ} (z₁ z₂ : Fin d → Fin B → Fin k) :
    macroFirstDiff z₁ z₂ ≤ d := by
  unfold macroFirstDiff
  split_ifs with h
  · exact (@Nat.find_spec _ (Classical.decPred _) h).1.le
  · exact le_rfl

/-- `z₁` and `z₂` agree on all indices strictly below `macroFirstDiff z₁ z₂`. -/
theorem macroFirstDiff_prefix_eq {k B d : ℕ} (z₁ z₂ : Fin d → Fin B → Fin k)
    {i : Fin d} (hi : i.val < macroFirstDiff z₁ z₂) : z₁ i = z₂ i := by
  unfold macroFirstDiff at hi
  split_ifs at hi with h
  · by_contra hne
    exact @Nat.find_min _ (Classical.decPred _) h i.val hi ⟨i.isLt, hne⟩
  · push Not at h
    exact h i.val i.isLt

/-- If `macroFirstDiff z₁ z₂ < d`, then `z₁` and `z₂` differ at `macroFirstDiff z₁ z₂`. -/
theorem macroFirstDiff_ne {k B d : ℕ} (z₁ z₂ : Fin d → Fin B → Fin k)
    (hlt : macroFirstDiff z₁ z₂ < d) :
    z₁ ⟨macroFirstDiff z₁ z₂, hlt⟩ ≠ z₂ ⟨macroFirstDiff z₁ z₂, hlt⟩ := by
  unfold macroFirstDiff at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (@Nat.find_spec _ (Classical.decPred _) h).2
  · exact absurd hlt (lt_irrefl d)

/-- Disjointness of geodesic tubes at depth `s > r₀ := macroFirstDiff z₁ z₂` for two macro-words. -/
theorem disjoint_macroTreeNode_tubes {k : ℕ} (hk : 1 ≤ k) (R₀ B d : ℕ)
    {z₁ z₂ : Fin d → Fin B → Fin k} {s : ℕ} (hs_gt : macroFirstDiff z₁ z₂ < s) (hs_lt : s < d) :
    Disjoint
      (treeTube k
        (.branch 0 (macroTreeNode hk R₀ B d z₁ s hs_lt.le))
        (.branch 0 (macroTreeNode hk R₀ B d z₁ (s + 1) hs_lt)) R₀ : Set (RegularTreeBranch k))
      (treeTube k
        (.branch 0 (macroTreeNode hk R₀ B d z₂ s hs_lt.le))
        (.branch 0 (macroTreeNode hk R₀ B d z₂ (s + 1) hs_lt)) R₀ : Set (RegularTreeBranch k)) := by
  let r₀ := macroFirstDiff z₁ z₂
  have hr₀_lt : r₀ < d := hs_gt.trans hs_lt
  have hbase_eq :
      macroTreeNode hk R₀ B d z₁ r₀ hr₀_lt.le = macroTreeNode hk R₀ B d z₂ r₀ hr₀_lt.le :=
    macroTreeNode_eq_of_prefix_eq hk R₀ B d hr₀_lt.le (fun i hi ↦ macroFirstDiff_prefix_eq z₁ z₂ hi)
  let s₁ : List (Fin k) := List.ofFn (z₁ ⟨r₀, hr₀_lt⟩) ++ macroTreeNode hk R₀ B d z₁ r₀ hr₀_lt.le
  let s₂ : List (Fin k) := List.ofFn (z₂ ⟨r₀, hr₀_lt⟩) ++ macroTreeNode hk R₀ B d z₂ r₀ hr₀_lt.le
  have hs₁_ne_s₂ : s₁ ≠ s₂ := by
    intro heq
    have hlen : (List.ofFn (z₁ ⟨r₀, hr₀_lt⟩)).length = (List.ofFn (z₂ ⟨r₀, hr₀_lt⟩)).length := by
      simp
    have hof := (List.append_inj heq hlen).1
    exact macroFirstDiff_ne z₁ z₂ hr₀_lt (List.ofFn_injective hof)
  have hs_len : s₁.length = s₂.length := by
    simp only [s₁, s₂, List.length_append, List.length_ofFn, hbase_eq]
  have hsub₁ : ∀ y ∈ treeTube k (.branch 0 (macroTreeNode hk R₀ B d z₁ s hs_lt.le))
      (.branch 0 (macroTreeNode hk R₀ B d z₁ (s + 1) hs_lt)) R₀,
      ∃ l, s₁ <:+ l ∧ y = .branch 0 l := by
    intro y hy
    have hs₁_suf : s₁ <:+ macroTreeNode hk R₀ B d z₁ s hs_lt.le := by
      have hstep : s₁ <:+ macroTreeNode hk R₀ B d z₁ (r₀ + 1) hr₀_lt := by
        rw [macroTreeNode_succ, List.append_assoc]
        exact ⟨List.replicate (R₀ + 1) ⟨0, hk⟩, rfl⟩
      exact hstep.trans (macroTreeNode_suffix_of_le hk R₀ B d z₁ hs_gt hs_lt.le)
    have hbuf : s₁.length + R₀ + 1 ≤ (macroTreeNode hk R₀ B d z₁ s hs_lt.le).length := by
      simp only [s₁, List.length_append, List.length_ofFn, length_macroTreeNode]
      have hle : r₀ + 1 ≤ s := hs_gt
      have hmul : (r₀ + 1) * (R₀ + 1 + B) ≤ s * (R₀ + 1 + B) := Nat.mul_le_mul_right _ hle
      rw [Nat.succ_mul] at hmul
      omega
    exact treeTube_subset_branch_suffix 0 s₁ _ _ R₀ hs₁_suf
      (macroTreeNode_suffix_of_le hk R₀ B d z₁ (Nat.le_succ s) hs_lt) hbuf hy
  have hsub₂ : ∀ y ∈ treeTube k (.branch 0 (macroTreeNode hk R₀ B d z₂ s hs_lt.le))
      (.branch 0 (macroTreeNode hk R₀ B d z₂ (s + 1) hs_lt)) R₀,
      ∃ l, s₂ <:+ l ∧ y = .branch 0 l := by
    intro y hy
    have hs₂_suf : s₂ <:+ macroTreeNode hk R₀ B d z₂ s hs_lt.le := by
      have hstep : s₂ <:+ macroTreeNode hk R₀ B d z₂ (r₀ + 1) hr₀_lt := by
        rw [macroTreeNode_succ, List.append_assoc]
        exact ⟨List.replicate (R₀ + 1) ⟨0, hk⟩, rfl⟩
      exact hstep.trans (macroTreeNode_suffix_of_le hk R₀ B d z₂ hs_gt hs_lt.le)
    have hbuf : s₂.length + R₀ + 1 ≤ (macroTreeNode hk R₀ B d z₂ s hs_lt.le).length := by
      simp only [s₂, List.length_append, List.length_ofFn, length_macroTreeNode]
      have hle : r₀ + 1 ≤ s := hs_gt
      have hmul : (r₀ + 1) * (R₀ + 1 + B) ≤ s * (R₀ + 1 + B) := Nat.mul_le_mul_right _ hle
      rw [Nat.succ_mul] at hmul
      omega
    exact treeTube_subset_branch_suffix 0 s₂ _ _ R₀ hs₂_suf
      (macroTreeNode_suffix_of_le hk R₀ B d z₂ (Nat.le_succ s) hs_lt) hbuf hy
  rw [Set.disjoint_left]
  intro y hy1 hy2
  obtain ⟨l₁, hl₁, rfl⟩ := hsub₁ y hy1
  obtain ⟨l₂, hl₂, heq⟩ := hsub₂ (.branch 0 l₁) hy2
  have hl : l₁ = l₂ := (RegularTreeBranch.branch.inj heq).2
  subst hl
  exact hs₁_ne_s₂ (eq_of_isSuffix_of_length_eq hl₁ hl₂ hs_len)

/-- Pairwise independence inside a single time slab `slabSample rate Δ j` for events supported on
disjoint vertex subsets `S₁, S₂`. -/
theorem slabSample_inter_tube_measure_eq_mul {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate : ℝ} (Δ : ℕ → ℝ) (j : ℕ) {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    {u₁ v₁ u₂ v₂ : V} (hu₁ : u₁ ∈ S₁) (hv₁ : v₁ ∈ S₁) (hu₂ : u₂ ∈ S₂) (hv₂ : v₂ ∈ S₂) :
    let E₁ : Set (ContactGraphicalSample V) :=
      {ω' | v₁ ∈ (canonicalHarrisEnv rate ω').infectedSet (G.subgraphOn S₁) rate {u₁} (Δ j)}
    let E₂ : Set (ContactGraphicalSample V) :=
      {ω' | v₂ ∈ (canonicalHarrisEnv rate ω').infectedSet (G.subgraphOn S₂) rate {u₂} (Δ j)}
    (contactGraphicalMeasure V).real (slabSample rate Δ j ⁻¹' (E₁ ∩ E₂)) =
      (contactGraphicalMeasure V).real (slabSample rate Δ j ⁻¹' E₁) *
        (contactGraphicalMeasure V).real (slabSample rate Δ j ⁻¹' E₂) := by
  intro E₁ E₂
  let u₁' : ↥S₁ := ⟨u₁, hu₁⟩
  let v₁' : ↥S₁ := ⟨v₁, hv₁⟩
  let u₂' : ↥S₂ := ⟨u₂, hu₂⟩
  let v₂' : ↥S₂ := ⟨v₂, hv₂⟩
  let E₁' : Set (ContactGraphicalSample ↥S₁) :=
    {ω' | v₁' ∈ (canonicalHarrisEnv rate ω').infectedSet (G.induce S₁) rate {u₁'} (Δ j)}
  let E₂' : Set (ContactGraphicalSample ↥S₂) :=
    {ω' | v₂' ∈ (canonicalHarrisEnv rate ω').infectedSet (G.induce S₂) rate {u₂'} (Δ j)}
  have hE₁_eq : E₁ = comapGraphicalSample (Subtype.val : ↥S₁ → V) ⁻¹' E₁' := by
    ext ω'
    simp only [E₁, E₁', u₁', v₁', mem_preimage, mem_ofPred_eq, HarrisEnv.mem_infectedSet,
      Set.mem_singleton_iff, exists_eq_left]
    exact hasOpenPath_subgraphOn_iff_induce G S₁ rate 0 (Δ j) hu₁ hv₁ ω'
  have hE₂_eq : E₂ = comapGraphicalSample (Subtype.val : ↥S₂ → V) ⁻¹' E₂' := by
    ext ω'
    simp only [E₂, E₂', u₂', v₂', mem_preimage, mem_ofPred_eq, HarrisEnv.mem_infectedSet,
      Set.mem_singleton_iff, exists_eq_left]
    exact hasOpenPath_subgraphOn_iff_induce G S₂ rate 0 (Δ j) hu₂ hv₂ ω'
  have hcomm₁ : comapGraphicalSample (Subtype.val : ↥S₁ → V) ∘ sampleBefore rate (Δ j) =
      sampleBefore rate (Δ j) ∘ comapGraphicalSample (Subtype.val : ↥S₁ → V) := rfl
  have hcomm₂ : comapGraphicalSample (Subtype.val : ↥S₂ → V) ∘ sampleBefore rate (Δ j) =
      sampleBefore rate (Δ j) ∘ comapGraphicalSample (Subtype.val : ↥S₂ → V) := rfl
  have hE₁'_meas : MeasurableSet E₁' :=
    measurableSet_mem_infectedSet (G.induce S₁) rate {u₁'} v₁' measurable_const
  have hE₂'_meas : MeasurableSet E₂' :=
    measurableSet_mem_infectedSet (G.induce S₂) rate {u₂'} v₂' measurable_const
  have hE₁_meas : MeasurableSet E₁ :=
    hE₁_eq ▸ hE₁'_meas.preimage (measurable_comapGraphicalSample _)
  have hE₂_meas : MeasurableSet E₂ :=
    hE₂_eq ▸ hE₂'_meas.preimage (measurable_comapGraphicalSample _)
  have hid := identDistrib_slabSample (V := V) rate Δ j
  have hmap (S : Set (ContactGraphicalSample V)) (hS : MeasurableSet S) :
      (contactGraphicalMeasure V).real (slabSample rate Δ j ⁻¹' S) =
        (contactGraphicalMeasure V).real (sampleBefore rate (Δ j) ⁻¹' S) := by
    rw [measureReal_def, measureReal_def, hid.measure_mem_eq hS]
  rw [hmap (E₁ ∩ E₂) (hE₁_meas.inter hE₂_meas), hmap E₁ hE₁_meas, hmap E₂ hE₂_meas]
  have hpre₁ : sampleBefore rate (Δ j) ⁻¹' E₁ =
      comapGraphicalSample (Subtype.val : ↥S₁ → V) ⁻¹' (sampleBefore rate (Δ j) ⁻¹' E₁') := by
    rw [hE₁_eq, ← Set.preimage_comp, hcomm₁, Set.preimage_comp]
  have hpre₂ : sampleBefore rate (Δ j) ⁻¹' E₂ =
      comapGraphicalSample (Subtype.val : ↥S₂ → V) ⁻¹' (sampleBefore rate (Δ j) ⁻¹' E₂') := by
    rw [hE₂_eq, ← Set.preimage_comp, hcomm₂, Set.preimage_comp]
  rw [Set.preimage_inter, hpre₁, hpre₂, measureReal_def,
    (indepFun_comapGraphicalSample_of_disjoint hdisj).measure_inter_preimage_eq_mul _ _
      (hE₁'_meas.preimage (measurable_sampleBefore rate (Δ j)))
      (hE₂'_meas.preimage (measurable_sampleBefore rate (Δ j))),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

/-- Elementary Paley–Zygmund lower bound for a finite sum of indicator functions:
if `U = ⋃ z, A z`, then `E[Z]^2 ≤ E[Z^2] * μ.real U`. -/
theorem paleyZygmund_finset_indicator {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i)) :
    (∑ i : ι, μ.real (A i)) ^ 2 ≤
      (∑ i : ι, ∑ j : ι, μ.real (A i ∩ A j)) * μ.real (⋃ i : ι, A i) := by
  let Z : α → ℝ := fun ω ↦ ∑ i : ι, (A i).indicator (1 : α → ℝ) ω
  let U : Set α := ⋃ i : ι, A i
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hA
  let m1 : ℝ := ∑ i : ι, μ.real (A i)
  let m2 : ℝ := ∑ i : ι, ∑ j : ι, μ.real (A i ∩ A j)
  have hA_int (i : ι) : Integrable ((A i).indicator (1 : α → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hA i)
  have hAA_int (i j : ι) : Integrable ((A i ∩ A j).indicator (1 : α → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator ((hA i).inter (hA j))
  have hZ_int : Integrable Z μ := integrable_finsetSum Finset.univ fun i _ ↦ hA_int i
  have hZ_mean : ∫ ω, Z ω ∂μ = m1 := by
    simp only [Z, m1]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hA_int i]
    refine Finset.sum_congr rfl fun i _ ↦ integral_indicator_one (hA i)
  have hZ2_eq : ∀ ω, Z ω ^ 2 =
      ∑ i : ι, ∑ j : ι, (A i ∩ A j).indicator (1 : α → ℝ) ω := by
    intro ω
    simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : ω ∈ A i <;> by_cases hj : ω ∈ A j <;> simp [hi, hj]
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) μ := by
    simp_rw [hZ2_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hAA_int i j
  have hZ2_mean : ∫ ω, Z ω ^ 2 ∂μ = m2 := by
    simp_rw [hZ2_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hAA_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hAA_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ integral_indicator_one ((hA i).inter (hA j))
  have hZU : ∀ ω, Z ω * U.indicator (1 : α → ℝ) ω = Z ω := by
    intro ω
    by_cases hω : ω ∈ U
    · simp [Set.indicator_of_mem hω]
    · have hzero : Z ω = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hni : ω ∉ A i := fun hi ↦ hω (Set.mem_iUnion.mpr ⟨i, hi⟩)
        simp [Set.indicator_of_notMem hni]
      simp [hzero]
  have hU_sq : ∀ ω, U.indicator (1 : α → ℝ) ω ^ 2 = U.indicator (1 : α → ℝ) ω := by
    intro ω
    by_cases hω : ω ∈ U <;> simp [hω]
  let Q : α → ℝ := fun ω ↦ (m2 * U.indicator (1 : α → ℝ) ω - m1 * Z ω) ^ 2
  have hQ_expand : Q = fun ω ↦
      (m2 ^ 2 * U.indicator (1 : α → ℝ) ω - 2 * m2 * m1 * Z ω) + m1 ^ 2 * Z ω ^ 2 := by
    ext ω
    dsimp only [Q]
    have h1 := hZU ω
    have h2 := hU_sq ω
    calc
      (m2 * U.indicator (1 : α → ℝ) ω - m1 * Z ω) ^ 2
          = m2 ^ 2 * U.indicator (1 : α → ℝ) ω ^ 2 -
              2 * m2 * m1 * (Z ω * U.indicator (1 : α → ℝ) ω) +
              m1 ^ 2 * Z ω ^ 2 := by ring
      _ = (m2 ^ 2 * U.indicator (1 : α → ℝ) ω -
              2 * m2 * m1 * Z ω) + m1 ^ 2 * Z ω ^ 2 := by rw [h1, h2]
  have hU_int : Integrable (U.indicator (1 : α → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hU_meas
  have hQ_nn : 0 ≤ ∫ ω, Q ω ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hQ_int : ∫ ω, Q ω ∂μ = m2 * (m2 * μ.real U - m1 ^ 2) := by
    have h1 : Integrable (fun ω ↦ m2 ^ 2 * U.indicator (1 : α → ℝ) ω) μ := hU_int.const_mul _
    have h2 : Integrable (fun ω ↦ 2 * m2 * m1 * Z ω) μ := hZ_int.const_mul _
    have h3 : Integrable (fun ω ↦ m1 ^ 2 * Z ω ^ 2) μ := hZ2_int.const_mul _
    have h12 : Integrable (fun ω ↦ m2 ^ 2 * U.indicator (1 : α → ℝ) ω - 2 * m2 * m1 * Z ω) μ :=
      h1.sub h2
    rw [hQ_expand, integral_add h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator_one hU_meas, hZ_mean, hZ2_mean]
    ring
  rw [hQ_int] at hQ_nn
  change m1 ^ 2 ≤ m2 * μ.real U
  have hm2_nn : 0 ≤ m2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  rcases eq_or_lt_of_le hm2_nn with hm2_eq | hm2_pos
  · have hm1_zero : m1 = 0 := by
      have hle : m1 ≤ m2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdiag := Finset.single_le_sum (f := fun j ↦ μ.real (A i ∩ A j))
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ i)
        simpa only [Set.inter_self] using hdiag
      have hm1_nn : 0 ≤ m1 := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      linarith
    rw [hm1_zero, ← hm2_eq]
    norm_num
  · nlinarith

/-- **Supercritical Macro-Tree Half-Tree Survival**: given supercritical tube-slab parameters
`(R₀, L, T, p_slab)` with `R₀ + 1 < L`, `1 ≤ T`, `0 < p_slab`,
`2 ≤ k ^ (L - (R₀ + 1)) * p_slab ^ 2`, the contact process on `regularHalfTreeGraph k` survives
locally at `[]` with strictly positive probability. -/
theorem contactLocalTheta_regularHalfTreeGraph_pos_of_tube_slab {k : ℕ} (hk : 2 ≤ k)
    {rate : ℝ} (hr : 0 < rate) {R₀ L T : ℕ} {p_slab : ℝ}
    (hL : R₀ + 1 < L) (hT : 1 ≤ T) (hp : 0 < p_slab)
    (hsuper : 2 ≤ (k : ℝ) ^ (L - (R₀ + 1)) * p_slab ^ 2)
    (hprob : ∀ u v : RegularTreeBranch k, (regularTreeBranchGraph k).dist u v = L →
      p_slab ≤ (contactGraphicalMeasure (RegularTreeBranch k)).real
        {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet
          ((regularTreeBranchGraph k).subgraphOn (treeTube k u v R₀ : Set _)) rate {u} (T : ℝ)}) :
    0 < contactLocalTheta (regularHalfTreeGraph k) rate {[]} [] := by
  have hk1 : 1 ≤ k := by omega
  let B : ℕ := L - (R₀ + 1)
  have hB_add : R₀ + 1 + B = L := by omega
  let K : ℕ := k ^ B
  let z₀ : Fin k := ⟨0, hk1⟩
  let buf : List (Fin k) := List.replicate (R₀ + 1) z₀
  let o : RegularTreeBranch k := RegularTreeBranch.base
  let vL : RegularTreeBranch k := treeRayVertex hk1 L
  let p₀ : ℝ := (contactGraphicalMeasure (RegularTreeBranch k)).real
    {ω | vL ∈ (canonicalHarrisEnv rate ω).infectedSet
      ((regularTreeBranchGraph k).subgraphOn (treeTube k o vL R₀ : Set _)) rate {o} (T : ℝ)}
  have hp₀_ge : p_slab ≤ p₀ := by
    apply hprob o vL
    rw [dist_base_regularTreeBranchGraph_eq_depth, depth_treeRayVertex]
  have hp₀_pos : 0 < p₀ := hp.trans_le hp₀_ge
  have hp₀_le_one : p₀ ≤ 1 := by
    dsimp only [p₀]
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hKp₀ : 2 ≤ (K : ℝ) * p₀ ^ 2 := by
    have hsq : p_slab ^ 2 ≤ p₀ ^ 2 := by nlinarith
    have hK_eq : (K : ℝ) = (k : ℝ) ^ (L - (R₀ + 1)) := by push_cast [K, B]; rfl
    rw [hK_eq]
    exact hsuper.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hp₀_eq : ∀ u v : RegularTreeBranch k, (regularTreeBranchGraph k).dist u v = L →
      (contactGraphicalMeasure (RegularTreeBranch k)).real
        {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet
          ((regularTreeBranchGraph k).subgraphOn (treeTube k u v R₀ : Set _)) rate {u} (T : ℝ)} =
        p₀ := by
    intro u v hdist
    apply tube_slab_prob_eq_of_dist_eq hk1 rate R₀ (T : ℝ)
    rw [hdist, dist_base_regularTreeBranchGraph_eq_depth, depth_treeRayVertex]
  -- For every depth d ≥ 1, show P_{halfTree}(buf ∈ ξ_{2*d*T}^{{buf}}) ≥ p₀^2 / 2
  have hdepth : ∀ d : ℕ, 1 ≤ d →
      p₀ ^ 2 / 2 ≤ (contactGraphicalMeasure (List (Fin k))).real
        {ω | buf ∈ (canonicalHarrisEnv rate ω).infectedSet
          (regularHalfTreeGraph k) rate {buf} (((2 * d * T : ℕ) : ℝ))} := by
    intro d hd
    let Ω := Fin d → Fin B → Fin k
    let Δ : ℕ → ℝ := fun _ ↦ (T : ℝ)
    have hΔ_nn : ∀ j, 0 ≤ Δ j := fun _ ↦ Nat.cast_nonneg T
    -- Endpoints of slab j : Fin (2 * d) for leaf z : Ω
    let epU (z : Ω) (j : Fin (2 * d)) : RegularTreeBranch k :=
      if hj : j.val < d then
        .branch 0 (macroTreeNode hk1 R₀ B d z j.val hj.le)
      else
        .branch 0 (macroTreeNode hk1 R₀ B d z (2 * d - 1 - j.val + 1) (by omega))
    let epV (z : Ω) (j : Fin (2 * d)) : RegularTreeBranch k :=
      if hj : j.val < d then
        .branch 0 (macroTreeNode hk1 R₀ B d z (j.val + 1) hj)
      else
        .branch 0 (macroTreeNode hk1 R₀ B d z (2 * d - 1 - j.val) (by omega))
    have hep_dist (z : Ω) (j : Fin (2 * d)) :
        (regularTreeBranchGraph k).dist (epU z j) (epV z j) = L := by
      dsimp only [epU, epV]
      split_ifs with hj
      · rw [dist_macroTreeNode_step hk1 R₀ B d z j.val hj, hB_add]
      · rw [(regularTreeBranchGraph k).dist_comm,
          dist_macroTreeNode_step hk1 R₀ B d z (2 * d - 1 - j.val) (by omega), hB_add]
    let tubeEv (z : Ω) (j : Fin (2 * d)) : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
      {ω' | epV z j ∈ (canonicalHarrisEnv rate ω').infectedSet
        ((regularTreeBranchGraph k).subgraphOn (treeTube k (epU z j) (epV z j) R₀ : Set _))
        rate {epU z j} (T : ℝ)}
    have htubeEv_meas (z : Ω) (j : Fin (2 * d)) : MeasurableSet (tubeEv z j) :=
      measurableSet_mem_infectedSet _ _ _ _ measurable_const
    let A (z : Ω) : Set (ContactGraphicalSample (RegularTreeBranch k)) :=
      ⋂ j : Fin (2 * d), slabSample rate Δ j.val ⁻¹' tubeEv z j
    have hA_meas (z : Ω) : MeasurableSet (A z) :=
      MeasurableSet.iInter fun j ↦ (htubeEv_meas z j).preimage (measurable_slabSample rate Δ j.val)
    have hslab_prob (z : Ω) (j : Fin (2 * d)) :
        (contactGraphicalMeasure (RegularTreeBranch k)).real
          (slabSample rate Δ j.val ⁻¹' tubeEv z j) = p₀ := by
      have hid := identDistrib_slabSample (V := RegularTreeBranch k) rate Δ j.val
      rw [measureReal_def, hid.measure_mem_eq (htubeEv_meas z j)]
      have hae : sampleBefore rate (T : ℝ) ⁻¹' tubeEv z j =ᵐ[contactGraphicalMeasure _]
          tubeEv z j := by
        filter_upwards [ae_infectedSet_sampleBefore
          ((regularTreeBranchGraph k).subgraphOn (treeTube k (epU z j) (epV z j) R₀ : Set _))
          hr (Nat.cast_nonneg T) le_rfl {epU z j}] with ω hω
        simp only [tubeEv, mem_preimage, mem_ofPred_eq, hω]
      rw [measure_congr hae, ← measureReal_def]
      exact hp₀_eq (epU z j) (epV z j) (hep_dist z j)
    have hA_prob (z : Ω) :
        (contactGraphicalMeasure (RegularTreeBranch k)).real (A z) = p₀ ^ (2 * d) := by
      have hind := iIndepFun_slabSample (V := RegularTreeBranch k) rate Δ (2 * d)
      have hA_eq : A z = ⋂ j ∈ (Finset.univ : Finset (Fin (2 * d))),
          slabSample rate Δ j.val ⁻¹' tubeEv z j := by
        ext ω; simp [A]
      rw [hA_eq, measureReal_def,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
          (fun j _ ↦ htubeEv_meas z j),
        ENNReal.toReal_prod]
      simp_rw [← measureReal_def, hslab_prob]
      simp
    have hcard_Ω : (Fintype.card Ω : ℝ) = (K : ℝ) ^ d := by
      have hnat : Fintype.card Ω = K ^ d := by
        simp [Ω, K, Fintype.card_fin]
      exact_mod_cast hnat
    have hm1_eq : ∑ z : Ω, (contactGraphicalMeasure (RegularTreeBranch k)).real (A z) =
        (K : ℝ) ^ d * p₀ ^ (2 * d) := by
      simp_rw [hA_prob]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_Ω]
    -- Second-moment bound for each pair (z₁, z₂)
    have hpair_le (z₁ z₂ : Ω) :
        p₀ ^ 2 * (contactGraphicalMeasure (RegularTreeBranch k)).real (A z₁ ∩ A z₂) ≤
          p₀ ^ (4 * d - 2 * macroFirstDiff z₁ z₂) := by
      let r₀ := macroFirstDiff z₁ z₂
      have hr₀_le : r₀ ≤ d := macroFirstDiff_le z₁ z₂
      rcases eq_or_lt_of_le hr₀_le with hr₀_eq | hr₀_lt
      · have hle : (contactGraphicalMeasure (RegularTreeBranch k)).real (A z₁ ∩ A z₂) ≤
            p₀ ^ (2 * d) := by
          rw [← hA_prob z₁]
          exact measureReal_mono Set.inter_subset_left
        have hexp : 4 * d - 2 * r₀ = 2 * d := by omega
        rw [hexp]
        have hsq_le : p₀ ^ 2 ≤ 1 := by nlinarith
        calc
          p₀ ^ 2 * (contactGraphicalMeasure (RegularTreeBranch k)).real (A z₁ ∩ A z₂)
              ≤ 1 * p₀ ^ (2 * d) := mul_le_mul hsq_le hle measureReal_nonneg zero_le_one
          _ = p₀ ^ (2 * d) := one_mul _
      · have hInter : A z₁ ∩ A z₂ = ⋂ j ∈ (Finset.univ : Finset (Fin (2 * d))),
            slabSample rate Δ j.val ⁻¹' (tubeEv z₁ j ∩ tubeEv z₂ j) := by
          ext ω; simp [A, forall_and]
        have hind := iIndepFun_slabSample (V := RegularTreeBranch k) rate Δ (2 * d)
        rw [hInter, measureReal_def,
          (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
            (fun j _ ↦ (htubeEv_meas z₁ j).inter (htubeEv_meas z₂ j)),
          ENNReal.toReal_prod]
        simp_rw [← measureReal_def]
        let sep : Finset (Fin (2 * d)) :=
          Finset.univ.filter fun j : Fin (2 * d) ↦ r₀ + 1 ≤ j.val ∧ j.val < 2 * d - 1 - r₀
        have hsep_card : sep.card = 2 * d - 2 * r₀ - 2 := by
          have hbij : sep.card = (Finset.Ico (r₀ + 1) (2 * d - 1 - r₀)).card := by
            refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
            · intro j hj
              simp only [sep, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_Ico.mpr hj
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro m hm
              rw [Finset.mem_Ico] at hm
              refine ⟨⟨m, by omega⟩, ?_, rfl⟩
              simp only [sep, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hm
          rw [hbij, Nat.card_Ico]
          omega
        have hcomp_card : (Finset.univ \ sep).card = 2 * r₀ + 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hsep_card]
          omega
        have hfactor_le : ∀ j : Fin (2 * d),
            (contactGraphicalMeasure (RegularTreeBranch k)).real
              (slabSample rate Δ j.val ⁻¹' (tubeEv z₁ j ∩ tubeEv z₂ j)) ≤
              if j ∈ sep then p₀ ^ 2 else p₀ := by
          intro j
          split_ifs with hj
          · simp only [sep, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hdisj : Disjoint
                (treeTube k (epU z₁ j) (epV z₁ j) R₀ : Set (RegularTreeBranch k))
                (treeTube k (epU z₂ j) (epV z₂ j) R₀ : Set (RegularTreeBranch k)) := by
              by_cases hjd : j.val < d
              · dsimp only [epU, epV]
                simp only [hjd, ↓reduceDIte]
                exact disjoint_macroTreeNode_tubes hk1 R₀ B d (by omega) hjd
              · dsimp only [epU, epV]
                simp only [hjd, ↓reduceDIte]
                rw [treeTube_comm k _ (.branch 0 (macroTreeNode hk1 R₀ B d z₁ _ _)),
                  treeTube_comm k _ (.branch 0 (macroTreeNode hk1 R₀ B d z₂ _ _))]
                exact disjoint_macroTreeNode_tubes hk1 R₀ B d (by omega) (by omega)
            have hu1 : epU z₁ j ∈ (treeTube k (epU z₁ j) (epV z₁ j) R₀ : Set _) := by
              rw [Finset.mem_coe, mem_treeTube_iff]; simp
            have hv1 : epV z₁ j ∈ (treeTube k (epU z₁ j) (epV z₁ j) R₀ : Set _) := by
              rw [Finset.mem_coe, mem_treeTube_iff]; simp
            have hu2 : epU z₂ j ∈ (treeTube k (epU z₂ j) (epV z₂ j) R₀ : Set _) := by
              rw [Finset.mem_coe, mem_treeTube_iff]; simp
            have hv2 : epV z₂ j ∈ (treeTube k (epU z₂ j) (epV z₂ j) R₀ : Set _) := by
              rw [Finset.mem_coe, mem_treeTube_iff]; simp
            have hmul := slabSample_inter_tube_measure_eq_mul (regularTreeBranchGraph k)
              (rate := rate) Δ j.val hdisj hu1 hv1 hu2 hv2
            dsimp only at hmul
            rw [hmul, hslab_prob z₁ j, hslab_prob z₂ j, sq]
          · calc
              (contactGraphicalMeasure (RegularTreeBranch k)).real
                  (slabSample rate Δ j.val ⁻¹' (tubeEv z₁ j ∩ tubeEv z₂ j))
                  ≤ (contactGraphicalMeasure (RegularTreeBranch k)).real
                      (slabSample rate Δ j.val ⁻¹' tubeEv z₁ j) :=
                    measureReal_mono (Set.preimage_mono Set.inter_subset_left)
              _ = p₀ := hslab_prob z₁ j
        have hprod_le :
            ∏ j : Fin (2 * d), (contactGraphicalMeasure (RegularTreeBranch k)).real
              (slabSample rate Δ j.val ⁻¹' (tubeEv z₁ j ∩ tubeEv z₂ j)) ≤
              ∏ j : Fin (2 * d), if j ∈ sep then p₀ ^ 2 else p₀ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun j _ ↦ hfactor_le j
        have hprod_eval :
            (∏ j : Fin (2 * d), if j ∈ sep then p₀ ^ 2 else p₀) = p₀ ^ (4 * d - 2 * r₀ - 2) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
            Finset.filter_mem_eq_inter, Finset.univ_inter,
            show (Finset.univ.filter fun j : Fin (2 * d) ↦ j ∉ sep) = Finset.univ \ sep by
              ext j; simp,
            hsep_card, hcomp_card, ← pow_mul, ← pow_add]
          congr 1
          omega
        calc
          p₀ ^ 2 * ∏ j : Fin (2 * d), (contactGraphicalMeasure (RegularTreeBranch k)).real
              (slabSample rate Δ j.val ⁻¹' (tubeEv z₁ j ∩ tubeEv z₂ j))
              ≤ p₀ ^ 2 * p₀ ^ (4 * d - 2 * r₀ - 2) := by
                rw [← hprod_eval]
                exact mul_le_mul_of_nonneg_left hprod_le (sq_nonneg p₀)
          _ = p₀ ^ (4 * d - 2 * r₀) := by
                rw [← pow_add]
                congr 1
                omega
    -- Count pairs with macroFirstDiff = r
    have hcount (r : ℕ) (hr_le : r ≤ d) :
        ((Finset.univ.filter fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2 = r).card : ℝ) ≤
          (K : ℝ) ^ (2 * d - r) := by
      let Target := (Fin r → Fin B → Fin k) × (Fin (d - r) → Fin B → Fin k) ×
        (Fin (d - r) → Fin B → Fin k)
      let φ : Ω × Ω → Target := fun p ↦
        (fun i ↦ p.1 ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩,
         fun i ↦ p.1 ⟨r + i.val, by omega⟩,
         fun i ↦ p.2 ⟨r + i.val, by omega⟩)
      have hinj : Set.InjOn φ
          ((Finset.univ.filter fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2 = r) : Set (Ω × Ω)) := by
        intro p₁ hp₁ p₂ hp₂ hφ
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp₁ hp₂
        have h1 : (φ p₁).1 = (φ p₂).1 := congr_arg Prod.fst hφ
        have h2 : (φ p₁).2.1 = (φ p₂).2.1 := congr_arg (fun t ↦ t.2.1) hφ
        have h3 : (φ p₁).2.2 = (φ p₂).2.2 := congr_arg (fun t ↦ t.2.2) hφ
        apply Prod.ext <;> funext i j
        · by_cases hi : i.val < r
          · exact congr_fun (congr_fun h1 ⟨i.val, hi⟩) j
          · have hsub : i.val - r < d - r := by omega
            have hidx : (⟨r + (i.val - r), by omega⟩ : Fin d) = i := by
              apply Fin.ext; dsimp only; omega
            have := congr_fun (congr_fun h2 ⟨i.val - r, hsub⟩) j
            simpa only [φ, hidx] using this
        · by_cases hi : i.val < r
          · have hp1_eq := macroFirstDiff_prefix_eq p₁.1 p₁.2 (i := i) (hp₁ ▸ hi)
            have hp2_eq := macroFirstDiff_prefix_eq p₂.1 p₂.2 (i := i) (hp₂ ▸ hi)
            have h1ij := congr_fun (congr_fun h1 ⟨i.val, hi⟩) j
            simpa only [φ, hp1_eq, hp2_eq] using h1ij
          · have hsub : i.val - r < d - r := by omega
            have hidx : (⟨r + (i.val - r), by omega⟩ : Fin d) = i := by
              apply Fin.ext; dsimp only; omega
            have := congr_fun (congr_fun h3 ⟨i.val - r, hsub⟩) j
            simpa only [φ, hidx] using this
      have hcard_le : (Finset.univ.filter fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2 = r).card ≤
          Fintype.card Target := by
        calc
          (Finset.univ.filter fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2 = r).card
              = ((Finset.univ.filter fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2 = r).image φ).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset Target).card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card Target := Finset.card_univ
      have hcard_T : Fintype.card Target = K ^ (2 * d - r) := by
        simp only [Target, K, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
        congr 1
        omega
      rw [hcard_T] at hcard_le
      exact_mod_cast hcard_le
    -- Aggregate second moment over r = 0..d
    have hm2_bound :
        p₀ ^ 2 * ∑ z₁ : Ω, ∑ z₂ : Ω,
          (contactGraphicalMeasure (RegularTreeBranch k)).real (A z₁ ∩ A z₂) ≤
          2 * ((K : ℝ) ^ d * p₀ ^ (2 * d)) ^ 2 := by
      have hgeom : ∑ r ∈ Finset.range (d + 1), (((K : ℝ) * p₀ ^ 2)⁻¹) ^ r ≤ 2 := by
        have hterm : ∀ r ∈ Finset.range (d + 1),
            (((K : ℝ) * p₀ ^ 2)⁻¹) ^ r ≤ ((1 / 2 : ℝ)) ^ r := fun r _ ↦
          pow_le_pow_left₀ (by positivity)
            (by rw [one_div]; exact inv_anti₀ zero_lt_two hKp₀) r
        have hsum_half : ∑ r ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ r ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hcalc : ((1 / 2 : ℝ) ^ (d + 1) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (d + 1) := by ring
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 1) := by positivity
          rw [hcalc]
          linarith
        exact (Finset.sum_le_sum hterm).trans hsum_half
      have hfib :
          p₀ ^ 2 * ∑ z₁ : Ω, ∑ z₂ : Ω,
              (contactGraphicalMeasure (RegularTreeBranch k)).real (A z₁ ∩ A z₂) =
            ∑ r ∈ Finset.range (d + 1),
              ∑ p ∈ Finset.univ.filter (fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2 = r),
                p₀ ^ 2 * (contactGraphicalMeasure (RegularTreeBranch k)).real (A p.1 ∩ A p.2) := by
        rw [← Fintype.sum_prod_type', Finset.mul_sum]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2)
          (s := Finset.univ) (t := Finset.range (d + 1))]
        intro p _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (macroFirstDiff_le p.1 p.2))
      rw [hfib]
      calc
        ∑ r ∈ Finset.range (d + 1),
            ∑ p ∈ Finset.univ.filter (fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2 = r),
              p₀ ^ 2 * (contactGraphicalMeasure (RegularTreeBranch k)).real (A p.1 ∩ A p.2)
            ≤ ∑ r ∈ Finset.range (d + 1),
                (K : ℝ) ^ (2 * d - r) * p₀ ^ (4 * d - 2 * r) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              calc
                ∑ p ∈ Finset.univ.filter (fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2 = r),
                    p₀ ^ 2 * (contactGraphicalMeasure (RegularTreeBranch k)).real (A p.1 ∩ A p.2)
                    ≤ ∑ _p ∈ Finset.univ.filter (fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2 = r),
                        p₀ ^ (4 * d - 2 * r) := by
                      refine Finset.sum_le_sum fun p hp ↦ ?_
                      have hfd : macroFirstDiff p.1 p.2 = r := (Finset.mem_filter.mp hp).2
                      simpa only [hfd] using hpair_le p.1 p.2
                _ = ((Finset.univ.filter fun p : Ω × Ω ↦ macroFirstDiff p.1 p.2 = r).card : ℝ) *
                      p₀ ^ (4 * d - 2 * r) := by simp
                _ ≤ (K : ℝ) ^ (2 * d - r) * p₀ ^ (4 * d - 2 * r) :=
                      mul_le_mul_of_nonneg_right (hcount r hr_le) (by positivity)
        _ = ((K : ℝ) ^ d * p₀ ^ (2 * d)) ^ 2 *
              ∑ r ∈ Finset.range (d + 1), (((K : ℝ) * p₀ ^ 2)⁻¹) ^ r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              have h1 : (K : ℝ) ^ (2 * d - r) * (K : ℝ) ^ r = (K : ℝ) ^ (2 * d) := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
              have h2 : p₀ ^ (4 * d - 2 * r) * p₀ ^ (2 * r) = p₀ ^ (4 * d) := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
              have hinv : (((K : ℝ) * p₀ ^ 2)⁻¹) ^ r = ((K : ℝ) ^ r * p₀ ^ (2 * r))⁻¹ := by
                rw [inv_pow, mul_pow, ← pow_mul, mul_comm 2 r, mul_inv]
              rw [hinv, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2,
                show 2 * d * 2 = 4 * d by ring, ← h1, ← h2]
              have hne1 : (K : ℝ) ^ r ≠ 0 := by positivity
              have hne2 : p₀ ^ (2 * r) ≠ 0 := by positivity
              field_simp
        _ ≤ ((K : ℝ) ^ d * p₀ ^ (2 * d)) ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
        _ = 2 * ((K : ℝ) ^ d * p₀ ^ (2 * d)) ^ 2 := mul_comm _ _
    -- Paley–Zygmund gives P(⋃ z, A z) ≥ p₀^2 / 2
    have hUnion_ge : p₀ ^ 2 / 2 ≤
        (contactGraphicalMeasure (RegularTreeBranch k)).real (⋃ z : Ω, A z) := by
      have hpz := paleyZygmund_finset_indicator (contactGraphicalMeasure (RegularTreeBranch k))
        A hA_meas
      rw [hm1_eq] at hpz
      have hm1_sq_pos : 0 < ((K : ℝ) ^ d * p₀ ^ (2 * d)) ^ 2 := by positivity
      have hmul_le : p₀ ^ 2 * ((K : ℝ) ^ d * p₀ ^ (2 * d)) ^ 2 ≤
          (2 * ((K : ℝ) ^ d * p₀ ^ (2 * d)) ^ 2) *
            (contactGraphicalMeasure (RegularTreeBranch k)).real (⋃ z : Ω, A z) := by
        calc
          p₀ ^ 2 * ((K : ℝ) ^ d * p₀ ^ (2 * d)) ^ 2
              ≤ p₀ ^ 2 * ((∑ z₁ : Ω, ∑ z₂ : Ω,
                  (contactGraphicalMeasure (RegularTreeBranch k)).real (A z₁ ∩ A z₂)) *
                    (contactGraphicalMeasure (RegularTreeBranch k)).real (⋃ z : Ω, A z)) :=
                mul_le_mul_of_nonneg_left hpz (sq_nonneg p₀)
          _ = (p₀ ^ 2 * ∑ z₁ : Ω, ∑ z₂ : Ω,
                  (contactGraphicalMeasure (RegularTreeBranch k)).real (A z₁ ∩ A z₂)) *
                (contactGraphicalMeasure (RegularTreeBranch k)).real (⋃ z : Ω, A z) := by ring
          _ ≤ (2 * ((K : ℝ) ^ d * p₀ ^ (2 * d)) ^ 2) *
                (contactGraphicalMeasure (RegularTreeBranch k)).real (⋃ z : Ω, A z) :=
                mul_le_mul_of_nonneg_right hm2_bound measureReal_nonneg
      nlinarith
    -- Every sample in ⋃ z, A z (a.s.) yields an open path in regularHalfTreeGraph k from buf to buf
    have hUnion_sub : ∀ᵐ ω ∂(contactGraphicalMeasure (RegularTreeBranch k)),
        ω ∈ (⋃ z : Ω, A z) →
          buf ∈ (canonicalHarrisEnv rate
            (comapGraphicalSample (halfTreeToBranchEmb k 0) ω)).infectedSet
              (regularHalfTreeGraph k) rate {buf} (((2 * d * T : ℕ) : ℝ)) := by
      have hall : ∀ᵐ ω ∂(contactGraphicalMeasure (RegularTreeBranch k)),
          ∀ (z : Ω) (j : Fin (2 * d)),
            (canonicalHarrisEnv rate (slabSample rate Δ j.val ω)).HasOpenPath
              ((regularTreeBranchGraph k).subgraphOn (treeTube k (epU z j) (epV z j) R₀ : Set _))
              rate 0 (epU z j) (T : ℝ) (epV z j) →
            (canonicalHarrisEnv rate ω).HasOpenPath
              ((regularTreeBranchGraph k).subgraphOn (treeTube k (epU z j) (epV z j) R₀ : Set _))
              rate (∑ i ∈ Finset.range j.val, Δ i) (epU z j)
              ((∑ i ∈ Finset.range j.val, Δ i) + (T : ℝ)) (epV z j) := by
        rw [ae_all_iff]
        intro z
        rw [ae_all_iff]
        intro j
        filter_upwards [ae_slabSample_hasOpenPath_iff
          ((regularTreeBranchGraph k).subgraphOn (treeTube k (epU z j) (epV z j) R₀ : Set _))
          hr hΔ_nn j.val] with ω hω hp
        simpa only [add_zero, Δ] using (hω 0 (T : ℝ) (epU z j) (epV z j) le_rfl le_rfl).mp hp
      filter_upwards [hall,
        ae_noArrival_at_contactGraphicalMeasure (V := RegularTreeBranch k) hr 0]
        with ω hω ⟨hno_rec0, _⟩ hmem
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hmem
      -- Show inductively that for every m ≤ 2*d there is an open path in regularHalfTreeGraph k
      -- from buf at time 0 to vertex m along the out-and-back walk at time m * T
      let vert (m : ℕ) (hm : m ≤ 2 * d) : List (Fin k) :=
        if h1 : m ≤ d then macroTreeNode hk1 R₀ B d z m h1
        else macroTreeNode hk1 R₀ B d z (2 * d - m) (by omega)
      have hwalk : ∀ m : ℕ, ∀ hm : m ≤ 2 * d,
          (canonicalHarrisEnv rate
            (comapGraphicalSample (halfTreeToBranchEmb k 0) ω)).HasOpenPath
            (regularHalfTreeGraph k) rate 0 buf ((m : ℝ) * (T : ℝ)) (vert m hm) := by
        intro m
        induction m with
        | zero =>
          intro hm
          simp only [Nat.cast_zero, zero_mul, vert, Nat.zero_le, ↓reduceDIte, macroTreeNode_zero]
          refine .residence le_rfl ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
            fun τ ⟨h1, h2⟩ hτ ↦ ?_)
          have hτ0 : τ = 0 := le_antisymm h2 h1
          subst hτ0
          obtain ⟨n, hn⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate _ buf 0).mp hτ
          exact hno_rec0 (halfTreeToBranchEmb k 0 buf) n hn
        | succ m ih =>
          intro hm
          have hprev := ih (Nat.le_of_succ_le hm)
          let j : Fin (2 * d) := ⟨m, hm⟩
          have hzj : ω ∈ slabSample rate Δ j.val ⁻¹' tubeEv z j := Set.mem_iInter.mp hz j
          obtain ⟨u1, hu1, hp_slab⟩ := hzj
          simp only [Set.mem_singleton_iff] at hu1
          rcases hu1 with rfl
          have hp_full := hω z j hp_slab
          have hsum_Δ : ∑ i ∈ Finset.range m, Δ i = (m : ℝ) * (T : ℝ) := by
            simp [Δ]
          have hsum_succ : ((m + 1 : ℕ) : ℝ) * (T : ℝ) = (m : ℝ) * (T : ℝ) + (T : ℝ) := by
            push_cast; ring
          rw [hsum_Δ] at hp_full
          -- Verify tube stays in Set.range (halfTreeToBranchEmb k 0)
          have htube_sub : (treeTube k (epU z j) (epV z j) R₀ : Set _) ⊆
              Set.range (halfTreeToBranchEmb k 0) := by
            intro y hy
            have hres : ∃ l, ([] : List (Fin k)) <:+ l ∧ y = .branch 0 l := by
              by_cases hmd : m < d
              · dsimp only [epU, epV, j] at hy
                simp only [hmd, ↓reduceDIte] at hy
                have hbuf : ([] : List (Fin k)).length + R₀ + 1 ≤
                    (macroTreeNode hk1 R₀ B d z m hmd.le).length := by
                  rw [length_macroTreeNode]; simp
                exact treeTube_subset_branch_suffix 0 [] _ _ R₀ List.nil_suffix
                  (macroTreeNode_suffix_of_le hk1 R₀ B d z (Nat.le_succ m) hmd) hbuf hy
              · dsimp only [epU, epV, j] at hy
                simp only [hmd, ↓reduceDIte] at hy
                rw [treeTube_comm] at hy
                have hbuf : ([] : List (Fin k)).length + R₀ + 1 ≤
                    (macroTreeNode hk1 R₀ B d z (2 * d - 1 - m) (by omega)).length := by
                  rw [length_macroTreeNode]; simp
                exact treeTube_subset_branch_suffix 0 [] _ _ R₀ List.nil_suffix
                  (macroTreeNode_suffix_of_le hk1 R₀ B d z (Nat.le_succ _) (by omega)) hbuf hy
            obtain ⟨l, _, rfl⟩ := hres
            exact ⟨l, rfl⟩
          -- Identify epU z j = branch 0 (vert m) and epV z j = branch 0 (vert (m + 1))
          have hepU_eq : epU z j = .branch 0 (vert m (Nat.le_of_succ_le hm)) := by
            dsimp only [epU, vert, j]
            by_cases hmd : m < d
            · simp only [hmd, hmd.le, ↓reduceDIte]
            · have hnot : ¬ (m ≤ d) ∨ m = d := by omega
              rcases hnot with hgt | rfl
              · simp only [hmd, hgt, ↓reduceDIte]
                congr 2; omega
              · simp only [lt_irrefl, ↓reduceDIte, le_rfl]
                congr 2; omega
          have hepV_eq : epV z j = .branch 0 (vert (m + 1) hm) := by
            dsimp only [epV, vert, j]
            by_cases hmd : m < d
            · simp only [hmd, Nat.succ_le_of_lt hmd, ↓reduceDIte]
            · have hnot : ¬ (m + 1 ≤ d) := by omega
              simp only [hmd, hnot, ↓reduceDIte]
              congr 2; omega
          rw [hepU_eq, hepV_eq] at hp_full htube_sub
          have hp_half := hasOpenPath_halfTree_of_subgraphOn_branch 0 htube_sub rate _ _ ω hp_full
          rw [hsum_succ]
          exact hprev.trans hp_half
      have hfinal := hwalk (2 * d) le_rfl
      have hvert_end : vert (2 * d) le_rfl = buf := by
        dsimp only [vert]
        have hnot : ¬ (2 * d ≤ d) := by omega
        simp only [hnot, ↓reduceDIte, Nat.sub_self, macroTreeNode_zero, buf]
        rfl
      rw [hvert_end] at hfinal
      refine ⟨buf, rfl, ?_⟩
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hfinal
    have hpre_prob : (contactGraphicalMeasure (List (Fin k))).real
        {ω | buf ∈ (canonicalHarrisEnv rate ω).infectedSet
          (regularHalfTreeGraph k) rate {buf} (((2 * d * T : ℕ) : ℝ))} =
        (contactGraphicalMeasure (RegularTreeBranch k)).real
          {ω | buf ∈ (canonicalHarrisEnv rate
            (comapGraphicalSample (halfTreeToBranchEmb k 0) ω)).infectedSet
              (regularHalfTreeGraph k) rate {buf} (((2 * d * T : ℕ) : ℝ))} := by
      exact ((measurePreserving_comapGraphicalSample
        (halfTreeToBranchEmb k 0).injective).measureReal_preimage
          (measurableSet_mem_infectedSet _ _ _ _ measurable_const).nullMeasurableSet).symm
    rw [hpre_prob]
    exact hUnion_ge.trans (by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hUnion_sub))
  -- Reverse Fatou: P(buf ∈ ξ_{2*d*T} i.o.) ≥ p₀^2 / 2, hence contactLocalTheta {buf} buf > 0
  have hloc_buf : 0 < contactLocalTheta (regularHalfTreeGraph k) rate {buf} buf := by
    let c : ℝ := p₀ ^ 2 / 2
    have hc_pos : 0 < c := by positivity
    let E (d : ℕ) : Set (ContactGraphicalSample (List (Fin k))) :=
      {ω | buf ∈ (canonicalHarrisEnv rate ω).infectedSet
        (regularHalfTreeGraph k) rate {buf} (((2 * (d + 1) * T : ℕ) : ℝ))}
    have hE_meas (d : ℕ) : MeasurableSet (E d) :=
      measurableSet_mem_infectedSet _ _ _ _ measurable_const
    have hE_ge (d : ℕ) : ENNReal.ofReal c ≤ contactGraphicalMeasure (List (Fin k)) (E d) := by
      have h1 : c ≤ (contactGraphicalMeasure (List (Fin k))).real (E d) :=
        hdepth (d + 1) (Nat.succ_pos d)
      rw [measureReal_def] at h1
      exact (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_toReal_le
    let U (N : ℕ) : Set (ContactGraphicalSample (List (Fin k))) := ⋃ d ≥ N, E d
    have hU_meas (N : ℕ) : MeasurableSet (U N) :=
      MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun _ ↦ hE_meas d
    have hU_anti : Antitone U := fun N₁ N₂ hN ω hω ↦ by
      simp only [U, Set.mem_iUnion] at hω ⊢
      obtain ⟨d, hd, hEd⟩ := hω
      exact ⟨d, hN.trans hd, hEd⟩
    have hU_ge (N : ℕ) : ENNReal.ofReal c ≤ contactGraphicalMeasure (List (Fin k)) (U N) :=
      (hE_ge N).trans (measure_mono (Set.subset_iUnion₂_of_subset N le_rfl Set.Subset.rfl))
    have hInter_ge : ENNReal.ofReal c ≤ contactGraphicalMeasure (List (Fin k)) (⋂ N, U N) :=
      ge_of_tendsto (MeasureTheory.tendsto_measure_iInter_atTop
        (fun N ↦ (hU_meas N).nullMeasurableSet) hU_anti ⟨0, measure_ne_top _ _⟩)
        (Eventually.of_forall hU_ge)
    have hInter_sub : (⋂ N, U N) ⊆ localSurvivalEvent (regularHalfTreeGraph k) rate {buf} buf := by
      intro ω hω t
      obtain ⟨N, hN⟩ := exists_nat_gt t
      have hωN : ω ∈ U N := Set.mem_iInter.mp hω N
      simp only [U, Set.mem_iUnion] at hωN
      obtain ⟨d, hd, hEd⟩ := hωN
      refine ⟨((2 * (d + 1) * T : ℕ) : ℝ), ?_, hEd⟩
      have h1 : (N : ℝ) ≤ ((2 * (d + 1) * T : ℕ) : ℝ) := by
        have hnat : N ≤ 2 * (d + 1) * T := by nlinarith
        exact_mod_cast hnat
      exact hN.trans_le h1
    have hloc_real : c ≤ contactLocalTheta (regularHalfTreeGraph k) rate {buf} buf := by
      rw [contactLocalTheta_def, measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
        (hInter_ge.trans (measure_mono hInter_sub))
    exact hc_pos.trans_le hloc_real
  -- Push from {buf} back to {[]} via reachability in regularHalfTreeGraph k
  have hreach : (regularHalfTreeGraph k).Reachable [] buf := by
    have haux : ∀ l : List (Fin k), (regularHalfTreeGraph k).Reachable [] l := by
      intro l
      induction l with
      | nil => exact Reachable.refl []
      | cons c l' ih =>
        exact ih.trans (Adj.reachable (regularHalfTreeGraph_adj.mpr (Or.inl rfl)))
    exact haux buf
  exact contactLocalTheta_pos_of_reachable (regularHalfTreeGraph k) hr hreach hloc_buf

/-- **Claim (*)**: if `2 ≤ k`, `0 < rate`, and `(1 / √k)^{n₀} < treeHitProb hk rate n₀` for some
`n₀ ≥ 1`, then the contact process on `regularHalfTreeGraph k` survives locally at `[]`. -/
theorem contactLocalTheta_regularHalfTreeGraph_pos_of_hitProb_gt {k : ℕ} (hk : 2 ≤ k)
    {rate : ℝ} (hr : 0 < rate) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hhit : (1 / Real.sqrt (k : ℝ)) ^ n₀ < treeHitProb (by omega : 1 ≤ k) rate n₀) :
    0 < contactLocalTheta (regularHalfTreeGraph k) rate {[]} [] := by
  obtain ⟨R₀, L, T, p_slab, hL, hT, hp, hsuper, hprob⟩ :=
    exists_tube_slab_supercritical hk hr hn₀ hhit
  exact contactLocalTheta_regularHalfTreeGraph_pos_of_tube_slab hk hr hL hT hp hsuper hprob

end MacroTreeSecondMoment

end ProbabilityTheory
