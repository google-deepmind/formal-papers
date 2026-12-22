module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.CountableBellman

import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Visible Symmetry, Quotient MDPs, and Policy Pullback for Countable-State MDPs

Homomorphic state--action aggregation theory for infinite-horizon discounted Markov decision
processes (`ProbabilityTheory.CountableMDP`): visible symmetries on state and admissible
state--action pairs (Zinkevich and Balch 2001; Joosten and K\"ufer 2022), identification
multiplicities and simple symmetries, quotient and simple-quotient MDPs, fiber-preserving policy
pullbacks and the Ravindran--Barto optimality theorem (Ravindran and Barto 2001), and concrete
positive and negative witnesses on finite state spaces.

## Main declarations

- `ProbabilityTheory.CountableMDP.VisibleSymmetry`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.blockDyn`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.IsSimple`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.identClass`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.identMult`: visible symmetry equivalence
  relations on states and admissible state--action pairs, block transition-reward probabilities,
  simple symmetry predicate, and action-identification multiplicity $N_\Psi(s, a)$.
- `ProbabilityTheory.CountableMDP.VisibleSymmetry.quotientMDP`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.simpleQuotientMDP`: reduced quotient MDP on
  state and state--action equivalence classes, and simple quotient MDP on `Quotient sim.stateRel`
  and `A`.
- `ProbabilityTheory.CountableMDP.VisibleSymmetry.IsQuotientPullbackPolicy`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.valueFn_eq_of_isQuotientPullbackPolicy`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.pullbackPolicy`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.isQuotientPullbackPolicy_pullbackPolicy`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.valueFn_pullbackPolicy`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.isOptimalPolicy_pullbackPolicy`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.optValueFn_eq_quotientMDP`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.simplePullbackPolicy`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.valueFn_simplePullbackPolicy`,
  `ProbabilityTheory.CountableMDP.VisibleSymmetry.isOptimalPolicy_simplePullbackPolicy`:
  value preservation under fiber-preserving policy pullbacks, uniform pullback optimality
  (Ravindran--Barto theorem), and simple-quotient policy lifting.
- `ProbabilityTheory.CountableMDP.exists_visibleSymmetry_nonSimple_optimal_witness`,
  `ProbabilityTheory.CountableMDP.exists_no_nontrivial_visibleSymmetry_bool`: concrete non-simple
  symmetry witness combining action permutation and multiplicity-2 action identification, and
  asymmetric 2-state witness admitting no nontrivial visible symmetry.

## References

* Tobias Joosten, Karl-Heinz Küfer, *Hidden Symmetries and Model Reduction in Markov Decision
  Processes: Explained and Applied to the Multi-period Newsvendor Problem*, arXiv:2209.10295
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

universe u v

namespace ProbabilityTheory

namespace CountableMDP

section SymmetryDef

variable {S : Type u} {A : Type v}

/-- A visible symmetry on a countable-state MDP `M` consists of equivalence relations `stateRel` on
states and `actionRel` on admissible state--action pairs such that `actionRel` refines `stateRel`,
admissible actions lift across equivalent states, and block next-state--reward transition
probabilities are invariant under `actionRel`. -/
structure VisibleSymmetry (M : CountableMDP S A) where
  /-- Equivalence relation $\sim_S$ partitioning the state space `S`. -/
  stateRel : Setoid S
  /-- Equivalence relation $\sim_\Psi$ partitioning the admissible state--action pairs $\Psi$. -/
  actionRel : Setoid (Σ s : S, {a : A // a ∈ M.admissible s})
  /-- State compatibility: equivalent state--action pairs lie over equivalent states. -/
  actionRel_state :
    ∀ p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s}, actionRel p₁ p₂ → stateRel p₁.1 p₂.1
  /-- Action lifting: any admissible pair at `p₁.1` admits an equivalent action at `s₂ ~_S p₁.1`. -/
  lift_action :
    ∀ (p₁ : Σ s : S, {a : A // a ∈ M.admissible s}) (s₂ : S),
      stateRel p₁.1 s₂ → ∃ a₂ : {a : A // a ∈ M.admissible s₂}, actionRel p₁ ⟨s₂, a₂⟩
  /-- Block transition-reward invariance across `actionRel`-equivalent state--action pairs. -/
  block_dyn_eq :
    ∀ (p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s}),
      actionRel p₁ p₂ →
      ∀ (q : Quotient stateRel) (r : ℝ),
        (∑' s' : S, @ite ℝ≥0∞ (Quotient.mk stateRel s' = q) (Classical.propDecidable _)
          (M.dyn p₁.1 p₁.2.val p₁.2.property (s', r)) 0) =
        (∑' s' : S, @ite ℝ≥0∞ (Quotient.mk stateRel s' = q) (Classical.propDecidable _)
          (M.dyn p₂.1 p₂.2.val p₂.2.property (s', r)) 0)

/-- Extensionality for `CountableMDP.VisibleSymmetry` via equality of state and action relations. -/
@[ext]
theorem VisibleSymmetry.ext {M : CountableMDP S A} {sim₁ sim₂ : VisibleSymmetry M}
    (hs : sim₁.stateRel = sim₂.stateRel) (ha : sim₁.actionRel = sim₂.actionRel) :
    sim₁ = sim₂ := by
  cases sim₁; cases sim₂; cases hs; cases ha; rfl

namespace VisibleSymmetry

variable {M : CountableMDP S A} (sim : VisibleSymmetry M)

/-- Block transition-reward probability $\sum_{s' \in q} p(s', r \mid s, a)$ into a state
equivalence class `q : Quotient sim.stateRel` with reward `r : ℝ`. -/
@[expose]
def blockDyn (p : Σ s : S, {a : A // a ∈ M.admissible s})
    (q : Quotient sim.stateRel) (r : ℝ) : ℝ≥0∞ :=
  ∑' s' : S, @ite ℝ≥0∞ (Quotient.mk sim.stateRel s' = q) (Classical.propDecidable _)
    (M.dyn p.1 p.2.val p.2.property (s', r)) 0

/-- Definitional unfolding of `VisibleSymmetry.blockDyn`. -/
lemma blockDyn_def (p : Σ s : S, {a : A // a ∈ M.admissible s})
    (q : Quotient sim.stateRel) (r : ℝ) :
    sim.blockDyn p q r =
      ∑' s' : S, @ite ℝ≥0∞ (Quotient.mk sim.stateRel s' = q) (Classical.propDecidable _)
        (M.dyn p.1 p.2.val p.2.property (s', r)) 0 := by rfl

/-- Invariance of `blockDyn` under `sim.actionRel`. -/
lemma blockDyn_congr {p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s}}
    (hrel : sim.actionRel p₁ p₂) (q : Quotient sim.stateRel) (r : ℝ) :
    sim.blockDyn p₁ q r = sim.blockDyn p₂ q r :=
  sim.block_dyn_eq p₁ p₂ hrel q r

/-- A visible symmetry is simple if `actionRel`-equivalent pairs share the same underlying
action label in `A`. -/
@[expose]
def IsSimple : Prop :=
  ∀ p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s}, sim.actionRel p₁ p₂ → p₁.2.val = p₂.2.val

/-- Definitional unfolding of `VisibleSymmetry.IsSimple`. -/
lemma isSimple_def :
    sim.IsSimple =
      (∀ p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s},
        sim.actionRel p₁ p₂ → p₁.2.val = p₂.2.val) := by rfl

/-- Characterization of `VisibleSymmetry.IsSimple`. -/
@[simp, grind =]
lemma isSimple_iff :
    sim.IsSimple ↔
      ∀ p₁ p₂ : Σ s : S, {a : A // a ∈ M.admissible s}, sim.actionRel p₁ p₂ → p₁.2.val = p₂.2.val :=
  Iff.rfl

/-- Finite fiber of admissible actions at `s` equivalent to `(s, a)` under `sim.actionRel`. -/
@[expose]
def identClass (s : S) (a : A) (ha : a ∈ M.admissible s) :
    Finset {a' : A // a' ∈ M.admissible s} :=
  @Finset.filter _ (fun a' ↦ sim.actionRel ⟨s, ⟨a, ha⟩⟩ ⟨s, a'⟩)
    (fun _ ↦ Classical.propDecidable _) (M.admissible s).attach

/-- Membership characterization for `VisibleSymmetry.identClass`. -/
@[simp, grind =]
lemma mem_identClass_iff {s : S} {a : A} {ha : a ∈ M.admissible s}
    {a' : {a' : A // a' ∈ M.admissible s}} :
    a' ∈ sim.identClass s a ha ↔ sim.actionRel ⟨s, ⟨a, ha⟩⟩ ⟨s, a'⟩ := by
  simp [identClass]

/-- Every admissible action belongs to its own identification class. -/
lemma self_mem_identClass (s : S) (a : A) (ha : a ∈ M.admissible s) :
    ⟨a, ha⟩ ∈ sim.identClass s a ha :=
  (sim.mem_identClass_iff).mpr (sim.actionRel.refl _)

/-- Identification classes at `s` coincide for `actionRel`-equivalent actions. -/
lemma identClass_congr {s : S} {a₁ a₂ : A} {ha₁ : a₁ ∈ M.admissible s} {ha₂ : a₂ ∈ M.admissible s}
    (hrel : sim.actionRel ⟨s, ⟨a₁, ha₁⟩⟩ ⟨s, ⟨a₂, ha₂⟩⟩) :
    sim.identClass s a₁ ha₁ = sim.identClass s a₂ ha₂ := by
  ext a'
  simp only [mem_identClass_iff]
  exact ⟨fun h ↦ sim.actionRel.trans (sim.actionRel.symm hrel) h,
    fun h ↦ sim.actionRel.trans hrel h⟩

/-- Action-identification multiplicity $N_\Psi(s, a) = |\{a' \in \mathcal{A}(s) \mid
(s, a) \sim_\Psi (s, a')\}|$. -/
@[expose]
def identMult (s : S) (a : A) (ha : a ∈ M.admissible s) : ℕ :=
  (sim.identClass s a ha).card

/-- Definitional unfolding of `VisibleSymmetry.identMult`. -/
lemma identMult_def (s : S) (a : A) (ha : a ∈ M.admissible s) :
    sim.identMult s a ha = (sim.identClass s a ha).card := by rfl

/-- The identification multiplicity $N_\Psi(s, a)$ is strictly positive. -/
lemma identMult_pos (s : S) (a : A) (ha : a ∈ M.admissible s) : 0 < sim.identMult s a ha :=
  Finset.card_pos.mpr ⟨⟨a, ha⟩, sim.self_mem_identClass s a ha⟩

/-- Identification multiplicities coincide for `actionRel`-equivalent actions at `s`. -/
lemma identMult_congr {s : S} {a₁ a₂ : A} {ha₁ : a₁ ∈ M.admissible s} {ha₂ : a₂ ∈ M.admissible s}
    (hrel : sim.actionRel ⟨s, ⟨a₁, ha₁⟩⟩ ⟨s, ⟨a₂, ha₂⟩⟩) :
    sim.identMult s a₁ ha₁ = sim.identMult s a₂ ha₂ :=
  congrArg Finset.card (sim.identClass_congr hrel)

/-- Under a simple visible symmetry, $N_\Psi(s, a) = 1$ for every admissible pair `(s, a)`. -/
lemma IsSimple.identMult_eq_one {sim : VisibleSymmetry M} (hsimple : sim.IsSimple)
    (s : S) (a : A) (ha : a ∈ M.admissible s) : sim.identMult s a ha = 1 := by
  rw [identMult_def, Finset.card_eq_one]
  refine ⟨⟨a, ha⟩, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨sim.self_mem_identClass s a ha, fun a' ha' ↦ ?_⟩⟩
  exact Subtype.ext (hsimple _ _ (sim.mem_identClass_iff.mp ha')).symm

end VisibleSymmetry

end SymmetryDef

section QuotientMDP

variable {S : Type u} {A : Type v} {M : CountableMDP S A} (sim : VisibleSymmetry M)

private def quotientAdmissible : Quotient sim.stateRel → Finset (Quotient sim.actionRel) :=
  Quotient.lift
    (fun s ↦
      @Finset.image _ _ (Classical.decEq _)
        (fun a ↦ Quotient.mk sim.actionRel ⟨s, a⟩) (M.admissible s).attach)
    (fun s₁ s₂ hrel ↦ by
      classical
      ext u
      simp only [Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨a₁, rfl⟩
        obtain ⟨a₂, hact⟩ := sim.lift_action ⟨s₁, a₁⟩ s₂ hrel
        exact ⟨a₂, Quotient.sound (sim.actionRel.symm hact)⟩
      · rintro ⟨a₂, rfl⟩
        obtain ⟨a₁, hact⟩ := sim.lift_action ⟨s₂, a₂⟩ s₁ (sim.stateRel.symm hrel)
        exact ⟨a₁, Quotient.sound (sim.actionRel.symm hact)⟩)

private def quotientBlockDyn (u : Quotient sim.actionRel)
    (q' : Quotient sim.stateRel) (r : ℝ) : ℝ≥0∞ :=
  Quotient.liftOn u (fun p ↦ sim.blockDyn p q' r) fun _ _ hrel ↦
    sim.blockDyn_congr hrel q' r

private lemma tsum_quotientBlockDyn (u : Quotient sim.actionRel) :
    ∑' qr : Quotient sim.stateRel × ℝ, quotientBlockDyn sim u qr.1 qr.2 = 1 := by
  classical
  refine Quotient.inductionOn u fun p ↦ ?_
  calc
    ∑' qr : Quotient sim.stateRel × ℝ, sim.blockDyn p qr.1 qr.2
      = ∑' q' : Quotient sim.stateRel, ∑' r : ℝ, sim.blockDyn p q' r :=
          tsum_prod' (f := fun qr : Quotient sim.stateRel × ℝ ↦ sim.blockDyn p qr.1 qr.2)
    _ = ∑' r : ℝ, ∑' q' : Quotient sim.stateRel, sim.blockDyn p q' r := tsum_comm
    _ = ∑' r : ℝ, ∑' s' : S, ∑' q' : Quotient sim.stateRel,
          if q' = Quotient.mk sim.stateRel s' then M.dyn p.1 p.2.val p.2.property
              (s', r) else 0 := by
        refine tsum_congr fun r ↦ ?_
        rw [tsum_comm]
        refine tsum_congr fun q' ↦ tsum_congr fun s' ↦ ?_
        by_cases hq : q' = Quotient.mk sim.stateRel s' <;> simp [hq, eq_comm]
    _ = ∑' r : ℝ, ∑' s' : S, M.dyn p.1 p.2.val p.2.property (s', r) :=
        tsum_congr fun r ↦ tsum_congr fun s' ↦
          tsum_ite_eq (Quotient.mk sim.stateRel s') (fun _ ↦ M.dyn p.1 p.2.val p.2.property (s', r))
    _ = ∑' s' : S, ∑' r : ℝ, M.dyn p.1 p.2.val p.2.property (s', r) := tsum_comm
    _ = ∑' sr : S × ℝ, M.dyn p.1 p.2.val p.2.property sr :=
        (tsum_prod' (f := fun sr : S × ℝ ↦ M.dyn p.1 p.2.val p.2.property sr)).symm
    _ = 1 := (M.dyn p.1 p.2.val p.2.property).tsum_coe

/-- Quotient countable-state MDP on state classes `Quotient sim.stateRel` and state--action
classes `Quotient sim.actionRel`. -/
def VisibleSymmetry.quotientMDP :
    CountableMDP (Quotient sim.stateRel) (Quotient sim.actionRel) where
  admissible := quotientAdmissible sim
  admissible_nonempty q := by
    classical
    refine Quotient.inductionOn q fun s ↦ ?_
    obtain ⟨a₀, ha₀⟩ := M.admissible_nonempty s
    refine ⟨Quotient.mk sim.actionRel ⟨s, ⟨a₀, ha₀⟩⟩, ?_⟩
    simp only [quotientAdmissible, Quotient.lift_mk, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨⟨a₀, ha₀⟩, rfl⟩
  rewardSet := M.rewardSet
  rewardSet_bdd := M.rewardSet_bdd
  dyn _ u _ :=
    ⟨fun qr ↦ quotientBlockDyn sim u qr.1 qr.2,
      (CompleteLattice.summable.hasSum_iff).mpr (tsum_quotientBlockDyn sim u)⟩
  dyn_reward_mem _ u _ q' r hne := by
    refine Quotient.inductionOn u (fun p hne ↦ ?_) hne
    by_contra hr
    apply hne
    change sim.blockDyn p q' r = 0
    rw [sim.blockDyn_def]
    refine tsum_eq_zero_iff.mpr fun s' ↦ ?_
    have hzero : M.dyn p.1 p.2.val p.2.property (s', r) = 0 := by
      by_contra hdz
      exact hr (M.dyn_reward_mem p.1 p.2.val p.2.property s' r hdz)
    split_ifs <;> simp [hzero]

private lemma tsum_fiber_eq {α : Type*} {β : Type*} (f : α → β) (g : α → ℝ) (hg : Summable g) :
    (∑' b : β, ∑' a : α, @ite ℝ (f a = b) (Classical.propDecidable _) (g a) 0) = ∑' a : α, g a := by
  let e : (Σ b : β, {a : α // f a = b}) ≃ α := Equiv.sigmaFiberEquiv f
  have he : Summable fun x : Σ b : β, {a : α // f a = b} ↦ g (e x) := e.summable_iff.mpr hg
  rw [← e.tsum_eq g,
    he.tsum_sigma' (fun b ↦ he.comp_injective fun c₁ c₂ h ↦ by cases h; rfl)]
  refine tsum_congr fun b ↦ ?_
  have hsub :
      (∑' a : α, @ite ℝ (a ∈ {a : α | f a = b}) (Classical.propDecidable _) (g a) 0) =
        ∑' y : ↑{a : α | f a = b}, g y.val := by
    simpa only [Set.indicator] using (tsum_subtype {a : α | f a = b} g).symm
  have hcongr :
      (∑' a : α, @ite ℝ (f a = b) (Classical.propDecidable _) (g a) 0) =
        ∑' a : α, @ite ℝ (a ∈ {a : α | f a = b}) (Classical.propDecidable _) (g a) 0 := by
    refine tsum_congr fun a ↦ ?_
    by_cases hfa : f a = b
    · have hmem : a ∈ {a : α | f a = b} := hfa
      simp [hfa, hmem]
    · have hmem : a ∉ {a : α | f a = b} := hfa
      simp [hfa, hmem]
  rw [hcongr, hsub]
  rfl

namespace VisibleSymmetry

/-- Admissible action classes at `Quotient.mk sim.stateRel s`. -/
@[simp, grind =]
lemma quotientMDP_admissible_mk (s : S) :
    sim.quotientMDP.admissible (Quotient.mk sim.stateRel s) =
      @Finset.image _ _ (Classical.decEq _)
        (fun a ↦ Quotient.mk sim.actionRel ⟨s, a⟩) (M.admissible s).attach := by
  simp [quotientMDP, quotientAdmissible]

/-- Membership characterization for `sim.quotientMDP.admissible (Quotient.mk sim.stateRel s)`. -/
lemma mem_quotientMDP_admissible_mk_iff (s : S) (u : Quotient sim.actionRel) :
    u ∈ sim.quotientMDP.admissible (Quotient.mk sim.stateRel s) ↔
      ∃ a : {a : A // a ∈ M.admissible s}, Quotient.mk sim.actionRel ⟨s, a⟩ = u := by
  classical
  simp only [quotientMDP_admissible_mk, Finset.mem_image, Finset.mem_attach, true_and]

/-- Reward set of `sim.quotientMDP`. -/
@[simp, grind =]
lemma quotientMDP_rewardSet : sim.quotientMDP.rewardSet = M.rewardSet := by
  simp [quotientMDP]

/-- Transition PMF evaluation on `sim.quotientMDP` at an action class `Quotient.mk _ p`. -/
@[simp, grind =]
lemma quotientMDP_dyn_mk_apply (q : Quotient sim.stateRel)
    (p : Σ s : S, {a : A // a ∈ M.admissible s})
    (hu : Quotient.mk sim.actionRel p ∈ sim.quotientMDP.admissible q)
    (q' : Quotient sim.stateRel) (r : ℝ) :
    sim.quotientMDP.dyn q (Quotient.mk sim.actionRel p) hu (q', r) = sim.blockDyn p q' r := by
  simp only [quotientMDP, quotientBlockDyn, Quotient.liftOn_mk]
  rfl

/-- Marginal state transition probability on `sim.quotientMDP` equals the block sum of
`M.stateTrans`. -/
lemma quotientMDP_stateTrans_mk (q : Quotient sim.stateRel) (s : S) (a : A)
    (ha : a ∈ M.admissible s)
    (hu : Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ ∈ sim.quotientMDP.admissible q)
    (q' : Quotient sim.stateRel) :
    sim.quotientMDP.stateTrans q (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu q' =
      ∑' s' : S, @ite ℝ (Quotient.mk sim.stateRel s' = q') (Classical.propDecidable _)
        (M.stateTrans s a ha s') 0 := by
  rw [CountableMDP.stateTrans_def, PMF.map_fst_apply]
  simp only [quotientMDP_dyn_mk_apply, blockDyn_def]
  have hcomm :
      (∑' r : ℝ, ∑' s' : S, @ite ℝ≥0∞ (Quotient.mk sim.stateRel s' = q')
          (Classical.propDecidable _) (M.dyn s a ha (s', r)) 0) =
        ∑' s' : S, @ite ℝ≥0∞ (Quotient.mk sim.stateRel s' = q') (Classical.propDecidable _)
          ((M.dyn s a ha).map Prod.fst s') 0 := by
    rw [tsum_comm]
    refine tsum_congr fun s' ↦ ?_
    by_cases hq : Quotient.mk sim.stateRel s' = q'
    · simp only [hq, ↓reduceIte, PMF.map_fst_apply]
    · simp [hq]
  rw [hcomm]
  have hne :
      ∀ s' : S, @ite ℝ≥0∞ (Quotient.mk sim.stateRel s' = q') (Classical.propDecidable _)
        ((M.dyn s a ha).map Prod.fst s') 0 ≠ ⊤ := fun s' ↦ by
    split_ifs
    · exact ((M.dyn s a ha).map Prod.fst).apply_ne_top s'
    · exact ENNReal.zero_ne_top
  rw [ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun s' ↦ ?_
  by_cases hq : Quotient.mk sim.stateRel s' = q'
  · simp [hq, CountableMDP.stateTrans_def]
  · simp [hq]

/-- Expected immediate reward on `sim.quotientMDP` agrees with `M.expectedReward`. -/
lemma quotientMDP_expectedReward_mk (q : Quotient sim.stateRel) (s : S) (a : A)
    (ha : a ∈ M.admissible s)
    (hu : Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ ∈ sim.quotientMDP.admissible q) :
    sim.quotientMDP.expectedReward q (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu =
      M.expectedReward s a ha := by
  classical
  rw [CountableMDP.expectedReward_def, CountableMDP.expectedReward_def]
  have hM :
      (∑' p : S × ℝ, p.2 * (M.dyn s a ha p).toReal) =
        ∑' r : ℝ, r * (∑' s' : S, M.dyn s a ha (s', r)).toReal := by
    have hsumM := M.summable_reward_mul_dyn s a ha
    have hsumM_swap :
        Summable (Function.uncurry fun (r : ℝ) (s' : S) ↦ r * (M.dyn s a ha (s', r)).toReal) :=
      hsumM.comp_injective Prod.swap_injective
    calc
      (∑' p : S × ℝ, p.2 * (M.dyn s a ha p).toReal)
        = ∑' (s' : S) (r : ℝ), r * (M.dyn s a ha (s', r)).toReal :=
            Summable.tsum_prod' hsumM
              (fun s' ↦ hsumM.comp_injective (i := fun r : ℝ ↦ (s', r))
                (fun _ _ h ↦ (Prod.ext_iff.mp h).2))
      _ = ∑' (r : ℝ) (s' : S), r * (M.dyn s a ha (s', r)).toReal :=
            Summable.tsum_comm' hsumM_swap
              (fun r ↦ hsumM.comp_injective (i := fun s' : S ↦ (s', r))
                (fun _ _ h ↦ (Prod.ext_iff.mp h).1))
              (fun s' ↦ hsumM.comp_injective (i := fun r : ℝ ↦ (s', r))
                (fun _ _ h ↦ (Prod.ext_iff.mp h).2))
      _ = ∑' r : ℝ, r * (∑' s' : S, M.dyn s a ha (s', r)).toReal := by
            refine tsum_congr fun r ↦ ?_
            rw [tsum_mul_left,
              ENNReal.tsum_toReal_eq fun s' ↦ (M.dyn s a ha).apply_ne_top (s', r)]
  have hQ :
      (∑' qr : Quotient sim.stateRel × ℝ,
          qr.2 * (sim.quotientMDP.dyn q (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu qr).toReal) =
        ∑' r : ℝ, r * (∑' q' : Quotient sim.stateRel, sim.blockDyn ⟨s, ⟨a, ha⟩⟩ q' r).toReal := by
    have hsum := sim.quotientMDP.summable_reward_mul_dyn q
      (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu
    have hsum_swap :
        Summable (Function.uncurry fun (r : ℝ) (q' : Quotient sim.stateRel) ↦
          r * (sim.quotientMDP.dyn q (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu (q', r)).toReal) :=
      hsum.comp_injective Prod.swap_injective
    calc
      (∑' qr : Quotient sim.stateRel × ℝ,
          qr.2 * (sim.quotientMDP.dyn q (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu qr).toReal)
        = ∑' (q' : Quotient sim.stateRel) (r : ℝ),
            r * (sim.quotientMDP.dyn q (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu
              (q', r)).toReal :=
            Summable.tsum_prod' hsum
              (fun q' ↦ hsum.comp_injective (i := fun r : ℝ ↦ (q', r))
                (fun _ _ h ↦ (Prod.ext_iff.mp h).2))
      _ = ∑' (r : ℝ) (q' : Quotient sim.stateRel),
            r * (sim.quotientMDP.dyn q (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu
              (q', r)).toReal :=
            Summable.tsum_comm' hsum_swap
              (fun r ↦ hsum.comp_injective (i := fun q' : Quotient sim.stateRel ↦ (q', r))
                (fun _ _ h ↦ (Prod.ext_iff.mp h).1))
              (fun q' ↦ hsum.comp_injective (i := fun r : ℝ ↦ (q', r))
                (fun _ _ h ↦ (Prod.ext_iff.mp h).2))
      _ = ∑' r : ℝ,
            r * (∑' q' : Quotient sim.stateRel, sim.blockDyn ⟨s, ⟨a, ha⟩⟩ q' r).toReal := by
            refine tsum_congr fun r ↦ ?_
            simp only [quotientMDP_dyn_mk_apply]
            rw [tsum_mul_left, ENNReal.tsum_toReal_eq fun q' ↦ by
              have hle : sim.blockDyn ⟨s, ⟨a, ha⟩⟩ q' r ≤ 1 := by
                simpa using PMF.coe_le_one
                  (sim.quotientMDP.dyn q (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu) (q', r)
              exact ne_top_of_le_ne_top ENNReal.one_ne_top hle]
  rw [hQ, hM]
  refine tsum_congr fun r ↦ congrArg (fun x : ℝ≥0∞ ↦ r * x.toReal) ?_
  simp only [blockDyn_def]
  rw [tsum_comm]
  refine tsum_congr fun s' ↦ ?_
  have hcongr :
      (∑' q' : Quotient sim.stateRel,
        @ite ℝ≥0∞ (Quotient.mk sim.stateRel s' = q') (Classical.propDecidable _)
          (M.dyn s a ha (s', r)) 0) =
      ∑' q' : Quotient sim.stateRel,
        if q' = Quotient.mk sim.stateRel s' then M.dyn s a ha (s', r) else 0 := by
    refine tsum_congr fun q' ↦ ?_
    by_cases h1 : Quotient.mk sim.stateRel s' = q'
    · subst h1; simp
    · have h2 : q' ≠ Quotient.mk sim.stateRel s' := Ne.symm h1
      simp [h1, h2]
  convert hcongr.trans (tsum_ite_eq (Quotient.mk sim.stateRel s') (fun _ ↦ M.dyn s a ha (s', r)))

/-- State--action Bellman evaluation on `sim.quotientMDP` agrees with `M.bellmanActionVal` on
lifted value functions. -/
lemma quotientMDP_bellmanActionVal_mk (γ : ℝ) (vQ : Quotient sim.stateRel → ℝ)
    (hvQ : Memℓp vQ ∞) (q : Quotient sim.stateRel) (s : S) (a : A) (ha : a ∈ M.admissible s)
    (hu : Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ ∈ sim.quotientMDP.admissible q) :
    sim.quotientMDP.bellmanActionVal γ vQ q (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) hu =
      M.bellmanActionVal γ (fun s' ↦ vQ (Quotient.mk sim.stateRel s')) s a ha := by
  rw [CountableMDP.bellmanActionVal_def, CountableMDP.bellmanActionVal_def,
    sim.quotientMDP_expectedReward_mk q s a ha hu]
  refine congrArg (_ + γ * ·) ?_
  have hv_bdd : Memℓp (fun s' ↦ vQ (Quotient.mk sim.stateRel s')) ∞ := by
    rw [memℓp_infty_iff] at hvQ ⊢
    obtain ⟨B, hB⟩ := hvQ
    exact ⟨B, by rintro _ ⟨s', rfl⟩; exact hB ⟨Quotient.mk sim.stateRel s', rfl⟩⟩
  have hsumM := M.summable_stateTrans_mul hv_bdd s a ha
  simp_rw [sim.quotientMDP_stateTrans_mk q s a ha hu, ← tsum_mul_right]
  have hrew :
      (fun q' : Quotient sim.stateRel ↦
        ∑' s' : S, (@ite ℝ (Quotient.mk sim.stateRel s' = q') (Classical.propDecidable _)
          (M.stateTrans s a ha s') 0) * vQ q') =
      fun q' : Quotient sim.stateRel ↦
        ∑' s' : S, @ite ℝ (Quotient.mk sim.stateRel s' = q') (Classical.propDecidable _)
          (M.stateTrans s a ha s' * vQ (Quotient.mk sim.stateRel s')) 0 := by
    ext q'
    refine tsum_congr fun s' ↦ ?_
    by_cases hq : Quotient.mk sim.stateRel s' = q'
    · simp [hq]
    · simp [hq]
  rw [hrew]
  exact tsum_fiber_eq (Quotient.mk sim.stateRel)
    (fun s' ↦ M.stateTrans s a ha s' * vQ (Quotient.mk sim.stateRel s')) hsumM

end VisibleSymmetry

end QuotientMDP

section SimpleQuotient

variable {S : Type u} {A : Type v} {M : CountableMDP S A} (sim : VisibleSymmetry M)

private lemma simple_admissible_eq (hsimple : sim.IsSimple) {s₁ s₂ : S}
    (hrel : sim.stateRel s₁ s₂) : M.admissible s₁ = M.admissible s₂ := by
  ext a
  constructor
  · intro ha₁
    obtain ⟨a₂, hact⟩ := sim.lift_action ⟨s₁, ⟨a, ha₁⟩⟩ s₂ hrel
    have ha_eq : a = a₂.val := hsimple _ _ hact
    exact ha_eq ▸ a₂.property
  · intro ha₂
    obtain ⟨a₁, hact⟩ := sim.lift_action ⟨s₂, ⟨a, ha₂⟩⟩ s₁ (sim.stateRel.symm hrel)
    have ha_eq : a = a₁.val := hsimple _ _ hact
    exact ha_eq ▸ a₁.property

private def simpleAdmissible (hsimple : sim.IsSimple) : Quotient sim.stateRel → Finset A :=
  Quotient.lift M.admissible fun _ _ hrel ↦ simple_admissible_eq sim hsimple hrel

private lemma dyn_map_quotient_apply (s : S) (a : A) (ha : a ∈ M.admissible s)
    (q' : Quotient sim.stateRel) (r : ℝ) :
    ((M.dyn s a ha).map (Prod.map (Quotient.mk sim.stateRel) id)) (q', r) =
      sim.blockDyn ⟨s, ⟨a, ha⟩⟩ q' r := by
  rw [PMF.map_apply,
    tsum_prod' (f := fun sr : S × ℝ ↦
      @ite ℝ≥0∞ ((q', r) = Prod.map (Quotient.mk sim.stateRel) id sr)
        (Classical.propDecidable _) (M.dyn s a ha sr) 0),
    sim.blockDyn_def]
  refine tsum_congr fun s' ↦ ?_
  rw [tsum_eq_single r]
  · split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Prod.ext_iff.mp h1).1.symm h2
    · exact absurd (Prod.ext (h2.symm : q' = Quotient.mk sim.stateRel s') (rfl : r = r)) h1
    · rfl
  · intro r' hr'
    split_ifs with h1
    · exact absurd (Prod.ext_iff.mp h1).2.symm hr'
    · rfl

private lemma simple_dyn_map_eq (hsimple : sim.IsSimple) {s₁ s₂ : S}
    (hrel : sim.stateRel s₁ s₂) (a : A) (ha₁ : a ∈ M.admissible s₁) (ha₂ : a ∈ M.admissible s₂) :
    (M.dyn s₁ a ha₁).map (Prod.map (Quotient.mk sim.stateRel) id) =
      (M.dyn s₂ a ha₂).map (Prod.map (Quotient.mk sim.stateRel) id) := by
  ext ⟨q', r⟩
  rw [dyn_map_quotient_apply, dyn_map_quotient_apply]
  obtain ⟨a₂, hact⟩ := sim.lift_action ⟨s₁, ⟨a, ha₁⟩⟩ s₂ hrel
  have ha_sub : a₂ = ⟨a, ha₂⟩ := Subtype.ext (hsimple _ _ hact).symm
  rw [ha_sub] at hact
  exact sim.blockDyn_congr hact q' r

private def simpleDyn (hsimple : sim.IsSimple) (q : Quotient sim.stateRel) (a : A) :
    a ∈ simpleAdmissible sim hsimple q → PMF (Quotient sim.stateRel × ℝ) :=
  Quotient.hrecOn q
    (fun s ha ↦ (M.dyn s a ha).map (Prod.map (Quotient.mk sim.stateRel) id))
    (fun _ _ hrel ↦ Function.hfunext
      (by simp [simpleAdmissible, simple_admissible_eq sim hsimple hrel])
      (fun ha₁ ha₂ _ ↦ heq_of_eq (simple_dyn_map_eq sim hsimple hrel a ha₁ ha₂)))

/-- Simple quotient countable-state MDP on `Quotient sim.stateRel` and action space `A` when
`sim` is simple (`sim.IsSimple`). -/
def VisibleSymmetry.simpleQuotientMDP (hsimple : sim.IsSimple) :
    CountableMDP (Quotient sim.stateRel) A where
  admissible := simpleAdmissible sim hsimple
  admissible_nonempty q := Quotient.inductionOn q M.admissible_nonempty
  rewardSet := M.rewardSet
  rewardSet_bdd := M.rewardSet_bdd
  dyn q a ha := simpleDyn sim hsimple q a ha
  dyn_reward_mem q a ha q' r hne := by
    refine Quotient.inductionOn q (fun s ha hne ↦ ?_) ha hne
    change ((M.dyn s a ha).map (Prod.map (Quotient.mk sim.stateRel) id)) (q', r) ≠ 0 at hne
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hne
    obtain ⟨⟨s', r'⟩, hmem, heq⟩ := hne
    have hr : r' = r := (Prod.ext_iff.mp heq).2
    exact hr ▸ M.dyn_reward_mem s a ha s' r' ((PMF.mem_support_iff _ _).mp hmem)

namespace VisibleSymmetry

/-- Admissible action set of `sim.simpleQuotientMDP hsimple` at `Quotient.mk sim.stateRel s`. -/
@[simp, grind =]
lemma simpleQuotientMDP_admissible_mk (hsimple : sim.IsSimple) (s : S) :
    (sim.simpleQuotientMDP hsimple).admissible (Quotient.mk sim.stateRel s) = M.admissible s := by
  simp [simpleQuotientMDP, simpleAdmissible]

/-- Reward set of `sim.simpleQuotientMDP hsimple`. -/
@[simp, grind =]
lemma simpleQuotientMDP_rewardSet (hsimple : sim.IsSimple) :
    (sim.simpleQuotientMDP hsimple).rewardSet = M.rewardSet := by
  simp [simpleQuotientMDP]

/-- Transition PMF of `sim.simpleQuotientMDP hsimple` at `Quotient.mk sim.stateRel s`. -/
@[simp, grind =]
lemma simpleQuotientMDP_dyn_mk (hsimple : sim.IsSimple) (s : S) (a : A)
    (ha : a ∈ M.admissible s) :
    (sim.simpleQuotientMDP hsimple).dyn (Quotient.mk sim.stateRel s) a
        ((sim.simpleQuotientMDP_admissible_mk hsimple s).symm ▸ ha) =
      (M.dyn s a ha).map (Prod.map (Quotient.mk sim.stateRel) id) := by
  simp only [simpleQuotientMDP, simpleDyn]
  rfl

/-- Marginal state transition probability on `sim.simpleQuotientMDP hsimple` agrees with the
block sum of `M.stateTrans`. -/
lemma simpleQuotientMDP_stateTrans_mk (hsimple : sim.IsSimple) (s : S) (a : A)
    (ha : a ∈ M.admissible s) (q' : Quotient sim.stateRel) :
    (sim.simpleQuotientMDP hsimple).stateTrans (Quotient.mk sim.stateRel s) a
        ((sim.simpleQuotientMDP_admissible_mk hsimple s).symm ▸ ha) q' =
      ∑' s' : S, @ite ℝ (Quotient.mk sim.stateRel s' = q') (Classical.propDecidable _)
        (M.stateTrans s a ha s') 0 := by
  have hu : Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ ∈
      sim.quotientMDP.admissible (Quotient.mk sim.stateRel s) :=
    (sim.mem_quotientMDP_admissible_mk_iff s _).mpr ⟨⟨a, ha⟩, rfl⟩
  rw [← sim.quotientMDP_stateTrans_mk (Quotient.mk sim.stateRel s) s a ha hu q',
    CountableMDP.stateTrans_def, CountableMDP.stateTrans_def, PMF.map_fst_apply, PMF.map_fst_apply,
    sim.simpleQuotientMDP_dyn_mk hsimple s a ha]
  simp_rw [dyn_map_quotient_apply, sim.quotientMDP_dyn_mk_apply]

/-- Expected immediate reward on `sim.simpleQuotientMDP hsimple` agrees with `M.expectedReward`. -/
lemma simpleQuotientMDP_expectedReward_mk (hsimple : sim.IsSimple) (s : S) (a : A)
    (ha : a ∈ M.admissible s) :
    (sim.simpleQuotientMDP hsimple).expectedReward (Quotient.mk sim.stateRel s) a
        ((sim.simpleQuotientMDP_admissible_mk hsimple s).symm ▸ ha) =
      M.expectedReward s a ha := by
  have hu : Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ ∈
      sim.quotientMDP.admissible (Quotient.mk sim.stateRel s) :=
    (sim.mem_quotientMDP_admissible_mk_iff s _).mpr ⟨⟨a, ha⟩, rfl⟩
  rw [← sim.quotientMDP_expectedReward_mk (Quotient.mk sim.stateRel s) s a ha hu,
    CountableMDP.expectedReward_def, CountableMDP.expectedReward_def,
    sim.simpleQuotientMDP_dyn_mk hsimple s a ha]
  refine tsum_congr fun ⟨q', r⟩ ↦ ?_
  simp only [dyn_map_quotient_apply, sim.quotientMDP_dyn_mk_apply]

/-- State--action Bellman evaluation on `sim.simpleQuotientMDP hsimple` agrees with
`M.bellmanActionVal` on lifted value functions. -/
lemma simpleQuotientMDP_bellmanActionVal_mk (hsimple : sim.IsSimple) (γ : ℝ)
    (vQ : Quotient sim.stateRel → ℝ) (hvQ : Memℓp vQ ∞) (s : S) (a : A)
    (ha : a ∈ M.admissible s) :
    (sim.simpleQuotientMDP hsimple).bellmanActionVal γ vQ (Quotient.mk sim.stateRel s) a
        ((sim.simpleQuotientMDP_admissible_mk hsimple s).symm ▸ ha) =
      M.bellmanActionVal γ (fun s' ↦ vQ (Quotient.mk sim.stateRel s')) s a ha := by
  have hu : Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ ∈
      sim.quotientMDP.admissible (Quotient.mk sim.stateRel s) :=
    (sim.mem_quotientMDP_admissible_mk_iff s _).mpr ⟨⟨a, ha⟩, rfl⟩
  have hq := sim.quotientMDP_bellmanActionVal_mk γ vQ hvQ (Quotient.mk sim.stateRel s) s a ha hu
  rw [CountableMDP.bellmanActionVal_def, sim.quotientMDP_expectedReward_mk _ s a ha hu] at hq
  simp_rw [sim.quotientMDP_stateTrans_mk _ s a ha hu] at hq
  rw [CountableMDP.bellmanActionVal_def, sim.simpleQuotientMDP_expectedReward_mk hsimple s a ha]
  simp_rw [sim.simpleQuotientMDP_stateTrans_mk hsimple s a ha]
  exact hq

end VisibleSymmetry

end SimpleQuotient

section PolicyPullback

variable {S : Type u} {A : Type v} {M : CountableMDP S A} (sim : VisibleSymmetry M)

/-- Fiber-preserving policy pullback condition: `π` is admissible on `M` and for every `(s, a)`,
the probability mass assigned by `π(· | s)` to the equivalence class `{a' ∈ A(s) | (s, a) ~_Ψ
(s, a')}` equals `πQ([(s, a)] | [s])`. -/
@[expose]
def VisibleSymmetry.IsQuotientPullbackPolicy
    (πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel))
    (π : S → PMF A) : Prop :=
  M.IsAdmissiblePolicy π ∧
    ∀ (s : S) (a : A) (ha : a ∈ M.admissible s),
      (∑ a' ∈ sim.identClass s a ha, π s a'.val) =
        πQ (Quotient.mk sim.stateRel s) (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩)

/-- Definitional unfolding of `VisibleSymmetry.IsQuotientPullbackPolicy`. -/
lemma VisibleSymmetry.isQuotientPullbackPolicy_def
    (πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel))
    (π : S → PMF A) :
    sim.IsQuotientPullbackPolicy πQ π =
      (M.IsAdmissiblePolicy π ∧
        ∀ (s : S) (a : A) (ha : a ∈ M.admissible s),
          (∑ a' ∈ sim.identClass s a ha, π s a'.val) =
            πQ (Quotient.mk sim.stateRel s) (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩)) := by rfl

/-- Characterization of `VisibleSymmetry.IsQuotientPullbackPolicy`. -/
@[simp, grind =]
lemma VisibleSymmetry.isQuotientPullbackPolicy_iff
    {πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)} {π : S → PMF A} :
    sim.IsQuotientPullbackPolicy πQ π ↔
      M.IsAdmissiblePolicy π ∧
        ∀ (s : S) (a : A) (ha : a ∈ M.admissible s),
          (∑ a' ∈ sim.identClass s a ha, π s a'.val) =
            πQ (Quotient.mk sim.stateRel s) (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) := Iff.rfl

private lemma sum_identClass_toReal
    {πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)} {π : S → PMF A}
    (hπ : sim.IsQuotientPullbackPolicy πQ π) (s : S) (a : A) (ha : a ∈ M.admissible s) :
    ∑ a' ∈ sim.identClass s a ha, (π s a'.val).toReal =
      (πQ (Quotient.mk sim.stateRel s) (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩)).toReal := by
  rw [← ENNReal.toReal_sum fun a' _ ↦ (π s).apply_ne_top a'.val, hπ.2 s a ha]

private lemma policyBellmanOp_eq_quotientMDP (γ : ℝ)
    {πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)}
    {π : S → PMF A} (hπ : sim.IsQuotientPullbackPolicy πQ π)
    {vQ : Quotient sim.stateRel → ℝ} (hvQ : Memℓp vQ ∞) (s : S) :
    M.policyBellmanOp γ π (fun s' ↦ vQ (Quotient.mk sim.stateRel s')) s =
      sim.quotientMDP.policyBellmanOp γ πQ vQ (Quotient.mk sim.stateRel s) := by
  classical
  let q := Quotient.mk sim.stateRel s
  let g : {a' : A // a' ∈ M.admissible s} → Quotient sim.actionRel :=
    fun a' ↦ Quotient.mk sim.actionRel ⟨s, a'⟩
  have hmaps : ∀ a' ∈ (M.admissible s).attach, g a' ∈ sim.quotientMDP.admissible q := fun a' _ ↦
    (sim.mem_quotientMDP_admissible_mk_iff s (g a')).mpr ⟨a', rfl⟩
  rw [CountableMDP.policyBellmanOp_apply, CountableMDP.policyBellmanOp_apply,
    ← Finset.sum_fiberwise_of_maps_to hmaps,
    ← Finset.sum_attach (sim.quotientMDP.admissible q)]
  refine Finset.sum_congr rfl fun ⟨u, hu⟩ _ ↦ ?_
  dsimp only
  obtain ⟨a₀, ha₀_eq⟩ := (sim.mem_quotientMDP_admissible_mk_iff s u).mp hu
  have hfilt :
      Finset.filter (fun a' ↦ g a' = u) (M.admissible s).attach =
          sim.identClass s a₀.val a₀.property := by
    ext a'
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, VisibleSymmetry.mem_identClass_iff,
      g, ← ha₀_eq, Quotient.eq]
    exact ⟨fun h ↦ sim.actionRel.symm h, fun h ↦ sim.actionRel.symm h⟩
  have hterm :
      ∀ a' ∈ sim.identClass s a₀.val a₀.property,
        (π s a'.val).toReal *
            M.bellmanActionVal γ (fun s' ↦ vQ (Quotient.mk sim.stateRel s')) s a'.val a'.property =
          (π s a'.val).toReal * sim.quotientMDP.bellmanActionVal γ vQ q u hu := fun a' ha' ↦ by
    have hrel : sim.actionRel ⟨s, a₀⟩ ⟨s, a'⟩ := (sim.mem_identClass_iff).mp ha'
    have hu' : Quotient.mk sim.actionRel ⟨s, a'⟩ = u :=
      (Quotient.sound hrel).symm.trans ha₀_eq
    have hu'_adm : Quotient.mk sim.actionRel ⟨s, a'⟩ ∈ sim.quotientMDP.admissible q :=
      hu'.symm ▸ hu
    rw [← sim.quotientMDP_bellmanActionVal_mk γ vQ hvQ q s a'.val a'.property hu'_adm]
    subst hu'
    rfl
  refine (Finset.sum_congr hfilt hterm).trans ?_
  rw [← Finset.sum_mul, sum_identClass_toReal sim hπ s a₀.val a₀.property, ha₀_eq]

private def uniformFiberPMF (s : S) (u : Quotient sim.actionRel)
    (hu : u ∈ sim.quotientMDP.admissible (Quotient.mk sim.stateRel s)) : PMF A :=
  PMF.ofFinset
    (fun a : A ↦
      @dite ℝ≥0∞ (a ∈ M.admissible s) (Classical.propDecidable _)
        (fun ha ↦
          @ite ℝ≥0∞ (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ = u) (Classical.propDecidable _)
            (sim.identMult s a ha : ℝ≥0∞)⁻¹ 0)
        (fun _ ↦ 0))
    (M.admissible s)
    (by
      obtain ⟨a₀, ha₀_eq⟩ := (sim.mem_quotientMDP_admissible_mk_iff s u).mp hu
      have hsum :
          (∑ a ∈ M.admissible s,
              @dite ℝ≥0∞ (a ∈ M.admissible s) (Classical.propDecidable _)
                (fun ha ↦
                  @ite ℝ≥0∞ (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ = u) (Classical.propDecidable _)
                    (sim.identMult s a ha : ℝ≥0∞)⁻¹ 0)
                (fun _ ↦ 0)) =
            ∑ a' ∈ (M.admissible s).attach,
              @ite ℝ≥0∞ (Quotient.mk sim.actionRel ⟨s, a'⟩ = u) (Classical.propDecidable _)
                (sim.identMult s a'.val a'.property : ℝ≥0∞)⁻¹ 0 := by
        rw [← Finset.sum_attach (M.admissible s)]
        refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ ↦ ?_
        rw [dite_eq_left ha]
      rw [hsum, ← Finset.sum_filter]
      have hfilt :
          @Finset.filter _ (fun a' ↦ Quotient.mk sim.actionRel ⟨s, a'⟩ = u)
            (fun _ ↦ Classical.propDecidable _) (M.admissible s).attach =
          sim.identClass s a₀.val a₀.property := by
        ext a'
        simp only [Finset.mem_filter, Finset.mem_attach, true_and,
          VisibleSymmetry.mem_identClass_iff, ← ha₀_eq, Quotient.eq]
        exact ⟨fun h ↦ sim.actionRel.symm h, fun h ↦ sim.actionRel.symm h⟩
      rw [hfilt]
      have hconst :
          ∀ a' ∈ sim.identClass s a₀.val a₀.property,
            (sim.identMult s a'.val a'.property : ℝ≥0∞)⁻¹ =
                (sim.identMult s a₀.val a₀.property : ℝ≥0∞)⁻¹ :=
        fun a' ha' ↦ congrArg Inv.inv <| congrArg Nat.cast
          (sim.identMult_congr (sim.mem_identClass_iff.mp ha')).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← sim.identMult_def]
      have hne0 : (sim.identMult s a₀.val a₀.property : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (sim.identMult_pos s a₀.val a₀.property))
      have hnetop : (sim.identMult s a₀.val a₀.property : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.natCast_ne_top _
      exact ENNReal.mul_inv_cancel hne0 hnetop)
    (fun a ha ↦ by simp [ha])

private lemma uniformFiberPMF_apply (s : S) (u : Quotient sim.actionRel)
    (hu : u ∈ sim.quotientMDP.admissible (Quotient.mk sim.stateRel s)) (a : A) :
    uniformFiberPMF sim s u hu a =
      @dite ℝ≥0∞ (a ∈ M.admissible s) (Classical.propDecidable _)
        (fun ha ↦
          @ite ℝ≥0∞ (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ = u) (Classical.propDecidable _)
            (sim.identMult s a ha : ℝ≥0∞)⁻¹ 0)
        (fun _ ↦ 0) := by
  simp [uniformFiberPMF]

namespace VisibleSymmetry

/-- Value preservation for arbitrary fiber-preserving policy pullbacks: for `0 ≤ γ < 1`, any
policy `π` satisfying `sim.IsQuotientPullbackPolicy πQ π` achieves the same discounted value on
`M` as `πQ` on `sim.quotientMDP`. -/
theorem valueFn_eq_of_isQuotientPullbackPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)}
    (hπQ : sim.quotientMDP.IsAdmissiblePolicy πQ)
    {π : S → PMF A} (hπ : sim.IsQuotientPullbackPolicy πQ π) (s : S) :
    M.valueFn γ π s = sim.quotientMDP.valueFn γ πQ (Quotient.mk sim.stateRel s) := by
  let v : S → ℝ := fun s' ↦ sim.quotientMDP.valueFn γ πQ (Quotient.mk sim.stateRel s')
  have hv_bdd : Memℓp v ∞ := by
    refine memℓp_infty ⟨sim.quotientMDP.rewardBound / (1 - γ), ?_⟩
    rintro _ ⟨s', rfl⟩
    simpa [Real.norm_eq_abs] using
      sim.quotientMDP.abs_valueFn_le hγ₀ hγ₁ hπQ (Quotient.mk sim.stateRel s')
  have hv_fix : M.policyBellmanOp γ π v = v := by
    ext s'
    rw [policyBellmanOp_eq_quotientMDP sim γ hπ
      (sim.quotientMDP.valueFn_memℓp hγ₀ hγ₁ hπQ) s']
    exact congr_fun (sim.quotientMDP.policyBellmanOp_valueFn hγ₀ hγ₁ hπQ)
      (Quotient.mk sim.stateRel s')
  exact congr_fun (M.valueFn_eq_of_policyBellmanOp_eq hγ₀ hγ₁ hπ.1 hv_bdd hv_fix) s

/-- Canonical uniform policy pullback sending `(s, a)` with `a ∈ M.admissible s` to
`πQ([(s, a)] | [s]) / N_Ψ(s, a)` and routing any zero-mass non-admissible branches to a chosen
admissible action of `M`. -/
def pullbackPolicy (πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)) (s : S) : PMF A :=
  (πQ (Quotient.mk sim.stateRel s)).bind fun u ↦
    @dite (PMF A) (u ∈ sim.quotientMDP.admissible (Quotient.mk sim.stateRel s))
      (Classical.propDecidable _)
      (fun hu ↦ uniformFiberPMF sim s u hu)
      (fun _ ↦ PMF.pure (M.admissible_nonempty s).choose)

/-- Every pulled-back policy `sim.pullbackPolicy πQ` is admissible on `M`. -/
lemma isAdmissiblePolicy_pullbackPolicy
    (πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)) :
    M.IsAdmissiblePolicy (sim.pullbackPolicy πQ) := by
  rw [CountableMDP.isAdmissiblePolicy_iff]
  intro s a ha_nz
  have hmem : a ∈ (sim.pullbackPolicy πQ s).support := (PMF.mem_support_iff _ _).mpr ha_nz
  rw [pullbackPolicy, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨u, _, ha_branch⟩
  by_cases hu : u ∈ sim.quotientMDP.admissible (Quotient.mk sim.stateRel s)
  · rw [dite_eq_left hu] at ha_branch
    by_contra ha_not
    have hzero : uniformFiberPMF sim s u hu a = 0 := by
      rw [uniformFiberPMF_apply, dite_eq_right ha_not]
    exact ((PMF.mem_support_iff _ _).mp ha_branch) hzero
  · rw [dite_eq_right hu, PMF.mem_support_pure_iff] at ha_branch
    rw [ha_branch]
    exact (M.admissible_nonempty s).choose_spec

/-- Pointwise evaluation formula for `sim.pullbackPolicy πQ` on an admissible quotient policy
`πQ` at `a ∈ M.admissible s`. -/
lemma pullbackPolicy_apply_of_isAdmissible
    {πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)}
    (hπQ : sim.quotientMDP.IsAdmissiblePolicy πQ) {s : S} {a : A} (ha : a ∈ M.admissible s) :
    sim.pullbackPolicy πQ s a =
      πQ (Quotient.mk sim.stateRel s) (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) /
        (sim.identMult s a ha : ℝ≥0∞) := by
  rw [pullbackPolicy, PMF.bind_apply]
  let u₀ := Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩
  have hu₀ : u₀ ∈ sim.quotientMDP.admissible (Quotient.mk sim.stateRel s) :=
    (sim.mem_quotientMDP_admissible_mk_iff s u₀).mpr ⟨⟨a, ha⟩, rfl⟩
  rw [tsum_eq_single u₀]
  · rw [dite_eq_left hu₀, uniformFiberPMF_apply, dite_eq_left ha]
    simp [u₀, div_eq_mul_inv]
  · intro u hne
    by_cases hu : u ∈ sim.quotientMDP.admissible (Quotient.mk sim.stateRel s)
    · rw [dite_eq_left hu, uniformFiberPMF_apply, dite_eq_left ha]
      have hne' : Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩ ≠ u := hne.symm
      simp [hne']
    · simp [hπQ.apply_eq_zero hu]

/-- The uniform pullback `sim.pullbackPolicy πQ` of any admissible quotient policy `πQ` satisfies
`sim.IsQuotientPullbackPolicy πQ`. -/
theorem isQuotientPullbackPolicy_pullbackPolicy
    {πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)}
    (hπQ : sim.quotientMDP.IsAdmissiblePolicy πQ) :
    sim.IsQuotientPullbackPolicy πQ (sim.pullbackPolicy πQ) := by
  refine ⟨sim.isAdmissiblePolicy_pullbackPolicy πQ, fun s a ha ↦ ?_⟩
  have hterm :
      ∀ a' ∈ sim.identClass s a ha,
        sim.pullbackPolicy πQ s a'.val =
          πQ (Quotient.mk sim.stateRel s) (Quotient.mk sim.actionRel ⟨s, ⟨a, ha⟩⟩) /
            (sim.identMult s a ha : ℝ≥0∞) := fun a' ha' ↦ by
    rw [sim.pullbackPolicy_apply_of_isAdmissible hπQ a'.property]
    have hrel : sim.actionRel ⟨s, ⟨a, ha⟩⟩ ⟨s, a'⟩ := (sim.mem_identClass_iff).mp ha'
    rw [Quotient.sound hrel, sim.identMult_congr hrel]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← sim.identMult_def]
  have hne0 : (sim.identMult s a ha : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (sim.identMult_pos s a ha))
  have hnetop : (sim.identMult s a ha : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.mul_div_cancel' (fun h ↦ absurd h hne0) (fun h ↦ absurd h hnetop)

/-- Value function preservation under `sim.pullbackPolicy`. -/
theorem valueFn_pullbackPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)}
    (hπQ : sim.quotientMDP.IsAdmissiblePolicy πQ) (s : S) :
    M.valueFn γ (sim.pullbackPolicy πQ) s =
      sim.quotientMDP.valueFn γ πQ (Quotient.mk sim.stateRel s) :=
  sim.valueFn_eq_of_isQuotientPullbackPolicy hγ₀ hγ₁ hπQ
    (sim.isQuotientPullbackPolicy_pullbackPolicy hπQ) s

/-- Ravindran--Barto optimality pullback theorem: for `0 ≤ γ < 1`, if `πQ` is optimal on
`sim.quotientMDP`, then `sim.pullbackPolicy πQ` is optimal on `M`. -/
theorem isOptimalPolicy_pullbackPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)}
    (hπQ : sim.quotientMDP.IsOptimalPolicy γ πQ) :
    M.IsOptimalPolicy γ (sim.pullbackPolicy πQ) := by
  rcases sim.quotientMDP.isOptimalPolicy_iff.mp hπQ with ⟨hπQ_adm, hπQ_opt⟩
  rw [M.isOptimalPolicy_iff]
  refine ⟨sim.isAdmissiblePolicy_pullbackPolicy πQ, fun s ↦ ?_⟩
  let v : S → ℝ := fun s' ↦ sim.quotientMDP.optValueFn γ (Quotient.mk sim.stateRel s')
  have hv_val : M.valueFn γ (sim.pullbackPolicy πQ) s = v s := by
    rw [sim.valueFn_pullbackPolicy hγ₀ hγ₁ hπQ_adm s, hπQ_opt]
  rw [hv_val]
  refine le_antisymm ?_ ?_
  · rw [← hv_val]
    exact M.valueFn_le_optValueFn hγ₀ hγ₁ (sim.isAdmissiblePolicy_pullbackPolicy πQ) s
  · have hv_bdd : BddAbove (Set.range fun s' : S ↦ |v s'|) := by
      refine ⟨sim.quotientMDP.rewardBound / (1 - γ), ?_⟩
      rintro _ ⟨s', rfl⟩
      exact sim.quotientMDP.abs_optValueFn_le hγ₀ hγ₁ (Quotient.mk sim.stateRel s')
    have hsuper : M.optBellmanOp γ v ≤ v := by
      rw [M.optBellmanOp_le_iff]
      intro s' a ha
      let q' := Quotient.mk sim.stateRel s'
      let u' := Quotient.mk sim.actionRel ⟨s', ⟨a, ha⟩⟩
      have hu' : u' ∈ sim.quotientMDP.admissible q' :=
        (sim.mem_quotientMDP_admissible_mk_iff s' u').mpr ⟨⟨a, ha⟩, rfl⟩
      rw [← sim.quotientMDP_bellmanActionVal_mk γ (sim.quotientMDP.optValueFn γ)
        (sim.quotientMDP.optValueFn_memℓp hγ₀ hγ₁) q' s' a ha hu']
      calc
        sim.quotientMDP.bellmanActionVal γ (sim.quotientMDP.optValueFn γ) q' u' hu'
          ≤ sim.quotientMDP.optBellmanOp γ (sim.quotientMDP.optValueFn γ) q' :=
              sim.quotientMDP.bellmanActionVal_le_optBellmanOp γ
                (sim.quotientMDP.optValueFn γ) q' u' hu'
        _ = v s' := congr_fun (sim.quotientMDP.optBellmanOp_optValueFn hγ₀ hγ₁) q'
    exact M.optValueFn_le_of_optBellmanOp_le hγ₀ hγ₁ hv_bdd hsuper s

/-- Optimal value function invariance between `M` and `sim.quotientMDP`. -/
theorem optValueFn_eq_quotientMDP {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    M.optValueFn γ s = sim.quotientMDP.optValueFn γ (Quotient.mk sim.stateRel s) := by
  obtain ⟨dQ, hdQ⟩ := sim.quotientMDP.exists_isOptimalPolicy_deterministic hγ₀ hγ₁
  have hopt := sim.isOptimalPolicy_pullbackPolicy hγ₀ hγ₁ hdQ
  have h1 := (M.isOptimalPolicy_iff.mp hopt).2 s
  have h2 := (sim.quotientMDP.isOptimalPolicy_iff.mp hdQ).2 (Quotient.mk sim.stateRel s)
  rw [sim.valueFn_pullbackPolicy hγ₀ hγ₁ (sim.quotientMDP.isOptimalPolicy_iff.mp hdQ).1 s] at h1
  exact h1.symm.trans h2

/-- Policy pullback for a simple visible symmetry: `π'(a | s) = πQ(a | [s])`. -/
@[expose]
def simplePullbackPolicy (_hsimple : sim.IsSimple)
    (πQ : Quotient sim.stateRel → PMF A) (s : S) : PMF A :=
  πQ (Quotient.mk sim.stateRel s)

/-- Definitional unfolding of `VisibleSymmetry.simplePullbackPolicy`. -/
lemma simplePullbackPolicy_def (hsimple : sim.IsSimple)
    (πQ : Quotient sim.stateRel → PMF A) (s : S) :
    sim.simplePullbackPolicy hsimple πQ s = πQ (Quotient.mk sim.stateRel s) := rfl

/-- Evaluation formula for `VisibleSymmetry.simplePullbackPolicy`. -/
@[simp, grind =]
lemma simplePullbackPolicy_apply (hsimple : sim.IsSimple)
    (πQ : Quotient sim.stateRel → PMF A) (s : S) (a : A) :
    sim.simplePullbackPolicy hsimple πQ s a = πQ (Quotient.mk sim.stateRel s) a := rfl

/-- Lifting an admissible policy on `sim.simpleQuotientMDP hsimple` yields an admissible policy
on `M`. -/
lemma isAdmissiblePolicy_simplePullbackPolicy (hsimple : sim.IsSimple)
    {πQ : Quotient sim.stateRel → PMF A}
    (hπQ : (sim.simpleQuotientMDP hsimple).IsAdmissiblePolicy πQ) :
    M.IsAdmissiblePolicy (sim.simplePullbackPolicy hsimple πQ) := by
  rw [CountableMDP.isAdmissiblePolicy_iff] at hπQ ⊢
  intro s a ha
  have ha' := hπQ (Quotient.mk sim.stateRel s) a ha
  rwa [sim.simpleQuotientMDP_admissible_mk hsimple s] at ha'

/-- Value function preservation under `sim.simplePullbackPolicy` for a simple visible symmetry. -/
theorem valueFn_simplePullbackPolicy (hsimple : sim.IsSimple) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {πQ : Quotient sim.stateRel → PMF A}
    (hπQ : (sim.simpleQuotientMDP hsimple).IsAdmissiblePolicy πQ) (s : S) :
    M.valueFn γ (sim.simplePullbackPolicy hsimple πQ) s =
      (sim.simpleQuotientMDP hsimple).valueFn γ πQ (Quotient.mk sim.stateRel s) := by
  let v : S → ℝ := fun s' ↦
    (sim.simpleQuotientMDP hsimple).valueFn γ πQ (Quotient.mk sim.stateRel s')
  have hv_bdd : Memℓp v ∞ := by
    refine memℓp_infty ⟨(sim.simpleQuotientMDP hsimple).rewardBound / (1 - γ), ?_⟩
    rintro _ ⟨s', rfl⟩
    simpa [Real.norm_eq_abs] using
      (sim.simpleQuotientMDP hsimple).abs_valueFn_le hγ₀ hγ₁ hπQ (Quotient.mk sim.stateRel s')
  have hv_fix : M.policyBellmanOp γ (sim.simplePullbackPolicy hsimple πQ) v = v := by
    ext s'
    rw [CountableMDP.policyBellmanOp_apply]
    have hadm := sim.simpleQuotientMDP_admissible_mk hsimple s'
    have hvQ := (sim.simpleQuotientMDP hsimple).valueFn_memℓp hγ₀ hγ₁ hπQ
    have hsum :
        ∑ a ∈ (M.admissible s').attach,
            (sim.simplePullbackPolicy hsimple πQ s' a.val).toReal *
              M.bellmanActionVal γ v s' a.val a.property =
          ∑ a ∈ ((sim.simpleQuotientMDP hsimple).admissible
            (Quotient.mk sim.stateRel s')).attach,
            (πQ (Quotient.mk sim.stateRel s') a.val).toReal *
              (sim.simpleQuotientMDP hsimple).bellmanActionVal γ
                ((sim.simpleQuotientMDP hsimple).valueFn γ πQ)
                (Quotient.mk sim.stateRel s') a.val a.property := by
      refine Finset.sum_equiv (Equiv.subtypeEquivRight fun a ↦ by rw [hadm]) (by simp) ?_
      rintro ⟨a, ha⟩ _
      simp only [Equiv.subtypeEquivRight_apply, simplePullbackPolicy_apply]
      rw [sim.simpleQuotientMDP_bellmanActionVal_mk hsimple γ
        ((sim.simpleQuotientMDP hsimple).valueFn γ πQ) hvQ s' a ha]
    rw [hsum, ← CountableMDP.policyBellmanOp_apply]
    exact congr_fun ((sim.simpleQuotientMDP hsimple).policyBellmanOp_valueFn hγ₀ hγ₁ hπQ)
      (Quotient.mk sim.stateRel s')
  exact congr_fun (M.valueFn_eq_of_policyBellmanOp_eq hγ₀ hγ₁
    (sim.isAdmissiblePolicy_simplePullbackPolicy hsimple hπQ) hv_bdd hv_fix) s

/-- Optimality preservation under `sim.simplePullbackPolicy` for a simple visible symmetry. -/
theorem isOptimalPolicy_simplePullbackPolicy (hsimple : sim.IsSimple) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {πQ : Quotient sim.stateRel → PMF A}
    (hπQ : (sim.simpleQuotientMDP hsimple).IsOptimalPolicy γ πQ) :
    M.IsOptimalPolicy γ (sim.simplePullbackPolicy hsimple πQ) := by
  rcases (sim.simpleQuotientMDP hsimple).isOptimalPolicy_iff.mp hπQ with ⟨hπQ_adm, hπQ_opt⟩
  rw [M.isOptimalPolicy_iff]
  refine ⟨sim.isAdmissiblePolicy_simplePullbackPolicy hsimple hπQ_adm, fun s ↦ ?_⟩
  let v : S → ℝ := fun s' ↦
    (sim.simpleQuotientMDP hsimple).optValueFn γ (Quotient.mk sim.stateRel s')
  have hv_val : M.valueFn γ (sim.simplePullbackPolicy hsimple πQ) s = v s := by
    rw [sim.valueFn_simplePullbackPolicy hsimple hγ₀ hγ₁ hπQ_adm s, hπQ_opt]
  rw [hv_val]
  refine le_antisymm ?_ ?_
  · rw [← hv_val]
    exact M.valueFn_le_optValueFn hγ₀ hγ₁
      (sim.isAdmissiblePolicy_simplePullbackPolicy hsimple hπQ_adm) s
  · have hv_bdd : BddAbove (Set.range fun s' : S ↦ |v s'|) := by
      refine ⟨(sim.simpleQuotientMDP hsimple).rewardBound / (1 - γ), ?_⟩
      rintro _ ⟨s', rfl⟩
      exact (sim.simpleQuotientMDP hsimple).abs_optValueFn_le hγ₀ hγ₁
        (Quotient.mk sim.stateRel s')
    have hsuper : M.optBellmanOp γ v ≤ v := by
      rw [M.optBellmanOp_le_iff]
      intro s' a ha
      rw [← sim.simpleQuotientMDP_bellmanActionVal_mk hsimple γ
        ((sim.simpleQuotientMDP hsimple).optValueFn γ)
        ((sim.simpleQuotientMDP hsimple).optValueFn_memℓp hγ₀ hγ₁) s' a ha]
      calc
        (sim.simpleQuotientMDP hsimple).bellmanActionVal γ
            ((sim.simpleQuotientMDP hsimple).optValueFn γ)
            (Quotient.mk sim.stateRel s') a
            ((sim.simpleQuotientMDP_admissible_mk hsimple s').symm ▸ ha)
          ≤ (sim.simpleQuotientMDP hsimple).optBellmanOp γ
              ((sim.simpleQuotientMDP hsimple).optValueFn γ) (Quotient.mk sim.stateRel s') :=
              (sim.simpleQuotientMDP hsimple).bellmanActionVal_le_optBellmanOp γ
                ((sim.simpleQuotientMDP hsimple).optValueFn γ)
                (Quotient.mk sim.stateRel s') a
                ((sim.simpleQuotientMDP_admissible_mk hsimple s').symm ▸ ha)
        _ = v s' := congr_fun
              ((sim.simpleQuotientMDP hsimple).optBellmanOp_optValueFn hγ₀ hγ₁)
              (Quotient.mk sim.stateRel s')
    exact M.optValueFn_le_of_optBellmanOp_le hγ₀ hγ₁ hv_bdd hsuper s

end VisibleSymmetry

end PolicyPullback

section Witnesses

private def symWitnessMDP : CountableMDP Bool (Fin 3) where
  admissible _ := Finset.univ
  admissible_nonempty _ := Finset.univ_nonempty
  rewardSet := {(0 : ℝ), 1}
  rewardSet_bdd := (Set.finite_singleton (1 : ℝ) |>.insert (0 : ℝ)).isBounded
  dyn s a _ :=
    if s = false then
      if a = 0 then PMF.pure (true, 1) else PMF.pure (false, 0)
    else
      if a = 1 then PMF.pure (false, 1) else PMF.pure (true, 0)
  dyn_reward_mem s a _ s' r hne := by
    split_ifs at hne <;>
      · rw [← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at hne
        rcases Prod.mk.inj hne with ⟨_, rfl⟩
        simp

private def symWitnessClass (p : Σ s : Bool, {a : Fin 3 // a ∈ symWitnessMDP.admissible s}) :
    Bool :=
  (p.1 = false ∧ p.2.val = 0) ∨ (p.1 = true ∧ p.2.val = 1)

private def symWitnessSymmetry : VisibleSymmetry symWitnessMDP where
  stateRel := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  actionRel := Setoid.ker symWitnessClass
  actionRel_state _ _ _ := trivial
  lift_action p₁ s₂ _ := by
    rcases p₁ with ⟨s₁, ⟨a₁, _⟩⟩
    cases s₁ <;> cases s₂ <;> fin_cases a₁
    · exact ⟨⟨0, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨1, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨2, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨1, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨0, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨0, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨1, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨0, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨1, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨0, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨1, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨⟨2, Finset.mem_univ _⟩, rfl⟩
  block_dyn_eq p₁ p₂ hrel q r := by
    have hq : ∀ s' : Bool,
        Quotient.mk (⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩ :
          Setoid Bool) s' = q := fun s' ↦ by
      refine Quotient.inductionOn q fun s₀ ↦ Quotient.sound trivial
    simp only [hq, ↓reduceIte, tsum_fintype, Fintype.sum_bool]
    rcases p₁ with ⟨s₁, ⟨a₁, ha₁⟩⟩
    rcases p₂ with ⟨s₂, ⟨a₂, ha₂⟩⟩
    change symWitnessClass ⟨s₁, ⟨a₁, ha₁⟩⟩ = symWitnessClass ⟨s₂, ⟨a₂, ha₂⟩⟩ at hrel
    cases s₁ <;> cases s₂ <;> fin_cases a₁ <;> fin_cases a₂ <;>
      simp_all [symWitnessClass, symWitnessMDP, PMF.pure_apply]

private def asymWitnessMDP : CountableMDP Bool Bool where
  admissible _ := Finset.univ
  admissible_nonempty _ := Finset.univ_nonempty
  rewardSet := {(0 : ℝ), 1}
  rewardSet_bdd := (Set.finite_singleton (1 : ℝ) |>.insert (0 : ℝ)).isBounded
  dyn s _ _ := if s = false then PMF.pure (false, 0) else PMF.pure (true, 1)
  dyn_reward_mem s a _ s' r hne := by
    split_ifs at hne <;>
      · rw [← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at hne
        rcases Prod.mk.inj hne with ⟨_, rfl⟩
        simp

/-- Concrete positive witness: a non-simple visible symmetry combining cross-state action
permutation (with identification multiplicity `1`) and within-state action duplication (with
identification multiplicity `2`), together with optimal quotient policy pullback for every
discount factor `0 ≤ γ < 1`. -/
theorem exists_visibleSymmetry_nonSimple_optimal_witness :
    ∃ (M : CountableMDP Bool (Fin 3)) (sim : VisibleSymmetry M)
      (πQ : Quotient sim.stateRel → PMF (Quotient sim.actionRel)),
      ¬ sim.IsSimple ∧
      (∃ (s : Bool) (a : Fin 3) (ha : a ∈ M.admissible s), sim.identMult s a ha = 1) ∧
      (∃ (s : Bool) (a : Fin 3) (ha : a ∈ M.admissible s), sim.identMult s a ha = 2) ∧
      ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 →
        sim.quotientMDP.IsOptimalPolicy γ πQ ∧ M.IsOptimalPolicy γ (sim.pullbackPolicy πQ) := by
  let uOpt : Quotient symWitnessSymmetry.actionRel :=
    Quotient.mk symWitnessSymmetry.actionRel ⟨false, ⟨0, Finset.mem_univ _⟩⟩
  let πQ : Quotient symWitnessSymmetry.stateRel → PMF (Quotient symWitnessSymmetry.actionRel) :=
    fun _ ↦ PMF.pure uOpt
  have ha0 : (0 : Fin 3) ∈ symWitnessMDP.admissible false := Finset.mem_univ _
  have ha1 : (1 : Fin 3) ∈ symWitnessMDP.admissible false := Finset.mem_univ _
  refine ⟨symWitnessMDP, symWitnessSymmetry, πQ, ?_, ?_, ?_, ?_⟩
  · intro hsimple
    have hrel : symWitnessSymmetry.actionRel
        ⟨false, ⟨0, ha0⟩⟩ ⟨true, ⟨1, Finset.mem_univ _⟩⟩ := rfl
    have heq := hsimple _ _ hrel
    simp at heq
  · refine ⟨false, 0, ha0, ?_⟩
    rw [VisibleSymmetry.identMult_def, Finset.card_eq_one]
    refine ⟨⟨0, ha0⟩, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨symWitnessSymmetry.self_mem_identClass _ _ _, fun ⟨a', ha'⟩ hmem ↦ ?_⟩⟩
    rw [VisibleSymmetry.mem_identClass_iff] at hmem
    change symWitnessClass ⟨false, ⟨0, ha0⟩⟩ = symWitnessClass ⟨false, ⟨a', ha'⟩⟩ at hmem
    fin_cases a' <;> simp_all [symWitnessClass]
  · refine ⟨false, 1, ha1, ?_⟩
    have hclass :
        symWitnessSymmetry.identClass false 1 ha1 =
          {⟨1, ha1⟩, ⟨2, Finset.mem_univ _⟩} := by
      ext ⟨a', ha'⟩
      rw [VisibleSymmetry.mem_identClass_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      change symWitnessClass ⟨false, ⟨1, ha1⟩⟩ = symWitnessClass ⟨false, ⟨a', ha'⟩⟩ ↔ _
      fin_cases a'
      · simp only [symWitnessClass, Fin.isValue, Fin.zero_eta, Subtype.mk.injEq,
          zero_ne_one, false_or]
        decide +revert
      · simp [symWitnessClass]
      · simp [symWitnessClass]
    rw [VisibleSymmetry.identMult_def, hclass, Finset.card_pair]
    intro h
    have hval : (1 : Fin 3) = 2 := congrArg Subtype.val h
    cases hval
  · intro γ hγ₀ hγ₁
    have hπQ_adm : symWitnessSymmetry.quotientMDP.IsAdmissiblePolicy πQ := by
      rw [CountableMDP.isAdmissiblePolicy_iff]
      intro q u hu
      refine Quotient.inductionOn q (fun s hu ↦ ?_) hu
      have hu_eq : u = uOpt := (PMF.mem_support_pure_iff _ _).mp ((PMF.mem_support_iff _ _).mpr hu)
      subst hu_eq
      cases s
      · exact (symWitnessSymmetry.mem_quotientMDP_admissible_mk_iff false uOpt).mpr
          ⟨⟨0, ha0⟩, rfl⟩
      · exact (symWitnessSymmetry.mem_quotientMDP_admissible_mk_iff true uOpt).mpr
          ⟨⟨1, Finset.mem_univ _⟩, Quotient.sound rfl⟩
    let vStar : Quotient symWitnessSymmetry.stateRel → ℝ := fun _ ↦ 1 / (1 - γ)
    have hv_bdd : Memℓp vStar ∞ := by
      refine memℓp_infty ⟨|1 / (1 - γ)|, ?_⟩
      rintro _ ⟨_, rfl⟩
      simp [Real.norm_eq_abs, vStar]
    have hbav_uOpt :
        ∀ (q : Quotient symWitnessSymmetry.stateRel)
          (hu : uOpt ∈ symWitnessSymmetry.quotientMDP.admissible q),
          symWitnessSymmetry.quotientMDP.bellmanActionVal γ vStar q uOpt hu = 1 / (1 - γ) := by
      intro q hu
      rw [symWitnessSymmetry.quotientMDP_bellmanActionVal_mk γ vStar hv_bdd q false 0 ha0 hu,
        CountableMDP.bellmanActionVal_def]
      have hexp : symWitnessMDP.expectedReward false 0 ha0 = 1 := by
        rw [CountableMDP.expectedReward_def, tsum_eq_single (true, (1 : ℝ))]
        · simp [symWitnessMDP]
        · rintro ⟨s', r'⟩ hne; simp [symWitnessMDP, PMF.pure_apply, hne]
      have htrans :
          (∑' s' : Bool, symWitnessMDP.stateTrans false 0 ha0 s' *
            vStar (Quotient.mk symWitnessSymmetry.stateRel s')) = 1 / (1 - γ) := by
        rw [tsum_fintype, Fintype.sum_bool]
        simp only [CountableMDP.stateTrans_def, PMF.map_fst_apply, symWitnessMDP, ↓reduceIte,
          vStar]
        rw [tsum_eq_single (1 : ℝ), tsum_eq_single (1 : ℝ)]
        · simp [PMF.pure_apply]
        · intro r' hr'; simp [PMF.pure_apply, hr']
        · intro r' hr'; simp [PMF.pure_apply, hr']
      rw [hexp, htrans]
      have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ₁)
      field_simp [hne]
      ring
    have hv_opt : symWitnessSymmetry.quotientMDP.optBellmanOp γ vStar = vStar := by
      ext q
      refine le_antisymm ?_ ?_
      · rw [CountableMDP.optBellmanOp_apply]
        refine Finset.sup'_le _ _ fun ⟨u, hu⟩ _ ↦ ?_
        refine Quotient.inductionOn q (fun s hu ↦ ?_) hu
        obtain ⟨⟨a, ha⟩, rfl⟩ :=
          (symWitnessSymmetry.mem_quotientMDP_admissible_mk_iff s u).mp hu
        rw [symWitnessSymmetry.quotientMDP_bellmanActionVal_mk γ vStar hv_bdd _ s a ha hu,
          CountableMDP.bellmanActionVal_def]
        have hexp_le : symWitnessMDP.expectedReward s a ha ≤ 1 := by
          cases s <;> fin_cases a
          · rw [CountableMDP.expectedReward_def, tsum_eq_single (true, (1 : ℝ))]
            · simp [symWitnessMDP]
            · rintro ⟨s', r'⟩ hne; simp [symWitnessMDP, PMF.pure_apply, hne]
          · rw [CountableMDP.expectedReward_def, tsum_eq_single (false, (0 : ℝ))]
            · simp [symWitnessMDP]
            · rintro ⟨s', r'⟩ hne; simp [symWitnessMDP, PMF.pure_apply, hne]
          · rw [CountableMDP.expectedReward_def, tsum_eq_single (false, (0 : ℝ))]
            · simp [symWitnessMDP]
            · rintro ⟨s', r'⟩ hne; simp [symWitnessMDP, PMF.pure_apply, hne]
          · rw [CountableMDP.expectedReward_def, tsum_eq_single (true, (0 : ℝ))]
            · simp [symWitnessMDP]
            · rintro ⟨s', r'⟩ hne; simp [symWitnessMDP, PMF.pure_apply, hne]
          · rw [CountableMDP.expectedReward_def, tsum_eq_single (false, (1 : ℝ))]
            · simp [symWitnessMDP]
            · rintro ⟨s', r'⟩ hne; simp [symWitnessMDP, PMF.pure_apply, hne]
          · rw [CountableMDP.expectedReward_def, tsum_eq_single (true, (0 : ℝ))]
            · simp [symWitnessMDP]
            · rintro ⟨s', r'⟩ hne; simp [symWitnessMDP, PMF.pure_apply, hne]
        have htrans_eq :
            (∑' s' : Bool, symWitnessMDP.stateTrans s a ha s' *
              vStar (Quotient.mk symWitnessSymmetry.stateRel s')) = 1 / (1 - γ) := by
          simp only [vStar, tsum_mul_right, symWitnessMDP.tsum_stateTrans_eq_one s a ha, one_mul]
        rw [htrans_eq]
        have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ₁)
        have h1 : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp [hne]; ring
        linarith
      · have hu_opt : uOpt ∈ symWitnessSymmetry.quotientMDP.admissible q := by
          refine Quotient.inductionOn q fun s ↦ ?_
          cases s
          · exact (symWitnessSymmetry.mem_quotientMDP_admissible_mk_iff false uOpt).mpr
              ⟨⟨0, ha0⟩, rfl⟩
          · exact (symWitnessSymmetry.mem_quotientMDP_admissible_mk_iff true uOpt).mpr
              ⟨⟨1, Finset.mem_univ _⟩, Quotient.sound rfl⟩
        calc
          vStar q = 1 / (1 - γ) := rfl
          _ = symWitnessSymmetry.quotientMDP.bellmanActionVal γ vStar q uOpt hu_opt :=
              (hbav_uOpt q hu_opt).symm
          _ ≤ symWitnessSymmetry.quotientMDP.optBellmanOp γ vStar q :=
              symWitnessSymmetry.quotientMDP.bellmanActionVal_le_optBellmanOp γ vStar q uOpt hu_opt
    have hopt_val : symWitnessSymmetry.quotientMDP.optValueFn γ = vStar :=
      (symWitnessSymmetry.quotientMDP.optValueFn_unique hγ₀ hγ₁ hv_bdd hv_opt).symm
    have hpol_fix : symWitnessSymmetry.quotientMDP.policyBellmanOp γ πQ vStar = vStar := by
      ext q
      rw [CountableMDP.policyBellmanOp_apply]
      have hu_opt : uOpt ∈ symWitnessSymmetry.quotientMDP.admissible q := by
        refine Quotient.inductionOn q fun s ↦ ?_
        cases s
        · exact (symWitnessSymmetry.mem_quotientMDP_admissible_mk_iff false uOpt).mpr
            ⟨⟨0, ha0⟩, rfl⟩
        · exact (symWitnessSymmetry.mem_quotientMDP_admissible_mk_iff true uOpt).mpr
            ⟨⟨1, Finset.mem_univ _⟩, Quotient.sound rfl⟩
      rw [Finset.sum_eq_single ⟨uOpt, hu_opt⟩]
      · simp only [πQ, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hbav_uOpt q hu_opt]
        rfl
      · intro ⟨u, _⟩ _ hne
        have hne' : u ≠ uOpt := fun h ↦ hne (Subtype.ext h)
        simp [πQ, PMF.pure_apply, hne']
      · intro hnot
        exact absurd (Finset.mem_attach _ _) hnot
    have hpol_val : symWitnessSymmetry.quotientMDP.valueFn γ πQ = vStar :=
      symWitnessSymmetry.quotientMDP.valueFn_eq_of_policyBellmanOp_eq
        hγ₀ hγ₁ hπQ_adm hv_bdd hpol_fix
    have hπQ_opt : symWitnessSymmetry.quotientMDP.IsOptimalPolicy γ πQ :=
      symWitnessSymmetry.quotientMDP.isOptimalPolicy_iff.mpr
        ⟨hπQ_adm, fun q ↦ by rw [hpol_val, hopt_val]⟩
    exact ⟨hπQ_opt, symWitnessSymmetry.isOptimalPolicy_pullbackPolicy hγ₀ hγ₁ hπQ_opt⟩

/-- Concrete negative witness: there exists an asymmetric 2-state MDP on `Bool` admitting no
nontrivial visible symmetry (every state equivalence relation is discrete). -/
theorem exists_no_nontrivial_visibleSymmetry_bool :
    ∃ M : CountableMDP Bool Bool,
      ∀ (sim : VisibleSymmetry M) (s₁ s₂ : Bool), sim.stateRel s₁ s₂ → s₁ = s₂ := by
  refine ⟨asymWitnessMDP, fun sim s₁ s₂ hrel ↦ ?_⟩
  have hnot_ft : ¬ sim.stateRel false true := by
    intro hft
    let p₁ : Σ s : Bool, {a : Bool // a ∈ asymWitnessMDP.admissible s} :=
      ⟨false, ⟨false, Finset.mem_univ _⟩⟩
    obtain ⟨a₂, hact⟩ := sim.lift_action p₁ true hft
    have hdyn := sim.block_dyn_eq p₁ ⟨true, a₂⟩ hact (Quotient.mk sim.stateRel true) 1
    dsimp only [p₁] at hdyn
    simp only [tsum_fintype, Fintype.sum_bool, ↓reduceIte] at hdyn
    have hlhs :
        (asymWitnessMDP.dyn false false (Finset.mem_univ _) (true, 1)) +
          (@ite ℝ≥0∞ (Quotient.mk sim.stateRel false = Quotient.mk sim.stateRel true)
            (Classical.propDecidable _)
            (asymWitnessMDP.dyn false false (Finset.mem_univ _) (false, 1)) 0) = 0 := by
      simp [asymWitnessMDP, PMF.pure_apply]
    have hrhs :
        (asymWitnessMDP.dyn true a₂.val a₂.property (true, 1)) +
          (@ite ℝ≥0∞ (Quotient.mk sim.stateRel false = Quotient.mk sim.stateRel true)
            (Classical.propDecidable _)
            (asymWitnessMDP.dyn true a₂.val a₂.property (false, 1)) 0) ≠ 0 := by
      simp [asymWitnessMDP, PMF.pure_apply]
    exact hrhs (hdyn.symm.trans hlhs)
  cases s₁ <;> cases s₂
  · rfl
  · exact absurd hrel hnot_ft
  · exact absurd (sim.stateRel.symm hrel) hnot_ft
  · rfl

end Witnesses

end CountableMDP
end ProbabilityTheory
end
