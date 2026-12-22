/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Sandpile.InstructionStack
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Stochastic Sandpile Model, Stabilisation Law, and Markov Recurrence

Probabilistic theory of the stochastic sandpile model (SSM) on finite connected sinked simple
graphs `G : SimpleGraph (Option V)`, equipping instruction stacks with the product `Bernoulli(p)`
probability measure `ℙ_p` (`p ∈ (0, 1)`), proving almost-sure stabilisation, constructing the
order-independent stabilisation law `stoStab` and the SSM Markov chain, and characterizing
stochastic recurrence and its `p`-independence following Diaconis–Fulton and Chan–Marckert–Selig.

## Main declarations

- `SimpleGraph.sandpileInstPMF`, `SimpleGraph.sandpileStackMeasure`, `SimpleGraph.queriedSlots`,
  `SimpleGraph.sandpileStackMeasure_map_shiftStack`,
  `SimpleGraph.indepFun_restrict_queriedSlots_shiftStack`: product Bernoulli instruction-stack
  measure, shift invariance, and independence of queried prefixes from shifted tails.
- `SimpleGraph.haltingStackSet`, `SimpleGraph.measurableSet_haltingStackSet`,
  `SimpleGraph.sandpileStackMeasure_haltingStackSet`, `SimpleGraph.stoTermConfig`,
  `SimpleGraph.stoStab`, `SimpleGraph.stoStab_apply_eq_measure`, `SimpleGraph.stoStab_val`,
  `SimpleGraph.stoStab_eq_bind_stoToppleAt`, `SimpleGraph.stoStab_add_eq_bind`: almost-sure stack
  stabilisation, order-independent stochastic stabilisation law, one-step Markov toppling
  decomposition, and stochastic Abelian addition compatibility.
- `SimpleGraph.ssmStepPMF`, `SimpleGraph.ssmKernel`, `SimpleGraph.IsStoRecurrent`,
  `SimpleGraph.stoStab_pos_iff_exists_stoStackStep`,
  `SimpleGraph.reaches_ssmKernel_iff_exists_add_stoStackStep`,
  `SimpleGraph.isStoRecurrent_iff_reaches_from_maxStableSandpile`,
  `SimpleGraph.isStoRecurrent_iff_ae_infinite_visits`,
  `SimpleGraph.isStoRecurrent_iff_of_mem_Ioo`,
  `SimpleGraph.IsDetRecurrent.isStoRecurrent`: the SSM Markov chain on `G.StableSandpile`,
  characterization and `p`-independence of stochastic recurrence for `p ∈ (0, 1)`, and inclusion of
  deterministically recurrent configurations.

## References

* Thomas Selig, Haoyue Zhu, *Abelian and stochastic sandpile models on complete bipartite
  graphs*, arXiv:2409.11811 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace SimpleGraph

/-! ### Measurability of stack shifts, finite cylinders, and coordinate extensions -/

section Blocks

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableRel G.Adj]

/-- `G.shiftStack τ` is measurable with respect to the product σ-algebra on `G.InstructionStack`. -/
theorem measurable_shiftStack (τ : V → ℕ) :
    Measurable (G.shiftStack τ) :=
  Measurable.of_eval fun q : V × ℕ ↦ measurable_pi_apply (q.1, τ q.1 + q.2)

/-- Finite cylinder event on which the first `L` instruction slots at every vertex `v : V` are the
constant all-`true` instruction. -/
def allTrueBlock (L : ℕ) : Set G.InstructionStack :=
  {ξ | ∀ v : V, ∀ m < L, ξ (v, m) = fun _ ↦ true}

theorem allTrueBlock_def (L : ℕ) :
    G.allTrueBlock L = {ξ | ∀ v : V, ∀ m < L, ξ (v, m) = fun _ ↦ true} := rfl

@[simp, grind =]
theorem mem_allTrueBlock {L : ℕ} {ξ : G.InstructionStack} :
    ξ ∈ G.allTrueBlock L ↔ ∀ v : V, ∀ m < L, ξ (v, m) = fun _ ↦ true := Iff.rfl

private theorem allTrueBlock_eq_pi (L : ℕ) :
    G.allTrueBlock L =
      Set.pi ↑((Finset.univ : Finset V) ×ˢ Finset.range L) fun _ ↦ {fun _ ↦ true} := by
  ext ξ
  simp [allTrueBlock, Prod.forall]

private theorem measurableSet_allTrueBlock (L : ℕ) :
    MeasurableSet (G.allTrueBlock L) := by
  rw [allTrueBlock_eq_pi G L]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _

private noncomputable def extendSlots (S : Finset (V × ℕ))
    (f : ∀ q : S, G.SandpileInstruction q.val.1) : G.InstructionStack := by
  classical
  exact fun q ↦ if hq : q ∈ S then f ⟨q, hq⟩ else fun _ ↦ false

private theorem extendSlots_restrict_apply {S : Finset (V × ℕ)} (ξ : G.InstructionStack)
    {q : V × ℕ} (hq : q ∈ S) :
    extendSlots G S (S.restrict ξ) q = ξ q := by
  classical
  simp [extendSlots, dite_eq_left_of_eq_true (eq_true hq)]

private theorem preimage_restrict_of_dependsOn {S : Finset (V × ℕ)} {E : Set G.InstructionStack}
    (hE : ∀ ξ₁ ξ₂ : G.InstructionStack, (∀ q ∈ S, ξ₁ q = ξ₂ q) → (ξ₁ ∈ E ↔ ξ₂ ∈ E)) :
    E = S.restrict ⁻¹' (extendSlots G S ⁻¹' E) := by
  ext ξ
  exact hE ξ (extendSlots G S (S.restrict ξ)) fun q hq ↦
    (extendSlots_restrict_apply G ξ hq).symm

private theorem measurableSet_of_dependsOn {S : Finset (V × ℕ)} {E : Set G.InstructionStack}
    (hE : ∀ ξ₁ ξ₂ : G.InstructionStack, (∀ q ∈ S, ξ₁ q = ξ₂ q) → (ξ₁ ∈ E ↔ ξ₂ ∈ E)) :
    MeasurableSet E := by
  rw [preimage_restrict_of_dependsOn G hE]
  exact (DiscreteMeasurableSpace.forall_measurableSet _).preimage (Finset.measurable_restrict S)

/-- Single-step `Bernoulli(p)` weight assigned to instruction `b : G.SandpileInstruction v`. -/
noncomputable def sandpileInstWeight (p : ℝ) (v : V) (b : G.SandpileInstruction v) : ℝ≥0∞ :=
  ENNReal.ofReal
    (p ^ (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card *
      (1 - p) ^ (G.degree (some v) -
        (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card))

theorem sandpileInstWeight_def (p : ℝ) (v : V) (b : G.SandpileInstruction v) :
    G.sandpileInstWeight p v b =
      ENNReal.ofReal
        (p ^ (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card *
          (1 - p) ^ (G.degree (some v) -
            (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card)) := rfl

private theorem sum_bool_bernoulli_weights {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    (∑ f : α → Bool,
        p ^ (Finset.univ.filter fun x : α ↦ f x).card *
          (1 - p) ^ (Fintype.card α - (Finset.univ.filter fun x : α ↦ f x).card)) = 1 := by
  have hprod :
      (∏ _x : α, ((if true = true then p else 1 - p) + (if false = true then p else 1 - p))) =
        ∑ f : α → Bool, ∏ x : α, (if f x = true then p else 1 - p) := by
    simpa [Fintype.sum_bool] using
      (Fintype.prod_sum (fun (_ : α) (b : Bool) ↦ if b = true then p else 1 - p))
  have hlhs :
      (∏ _x : α, ((if true = true then p else 1 - p) + (if false = true then p else 1 - p))) =
        1 := by simp
  have hsum_eq : (∑ f : α → Bool, ∏ x : α, (if f x = true then p else 1 - p)) = 1 :=
    hprod.symm.trans hlhs
  refine Eq.trans ?_ hsum_eq
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard : (Finset.univ.filter fun x : α ↦ f x = true).card +
      (Finset.univ.filter fun x : α ↦ ¬(f x = true)).card = Fintype.card α := by
    simpa [Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (fun x : α ↦ f x = true))
  rw [(Nat.eq_sub_of_add_eq' hcard).symm]

end Blocks

/-! ### Product Bernoulli stack measure, almost-sure termination, and `stoStab` -/

section StoStab

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The independent `Bernoulli(p)` weights on `G.SandpileInstruction v` sum to `1` for
`p ∈ (0, 1)`. -/
theorem sum_sandpileInstWeight (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (v : V) :
    (∑ b : G.SandpileInstruction v, G.sandpileInstWeight p v b) = 1 := by
  have hp0 : 0 ≤ p := le_of_lt hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (le_of_lt hp.2)
  have hdeg : G.degree (some v) = Fintype.card (G.neighborFinset (some v)) := by
    rw [Fintype.card_coe, G.card_neighborFinset_eq_degree]
  simp only [sandpileInstWeight]
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hp1 _)]
  simp_rw [hdeg]
  rw [sum_bool_bernoulli_weights p, ENNReal.ofReal_one]

/-- Independent `Bernoulli(p)` probability mass function on single-step toppling instructions
`G.SandpileInstruction v` at vertex `v : V` for `p ∈ (0, 1)`. -/
noncomputable def sandpileInstPMF (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (v : V) :
    PMF (G.SandpileInstruction v) :=
  PMF.ofFintype (G.sandpileInstWeight p v) (G.sum_sandpileInstWeight p hp v)

theorem sandpileInstPMF_def (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (v : V) :
    G.sandpileInstPMF p hp v =
      PMF.ofFintype (G.sandpileInstWeight p v) (G.sum_sandpileInstWeight p hp v) := rfl

@[simp, grind =]
theorem sandpileInstPMF_apply (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (v : V)
    (b : G.SandpileInstruction v) :
    G.sandpileInstPMF p hp v b =
      ENNReal.ofReal
        (p ^ (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card *
          (1 - p) ^ (G.degree (some v) -
            (Finset.univ.filter fun x : G.neighborFinset (some v) ↦ b x).card)) :=
  PMF.ofFintype_apply _ b

/-- For `p ∈ (0, 1)`, every single-step instruction `b : G.SandpileInstruction v` has strictly
positive `sandpileInstPMF` weight. -/
theorem sandpileInstPMF_pos (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (v : V)
    (b : G.SandpileInstruction v) :
    0 < G.sandpileInstPMF p hp v b := by
  rw [G.sandpileInstPMF_apply]
  exact ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _))

/-- Product `Bernoulli(p)` probability measure `ℙ_p` on instruction stacks `G.InstructionStack`,
built as the infinite product measure over `q : V × ℕ` of `(G.sandpileInstPMF p hp q.1).toMeasure`.
-/
noncomputable def sandpileStackMeasure (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    Measure G.InstructionStack :=
  Measure.infinitePi fun q : V × ℕ ↦ (G.sandpileInstPMF p hp q.1).toMeasure

theorem sandpileStackMeasure_def (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    G.sandpileStackMeasure p hp =
      Measure.infinitePi fun q : V × ℕ ↦ (G.sandpileInstPMF p hp q.1).toMeasure := rfl

/-- `G.sandpileStackMeasure p hp` is a probability measure on `G.InstructionStack`. -/
instance instIsProbabilityMeasureSandpileStackMeasure (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (G.sandpileStackMeasure p hp) := by
  unfold sandpileStackMeasure
  infer_instance

/-- **Shift invariance of the product Bernoulli stack measure**: shifting an instruction stack by
any deterministic odometer `τ : V → ℕ` preserves `G.sandpileStackMeasure p hp`. -/
@[simp, grind =]
theorem sandpileStackMeasure_map_shiftStack (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (τ : V → ℕ) :
    (G.sandpileStackMeasure p hp).map (G.shiftStack τ) = G.sandpileStackMeasure p hp := by
  have hf : Function.Injective (fun q : V × ℕ ↦ (q.1, τ q.1 + q.2)) := by
    rintro ⟨v₁, k₁⟩ ⟨v₂, k₂⟩ h
    obtain ⟨rfl, h₂⟩ := Prod.mk.inj h
    exact Prod.ext rfl (Nat.add_left_cancel h₂)
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun q : V × ℕ ↦ (G.sandpileInstPMF p hp q.1).toMeasure) hf

/-- Finite set of stack coordinates `{(v, k) | k < τ v}` queried up to odometer `τ : V → ℕ`. -/
def queriedSlots (τ : V → ℕ) : Finset (V × ℕ) :=
  Finset.univ.biUnion fun v : V ↦
    (Finset.range (τ v)).map ⟨fun k ↦ (v, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩

theorem queriedSlots_def (τ : V → ℕ) :
    queriedSlots τ =
      Finset.univ.biUnion fun v : V ↦
        (Finset.range (τ v)).map ⟨fun k ↦ (v, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := rfl

@[simp, grind =]
theorem mem_queriedSlots {τ : V → ℕ} {q : V × ℕ} :
    q ∈ queriedSlots τ ↔ q.2 < τ q.1 := by
  rcases q with ⟨v, k⟩
  simp only [queriedSlots, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.mem_range]
  constructor
  · rintro ⟨u, m, hm, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact hm
  · exact fun hk ↦ ⟨v, k, hk, rfl⟩

/-- **Independence of queried prefix and shifted tail stack**: for every deterministic odometer
`τ : V → ℕ`, the finite coordinate restriction `(queriedSlots τ).restrict` and the shifted stack
`G.shiftStack τ` are independent under `G.sandpileStackMeasure p hp`. -/
theorem indepFun_restrict_queriedSlots_shiftStack (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (τ : V → ℕ) :
    IndepFun (queriedSlots τ).restrict (G.shiftStack τ) (G.sandpileStackMeasure p hp) := by
  let Z : ∀ q : V × ℕ, G.InstructionStack → G.SandpileInstruction q.1 := fun q ξ ↦ ξ q
  let S : Set (V × ℕ) := ↑(queriedSlots τ)
  let T : Set (V × ℕ) := {q : V × ℕ | τ q.1 ≤ q.2}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun q hqS hqT ↦ by
    have hlt : q.2 < τ q.1 := mem_queriedSlots.mp hqS
    have hge : τ q.1 ≤ q.2 := hqT
    omega
  have hU : Measurable[blockSigma Z S] (queriedSlots τ).restrict := by
    rw [blockSigma_coe_eq_comap_finset_restrict Z (queriedSlots τ)]
    exact Measurable.of_comap_le le_rfl
  have hV : Measurable[blockSigma Z T] (G.shiftStack τ) := by
    refine @Measurable.of_eval _ _ _ (blockSigma Z T) _ _ fun q ↦ ?_
    exact measurable_blockSigma_of_mem (Z := Z) (S := T) (i := (q.1, τ q.1 + q.2)) (by simp [T])
  exact indepFun_of_measurable_blockSigma
    (μ := G.sandpileStackMeasure p hp) (Z := Z) (S := S) (T := T)
    ((iIndepFun_infinitePi (X := fun _ y ↦ y) fun _ ↦ measurable_id).precomp Subtype.val_injective)
    (fun i _ ↦ measurable_pi_apply i) hST hU hV

private theorem measure_inter_shiftStack_preimage (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (τ : V → ℕ)
    {E B : Set G.InstructionStack}
    (hE : ∀ ξ₁ ξ₂ : G.InstructionStack,
      (∀ v : V, ∀ k < τ v, ξ₁ (v, k) = ξ₂ (v, k)) → (ξ₁ ∈ E ↔ ξ₂ ∈ E))
    (hB : MeasurableSet B) :
    G.sandpileStackMeasure p hp (E ∩ G.shiftStack τ ⁻¹' B) =
      G.sandpileStackMeasure p hp E * G.sandpileStackMeasure p hp B := by
  have hES : ∀ ξ₁ ξ₂ : G.InstructionStack,
      (∀ q ∈ queriedSlots τ, ξ₁ q = ξ₂ q) → (ξ₁ ∈ E ↔ ξ₂ ∈ E) :=
    fun ξ₁ ξ₂ h ↦ hE ξ₁ ξ₂ fun v k hk ↦ h (v, k) (mem_queriedSlots.mpr hk)
  have hE_eq := preimage_restrict_of_dependsOn G hES
  set A : Set (∀ q : queriedSlots τ, G.SandpileInstruction q.val.1) :=
    extendSlots G (queriedSlots τ) ⁻¹' E
  have hA : MeasurableSet A := DiscreteMeasurableSpace.forall_measurableSet A
  calc
    G.sandpileStackMeasure p hp (E ∩ G.shiftStack τ ⁻¹' B)
      = G.sandpileStackMeasure p hp ((queriedSlots τ).restrict ⁻¹' A ∩ G.shiftStack τ ⁻¹' B) := by
        rw [← hE_eq]
    _ = G.sandpileStackMeasure p hp ((queriedSlots τ).restrict ⁻¹' A) *
          G.sandpileStackMeasure p hp (G.shiftStack τ ⁻¹' B) :=
        (G.indepFun_restrict_queriedSlots_shiftStack p hp τ).measure_inter_preimage_eq_mul
          A B hA hB
    _ = G.sandpileStackMeasure p hp E * G.sandpileStackMeasure p hp B := by
        rw [← hE_eq, ← Measure.map_apply (G.measurable_shiftStack τ) hB,
          G.sandpileStackMeasure_map_shiftStack]

/-- Each `t`-step greedy iterate `ξ ↦ (G.stoGreedyStep ξ)^[t] (c, 0)` is measurable on
`G.InstructionStack` (depending only on the finite box `Finset.univ ×ˢ Finset.range t`). -/
theorem measurable_stoGreedyStep_iterate (c : V → ℕ) (t : ℕ) :
    Measurable fun ξ : G.InstructionStack ↦ (G.stoGreedyStep ξ)^[t] (c, 0) := by
  let S : Finset (V × ℕ) := Finset.univ ×ˢ Finset.range t
  let g : (∀ q : S, G.SandpileInstruction q.val.1) → (V → ℕ) × (V → ℕ) :=
    fun f ↦ (G.stoGreedyStep (extendSlots G S f))^[t] (c, 0)
  have hfactor : (fun ξ : G.InstructionStack ↦ (G.stoGreedyStep ξ)^[t] (c, 0)) =
      g ∘ S.restrict := by
    funext ξ
    exact G.stoGreedyStep_iterate_congr_range c t fun v k hk ↦
      (extendSlots_restrict_apply G ξ
        (Finset.mem_product.mpr ⟨Finset.mem_univ v, Finset.mem_range.mpr hk⟩)).symm
  rw [hfactor]
  have hg : Measurable g := fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  exact hg.comp (Finset.measurable_restrict S)

/-- Event `𝓔_c` of instruction stacks `ξ : G.InstructionStack` under which `(c, 0)` reduces to
some sandpile-stable configuration. -/
def haltingStackSet (c : V → ℕ) : Set G.InstructionStack :=
  {ξ | ∃ (s : G.StableSandpile) (τ : V → ℕ),
    Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)}

theorem haltingStackSet_def (c : V → ℕ) :
    G.haltingStackSet c =
      {ξ | ∃ (s : G.StableSandpile) (τ : V → ℕ),
        Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)} := rfl

@[simp, grind =]
theorem mem_haltingStackSet {c : V → ℕ} {ξ : G.InstructionStack} :
    ξ ∈ G.haltingStackSet c ↔
      ∃ (s : G.StableSandpile) (τ : V → ℕ),
        Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ) := Iff.rfl

/-- `G.haltingStackSet c` equals the countable union of finite-time greedy halting events. -/
theorem haltingStackSet_eq_iUnion (c : V → ℕ) :
    G.haltingStackSet c =
      ⋃ t : ℕ, {ξ : G.InstructionStack |
        G.IsSandpileStable ((G.stoGreedyStep ξ)^[t] (c, 0)).1} := by
  ext ξ
  simp [mem_haltingStackSet, G.exists_reflTransGen_stoStackStep_iff_exists_stoGreedyStep]

/-- The instruction-stack halting event `G.haltingStackSet c` is measurable. -/
theorem measurableSet_haltingStackSet (c : V → ℕ) :
    MeasurableSet (G.haltingStackSet c) := by
  rw [G.haltingStackSet_eq_iUnion]
  exact MeasurableSet.iUnion fun t ↦
    (DiscreteMeasurableSpace.forall_measurableSet
      {st : (V → ℕ) × (V → ℕ) | G.IsSandpileStable st.1}).preimage
      (G.measurable_stoGreedyStep_iterate c t)

private theorem sandpileStackMeasure_allTrueBlock_pos (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (L : ℕ) :
    0 < G.sandpileStackMeasure p hp (G.allTrueBlock L) := by
  rw [G.sandpileStackMeasure_def, allTrueBlock_eq_pi G L,
    Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _, pos_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro q _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact (G.sandpileInstPMF_pos p hp q.1 _).ne'

private theorem stable_stoGreedyStep_iterate_of_mem_allTrueBlock (hG : G.Connected)
    {L : ℕ} {ξ : G.InstructionStack} (hξ : ξ ∈ G.allTrueBlock L)
    {d : V → ℕ} (hw : G.sandpileWeight d < L) :
    G.IsSandpileStable ((G.stoGreedyStep ξ)^[L] (d, 0)).1 := by
  by_contra hnot
  have hdec : ∀ j ≤ L,
      G.sandpileWeight ((G.stoGreedyStep ξ)^[j] (d, 0)).1 + j ≤ G.sandpileWeight d := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj1
      have hj_le : j ≤ L := Nat.le_of_succ_le hj1
      have hj_not := G.not_stable_stoGreedyStep_iterate_of_le ξ (d, 0) hj_le hnot
      have hj_ih := ih hj_le
      rcases G.stoStackStep_stoGreedyStep_of_not_stable ξ hj_not with ⟨v, hv, hc_eq, -⟩
      have hτ_lt : ((G.stoGreedyStep ξ)^[j] (d, 0)).2 v < L :=
        lt_of_le_of_lt (G.odometer_stoGreedyStep_iterate_le ξ d j v) hj1
      have hall : ξ (v, ((G.stoGreedyStep ξ)^[j] (d, 0)).2 v) = fun _ ↦ true :=
        G.mem_allTrueBlock.mp hξ v _ hτ_lt
      have hdet : G.DetToppleStep ((G.stoGreedyStep ξ)^[j] (d, 0)).1
          ((G.stoGreedyStep ξ)^[j + 1] (d, 0)).1 := by
        rw [Function.iterate_succ_apply', hc_eq, hall, G.stoToppleAt_allTrue_eq_detToppleAt]
        exact ⟨v, hv, rfl⟩
      have hlt := G.sandpileWeight_lt_of_detToppleStep hG hdet
      omega
  have hL := hdec L le_rfl
  omega

/-- **Almost-sure instruction-stack stabilisation**: on a connected sinked graph `G`, for every
parameter `p ∈ (0, 1)` and initial grain configuration `c : V → ℕ`, the halting event
`G.haltingStackSet c` has `G.sandpileStackMeasure p hp`-measure `1`. -/
theorem sandpileStackMeasure_haltingStackSet (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : V → ℕ) :
    G.sandpileStackMeasure p hp (G.haltingStackSet c) = 1 := by
  set μ := G.sandpileStackMeasure p hp
  set M := ∑ u : V, c u
  obtain ⟨L, hw_lt⟩ : ∃ L : ℕ, ∀ d : V → ℕ, ∑ u : V, d u ≤ M → G.sandpileWeight d < L := by
    let B_G := ∑ u : V, ∑ r ∈ Finset.Icc 1 (G.dist (some u) none),
      (Fintype.card V + 1) ^ (Fintype.card V + 1 - r)
    refine ⟨M * B_G + 1, fun d hd ↦ ?_⟩
    have hle : G.sandpileWeight d ≤ (∑ v : V, d v) * B_G := by
      rw [G.sandpileWeight_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ ↦
        Nat.mul_le_mul_right _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
    have hMB : (∑ v : V, d v) * B_G ≤ M * B_G := Nat.mul_le_mul_right B_G hd
    omega
  set q_pos := μ (G.allTrueBlock L)
  have hq_pos : 0 < q_pos := sandpileStackMeasure_allTrueBlock_pos G p hp L
  have hcompl_allTrue : μ (G.allTrueBlock L)ᶜ = 1 - q_pos :=
    prob_compl_eq_one_sub (measurableSet_allTrueBlock G L)
  let NotHalted : ℕ → Set G.InstructionStack :=
    fun t ↦ {ξ | ¬ G.IsSandpileStable ((G.stoGreedyStep ξ)^[t] (c, 0)).1}
  let UnstablePair := {st : (V → ℕ) × (V → ℕ) // ¬ G.IsSandpileStable st.1}
  have hstep_decay :
      ∀ k : ℕ, μ (NotHalted ((k + 1) * L)) ≤ μ (NotHalted (k * L)) * (1 - q_pos) := by
    intro k
    let cell : (V → ℕ) × (V → ℕ) → Set G.InstructionStack :=
      fun st ↦ {ξ | (G.stoGreedyStep ξ)^[k * L] (c, 0) = st}
    have hcell_meas : ∀ st, MeasurableSet (cell st) := fun st ↦
      (measurableSet_singleton st).preimage (G.measurable_stoGreedyStep_iterate c (k * L))
    have hNotHalted_eq : NotHalted (k * L) = ⋃ st : UnstablePair, cell st.val := by
      ext ξ
      simp only [NotHalted, cell, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨st, hξ⟩ ↦ hξ.symm ▸ st.property⟩
    have hdisj : Pairwise fun a b : UnstablePair ↦ Disjoint (cell a.val) (cell b.val) :=
      fun a b hne ↦ Set.disjoint_left.mpr fun ξ h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
    have htsum_cell : μ (NotHalted (k * L)) = ∑' st : UnstablePair, μ (cell st.val) := by
      rw [hNotHalted_eq]
      exact measure_iUnion hdisj fun st ↦ hcell_meas st.val
    have hsub : NotHalted ((k + 1) * L) ⊆
        ⋃ st : UnstablePair, (cell st.val ∩ G.shiftStack st.val.2 ⁻¹' (G.allTrueBlock L)ᶜ) := by
      intro ξ hξ
      have hk_not : ¬ G.IsSandpileStable ((G.stoGreedyStep ξ)^[k * L] (c, 0)).1 :=
        G.not_stable_stoGreedyStep_iterate_of_le ξ (c, 0)
          (Nat.mul_le_mul_right L (Nat.le_succ k)) hξ
      set st := (G.stoGreedyStep ξ)^[k * L] (c, 0)
      refine Set.mem_iUnion.mpr ⟨⟨st, hk_not⟩, rfl, ?_⟩
      intro hall
      have hreach := G.reflTransGen_stoStackStep_stoGreedyStep_iterate ξ (c, 0) (k * L)
      have hmass : ∑ u : V, st.1 u ≤ M :=
        G.sum_le_of_reflTransGen_stoStackStep (c := st.1) (τ := st.2) hreach
      have hstab_shift :=
        stable_stoGreedyStep_iterate_of_mem_allTrueBlock G hG hall (hw_lt st.1 hmass)
      have hfst : ((G.stoGreedyStep ξ)^[(k + 1) * L] (c, 0)).1 =
          ((G.stoGreedyStep (G.shiftStack st.2 ξ))^[L] (st.1, 0)).1 := by
        rw [show (k + 1) * L = L + k * L by ring, Function.iterate_add_apply]
        exact G.stoGreedyStep_iterate_shiftStack_fst st.2 ξ st.1 L
      exact hξ (hfst ▸ hstab_shift)
    have hterm : ∀ st : UnstablePair,
        μ (cell st.val ∩ G.shiftStack st.val.2 ⁻¹' (G.allTrueBlock L)ᶜ) =
          μ (cell st.val) * (1 - q_pos) := by
      rintro ⟨⟨d, τ⟩, -⟩
      rw [measure_inter_shiftStack_preimage G p hp τ _ (measurableSet_allTrueBlock G L).compl,
        hcompl_allTrue]
      intro ξ₁ ξ₂ hξ
      exact ⟨fun h ↦ G.stoGreedyStep_iterate_congr_odometer c (k * L) h hξ,
        fun h ↦ G.stoGreedyStep_iterate_congr_odometer c (k * L) h fun v m hm ↦ (hξ v m hm).symm⟩
    calc
      μ (NotHalted ((k + 1) * L))
        ≤ ∑' st : UnstablePair, μ (cell st.val ∩ G.shiftStack st.val.2 ⁻¹' (G.allTrueBlock L)ᶜ) :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ = ∑' st : UnstablePair, μ (cell st.val) * (1 - q_pos) := tsum_congr hterm
      _ = μ (NotHalted (k * L)) * (1 - q_pos) := by rw [ENNReal.tsum_mul_right, htsum_cell]
  have hpow : ∀ k : ℕ, μ (NotHalted (k * L)) ≤ (1 - q_pos) ^ k := by
    intro k
    induction k with
    | zero => simp [prob_le_one]
    | succ k ih =>
      calc
        μ (NotHalted ((k + 1) * L)) ≤ μ (NotHalted (k * L)) * (1 - q_pos) := hstep_decay k
        _ ≤ (1 - q_pos) ^ k * (1 - q_pos) := by gcongr
        _ = (1 - q_pos) ^ (k + 1) := (pow_succ _ _).symm
  have hcompl_le : ∀ k : ℕ, μ (G.haltingStackSet c)ᶜ ≤ (1 - q_pos) ^ k := by
    intro k
    refine (measure_mono ?_).trans (hpow k)
    intro ξ hξ hstab
    have hmem : ξ ∈ G.haltingStackSet c := by
      rw [G.haltingStackSet_eq_iUnion]
      exact Set.mem_iUnion.mpr ⟨k * L, hstab⟩
    exact Set.mem_compl_iff _ _ |>.mp hξ hmem
  have hlt_one : 1 - q_pos < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hq_pos.ne'
  have hzero : μ (G.haltingStackSet c)ᶜ = 0 :=
    le_antisymm
      (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt_one) hcompl_le)
      bot_le
  exact (prob_compl_eq_zero_iff (G.measurableSet_haltingStackSet c)).mp hzero

/-- Terminal stable configuration `S_c(ξ) : G.StableSandpile` produced from `c : V → ℕ` under
instruction stack `ξ`: equals the unique stable configuration reached on `G.haltingStackSet c`,
and defaults to `G.maxStableSandpile hG` off `G.haltingStackSet c`. -/
noncomputable def stoTermConfig (hG : G.Connected) (c : V → ℕ)
    (ξ : G.InstructionStack) : G.StableSandpile := by
  classical
  exact if h : ξ ∈ G.haltingStackSet c then h.choose else G.maxStableSandpile hG

/-- Off `G.haltingStackSet c`, `G.stoTermConfig hG c ξ` defaults to `G.maxStableSandpile hG`. -/
theorem stoTermConfig_of_notMem (hG : G.Connected) {c : V → ℕ} {ξ : G.InstructionStack}
    (h : ξ ∉ G.haltingStackSet c) :
    G.stoTermConfig hG c ξ = G.maxStableSandpile hG := by
  classical
  simp only [stoTermConfig, dite_eq_right_of_eq_false (eq_false h)]

/-- On any reduction `(c, 0) →*_ξ (s.1, τ)` to `s : G.StableSandpile`, `G.stoTermConfig hG c ξ`
equals `s`. -/
theorem stoTermConfig_eq_of_reflTransGen (hG : G.Connected) {c τ : V → ℕ}
    {ξ : G.InstructionStack} {s : G.StableSandpile}
    (h : Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)) :
    G.stoTermConfig hG c ξ = s := by
  classical
  have hmem : ξ ∈ G.haltingStackSet c := ⟨s, τ, h⟩
  simp only [stoTermConfig, dite_eq_left_of_eq_true (eq_true hmem)]
  obtain ⟨τ', h'⟩ := hmem.choose_spec
  exact (G.unique_stable_of_reflTransGen_stoStackStep h' h).1

private theorem measurableSet_exists_reflTransGen_stoStackStep (c : V → ℕ)
    (s : G.StableSandpile) :
    MeasurableSet {ξ : G.InstructionStack |
      ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)} := by
  have heq : {ξ : G.InstructionStack |
      ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)} =
      ⋃ t : ℕ, {ξ : G.InstructionStack | ((G.stoGreedyStep ξ)^[t] (c, 0)).1 = s.val} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨τ, h⟩
      obtain ⟨t, ht⟩ := (G.reflTransGen_stoStackStep_iff_exists_stoGreedyStep_eq ξ c s τ).mp h
      exact ⟨t, congrArg Prod.fst ht⟩
    · rintro ⟨t, ht⟩
      refine ⟨((G.stoGreedyStep ξ)^[t] (c, 0)).2, ?_⟩
      have hpair : (G.stoGreedyStep ξ)^[t] (c, 0) =
          (s.val, ((G.stoGreedyStep ξ)^[t] (c, 0)).2) := Prod.ext ht rfl
      exact hpair ▸ G.reflTransGen_stoStackStep_stoGreedyStep_iterate ξ (c, 0) t
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    (DiscreteMeasurableSpace.forall_measurableSet {st : (V → ℕ) × (V → ℕ) | st.1 = s.val}).preimage
      (G.measurable_stoGreedyStep_iterate c t)

private theorem preimage_stoTermConfig_singleton (hG : G.Connected) (c : V → ℕ)
    (s : G.StableSandpile) :
    G.stoTermConfig hG c ⁻¹' {s} =
      if s = G.maxStableSandpile hG then
        {ξ | ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)} ∪
          (G.haltingStackSet c)ᶜ
      else
        {ξ | ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)} := by
  ext ξ
  by_cases hmem : ξ ∈ G.haltingStackSet c
  · have ⟨s₀, τ₀, h₀⟩ := hmem
    have hterm : G.stoTermConfig hG c ξ = s₀ := G.stoTermConfig_eq_of_reflTransGen hG h₀
    have hiff : (s₀ = s) ↔
        ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ) :=
      ⟨fun hs ↦ ⟨τ₀, hs ▸ h₀⟩,
        fun ⟨τ, h⟩ ↦ (G.unique_stable_of_reflTransGen_stoStackStep h₀ h).1⟩
    have hnot_compl : ξ ∉ (G.haltingStackSet c)ᶜ := fun hc ↦ hc hmem
    split_ifs with hmax
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, hterm, Set.mem_union,
        Set.mem_ofPred_eq, hnot_compl, or_false]
      exact hiff
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, hterm, Set.mem_ofPred_eq]
      exact hiff
  · have hnot : ¬ ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ) :=
      fun ⟨τ, h⟩ ↦ hmem ⟨s, τ, h⟩
    have hterm : G.stoTermConfig hG c ξ = G.maxStableSandpile hG :=
      G.stoTermConfig_of_notMem hG hmem
    have hcompl : ξ ∈ (G.haltingStackSet c)ᶜ := hmem
    split_ifs with hmax
    · simp [hterm, hmax, hcompl]
    · simp [hterm, Ne.symm hmax, hnot]

/-- `G.stoTermConfig hG c` is measurable from `G.InstructionStack` to `G.StableSandpile`. -/
theorem measurable_stoTermConfig (hG : G.Connected) (c : V → ℕ) :
    Measurable (G.stoTermConfig hG c) := by
  intro A _
  have hA : G.stoTermConfig hG c ⁻¹' A = ⋃ s ∈ A, G.stoTermConfig hG c ⁻¹' {s} := by ext ξ; simp
  rw [hA]
  refine MeasurableSet.biUnion (Set.to_countable A) fun s _ ↦ ?_
  rw [preimage_stoTermConfig_singleton G hG c s]
  split_ifs
  · exact (measurableSet_exists_reflTransGen_stoStackStep G c s).union
      (G.measurableSet_haltingStackSet c).compl
  · exact measurableSet_exists_reflTransGen_stoStackStep G c s

/-- **Order-independent stochastic sandpile stabilisation** `StoStab`: the probability mass
function on `G.StableSandpile` induced by pushing `G.sandpileStackMeasure p hp` forward along
`G.stoTermConfig hG c`. -/
noncomputable def stoStab (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : V → ℕ) : PMF G.StableSandpile :=
  ((G.sandpileStackMeasure p hp).map (G.stoTermConfig hG c)).toPMF

theorem stoStab_def (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (c : V → ℕ) :
    G.stoStab hG p hp c =
      ((G.sandpileStackMeasure p hp).map (G.stoTermConfig hG c)).toPMF := rfl

private theorem measure_union_eq_left_of_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s t : Set α} (ht : μ t = 0) : μ (s ∪ t) = μ s :=
  le_antisymm ((measure_union_le s t).trans (by simp [ht])) (measure_mono Set.subset_union_left)

/-- **Order-independent probability formula for `stoStab`**: the mass assigned by
`G.stoStab hG p hp c` to `s : G.StableSandpile` equals the `ℙ_p`-probability of the event of
instruction stacks `ξ` admitting a reduction `(c, 0) →*_ξ (s.1, τ)`. -/
theorem stoStab_apply_eq_measure (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : V → ℕ) (s : G.StableSandpile) :
    G.stoStab hG p hp c s =
      G.sandpileStackMeasure p hp
        {ξ | ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)} := by
  rw [stoStab, Measure.toPMF_apply,
    Measure.map_apply (G.measurable_stoTermConfig hG c) (measurableSet_singleton s),
    preimage_stoTermConfig_singleton G hG c s]
  split_ifs with hmax
  · exact measure_union_eq_left_of_null _
      ((prob_compl_eq_zero_iff (G.measurableSet_haltingStackSet c)).mpr
        (G.sandpileStackMeasure_haltingStackSet hG p hp c))
  · rfl

/-- Stochastically stabilising an already-stable configuration `s : G.StableSandpile` yields the
Dirac point mass `PMF.pure s`. -/
@[simp, grind =]
theorem stoStab_val (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (s : G.StableSandpile) :
    G.stoStab hG p hp s.val = PMF.pure s := by
  ext s'
  rw [G.stoStab_apply_eq_measure, PMF.pure_apply]
  have hiff : ∀ ξ : G.InstructionStack,
      (∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (s.val, 0) (s'.val, τ)) ↔ s' = s := by
    intro ξ
    constructor
    · rintro ⟨τ, h⟩
      have key : ∀ st : (V → ℕ) × (V → ℕ),
          Relation.ReflTransGen (G.StoStackStep ξ) (s.val, 0) st → st.1 = s.val := by
        intro st hst
        induction hst with
        | refl => rfl
        | @tail st₁ st₂ _ hstep ih =>
          exact False.elim
            ((G.isSandpileStable_iff_forall_not_stoStackStep ξ st₁).mp (ih ▸ s.property) st₂ hstep)
      exact Subtype.ext (key (s'.val, τ) h)
    · rintro rfl
      exact ⟨0, .refl⟩
  simp_rw [hiff]
  by_cases hs : s' = s <;> simp [hs]

/-- **One-step Markov toppling equation for `stoStab`**: for any unstable vertex `v : V`
(`G.degree (some v) ≤ c v`), `G.stoStab hG p hp c` decomposes as sampling an instruction
`b ~ G.sandpileInstPMF p hp v` and then stabilising `G.stoToppleAt c v b`. -/
theorem stoStab_eq_bind_stoToppleAt (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    {c : V → ℕ} {v : V} (hv : G.degree (some v) ≤ c v) :
    G.stoStab hG p hp c =
      (G.sandpileInstPMF p hp v).bind fun b ↦ G.stoStab hG p hp (G.stoToppleAt c v b) := by
  set μ := G.sandpileStackMeasure p hp
  ext s
  rw [PMF.bind_apply, tsum_fintype, G.stoStab_apply_eq_measure]
  let E : G.SandpileInstruction v → Set G.InstructionStack := fun b ↦ {ξ | ξ (v, 0) = b}
  let H : (V → ℕ) → Set G.InstructionStack :=
    fun d ↦ {ξ | ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (d, 0) (s.val, τ)}
  have hE_meas : ∀ b, MeasurableSet (E b) := fun b ↦
    (measurableSet_singleton b).preimage (measurable_pi_apply (v, 0))
  have hdisj : ((Finset.univ : Finset (G.SandpileInstruction v)) :
      Set (G.SandpileInstruction v)).PairwiseDisjoint (fun b ↦ E b ∩ H c) :=
    fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun ξ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have huniv : H c = ⋃ b ∈ (Finset.univ : Finset (G.SandpileInstruction v)), (E b ∩ H c) := by
    ext ξ; simp [E]
  change μ (H c) = _
  rw [huniv, measure_biUnion_finset hdisj fun b _ ↦
    (hE_meas b).inter (measurableSet_exists_reflTransGen_stoStackStep G c s)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hset_eq : E b ∩ H c =
      E b ∩ G.shiftStack (Pi.single v 1) ⁻¹' H (G.stoToppleAt c v b) := by
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_preimage, E, H, Set.mem_ofPred_eq]
    refine and_congr_right fun hξb ↦ ?_
    have hstep0 : G.StoStackStep ξ (c, 0) (G.stoToppleAt c v b, Pi.single v 1) :=
      ⟨v, hv, by dsimp only; rw [Pi.zero_apply, hξb], by simp⟩
    constructor
    · rintro ⟨τ, h⟩
      have htail := G.reflTransGen_stoStackStep_of_reflTransGen_stable (.single hstep0) h
      have hle : Pi.single v 1 ≤ τ := G.odometer_le_of_reflTransGen_stoStackStep htail
      refine ⟨τ - Pi.single v 1, ?_⟩
      rw [G.reflTransGen_stoStackStep_shiftStack_iff]
      have hadd : Pi.single v 1 + (τ - Pi.single v 1) = τ :=
        funext fun u ↦ Nat.add_sub_of_le (hle u)
      rwa [hadd]
    · rintro ⟨τ', h'⟩
      rw [G.reflTransGen_stoStackStep_shiftStack_iff] at h'
      exact ⟨Pi.single v 1 + τ', .head hstep0 h'⟩
  have hμE : μ (E b) = G.sandpileInstPMF p hp v b := by
    change G.sandpileStackMeasure p hp ((fun ξ : G.InstructionStack ↦ ξ (v, 0)) ⁻¹' {b}) = _
    rw [← Measure.map_apply (measurable_pi_apply (v, 0)) (measurableSet_singleton b),
      G.sandpileStackMeasure_def, Measure.infinitePi_map_eval,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  rw [hset_eq,
    measure_inter_shiftStack_preimage G p hp (Pi.single v 1) _
      (measurableSet_exists_reflTransGen_stoStackStep G _ s),
    hμE, G.stoStab_apply_eq_measure]
  intro ξ₁ ξ₂ hξ
  simp only [E, Set.mem_ofPred_eq]
  rw [hξ v 0 (by simp)]

/-- Explicit finite-sum form of the one-step Markov toppling equation for `G.stoStab`. -/
theorem stoStab_apply_of_degree_le (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    {c : V → ℕ} {v : V} (hv : G.degree (some v) ≤ c v) (s : G.StableSandpile) :
    G.stoStab hG p hp c s =
      ∑ b : G.SandpileInstruction v,
        G.sandpileInstPMF p hp v b * G.stoStab hG p hp (G.stoToppleAt c v b) s := by
  rw [G.stoStab_eq_bind_stoToppleAt hG p hp hv, PMF.bind_apply, tsum_fintype]

/-- **Stochastic Abelian addition compatibility**: stabilising `a + b` has the exact same law on
`G.StableSandpile` as first sampling `s ~ G.stoStab hG p hp a` and then stabilising `s.1 + b`. -/
theorem stoStab_add_eq_bind (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (a b : V → ℕ) :
    G.stoStab hG p hp (a + b) =
      (G.stoStab hG p hp a).bind fun s ↦ G.stoStab hG p hp (s.val + b) := by
  set μ := G.sandpileStackMeasure p hp
  ext c'
  rw [PMF.bind_apply, tsum_fintype, G.stoStab_apply_eq_measure]
  let E : G.StableSandpile → (V → ℕ) → Set G.InstructionStack :=
    fun s₁ τ₁ ↦ {ξ | Relation.ReflTransGen (G.StoStackStep ξ) (a, 0) (s₁.val, τ₁)}
  let H : (V → ℕ) → Set G.InstructionStack :=
    fun d ↦ {ξ | ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (d, 0) (c'.val, τ)}
  have hE_dep : ∀ s₁ τ₁ (ξ₁ ξ₂ : G.InstructionStack),
      (∀ v : V, ∀ k < τ₁ v, ξ₁ (v, k) = ξ₂ (v, k)) → (ξ₁ ∈ E s₁ τ₁ ↔ ξ₂ ∈ E s₁ τ₁) :=
    fun s₁ τ₁ ξ₁ ξ₂ hξ ↦
      ⟨fun h ↦ G.reflTransGen_stoStackStep_congr h fun v k _ hk ↦ hξ v k hk,
       fun h ↦ G.reflTransGen_stoStackStep_congr h fun v k _ hk ↦ (hξ v k hk).symm⟩
  have hE_meas : ∀ s₁ τ₁, MeasurableSet (E s₁ τ₁) := fun s₁ τ₁ ↦
    measurableSet_of_dependsOn G (S := queriedSlots τ₁) fun ξ₁ ξ₂ h ↦
      hE_dep s₁ τ₁ ξ₁ ξ₂ fun v k hk ↦ h (v, k) (mem_queriedSlots.mpr hk)
  have hE_disj : Pairwise fun p₁ p₂ : G.StableSandpile × (V → ℕ) ↦
      Disjoint (E p₁.1 p₁.2) (E p₂.1 p₂.2) := by
    intro ⟨s₁, τ₁⟩ ⟨s₂, τ₂⟩ hne
    refine Set.disjoint_left.mpr fun ξ h₁ h₂ ↦ hne ?_
    obtain ⟨hs, hτ⟩ := G.unique_stable_of_reflTransGen_stoStackStep h₁ h₂
    exact Prod.ext hs hτ
  have hnull : μ (G.haltingStackSet a)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (G.measurableSet_haltingStackSet a)).mpr
      (G.sandpileStackMeasure_haltingStackSet hG p hp a)
  have hHab_split : μ (H (a + b)) = μ (G.haltingStackSet a ∩ H (a + b)) := by
    have hunion : H (a + b) = (G.haltingStackSet a ∩ H (a + b)) ∪
        ((G.haltingStackSet a)ᶜ ∩ H (a + b)) := by
      ext ξ; by_cases h : ξ ∈ G.haltingStackSet a <;> simp [h]
    conv_lhs => rw [hunion]
    exact measure_union_eq_left_of_null μ (measure_mono_null Set.inter_subset_left hnull)
  have hhalt_eq : G.haltingStackSet a ∩ H (a + b) =
      ⋃ q : G.StableSandpile × (V → ℕ), (E q.1 q.2 ∩ H (a + b)) := by
    ext ξ; simp [mem_haltingStackSet, E, Prod.exists]
  have htsum_pair :
      μ (H (a + b)) = ∑' q : G.StableSandpile × (V → ℕ), μ (E q.1 q.2 ∩ H (a + b)) := by
    rw [hHab_split, hhalt_eq]
    exact measure_iUnion
      (fun p₁ p₂ hne ↦ (hE_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
      fun q ↦ (hE_meas q.1 q.2).inter
        (measurableSet_exists_reflTransGen_stoStackStep G (a + b) c')
  have hfiber_eq : ∀ s₁ τ₁,
      E s₁ τ₁ ∩ H (a + b) = E s₁ τ₁ ∩ G.shiftStack τ₁ ⁻¹' H (s₁.val + b) := by
    intro s₁ τ₁
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_preimage, E, H, Set.mem_ofPred_eq]
    refine and_congr_right fun hξ₁ ↦ ?_
    have hstage1 := G.reflTransGen_stoStackStep_add_right b hξ₁
    constructor
    · rintro ⟨τ, h⟩
      have htail := G.reflTransGen_stoStackStep_of_reflTransGen_stable hstage1 h
      have hle : τ₁ ≤ τ := G.odometer_le_of_reflTransGen_stoStackStep htail
      refine ⟨τ - τ₁, ?_⟩
      rw [G.reflTransGen_stoStackStep_shiftStack_iff]
      have hadd : τ₁ + (τ - τ₁) = τ := funext fun u ↦ Nat.add_sub_of_le (hle u)
      rwa [hadd]
    · rintro ⟨τ₂, h₂⟩
      rw [G.reflTransGen_stoStackStep_shiftStack_iff] at h₂
      exact ⟨τ₁ + τ₂, hstage1.trans h₂⟩
  have hsum_τ : ∀ s₁ : G.StableSandpile, ∑' τ₁ : V → ℕ, μ (E s₁ τ₁) = G.stoStab hG p hp a s₁ := by
    intro s₁
    rw [G.stoStab_apply_eq_measure]
    have hiUnion :
        {ξ | ∃ τ₁ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (a, 0) (s₁.val, τ₁)} =
        ⋃ τ₁ : V → ℕ, E s₁ τ₁ := by ext ξ; simp [E]
    rw [hiUnion]
    exact (measure_iUnion
      (fun τ₁ τ₂ hne ↦ @hE_disj (s₁, τ₁) (s₁, τ₂) (fun h ↦ hne (Prod.mk.inj h).2))
      (fun τ₁ ↦ hE_meas s₁ τ₁)).symm
  change μ (H (a + b)) = _
  rw [htsum_pair, tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  have hinner : ∀ τ₁ : V → ℕ,
      μ (E s₁ τ₁ ∩ H (a + b)) = μ (E s₁ τ₁) * G.stoStab hG p hp (s₁.val + b) c' := by
    intro τ₁
    rw [hfiber_eq s₁ τ₁,
      measure_inter_shiftStack_preimage G p hp τ₁ (hE_dep s₁ τ₁)
        (measurableSet_exists_reflTransGen_stoStackStep G (s₁.val + b) c'),
      G.stoStab_apply_eq_measure]
  simp_rw [hinner, ENNReal.tsum_mul_right, hsum_τ s₁]

/-- Explicit convolution formula for `G.stoStab hG p hp (a + b) c'`. -/
theorem stoStab_add_apply (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (a b : V → ℕ) (c' : G.StableSandpile) :
    G.stoStab hG p hp (a + b) c' =
      ∑ s : G.StableSandpile,
        G.stoStab hG p hp a s * G.stoStab hG p hp (s.val + b) c' := by
  rw [G.stoStab_add_eq_bind hG p hp a b, PMF.bind_apply, tsum_fintype]

/-- **Support characterization of `stoStab` and `p`-independence of positive mass**: for every
`p ∈ (0, 1)`, `0 < G.stoStab hG p hp c s` holds if and only if there exist an instruction stack `ξ`
and an odometer `τ : V → ℕ` such that `(c, 0) →*_ξ (s.1, τ)`. -/
theorem stoStab_pos_iff_exists_stoStackStep (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : V → ℕ) (s : G.StableSandpile) :
    0 < G.stoStab hG p hp c s ↔
      ∃ (ξ : G.InstructionStack) (τ : V → ℕ),
        Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ) := by
  rw [G.stoStab_apply_eq_measure]
  constructor
  · intro hpos
    have hne : {ξ : G.InstructionStack |
        ∃ τ : V → ℕ, Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨ξ, τ, h⟩ := hne
    exact ⟨ξ, τ, h⟩
  · rintro ⟨ξ₀, τ₀, h₀⟩
    let C : Set G.InstructionStack := Set.pi (↑(queriedSlots τ₀)) fun q ↦ {ξ₀ q}
    have hsub : C ⊆ {ξ | ∃ τ : V → ℕ,
        Relation.ReflTransGen (G.StoStackStep ξ) (c, 0) (s.val, τ)} := fun ξ hξ ↦
      ⟨τ₀, G.reflTransGen_stoStackStep_congr h₀ fun v k _ hk ↦
        (Set.mem_singleton_iff.mp (hξ (v, k) (mem_queriedSlots.mpr hk))).symm⟩
    have hC_pos : 0 < G.sandpileStackMeasure p hp C := by
      rw [G.sandpileStackMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
        pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro q _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact (G.sandpileInstPMF_pos p hp q.1 (ξ₀ q)).ne'
    exact hC_pos.trans_le (measure_mono hsub)

end StoStab

/-! ### The SSM Markov chain, stochastic recurrence, `p`-independence, and `DetRec ⊆ StoRec` -/

section Markov

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Nonempty V]

/-- One-step probability mass function of the **stochastic sandpile Markov chain** at parameter
`p ∈ (0, 1)`: sample a non-sink vertex `v : V` uniformly at random, add `1` grain at `v`, and
transition according to `G.stoStab hG p hp (c.1 + Pi.single v 1)`. -/
noncomputable def ssmStepPMF (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : G.StableSandpile) : PMF G.StableSandpile :=
  (PMF.ofFintype (fun _ : V ↦ (Fintype.card V : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)])).bind
    (fun v ↦ G.stoStab hG p hp (c.val + Pi.single v 1))

theorem ssmStepPMF_def (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : G.StableSandpile) :
    G.ssmStepPMF hG p hp c =
      (PMF.ofFintype (fun _ : V ↦ (Fintype.card V : ℝ≥0∞)⁻¹)
        (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])).bind
        (fun v ↦ G.stoStab hG p hp (c.val + Pi.single v 1)) := rfl

@[simp, grind =]
theorem ssmStepPMF_apply (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c c' : G.StableSandpile) :
    G.ssmStepPMF hG p hp c c' =
      (Fintype.card V : ℝ≥0∞)⁻¹ * ∑ v : V, G.stoStab hG p hp (c.val + Pi.single v 1) c' := by
  rw [ssmStepPMF, PMF.bind_apply, tsum_fintype]
  simp [Finset.mul_sum]

/-- Transition kernel of the **stochastic sandpile Markov chain** on `G.StableSandpile` at
parameter `p ∈ (0, 1)`. -/
noncomputable def ssmKernel (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    Kernel G.StableSandpile G.StableSandpile :=
  Kernel.ofPMF (G.ssmStepPMF hG p hp)

theorem ssmKernel_def (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    G.ssmKernel hG p hp = Kernel.ofPMF (G.ssmStepPMF hG p hp) := rfl

/-- `G.ssmKernel hG p hp` is a Markov kernel on `G.StableSandpile`. -/
instance instIsMarkovKernelSsmKernel (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    IsMarkovKernel (G.ssmKernel hG p hp) := by
  unfold ssmKernel
  infer_instance

@[simp, grind =]
theorem ssmKernel_apply_singleton (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c c' : G.StableSandpile) :
    G.ssmKernel hG p hp c {c'} = G.ssmStepPMF hG p hp c c' :=
  Kernel.ofPMF_apply_singleton _ _ _

/-- A one-step transition `c → c'` under `G.ssmKernel hG p hp` has strictly positive mass if and
only if `0 < G.stoStab hG p hp (c.1 + Pi.single v 1) c'` for some `v : V`. -/
theorem ssmKernel_pos_iff (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c c' : G.StableSandpile) :
    0 < G.ssmKernel hG p hp c {c'} ↔
      ∃ v : V, 0 < G.stoStab hG p hp (c.val + Pi.single v 1) c' := by
  rw [ssmKernel_apply_singleton, pos_iff_ne_zero, ← PMF.mem_support_iff, ssmStepPMF,
    PMF.mem_support_bind_iff]
  simp [ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, pos_iff_ne_zero]

/-- A stable sandpile configuration `c : G.StableSandpile` is **stochastically recurrent** at
parameter `p ∈ (0, 1)` if it is a recurrent state of `G.ssmKernel hG p hp`. -/
def IsStoRecurrent (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : G.StableSandpile) : Prop :=
  (G.ssmKernel hG p hp).IsRecurrent c

theorem isStoRecurrent_def (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : G.StableSandpile) :
    G.IsStoRecurrent hG p hp c = (G.ssmKernel hG p hp).IsRecurrent c := rfl

@[simp, grind =]
theorem isStoRecurrent_iff (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : G.StableSandpile) :
    G.IsStoRecurrent hG p hp c ↔ (G.ssmKernel hG p hp).IsRecurrent c := Iff.rfl

/-- **Stack characterization of SSM multi-step reachability**: `(G.ssmKernel hG p hp).Reaches c c'`
holds if and only if there exist an added grain vector `e : V → ℕ`, an instruction stack `ξ`, and
an odometer `τ : V → ℕ` such that `(c.1 + e, 0) →*_ξ (c'.1, τ)`. -/
theorem reaches_ssmKernel_iff_exists_add_stoStackStep (hG : G.Connected) (p : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (c c' : G.StableSandpile) :
    (G.ssmKernel hG p hp).Reaches c c' ↔
      ∃ (e : V → ℕ) (ξ : G.InstructionStack) (τ : V → ℕ),
        Relation.ReflTransGen (G.StoStackStep ξ) (c.val + e, 0) (c'.val, τ) := by
  simp_rw [← G.stoStab_pos_iff_exists_stoStackStep hG p hp]
  constructor
  · intro hr
    obtain ⟨n, hn⟩ := (Kernel.reaches_def c c').mp hr
    clear hr
    induction n generalizing c' with
    | zero =>
      have hc' : c = c' := by
        by_contra hne
        rw [show ((G.ssmKernel hG p hp) ^ 0 : Kernel G.StableSandpile G.StableSandpile) =
              Kernel.id from rfl,
            Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton c'),
            Set.indicator_of_notMem (by simpa using hne)] at hn
        exact lt_irrefl _ hn
      exact ⟨0, by simp [hc']⟩
    | succ n ih =>
      rw [Kernel.pow_add_apply_eq_tsum _ n 1 c {c'}, pos_iff_ne_zero, Ne, tsum_eq_zero_iff] at hn
      push Not at hn
      obtain ⟨b, hb⟩ := hn
      have hb₁ : 0 < ((G.ssmKernel hG p hp) ^ n) c {b} :=
        pos_iff_ne_zero.mpr (left_ne_zero_of_mul hb)
      have hb₂ : 0 < G.ssmKernel hG p hp b {c'} := by
        simpa [pow_one, pos_iff_ne_zero] using right_ne_zero_of_mul hb
      obtain ⟨e₁, he₁⟩ := ih b hb₁
      obtain ⟨v, hv⟩ := (G.ssmKernel_pos_iff hG p hp b c').mp hb₂
      refine ⟨e₁ + Pi.single v 1, ?_⟩
      rw [← add_assoc, G.stoStab_add_apply hG p hp (c.val + e₁) (Pi.single v 1) c']
      have hne : ∑ s : G.StableSandpile,
          G.stoStab hG p hp (c.val + e₁) s * G.stoStab hG p hp (s.val + Pi.single v 1) c' ≠ 0 := by
        intro hsum0
        exact mul_ne_zero he₁.ne' hv.ne'
          (Finset.sum_eq_zero_iff.mp hsum0 b (Finset.mem_univ b))
      exact pos_iff_ne_zero.mpr hne
  · rintro ⟨e, he⟩
    suffices ∀ m : ℕ, ∀ (a : G.StableSandpile) (d : V → ℕ), ∑ u : V, d u = m →
        0 < G.stoStab hG p hp (a.val + d) c' → (G.ssmKernel hG p hp).Reaches a c' from
      this (∑ u : V, e u) c e rfl he
    intro m
    induction m with
    | zero =>
      intro a d hd hpos
      have hd0 : d = 0 := funext fun u ↦ Finset.sum_eq_zero_iff.mp hd u (Finset.mem_univ u)
      subst hd0
      rw [add_zero, G.stoStab_val hG p hp a, PMF.pure_apply] at hpos
      have hac : a = c' := by
        by_contra hne
        simp [Ne.symm hne] at hpos
      exact hac ▸ Kernel.Reaches.refl (κ := G.ssmKernel hG p hp) a
    | succ m ih =>
      intro a d hd hpos
      obtain ⟨v, -, hv_ne⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (by rw [hd]; exact Nat.succ_ne_zero m)
      set d' : V → ℕ := d - Pi.single v 1
      have hd_decomp : (Pi.single v 1 : V → ℕ) + d' = d := by
        funext u
        by_cases huv : u = v
        · subst huv
          simp only [d', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [d', huv]
      have hd'_sum : ∑ u : V, d' u = m := by
        have hsum : (∑ u : V, (Pi.single v 1 : V → ℕ) u) + ∑ u : V, d' u = ∑ u : V, d u := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ congrFun hd_decomp u
        have h1 : ∑ u : V, (Pi.single v 1 : V → ℕ) u = 1 := by simp [Pi.single_apply]
        omega
      rw [← hd_decomp, ← add_assoc,
        G.stoStab_add_apply hG p hp (a.val + Pi.single v 1) d' c'] at hpos
      obtain ⟨b, -, hb_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hb₁ : 0 < G.stoStab hG p hp (a.val + Pi.single v 1) b :=
        pos_iff_ne_zero.mpr (left_ne_zero_of_mul hb_ne)
      have hb₂ : 0 < G.stoStab hG p hp (b.val + d') c' :=
        pos_iff_ne_zero.mpr (right_ne_zero_of_mul hb_ne)
      have hab : (G.ssmKernel hG p hp).Reaches a b :=
        Kernel.reaches_of_pos ((G.ssmKernel_pos_iff hG p hp a b).mpr ⟨v, hb₁⟩)
      exact hab.trans (ih b d' hd'_sum hb₂)

/-- Every stable configuration `c₀ : G.StableSandpile` reaches `G.maxStableSandpile hG` under
`G.ssmKernel hG p hp`. -/
theorem reaches_ssmKernel_maxStableSandpile (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c₀ : G.StableSandpile) :
    (G.ssmKernel hG p hp).Reaches c₀ (G.maxStableSandpile hG) := by
  rw [G.reaches_ssmKernel_iff_exists_add_stoStackStep hG p hp]
  have hadd : c₀.val + ((G.maxStableSandpile hG).val - c₀.val) = (G.maxStableSandpile hG).val :=
    funext fun v ↦ Nat.add_sub_of_le (G.le_maxStableSandpile hG c₀ v)
  refine ⟨(G.maxStableSandpile hG).val - c₀.val, G.allTrueStack, 0, ?_⟩
  rw [hadd]

/-- The maximal stable configuration `G.maxStableSandpile hG` is stochastically recurrent for every
`p ∈ (0, 1)`. -/
theorem isStoRecurrent_maxStableSandpile (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    G.IsStoRecurrent hG p hp (G.maxStableSandpile hG) := by
  have : Nonempty G.StableSandpile := ⟨G.maxStableSandpile hG⟩
  obtain ⟨y, hy⟩ := (G.ssmKernel hG p hp).exists_isRecurrent
  exact hy.of_reaches (G.reaches_ssmKernel_maxStableSandpile hG p hp y)

/-- **Reachability characterization of SSM recurrence**: `c` is stochastically recurrent at
`p ∈ (0, 1)` if and only if `c` is reachable from `G.maxStableSandpile hG` under
`G.ssmKernel hG p hp`. -/
theorem isStoRecurrent_iff_reaches_from_maxStableSandpile (hG : G.Connected) (p : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (c : G.StableSandpile) :
    G.IsStoRecurrent hG p hp c ↔
      (G.ssmKernel hG p hp).Reaches (G.maxStableSandpile hG) c :=
  ⟨fun hc ↦ hc.reaches_of_reaches (G.reaches_ssmKernel_maxStableSandpile hG p hp c),
    fun hr ↦ (G.isStoRecurrent_maxStableSandpile hG p hp).of_reaches hr⟩

/-- **Stack-reduction characterization of SSM recurrence**: `c` is stochastically recurrent at
`p ∈ (0, 1)` if and only if there exist `e : V → ℕ`, an instruction stack `ξ`, and `τ : V → ℕ`
such that `((G.maxStableSandpile hG).1 + e, 0) →*_ξ (c.1, τ)`. -/
theorem isStoRecurrent_iff_exists_add_stoStackStep (hG : G.Connected) (p : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (c : G.StableSandpile) :
    G.IsStoRecurrent hG p hp c ↔
      ∃ (e : V → ℕ) (ξ : G.InstructionStack) (τ : V → ℕ),
        Relation.ReflTransGen (G.StoStackStep ξ)
          ((G.maxStableSandpile hG).val + e, 0) (c.val, τ) := by
  rw [G.isStoRecurrent_iff_reaches_from_maxStableSandpile hG p hp c,
    G.reaches_ssmKernel_iff_exists_add_stoStackStep hG p hp]

/-- **Infinite-visit characterization of SSM recurrence**: `c` is stochastically recurrent at
`p ∈ (0, 1)` if and only if for every initial probability measure `ν` on `G.StableSandpile`, almost
every trajectory of `markovChainLaw ν (G.ssmKernel hG p hp)` visits `c` infinitely often. -/
theorem isStoRecurrent_iff_ae_infinite_visits (hG : G.Connected) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (c : G.StableSandpile) :
    G.IsStoRecurrent hG p hp c ↔
      ∀ (ν : Measure G.StableSandpile) [IsProbabilityMeasure ν],
        ∀ᵐ ω ∂markovChainLaw ν (G.ssmKernel hG p hp), {t : ℕ | ω t = c}.Infinite := by
  constructor
  · intro hc ν _
    have hmax_c := (G.isStoRecurrent_iff_reaches_from_maxStableSandpile hG p hp c).mp hc
    have hreach : ∀ x : G.StableSandpile, ∃ n : ℕ, 0 < ((G.ssmKernel hG p hp) ^ n) x {c} :=
      fun x ↦ (Kernel.reaches_def x c).mp
        ((G.reaches_ssmKernel_maxStableSandpile hG p hp x).trans hmax_c)
    have hhit := (G.ssmKernel hG p hp).ae_hittingAfter_ne_top_of_finite
      (measurableSet_singleton c) hreach ν
    have hinf := Measure.ae_infinite_setOf_eq_of_hittingAfter_ne_top ν (G.ssmKernel hG p hp)
      (Kernel.isRecurrent_iff.mp hc)
    filter_upwards [hhit, hinf] with ω h₁ h₂ using h₂ h₁
  · intro hall
    rw [IsStoRecurrent, Kernel.isRecurrent_iff]
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac c) (G.ssmKernel hG p hp),
        Function.hittingAfter ω {c} 1 ≠ ⊤ := by
      filter_upwards [hall (Measure.dirac c)] with ω hω
      obtain ⟨t, ht_eq, ht_pos⟩ := hω.exists_gt 0
      exact ne_top_of_le_ne_top WithTop.coe_ne_top
        (Function.hittingAfter_le_of_mem (Nat.succ_le_of_lt ht_pos)
          (Set.mem_singleton_iff.mpr ht_eq))
    have hmeas : MeasurableSet
        {ω : ℕ → G.StableSandpile | Function.hittingAfter ω {c} 1 ≠ ⊤} :=
      measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton c) 1
    exact (prob_compl_eq_zero_iff hmeas).mp (ae_iff.mp hae)

/-- **Parameter independence of stochastic recurrence**: for any `p₁, p₂ ∈ (0, 1)`, stochastic
recurrence at `p₁` coincides with stochastic recurrence at `p₂`. -/
theorem isStoRecurrent_iff_of_mem_Ioo (hG : G.Connected) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Ioo 0 1) (hp₂ : p₂ ∈ Set.Ioo 0 1) (c : G.StableSandpile) :
    G.IsStoRecurrent hG p₁ hp₁ c ↔ G.IsStoRecurrent hG p₂ hp₂ c := by
  rw [G.isStoRecurrent_iff_exists_add_stoStackStep hG p₁ hp₁ c,
    G.isStoRecurrent_iff_exists_add_stoStackStep hG p₂ hp₂ c]

end Markov

section DetToSto

variable {V : Type*} {G : SimpleGraph (Option V)} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Nonempty V]

/-- **Inclusion of deterministically recurrent configurations (`DetRec(G) ⊆ StoRec(G)`)**: every
deterministically recurrent configuration `c : G.StableSandpile` is stochastically recurrent for
every parameter `p ∈ (0, 1)`. -/
theorem IsDetRecurrent.isStoRecurrent {hG : G.Connected} {c : G.StableSandpile}
    (hc : G.IsDetRecurrent hG c) (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    G.IsStoRecurrent hG p hp c := by
  obtain ⟨e, he⟩ := (G.reaches_asmKernel_iff_exists_add hG (G.maxStableSandpile hG) c).mp
    ((G.isDetRecurrent_iff_reaches_from_maxStableSandpile hG c).mp hc)
  have hdet : Relation.ReflTransGen G.DetToppleStep ((G.maxStableSandpile hG).val + e) c.val :=
    (G.reflTransGen_detToppleStep_iff_eq_detStab hG _ c).mpr he.symm
  obtain ⟨τ, hτ⟩ := G.exists_reflTransGen_stoStackStep_allTrueStack hdet 0
  exact (G.isStoRecurrent_iff_exists_add_stoStackStep hG p hp c).mpr ⟨e, G.allTrueStack, τ, hτ⟩

end DetToSto

end SimpleGraph
