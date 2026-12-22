module

public import PaperLib.Combinatorics.ExpanderRouting.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Probability.ConfigurationModel.Basic
import PaperLib.Probability.ConfigurationModel.CutCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of Cubic Edge Expanders via Cycle Plus Random Matching

This module proves Bollobás's 1988 existence theorem for cubic edge expanders unconditionally
under standard Lean axioms: for all sufficiently large even `n`, there exists a `3`-regular
simple graph on `n` vertices that is a `(3 / 20)`-edge-expander.

The proof superposes the `n`-cycle `SimpleGraph.cycleGraph n` with a uniformly random `1`-regular
configuration `C : Configuration (fun _ : Fin n ↦ 1)`:

1. **Cycle-avoidance and degree-`3` superposition**: whenever `C` pairs no vertex `v` with
   `v + 1`, `cyclePlusConfig C := cycleGraph n ⊔ C.toSimpleGraph` is `3`-regular and its edge
   boundary cardinality splits additively into
   `simpleCutCount (cycleGraph n) S + cutStubCount C S`.
2. **Cycle-avoidance probability lower bound**: combining a `≥ 10`-cycle-edge prescribed-pairs
   bound with a switching injection from configurations with `k` cycle edges (`1 ≤ k ≤ 9`) to
   configurations with `k - 1` cycle edges proves `configProb _ AvoidsCycle ≥ 1 / 10` for all
   even `n ≥ 100`.
3. **Cycle cut counting and tangent KL rate inequality**: proves
   `2 ≤ simpleCutCount (cycleGraph n) S` for proper nonempty subsets `S`, bounds the number of
   subsets with cycle cut size `c` by `2 * n.choose c`, and proves the tangent Kullback--Leibler
   inequality `cutRateExponent x α + binaryEntropy (δ * x) ≤ -(1 / 30) * binaryEntropy x` for
   `α + δ ≤ 3 / 20`.
4. **Union bound and existence**: combines the cycle cut count with `configProb_cutStubCount_eq_le`
   across `14 ≤ #S ≤ n / 2` to show the bad-expander probability is strictly less than `1 / 10`
   for all sufficiently large even `n`, yielding a cubic `(3 / 20)`-edge-expander on `Fin n` and
   on any finite vertex type `V` of sufficiently large even cardinality.

## Main declarations

- `SimpleGraph.exists_cubic_three_twentieths_edgeExpander`: existence of a `3`-regular
  `(3 / 20)`-edge-expander on `Fin n` for all sufficiently large even `n`.
- `SimpleGraph.exists_cubic_three_twentieths_edgeExpander_card`: universe-polymorphic existence for
  every finite vertex type `V` of sufficiently large even cardinality.
- `SimpleGraph.top_fin_four_isRegularOfDegree_three_and_isEdgeExpander`: the complete graph
  `⊤ : SimpleGraph (Fin 4)` is `3`-regular and a `(3 / 20)`-edge-expander.
- `SimpleGraph.not_isRegularOfDegree_three_cycleGraph_four`: `cycleGraph 4` is not `3`-regular.
- `SimpleGraph.not_isRegularOfDegree_three_of_odd`: no graph on an odd number of vertices is
  `3`-regular.
- `SimpleGraph.not_isEdgeExpander_three_twentieths_cycleGraph`: `cycleGraph n` is not a
  `(3 / 20)`-edge-expander for any `n ≥ 28`.

## References

* Andrea Munaro, *Subdivided expanders and counterexamples to the Tree Product Conjecture*,
  arXiv:2608.04659 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace SimpleGraph

open ProbabilityTheory.ConfigurationModel

/-! ### 1. Cycle Plus Configuration Model Superposition -/

section CubicProof

private def cyclePlusConfig {n : ℕ} (C : Configuration (fun _ : Fin n ↦ 1)) :
    SimpleGraph (Fin n) :=
  SimpleGraph.cycleGraph n ⊔ C.toSimpleGraph

private local instance instDecidableRelCyclePlusConfigAdj {n : ℕ}
    (C : Configuration (fun _ : Fin n ↦ 1)) : DecidableRel (cyclePlusConfig C).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((cycleGraph n).Adj u v ∨ C.toSimpleGraph.Adj u v))

section CyclePlusConfig

private abbrev unitDeg (n : ℕ) : Fin n → ℕ := fun _ ↦ 1

private lemma unitDeg_sum (n : ℕ) : degreeSequenceSum (unitDeg n) = n := by
  simp [degreeSequenceSum_def, unitDeg]

private lemma stubVolume_unitDeg {n : ℕ} (S : Finset (Fin n)) :
    stubVolume (unitDeg n) S = #S := by
  simp [stubVolume_def, unitDeg]

private def AvoidsCycle {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) : Prop :=
  ∀ v : Fin n, (C ⟨v, 0⟩).1 ≠ v + 1

private local instance instDecidablePredAvoidsCycle (n : ℕ) [NeZero n] :
    DecidablePred (AvoidsCycle (n := n)) :=
  fun C ↦ decidable_of_iff (∀ v : Fin n, (C ⟨v, 0⟩).1 ≠ v + 1) Iff.rfl

private lemma stub_eq_mk_zero {n : ℕ} {C : Configuration (unitDeg n)} {u v : Fin n}
    (h : (C ⟨u, 0⟩).1 = v) : C ⟨u, 0⟩ = ⟨v, 0⟩ :=
  Sigma.ext h (heq_of_eq (Fin.eq_zero _))

private lemma config_partner_symm {n : ℕ} {C : Configuration (unitDeg n)} {u v : Fin n}
    (h : (C ⟨u, 0⟩).1 = v) : C ⟨v, 0⟩ = ⟨u, 0⟩ := by
  have h1 := congrArg C (stub_eq_mk_zero h)
  rw [C.apply_apply] at h1
  exact h1.symm

private lemma config_fst_ne_self {n : ℕ} (C : Configuration (unitDeg n)) (v : Fin n) :
    (C ⟨v, 0⟩).1 ≠ v := fun h ↦ C.apply_ne_self ⟨v, 0⟩ (stub_eq_mk_zero h)

private lemma config_fst_ne_sub_one {n : ℕ} [NeZero n] {C : Configuration (unitDeg n)}
    (hC : AvoidsCycle C) (v : Fin n) : (C ⟨v, 0⟩).1 ≠ v - 1 := by
  intro h
  have hfst : (C ⟨v - 1, 0⟩).1 = v := congrArg Sigma.fst (config_partner_symm h)
  exact hC (v - 1) (hfst.trans (sub_add_cancel v 1).symm)

private lemma add_two_eq_add_one_add_one {n : ℕ} [NeZero n] (v : Fin n) :
    v + 2 = v + 1 + 1 := by
  ext; change (v.val + 2 % n) % n = ((v.val + 1 % n) % n + 1 % n) % n
  simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma two_ne_zero_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n) ≠ 0 := by
  intro h
  have hval : ((2 : Fin n) : ℕ) = ((0 : Fin n) : ℕ) := congrArg Fin.val h
  change 2 % n = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma sub_one_ne_add_one_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    v - 1 ≠ v + 1 := by
  intro h
  have h1 : v + (2 : Fin n) = v + 0 := by
    calc v + (2 : Fin n) = v + 1 + 1 := add_two_eq_add_one_add_one v
      _ = (v - 1) + 1 := by rw [← h]
      _ = v + 0 := by rw [sub_add_cancel, add_zero]
  exact two_ne_zero_fin hn (add_left_cancel h1)

private lemma cyclePlusConfig_isRegularOfDegree_three {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {C : Configuration (unitDeg n)} (hC : AvoidsCycle C) :
    (cyclePlusConfig C).IsRegularOfDegree 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  intro v
  rw [← card_neighborFinset_eq_degree]
  have hnb : (cyclePlusConfig C).neighborFinset v = {v - 1, v + 1, (C ⟨v, 0⟩).1} := by
    ext w
    rw [mem_neighborFinset, cyclePlusConfig, sup_adj]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hcyc : (cycleGraph (m + 2)).Adj v w ↔ w = v - 1 ∨ w = v + 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
        Set.ext_iff.mp (cycleGraph_neighborSet (n := m) (v := v)) w
    have hcfg : C.toSimpleGraph.Adj v w ↔ w = (C ⟨v, 0⟩).1 := by
      rw [Configuration.toSimpleGraph_adj]
      constructor
      · rintro ⟨_, s, hs⟩; rw [Fin.eq_zero s] at hs; exact hs.symm
      · intro hw; exact ⟨fun hvw ↦ config_fst_ne_self C v (hw ▸ hvw.symm), 0, hw.symm⟩
    tauto
  rw [hnb, Finset.card_insert_of_notMem, Finset.card_pair]
  · exact (hC v).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sub_one_ne_add_one_fin hn v, (config_fst_ne_sub_one hC v).symm⟩

private def simpleCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  #((S ×ˢ Sᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2)

private lemma card_edgeBoundaryFinset_eq_simpleCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(G.edgeBoundaryFinset S) = simpleCutCount G S := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, simpleCutCount]
  have hpart : (S ×ˢ Sᶜ).filter (fun p : V × V ↦ G.Adj p.1 p.2) =
      S.biUnion fun u ↦ (G.neighborFinset u \ S).image (u, ·) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_sdiff, mem_neighborFinset]
    constructor
    · rintro ⟨⟨hu, hv⟩, hadj⟩; exact ⟨u, hu, v, ⟨hadj, hv⟩, rfl⟩
    · rintro ⟨u', hu', v', ⟨hadj, hv'⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨⟨hu', hv'⟩, hadj⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact (Finset.card_image_of_injective (f := fun v : V ↦ (u, v))
      (G.neighborFinset u \ S) fun _ _ h ↦ (Prod.mk.inj h).2).symm
  · intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)

private lemma simpleCutCount_toSimpleGraph_eq_cutStubCount {n : ℕ}
    (C : Configuration (unitDeg n)) (S : Finset (Fin n)) :
    simpleCutCount C.toSimpleGraph S = cutStubCount C S := by
  rw [simpleCutCount, cutStubCount_def]
  refine Finset.card_bij (fun p _ ↦ (⟨p.1, 0⟩ : Stub (unitDeg n))) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
      Configuration.toSimpleGraph_adj] at hp
    obtain ⟨⟨hu, hv⟩, _, s, hs⟩ := hp
    rw [Fin.eq_zero s] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hs ▸ hv⟩
  · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    have hu : u₁ = u₂ := congrArg Sigma.fst hEq
    subst hu
    simp only [Finset.mem_filter, Configuration.toSimpleGraph_adj] at h₁ h₂
    obtain ⟨_, _, s₁, hs₁⟩ := h₁
    obtain ⟨_, _, s₂, hs₂⟩ := h₂
    rw [Fin.eq_zero s₁] at hs₁; rw [Fin.eq_zero s₂] at hs₂
    exact Prod.ext rfl (hs₁.symm.trans hs₂)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases x with ⟨u, s⟩
    rw [Fin.eq_zero s] at hx ⊢
    refine ⟨(u, (C ⟨u, 0⟩).1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hx.1, Finset.mem_compl.mpr hx.2⟩, (Configuration.toSimpleGraph_adj C u _).mpr
      ⟨(config_fst_ne_self C u).symm, 0, rfl⟩⟩, rfl⟩

private lemma disjoint_cycleGraph_toSimpleGraph {n : ℕ} [NeZero n]
    {C : Configuration (unitDeg n)} (hC : AvoidsCycle C) (u v : Fin n) :
    ¬ ((cycleGraph n).Adj u v ∧ C.toSimpleGraph.Adj u v) := by
  rintro ⟨hcyc, hcfg⟩
  rcases n with _ | _ | m
  · exact cycleGraph_zero_adj hcyc
  · exact cycleGraph_one_adj hcyc
  · have hmem : v ∈ (cycleGraph (m + 2)).neighborSet u := hcyc
    rw [cycleGraph_neighborSet] at hmem
    rw [Configuration.toSimpleGraph_adj] at hcfg
    obtain ⟨_, s, hs⟩ := hcfg
    rw [Fin.eq_zero s] at hs
    rcases hmem with rfl | rfl
    · exact config_fst_ne_sub_one hC u hs
    · exact hC u hs

private lemma card_edgeBoundaryFinset_cyclePlusConfig {n : ℕ} [NeZero n]
    {C : Configuration (unitDeg n)} (hC : AvoidsCycle C) (S : Finset (Fin n)) :
    #((cyclePlusConfig C).edgeBoundaryFinset S) =
      simpleCutCount (cycleGraph n) S + cutStubCount C S := by
  rw [card_edgeBoundaryFinset_eq_simpleCutCount, simpleCutCount,
    ← simpleCutCount_toSimpleGraph_eq_cutStubCount C S, simpleCutCount, simpleCutCount]
  have hunion : (S ×ˢ Sᶜ).filter (fun p ↦ (cyclePlusConfig C).Adj p.1 p.2) =
      (S ×ˢ Sᶜ).filter (fun p ↦ (cycleGraph n).Adj p.1 p.2) ∪
        (S ×ˢ Sᶜ).filter (fun p ↦ C.toSimpleGraph.Adj p.1 p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, cyclePlusConfig, sup_adj]; tauto
  have hdisj : Disjoint
      ((S ×ˢ Sᶜ).filter (fun p ↦ (cycleGraph n).Adj p.1 p.2))
      ((S ×ˢ Sᶜ).filter (fun p ↦ C.toSimpleGraph.Adj p.1 p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact disjoint_cycleGraph_toSimpleGraph hC p.1 p.2
      ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

end CyclePlusConfig

/-! ### 2. Lower Bound on the Cycle-Avoidance Probability -/

section CycleAvoidanceProbability

private def cycleEdgeFinset {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ (C ⟨v, 0⟩).1 = v + 1

private def cycleEdgeCount {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) : ℕ :=
  #(cycleEdgeFinset C)

private lemma mem_cycleEdgeFinset {n : ℕ} [NeZero n] (C : Configuration (unitDeg n))
    (v : Fin n) : v ∈ cycleEdgeFinset C ↔ (C ⟨v, 0⟩).1 = v + 1 := by
  simp [cycleEdgeFinset]

private lemma avoidsCycle_iff_cycleEdgeCount_eq_zero {n : ℕ} [NeZero n]
    (C : Configuration (unitDeg n)) : AvoidsCycle C ↔ cycleEdgeCount C = 0 := by
  rw [cycleEdgeCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [AvoidsCycle, mem_cycleEdgeFinset]

private lemma succ_notMem_cycleEdgeFinset {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {C : Configuration (unitDeg n)} {u : Fin n} (hu : u ∈ cycleEdgeFinset C) :
    u + 1 ∉ cycleEdgeFinset C := by
  rw [mem_cycleEdgeFinset] at hu ⊢
  intro h
  have hfst : (C ⟨u + 1, 0⟩).1 = u := congrArg Sigma.fst (config_partner_symm hu)
  have h1 : u + (2 : Fin n) = u + 0 := by
    calc u + (2 : Fin n) = u + 1 + 1 := add_two_eq_add_one_add_one u
      _ = (C ⟨u + 1, 0⟩).1 := h.symm
      _ = u + 0 := by rw [hfst, add_zero]
  exact two_ne_zero_fin hn (add_left_cancel h1)

private lemma configProb_ten_le_cycleEdgeCount_le {n : ℕ} [NeZero n] (hn : 100 ≤ n)
    (heven : Even n) :
    configProb (unitDeg n) (fun C ↦ 10 ≤ cycleEdgeCount C) ≤ 1 / 1000 := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hm_eq : degreeSequenceSum (unitDeg n) = 2 * m := by rw [unitDeg_sum]; omega
  have hn_eq : n = 2 * m := by omega
  let 𝒯 : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 10).filter fun T ↦ ∀ u ∈ T, u + 1 ∉ T
  have hsub_ev : ∀ C : Configuration (unitDeg n), 10 ≤ cycleEdgeCount C →
      ∃ T ∈ 𝒯, ∀ u : T, C ⟨u.val, 0⟩ = ⟨u.val + 1, 0⟩ := by
    intro C hC
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hC
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
      fun u hu hmem ↦ succ_notMem_cycleEdgeFinset (by omega) (hTsub hu) (hTsub hmem)⟩,
      fun ⟨u, hu⟩ ↦ stub_eq_mk_zero ((mem_cycleEdgeFinset C u).mp (hTsub hu))⟩
  have hmono := configProb_mono (d := unitDeg n) hsub_ev
  have hunion := configProb_biUnion_le 𝒯 (unitDeg n)
    (fun T C ↦ ∀ u : T, C ⟨u.val, 0⟩ = ⟨u.val + 1, 0⟩)
  have hterm : ∀ T ∈ 𝒯, configProb (unitDeg n) (fun C ↦ ∀ u : T, C ⟨u.val, 0⟩ = ⟨u.val + 1, 0⟩) ≤
      ((n : ℝ) - 19)⁻¹ ^ 10 := fun T hT ↦ by
    obtain ⟨hTpow, hTno⟩ := Finset.mem_filter.mp hT
    have hTcard : Fintype.card T = 10 := by
      rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hTpow).2]
    let f : T → Stub (unitDeg n) × Stub (unitDeg n) := fun u ↦ (⟨u.val, 0⟩, ⟨u.val + 1, 0⟩)
    have hf : Function.Injective (pairEndpoints f) := by
      rw [injective_pairEndpoints_iff]
      refine ⟨fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h),
        fun _ _ h ↦ Subtype.ext (add_right_cancel (congrArg Sigma.fst h)), fun u₁ u₂ h ↦ ?_⟩
      dsimp only [f] at h
      have heq : (u₁ : Fin n) = (u₂ : Fin n) + 1 := congrArg Sigma.fst h
      exact hTno u₂.val u₂.property (heq ▸ u₁.property)
    have hprob := configProb_prescribed_pairs_le hm_eq (by omega : Fintype.card T ≤ m) f hf
    rw [hTcard, ← inv_pow] at hprob
    refine hprob.trans_eq ?_
    have hn_r : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hn_eq
    rw [hn_r]; ring_nf
  have hsum_le : configProb (unitDeg n) (fun C ↦ 10 ≤ cycleEdgeCount C) ≤
      (#𝒯 : ℝ) * ((n : ℝ) - 19)⁻¹ ^ 10 :=
    hmono.trans (hunion.trans ((Finset.sum_le_sum hterm).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])))
  have h𝒯_card : (#𝒯 : ℝ) ≤ (n.choose 10 : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
  have hchoose_le : (n.choose 10 : ℝ) ≤ (n : ℝ) ^ 10 / (Nat.factorial 10 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (by
      rw [mul_comm]
      exact (Nat.descFactorial_eq_factorial_mul_choose n 10).symm.trans_le
        (Nat.descFactorial_le_pow n 10))
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 19 := by
    have : (100 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hratio : (n : ℝ) / ((n : ℝ) - 19) ≤ 5 / 4 := by
    rw [div_le_iff₀ hn_sub_pos]
    have : (100 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  calc configProb (unitDeg n) (fun C ↦ 10 ≤ cycleEdgeCount C)
      ≤ (#𝒯 : ℝ) * ((n : ℝ) - 19)⁻¹ ^ 10 := hsum_le
    _ ≤ (n.choose 10 : ℝ) * ((n : ℝ) - 19)⁻¹ ^ 10 :=
        mul_le_mul_of_nonneg_right h𝒯_card (by positivity)
    _ ≤ ((n : ℝ) ^ 10 / (Nat.factorial 10 : ℝ)) * ((n : ℝ) - 19)⁻¹ ^ 10 :=
        mul_le_mul_of_nonneg_right hchoose_le (by positivity)
    _ = ((n : ℝ) / ((n : ℝ) - 19)) ^ 10 / (Nat.factorial 10 : ℝ) := by
        rw [div_pow, inv_pow]; ring
    _ ≤ (5 / 4 : ℝ) ^ 10 / (Nat.factorial 10 : ℝ) := by gcongr
    _ ≤ 1 / 1000 := by norm_num [Nat.factorial]

private def cycleNeighborhood {n : ℕ} [NeZero n] (u : Fin n) : Finset (Fin n) :=
  {u - 1, u, u + 1, u + 2}

private def goodSwitchX {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) (u : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦
    x ∉ cycleNeighborhood u ∧ (C ⟨x, 0⟩).1 ∉ cycleNeighborhood u ∧
      x ∉ cycleEdgeFinset C ∧ (C ⟨x, 0⟩).1 ∉ cycleEdgeFinset C

private lemma card_goodSwitchX_ge {n : ℕ} [NeZero n] (C : Configuration (unitDeg n))
    (u : Fin n) : n - (8 + 2 * cycleEdgeCount C) ≤ #(goodSwitchX C u) := by
  have hinj : Function.Injective (fun x : Fin n ↦ (C ⟨x, 0⟩).1) := fun x₁ x₂ h ↦
    congrArg Sigma.fst (C.injective (Sigma.ext h (heq_of_eq ((Fin.eq_zero _).trans
      (Fin.eq_zero _).symm))))
  let A₁ := cycleNeighborhood u
  let A₂ := Finset.univ.filter fun x : Fin n ↦ (C ⟨x, 0⟩).1 ∈ cycleNeighborhood u
  let A₃ := cycleEdgeFinset C
  let A₄ := Finset.univ.filter fun x : Fin n ↦ (C ⟨x, 0⟩).1 ∈ cycleEdgeFinset C
  have hA₁ : #A₁ ≤ 4 := by
    calc #A₁ ≤ #({u, u + 1, u + 2} : Finset (Fin n)) + 1 := Finset.card_insert_le _ _
      _ ≤ (#({u + 1, u + 2} : Finset (Fin n)) + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ 4 := by have := Finset.card_le_two (a := u + 1) (b := u + 2); omega
  have hA₂ : #A₂ ≤ 4 := by
    have hsub : A₂.image (fun x : Fin n ↦ (C ⟨x, 0⟩).1) ⊆ A₁ := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    rw [← Finset.card_image_of_injective A₂ hinj]
    exact (Finset.card_le_card hsub).trans hA₁
  have hA₃ : #A₃ = cycleEdgeCount C := rfl
  have hA₄ : #A₄ ≤ cycleEdgeCount C := by
    have hsub : A₄.image (fun x : Fin n ↦ (C ⟨x, 0⟩).1) ⊆ A₃ := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    rw [← Finset.card_image_of_injective A₄ hinj, ← hA₃]
    exact Finset.card_le_card hsub
  have hcompl : (goodSwitchX C u)ᶜ ⊆ A₁ ∪ A₂ ∪ A₃ ∪ A₄ := fun x hx ↦ by
    rw [Finset.mem_compl, goodSwitchX, Finset.mem_filter] at hx
    simp only [Finset.mem_univ, true_and, not_and, not_not] at hx
    simp only [Finset.mem_union, A₁, A₂, A₃, A₄, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hbad : #(goodSwitchX C u)ᶜ ≤ 8 + 2 * cycleEdgeCount C := by
    refine (Finset.card_le_card hcompl).trans ?_
    calc #(A₁ ∪ A₂ ∪ A₃ ∪ A₄)
        ≤ #(A₁ ∪ A₂ ∪ A₃) + #A₄ := Finset.card_union_le _ _
      _ ≤ #(A₁ ∪ A₂) + #A₃ + #A₄ := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ #A₁ + #A₂ + #A₃ + #A₄ :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ 8 + 2 * cycleEdgeCount C := by omega
  have hadd := Finset.card_add_card_compl (goodSwitchX C u)
  rw [Fintype.card_fin] at hadd
  omega

private def switchFun {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) (u x : Fin n)
    (s : Stub (unitDeg n)) : Stub (unitDeg n) :=
  let y := (C ⟨x, 0⟩).1
  if s.1 = u then ⟨x, 0⟩
  else if s.1 = x then ⟨u, 0⟩
  else if s.1 = u + 1 then ⟨y, 0⟩
  else if s.1 = y then ⟨u + 1, 0⟩
  else C s

private lemma switchFun_u {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) (u x : Fin n) :
    switchFun C u x ⟨u, 0⟩ = ⟨x, 0⟩ := by simp [switchFun]

private lemma switchFun_x {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) {u x : Fin n}
    (hxu : x ≠ u) : switchFun C u x ⟨x, 0⟩ = ⟨u, 0⟩ := by simp [switchFun, hxu]

private lemma switchFun_u1 {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) {u x : Fin n}
    (hu1u : u + 1 ≠ u) (hu1x : u + 1 ≠ x) :
    switchFun C u x ⟨u + 1, 0⟩ = ⟨(C ⟨x, 0⟩).1, 0⟩ := by simp [switchFun, hu1u, hu1x]

private lemma switchFun_y {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) {u x : Fin n}
    (hyu : (C ⟨x, 0⟩).1 ≠ u) (hyx : (C ⟨x, 0⟩).1 ≠ x) (hyu1 : (C ⟨x, 0⟩).1 ≠ u + 1) :
    switchFun C u x ⟨(C ⟨x, 0⟩).1, 0⟩ = ⟨u + 1, 0⟩ := by simp [switchFun, hyu, hyx, hyu1]

private lemma switchFun_other {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) {u x z : Fin n}
    (hzu : z ≠ u) (hzx : z ≠ x) (hzu1 : z ≠ u + 1) (hzy : z ≠ (C ⟨x, 0⟩).1) :
    switchFun C u x ⟨z, 0⟩ = C ⟨z, 0⟩ := by simp [switchFun, hzu, hzx, hzu1, hzy]

private lemma four_distinct_of_goodSwitch {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Configuration (unitDeg n)} {u x : Fin n} (hx : x ∈ goodSwitchX C u) :
    let y := (C ⟨x, 0⟩).1
    u ≠ u + 1 ∧ x ≠ u ∧ x ≠ u + 1 ∧ y ≠ u ∧ y ≠ u + 1 ∧ x ≠ y := by
  rw [goodSwitchX, Finset.mem_filter] at hx
  obtain ⟨_, hxN, hyN, _, _⟩ := hx
  simp only [cycleNeighborhood, Finset.mem_insert, Finset.mem_singleton, not_or] at hxN hyN
  have hu1 : u ≠ u + 1 := fun h ↦ by
    have h1 : (1 : Fin n) = 0 := (add_left_cancel (a := u) (by rw [add_zero]; exact h)).symm
    have hval : ((1 : Fin n) : ℕ) = ((0 : Fin n) : ℕ) := congrArg Fin.val h1
    change 1 % n = 0 at hval; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  exact ⟨hu1, hxN.2.1, hxN.2.2.1, hyN.2.1, hyN.2.2.1, (config_fst_ne_self C x).symm⟩

private def switchConfig {n : ℕ} [NeZero n] (hn : 4 ≤ n) (C : Configuration (unitDeg n))
    (u x : Fin n) (hu : u ∈ cycleEdgeFinset C) (hx : x ∈ goodSwitchX C u) :
    Configuration (unitDeg n) :=
  let y := (C ⟨x, 0⟩).1
  have hd := four_distinct_of_goodSwitch hn hx
  have hu_pair : C ⟨u, 0⟩ = ⟨u + 1, 0⟩ := stub_eq_mk_zero ((mem_cycleEdgeFinset C u).mp hu)
  have hu1_pair : C ⟨u + 1, 0⟩ = ⟨u, 0⟩ := config_partner_symm ((mem_cycleEdgeFinset C u).mp hu)
  have hx_pair : C ⟨x, 0⟩ = ⟨y, 0⟩ := stub_eq_mk_zero rfl
  have hy_pair : C ⟨y, 0⟩ = ⟨x, 0⟩ := config_partner_symm rfl
  FixedPointFreeInvolution.ofFun (switchFun C u x)
    (fun s ↦ by
      rcases s with ⟨z, sz⟩; rw [Fin.eq_zero sz]
      by_cases hzu : z = u
      · rw [hzu, switchFun_u, switchFun_x C hd.2.1]
      · by_cases hzx : z = x
        · rw [hzx, switchFun_x C hd.2.1, switchFun_u]
        · by_cases hzu1 : z = u + 1
          · rw [hzu1, switchFun_u1 C hd.1.symm hd.2.2.1.symm,
              switchFun_y C hd.2.2.2.1 hd.2.2.2.2.2.symm hd.2.2.2.2.1]
          · by_cases hzy : z = y
            · rw [hzy, switchFun_y C hd.2.2.2.1 hd.2.2.2.2.2.symm hd.2.2.2.2.1,
                switchFun_u1 C hd.1.symm hd.2.2.1.symm]
            · have hCz_u : (C ⟨z, 0⟩).1 ≠ u := fun h ↦
                hzu1 (congrArg Sigma.fst (C.injective ((stub_eq_mk_zero h).trans hu1_pair.symm)))
              have hCz_x : (C ⟨z, 0⟩).1 ≠ x := fun h ↦
                hzy (congrArg Sigma.fst (C.injective ((stub_eq_mk_zero h).trans hy_pair.symm)))
              have hCz_u1 : (C ⟨z, 0⟩).1 ≠ u + 1 := fun h ↦
                hzu (congrArg Sigma.fst (C.injective ((stub_eq_mk_zero h).trans hu_pair.symm)))
              have hCz_y : (C ⟨z, 0⟩).1 ≠ y := fun h ↦
                hzx (congrArg Sigma.fst (C.injective ((stub_eq_mk_zero h).trans hx_pair.symm)))
              have hCz : C ⟨z, 0⟩ = ⟨(C ⟨z, 0⟩).1, 0⟩ := stub_eq_mk_zero rfl
              rw [switchFun_other C hzu hzx hzu1 hzy, hCz,
                switchFun_other C hCz_u hCz_x hCz_u1 hCz_y, ← hCz, C.apply_apply])
    (fun s ↦ by
      rcases s with ⟨z, sz⟩; rw [Fin.eq_zero sz]
      by_cases hzu : z = u
      · rw [hzu, switchFun_u]; exact fun h ↦ hd.2.1 (congrArg Sigma.fst h)
      · by_cases hzx : z = x
        · rw [hzx, switchFun_x C hd.2.1]; exact fun h ↦ hd.2.1 (congrArg Sigma.fst h).symm
        · by_cases hzu1 : z = u + 1
          · rw [hzu1, switchFun_u1 C hd.1.symm hd.2.2.1.symm]
            exact fun h ↦ hd.2.2.2.2.1 (congrArg Sigma.fst h)
          · by_cases hzy : z = y
            · rw [hzy, switchFun_y C hd.2.2.2.1 hd.2.2.2.2.2.symm hd.2.2.2.2.1]
              exact fun h ↦ hd.2.2.2.2.1 (congrArg Sigma.fst h).symm
            · rw [switchFun_other C hzu hzx hzu1 hzy]; exact C.apply_ne_self ⟨z, 0⟩)

private lemma switchConfig_apply {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (C : Configuration (unitDeg n)) (u x : Fin n) (hu : u ∈ cycleEdgeFinset C)
    (hx : x ∈ goodSwitchX C u) (s : Stub (unitDeg n)) :
    switchConfig hn C u x hu hx s = switchFun C u x s := rfl

private lemma cycleEdgeFinset_switchConfig {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (C : Configuration (unitDeg n)) (u x : Fin n) (hu : u ∈ cycleEdgeFinset C)
    (hx : x ∈ goodSwitchX C u) :
    cycleEdgeFinset (switchConfig hn C u x hu hx) = (cycleEdgeFinset C).erase u := by
  have hx' := hx; rw [goodSwitchX, Finset.mem_filter] at hx'
  obtain ⟨_, hxN, hyN, hxC, hyC⟩ := hx'
  simp only [cycleNeighborhood, Finset.mem_insert, Finset.mem_singleton, not_or] at hxN hyN
  have hd := four_distinct_of_goodSwitch hn hx
  let y := (C ⟨x, 0⟩).1
  ext z; rw [mem_cycleEdgeFinset, Finset.mem_erase, mem_cycleEdgeFinset]
  change (switchFun C u x ⟨z, 0⟩).1 = z + 1 ↔ z ≠ u ∧ (C ⟨z, 0⟩).1 = z + 1
  by_cases hzu : z = u
  · rw [hzu, switchFun_u]; exact ⟨fun h ↦ (hxN.2.2.1 h).elim, fun h ↦ (h.1 rfl).elim⟩
  · by_cases hzx : z = x
    · rw [hzx, switchFun_x C hd.2.1]
      have hne : u ≠ x + 1 := fun h ↦
        hxN.1 ((add_sub_cancel_right x 1).symm.trans (congrArg (· - 1) h.symm))
      rw [mem_cycleEdgeFinset] at hxC
      exact ⟨fun h ↦ (hne h).elim, fun h ↦ (hxC h.2).elim⟩
    · by_cases hzu1 : z = u + 1
      · rw [hzu1, switchFun_u1 C hd.1.symm hd.2.2.1.symm]
        have h1 : y ≠ u + 1 + 1 := by rw [← add_two_eq_add_one_add_one u]; exact hyN.2.2.2
        have h2 : u + 1 ∉ cycleEdgeFinset C := succ_notMem_cycleEdgeFinset (by omega) hu
        rw [mem_cycleEdgeFinset] at h2
        exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h.2).elim⟩
      · by_cases hzy : z = y
        · rw [hzy, switchFun_y C hd.2.2.2.1 hd.2.2.2.2.2.symm hd.2.2.2.2.1]
          have h1 : u + 1 ≠ y + 1 := fun h ↦ hyN.2.1 (add_right_cancel h).symm
          rw [mem_cycleEdgeFinset] at hyC
          exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (hyC h.2).elim⟩
        · rw [switchFun_other C hzu hzx hzu1 hzy]; simp [hzu]

private def cycleBucket (n : ℕ) [NeZero n] (k : ℕ) : Finset (Configuration (unitDeg n)) :=
  Finset.univ.filter fun C ↦ cycleEdgeCount C = k

private lemma card_cycleBucket_succ_le {n k : ℕ} [NeZero n] (hn : 4 ≤ n) (hk : k ≤ 8) :
    (k + 1) * (n - 26) * #(cycleBucket n (k + 1)) ≤ n * #(cycleBucket n k) := by
  classical
  let triples : Finset (Configuration (unitDeg n) × Fin n × Fin n) :=
    (cycleBucket n (k + 1) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ : Finset (Fin n))).filter fun p ↦
        p.2.1 ∈ cycleEdgeFinset p.1 ∧ p.2.2 ∈ goodSwitchX p.1 p.2.1
  let sw (p : Configuration (unitDeg n) × Fin n × Fin n) : Configuration (unitDeg n) :=
    if h : p.2.1 ∈ cycleEdgeFinset p.1 ∧ p.2.2 ∈ goodSwitchX p.1 p.2.1 then
      switchConfig hn p.1 p.2.1 p.2.2 h.1 h.2
    else p.1
  have htri_lower : (k + 1) * (n - 26) * #(cycleBucket n (k + 1)) ≤ #triples := by
    have hsum_eq : #triples = ∑ C ∈ cycleBucket n (k + 1), ∑ u ∈ cycleEdgeFinset C,
        #(goodSwitchX C u) := by
      have hpart : triples = (cycleBucket n (k + 1)).biUnion fun C ↦
          (cycleEdgeFinset C).biUnion fun u ↦ (goodSwitchX C u).image fun x ↦ (C, u, x) := by
        ext ⟨C, u, x⟩
        simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨hC, hu, hx⟩ ↦ ⟨C, hC, u, hu, x, hx, rfl, rfl, rfl⟩,
          fun ⟨_, hC', _, hu', _, hx', rfl, rfl, rfl⟩ ↦ ⟨hC', hu', hx'⟩⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun u _ ↦
            Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2
        · intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
          exact hne (Prod.mk.inj (Prod.mk.inj (h1'.trans h2'.symm)).2).1
      · intro C₁ _ C₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨_, _, hp1⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, hp2⟩ := Finset.mem_image.mp h2'
        exact hne (Prod.mk.inj (hp1.trans hp2.symm)).1
    rw [hsum_eq]
    calc (k + 1) * (n - 26) * #(cycleBucket n (k + 1))
        = ∑ _C ∈ cycleBucket n (k + 1), (k + 1) * (n - 26) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ C ∈ cycleBucket n (k + 1), ∑ u ∈ cycleEdgeFinset C, #(goodSwitchX C u) := by
          refine Finset.sum_le_sum fun C hC ↦ ?_
          have hcnt : cycleEdgeCount C = k + 1 := (Finset.mem_filter.mp hC).2
          calc (k + 1) * (n - 26) = #(cycleEdgeFinset C) * (n - 26) := by rw [← hcnt]; rfl
            _ = ∑ _u ∈ cycleEdgeFinset C, (n - 26) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ cycleEdgeFinset C, #(goodSwitchX C u) :=
                Finset.sum_le_sum fun u _ ↦ by have := card_goodSwitchX_ge C u; omega
  have htri_upper : #triples ≤ n * #(cycleBucket n k) := by
    have hcard_tgt : #(cycleBucket n k ×ˢ (Finset.univ : Finset (Fin n))) =
        n * #(cycleBucket n k) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    rw [← hcard_tgt]
    refine Finset.card_le_card_of_injOn (fun p ↦ (sw p, p.2.1)) ?_ ?_
    · rintro ⟨C, u, x⟩ hp
      simp only [Finset.mem_coe, triples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp
      obtain ⟨hC, hu, hx⟩ := hp
      have hcnt : cycleEdgeCount C = k + 1 := (Finset.mem_filter.mp hC).2
      have hsw : sw (C, u, x) = switchConfig hn C u x hu hx := by simp [sw, hu, hx]
      dsimp only; rw [Finset.mem_coe, Finset.mem_product, hsw]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      rw [cycleEdgeCount, cycleEdgeFinset_switchConfig hn C u x hu hx, Finset.card_erase_of_mem hu]
      change cycleEdgeCount C - 1 = k; omega
    · rintro ⟨C₁, u₁, x₁⟩ hp₁ ⟨C₂, u₂, x₂⟩ hp₂ hEq
      simp only [Finset.mem_coe, triples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp₁ hp₂
      obtain ⟨_, hu₁, hx₁⟩ := hp₁; obtain ⟨_, hu₂, hx₂⟩ := hp₂
      obtain ⟨hsw_eq, hu_eq⟩ := Prod.mk.inj hEq
      dsimp only at hsw_eq hu_eq; subst hu_eq
      have hsw₁ : sw (C₁, u₁, x₁) = switchConfig hn C₁ u₁ x₁ hu₁ hx₁ := by simp [sw, hu₁, hx₁]
      have hsw₂ : sw (C₂, u₁, x₂) = switchConfig hn C₂ u₁ x₂ hu₂ hx₂ := by simp [sw, hu₂, hx₂]
      rw [hsw₁, hsw₂] at hsw_eq
      have hx_eq : x₁ = x₂ := by
        have h0 := congrArg (fun C : Configuration (unitDeg n) ↦ (C ⟨u₁, 0⟩).1) hsw_eq
        simp only [switchConfig_apply, switchFun_u] at h0; exact h0
      subst hx_eq
      have hd₁ := four_distinct_of_goodSwitch hn hx₁
      have hy_eq : (C₁ ⟨x₁, 0⟩).1 = (C₂ ⟨x₁, 0⟩).1 := by
        have h1 := congrArg (fun C : Configuration (unitDeg n) ↦ (C ⟨u₁ + 1, 0⟩).1) hsw_eq
        simp only [switchConfig_apply, switchFun_u1 C₁ hd₁.1.symm hd₁.2.2.1.symm,
          switchFun_u1 C₂ hd₁.1.symm hd₁.2.2.1.symm] at h1
        exact h1
      have hC_eq : C₁ = C₂ := by
        refine FixedPointFreeInvolution.ext fun ⟨z, sz⟩ ↦ ?_
        rw [Fin.eq_zero sz]
        by_cases hzu : z = u₁
        · rw [hzu, stub_eq_mk_zero ((mem_cycleEdgeFinset C₁ u₁).mp hu₁),
            stub_eq_mk_zero ((mem_cycleEdgeFinset C₂ u₁).mp hu₂)]
        · by_cases hzu1 : z = u₁ + 1
          · rw [hzu1, config_partner_symm ((mem_cycleEdgeFinset C₁ u₁).mp hu₁),
              config_partner_symm ((mem_cycleEdgeFinset C₂ u₁).mp hu₂)]
          · by_cases hzx : z = x₁
            · rw [hzx]
              exact Sigma.ext hy_eq (heq_of_eq ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
            · by_cases hzy : z = (C₁ ⟨x₁, 0⟩).1
              · rw [hzy, config_partner_symm (C := C₁) rfl, hy_eq,
                  config_partner_symm (C := C₂) rfl]
              · have hswz := congrArg (fun C : Configuration (unitDeg n) ↦ C ⟨z, 0⟩) hsw_eq
                simp only [switchConfig_apply] at hswz
                have hzy2 : z ≠ (C₂ ⟨x₁, 0⟩).1 := hy_eq ▸ hzy
                rwa [switchFun_other C₁ hzu hzx hzu1 hzy,
                  switchFun_other C₂ hzu hzx hzu1 hzy2] at hswz
      subst hC_eq; rfl
  exact htri_lower.trans htri_upper

private lemma card_cycleBucket_mul_factorial_le {n : ℕ} [NeZero n] (hn : 100 ≤ n) :
    ∀ k : ℕ, k ≤ 9 → #(cycleBucket n k) * k.factorial ≤ 2 ^ k * #(cycleBucket n 0) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := card_cycleBucket_succ_le (k := k) (by omega : 4 ≤ n) (by omega : k ≤ 8)
    have h1 : (k + 1) * #(cycleBucket n (k + 1)) ≤ 2 * #(cycleBucket n k) := by
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < n - 26)
      calc ((k + 1) * #(cycleBucket n (k + 1))) * (n - 26)
          = (k + 1) * (n - 26) * #(cycleBucket n (k + 1)) := by ring
        _ ≤ n * #(cycleBucket n k) := hstep
        _ ≤ (2 * (n - 26)) * #(cycleBucket n k) := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * #(cycleBucket n k)) * (n - 26) := by ring
    calc #(cycleBucket n (k + 1)) * (k + 1).factorial
        = ((k + 1) * #(cycleBucket n (k + 1))) * k.factorial := by rw [Nat.factorial_succ]; ring
      _ ≤ (2 * #(cycleBucket n k)) * k.factorial := Nat.mul_le_mul_right _ h1
      _ = 2 * (#(cycleBucket n k) * k.factorial) := by ring
      _ ≤ 2 * (2 ^ k * #(cycleBucket n 0)) := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = 2 ^ (k + 1) * #(cycleBucket n 0) := by rw [pow_succ']; ring

private lemma configProb_avoidsCycle_ge {n : ℕ} [NeZero n] (hn : 100 ≤ n) (heven : Even n) :
    let _ : DecidablePred (AvoidsCycle (n := n)) := Classical.decPred _
    1 / 10 ≤ configProb (unitDeg n) AvoidsCycle := by
  classical
  have hne : Nonempty (Configuration (unitDeg n)) :=
    Configuration.nonempty_of_even (by rw [unitDeg_sum]; exact heven)
  have h9_sum : ∑ k ∈ Finset.range 10, #(cycleBucket n k) ≤ 8 * #(cycleBucket n 0) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos 9)
    have hterm : ∀ k ∈ Finset.range 10,
        Nat.factorial 9 * #(cycleBucket n k) ≤
          (Nat.factorial 9 / k.factorial) * (2 ^ k * #(cycleBucket n 0)) := fun k hk ↦ by
      have hk9 : k ≤ 9 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc Nat.factorial 9 * #(cycleBucket n k)
          = (Nat.factorial 9 / k.factorial * k.factorial) * #(cycleBucket n k) := by
            rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk9)]
        _ = (Nat.factorial 9 / k.factorial) * (#(cycleBucket n k) * k.factorial) := by ring
        _ ≤ (Nat.factorial 9 / k.factorial) * (2 ^ k * #(cycleBucket n 0)) :=
            Nat.mul_le_mul_left _ (card_cycleBucket_mul_factorial_le hn k hk9)
    have hcoeff : ∑ k ∈ Finset.range 10, (Nat.factorial 9 / k.factorial) * 2 ^ k ≤
        8 * Nat.factorial 9 := by decide
    calc Nat.factorial 9 * ∑ k ∈ Finset.range 10, #(cycleBucket n k)
        = ∑ k ∈ Finset.range 10, Nat.factorial 9 * #(cycleBucket n k) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range 10,
            (Nat.factorial 9 / k.factorial) * (2 ^ k * #(cycleBucket n 0)) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range 10, (Nat.factorial 9 / k.factorial) * 2 ^ k) *
            #(cycleBucket n 0) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (8 * Nat.factorial 9) * #(cycleBucket n 0) := Nat.mul_le_mul_right _ hcoeff
      _ = Nat.factorial 9 * (8 * #(cycleBucket n 0)) := by ring
  have hle9_card : #(Finset.univ.filter fun C : Configuration (unitDeg n) ↦
      cycleEdgeCount C ≤ 9) ≤ ∑ k ∈ Finset.range 10, #(cycleBucket n k) := by
    have hsub : Finset.univ.filter (fun C : Configuration (unitDeg n) ↦ cycleEdgeCount C ≤ 9) ⊆
        (Finset.range 10).biUnion (cycleBucket n) := fun C hC ↦ by
      rw [Finset.mem_filter] at hC
      exact Finset.mem_biUnion.mpr ⟨cycleEdgeCount C, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h0_eq : #(cycleBucket n 0) =
      #(Finset.univ.filter fun C : Configuration (unitDeg n) ↦ AvoidsCycle C) := by
    congr 1; ext C; simp [cycleBucket, avoidsCycle_iff_cycleEdgeCount_eq_zero]
  have hprob_le : configProb (unitDeg n) (fun C ↦ cycleEdgeCount C ≤ 9) ≤
      8 * configProb (unitDeg n) AvoidsCycle := by
    rw [configProb_def, configProb_def, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← h0_eq]; exact_mod_cast hle9_card.trans h9_sum
  have hcompl : configProb (unitDeg n) (fun C ↦ cycleEdgeCount C ≤ 9) =
      1 - configProb (unitDeg n) (fun C ↦ 10 ≤ cycleEdgeCount C) := by
    have hpred : (fun C : Configuration (unitDeg n) ↦ cycleEdgeCount C ≤ 9) =
        fun C ↦ ¬ (10 ≤ cycleEdgeCount C) := by ext C; omega
    simpa only [hpred] using configProb_compl (unitDeg n) (fun C ↦ 10 ≤ cycleEdgeCount C) hne
  have htail := configProb_ten_le_cycleEdgeCount_le hn heven
  linarith only [hprob_le, hcompl, htail]

end CycleAvoidanceProbability

/-! ### 3. Cycle Cut Counting and Tangent KL Rate Inequality -/

section CycleCutsAndEntropy

private def boundaryFlipFinset {n : ℕ} [NeZero n] (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ decide (v ∈ S) ≠ decide (v + 1 ∈ S)

private lemma two_ne_zero_of_succ_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a b : Fin n}
    (h1 : a + 1 = b) (h2 : b + 1 = a) : False :=
  two_ne_zero_fin hn (add_left_cancel (a := b) (by
    calc b + (2 : Fin n) = b + 1 + 1 := add_two_eq_add_one_add_one b
      _ = a + 1 := by rw [h2]
      _ = b + 0 := by rw [h1, add_zero]))

private lemma simpleCutCount_cycleGraph_eq_card_boundaryFlipFinset {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (S : Finset (Fin n)) :
    simpleCutCount (cycleGraph n) S = #(boundaryFlipFinset S) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  let fwd := Finset.univ.filter fun v : Fin (m + 2) ↦ v ∈ S ∧ v + 1 ∉ S
  let bwd := Finset.univ.filter fun v : Fin (m + 2) ↦ v ∉ S ∧ v + 1 ∈ S
  have hdisj : Disjoint fwd bwd := Finset.disjoint_left.mpr fun v h1 h2 ↦
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hunion : boundaryFlipFinset S = fwd ∪ bwd := by
    ext v; simp only [boundaryFlipFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, fwd, bwd]
    by_cases hv : v ∈ S <;> by_cases hv1 : v + 1 ∈ S <;> simp [hv, hv1]
  rw [hunion, Finset.card_union_of_disjoint hdisj, simpleCutCount, ← Finset.card_disjSum fwd bwd]
  symm
  refine Finset.card_bij (fun x _ ↦ Sum.elim (fun v ↦ (v, v + 1)) (fun v ↦ (v + 1, v)) x)
    ?_ ?_ ?_
  · rintro (v | v) hv
    · rw [Finset.inl_mem_disjSum, Finset.mem_filter] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv.2.1, Finset.mem_compl.mpr hv.2.2⟩,
        ?_⟩
      change (cycleGraph (m + 2)).Adj v (v + 1)
      rw [cycleGraph_adj]; right; rw [add_comm v 1, add_sub_cancel_right]
    · rw [Finset.inr_mem_disjSum, Finset.mem_filter] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv.2.2, Finset.mem_compl.mpr hv.2.1⟩,
        ?_⟩
      change (cycleGraph (m + 2)).Adj (v + 1) v
      rw [cycleGraph_adj]; left; rw [add_comm v 1, add_sub_cancel_right]
  · rintro (a | a) _ (b | b) _ hEq
    · exact congrArg Sum.inl (Prod.mk.inj hEq).1
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hEq; exact absurd (two_ne_zero_of_succ_eq hn h2 h1.symm) id
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hEq; exact absurd (two_ne_zero_of_succ_eq hn h1 h2.symm) id
    · exact congrArg Sum.inr (Prod.mk.inj hEq).2
  · rintro ⟨u, w⟩ huw
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at huw
    obtain ⟨⟨hu, hw⟩, hadj⟩ := huw
    have hmem : w ∈ (cycleGraph (m + 2)).neighborSet u := hadj
    rw [cycleGraph_neighborSet] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨Sum.inr (u - 1), Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hw, by simpa using hu⟩), by simp⟩
    · exact ⟨Sum.inl u, Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu, hw⟩), rfl⟩

private lemma exists_mem_notMem_succ {n : ℕ} [NeZero n] {S : Finset (Fin n)}
    (hS1 : 1 ≤ #S) (hSn : #S < n) : ∃ v : Fin n, v ∈ S ∧ v + 1 ∉ S := by
  by_contra hno; push Not at hno
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hS1
  have hstep : ∀ k : ℕ, v₀ + Fin.ofNat n k ∈ S := fun k ↦ by
    induction k with
    | zero => simpa using hv₀
    | succ k ih =>
      have h1 : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
        ext; change (k + 1) % n = (k % n + 1 % n) % n; simp only [Nat.add_mod_mod, Nat.mod_add_mod]
      rw [h1, ← add_assoc]; exact hno _ ih
  have huniv : S = Finset.univ := by
    ext w; simp only [Finset.mem_univ, iff_true]
    have hfin : Fin.ofNat n (w - v₀).val = w - v₀ := by
      ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (w - v₀).isLt]
    simpa only [hfin, add_sub_cancel] using hstep (w - v₀).val
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hSn; omega

private lemma two_le_simpleCutCount_cycleGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {S : Finset (Fin n)} (hS1 : 1 ≤ #S) (hSn : #S < n) :
    2 ≤ simpleCutCount (cycleGraph n) S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  obtain ⟨v₁, hv₁S, hv₁c⟩ := exists_mem_notMem_succ hS1 hSn
  have hSc1 : 1 ≤ #Sᶜ := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have hScn : #Sᶜ < m + 2 := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨v₂, hv₂c, hv₂S⟩ := exists_mem_notMem_succ hSc1 hScn
  rw [Finset.mem_compl] at hv₂c hv₂S; push Not at hv₂S
  have hne : (v₁, v₁ + 1) ≠ (v₂ + 1, v₂) := fun h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact two_ne_zero_of_succ_eq hn h2 h1.symm
  have hmem1 : (v₁, v₁ + 1) ∈ (S ×ˢ Sᶜ).filter fun p ↦ (cycleGraph (m + 2)).Adj p.1 p.2 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁S, Finset.mem_compl.mpr hv₁c⟩, ?_⟩
    rw [cycleGraph_adj]; right; rw [add_comm v₁ 1, add_sub_cancel_right]
  have hmem2 : (v₂ + 1, v₂) ∈ (S ×ˢ Sᶜ).filter fun p ↦ (cycleGraph (m + 2)).Adj p.1 p.2 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₂S, Finset.mem_compl.mpr hv₂c⟩, ?_⟩
    rw [cycleGraph_adj]; left; rw [add_comm v₂ 1, add_sub_cancel_right]
  rw [simpleCutCount]
  exact Finset.one_lt_card.mpr ⟨_, hmem1, _, hmem2, hne⟩

private lemma card_filter_simpleCutCount_cycleGraph_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) (c : ℕ) :
    #(Finset.univ.filter fun S : Finset (Fin n) ↦ simpleCutCount (cycleGraph n) S = c) ≤
      2 * n.choose c := by
  let tgt := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin n)).powersetCard c
  have htgt_card : #tgt = 2 * n.choose c := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [← htgt_card]
  refine Finset.card_le_card_of_injOn (fun S ↦ (decide ((0 : Fin n) ∈ S), boundaryFlipFinset S))
    ?_ ?_
  · intro S hS; have hc := (Finset.mem_filter.mp hS).2
    rw [simpleCutCount_cycleGraph_eq_card_boundaryFlipFinset hn] at hc
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩⟩)
  · intro S₁ _ S₂ _ hEq; obtain ⟨h0, hflip⟩ := Prod.mk.inj hEq
    have h0_iff : (0 : Fin n) ∈ S₁ ↔ (0 : Fin n) ∈ S₂ := by simpa only [decide_eq_decide] using h0
    have hflip_iff : ∀ v : Fin n, (v ∈ S₁ ↔ v + 1 ∈ S₁) ↔ (v ∈ S₂ ↔ v + 1 ∈ S₂) := fun v ↦ by
      have hv := Finset.ext_iff.mp hflip v
      simp only [boundaryFlipFinset, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        decide_eq_decide] at hv
      tauto
    have hmem_nat : ∀ k : ℕ, ∀ hk : k < n,
        (⟨k, hk⟩ : Fin n) ∈ S₁ ↔ (⟨k, hk⟩ : Fin n) ∈ S₂ := fun k ↦ by
      induction k with
      | zero => intro _; exact h0_iff
      | succ k ih =>
        intro hk; have hk' : k < n := by omega
        have hstep := hflip_iff ⟨k, hk'⟩
        have hsucc : (⟨k, hk'⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
          ext; change (k + 1 % n) % n = k + 1
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hk]
        rw [hsucc] at hstep; have hih := ih hk'; tauto
    ext v; exact hmem_nat v.val v.isLt

private lemma neg_one_sub_mul_log_one_sub_le {t : ℝ} (ht1 : t < 1) :
    -(1 - t) * Real.log (1 - t) ≤ t := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht1
  have hmul := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h1) h1.le
  have hEq : (1 - t) * (1 - (1 - t)⁻¹) = -t := by field_simp; ring
  linarith only [hmul, hEq]

private lemma neg_mul_log_le_tangent {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 < t₀) :
    -(t * Real.log t) ≤ t₀ + (-1 - Real.log t₀) * t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [ht₀.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos ht₀ ht_pos)
    rw [Real.log_div ht₀.ne' ht_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
    have hdiv : t * (t₀ / t - 1) = t₀ - t := by field_simp
    linarith only [hmul, hdiv]

private lemma cutRateExponent_add_binaryEntropy_le {x α δ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hsum : α + δ ≤ 3 / 20) :
    cutRateExponent x α + binaryEntropy (δ * x) ≤ -(1 / 30 : ℝ) * binaryEntropy x := by
  have h1mx : 0 < 1 - x := by linarith only [hx1]
  have hα1 : α ≤ 3 / 20 := by linarith only [hδ0, hsum]
  have h1mα : 0 < 1 - α := by linarith only [hα1]
  have h1m1αx : 0 < 1 - (1 + α) * x := by nlinarith only [hx0, hx1, hα1]
  have hδx_lt : δ * x < 1 := by nlinarith only [hx0, hx1, hα0, hsum]
  have hF : 2 * cutRateExponent x α + binaryEntropy x =
      -(α * x * Real.log x) + x * (-(2 * α * Real.log α) - (1 - α) * Real.log (1 - α)) +
        (-(1 - (1 + α) * x) * Real.log (1 - (1 + α) * x) - (-(1 - x) * Real.log (1 - x))) := by
    rw [cutRateExponent_def, binaryEntropy_def]
    have hlog1 : α * x * Real.log (α * x) = α * x * Real.log α + α * x * Real.log x := by
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · simp
      · rw [Real.log_mul hα_pos.ne' hx0.ne']; ring
    have hlog2 : (1 - α) * x * Real.log ((1 - α) * x) =
        (1 - α) * x * Real.log (1 - α) + (1 - α) * x * Real.log x := by
      rw [Real.log_mul h1mα.ne' hx0.ne']; ring
    linarith only [hlog1, hlog2]
  have hconc : -(1 - (1 + α) * x) * Real.log (1 - (1 + α) * x) -
      (-(1 - x) * Real.log (1 - x)) ≤ α * x := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1mx h1m1αx)
    rw [Real.log_div h1mx.ne' h1m1αx.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog h1m1αx.le
    have hdiv : (1 - (1 + α) * x) * ((1 - x) / (1 - (1 + α) * x) - 1) = α * x := by
      field_simp; ring
    have hnonpos : α * x * Real.log (1 - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos h1mx.le (by linarith only [hx0]))
    linarith only [hmul, hdiv, hnonpos]
  have h1mα_le : -(1 - α) * Real.log (1 - α) ≤ α :=
    neg_one_sub_mul_log_one_sub_le (by linarith only [hα1] : α < 1)
  have h2F_le : 2 * cutRateExponent x α + binaryEntropy x ≤
      α * (-(x * Real.log x)) + x * (2 * α - 2 * α * Real.log α) := by
    have hx_neg : x * (-(2 * α * Real.log α) - (1 - α) * Real.log (1 - α)) ≤
        x * (-(2 * α * Real.log α) + α) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1mα_le]) hx0.le
    linarith only [hF, hconc, hx_neg]
  have hHδ : binaryEntropy (δ * x) ≤ -(δ * x * Real.log δ) - δ * x * Real.log x + δ * x := by
    rw [binaryEntropy_def]
    have hlog_δx : δ * x * Real.log (δ * x) = δ * x * Real.log δ + δ * x * Real.log x := by
      rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
      · simp
      · rw [Real.log_mul hδ_pos.ne' hx0.ne']; ring
    linarith only [hlog_δx, neg_one_sub_mul_log_one_sub_le hδx_lt]
  have ha_tan : -(α * Real.log α) ≤ 1 / 16 + (4 * Real.log 2 - 1) * α := by
    have h := neg_mul_log_le_tangent hα0 (by norm_num : (0 : ℝ) < 1 / 16)
    have hlog : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      ring
    rw [hlog] at h; linarith only [h]
  have hd_tan : -(δ * Real.log δ) ≤ 3 / 32 + (5 * Real.log 2 - Real.log 3 - 1) * δ := by
    have h := neg_mul_log_le_tangent hδ0 (by norm_num : (0 : ℝ) < 3 / 32)
    have hlog : Real.log (3 / 32 : ℝ) = Real.log 3 - 5 * Real.log 2 := by
      rw [show (3 / 32 : ℝ) = (3 : ℝ) / (2 : ℝ) ^ (5 : ℕ) by norm_num,
        Real.log_div (by norm_num) (by positivity), Real.log_pow]
      ring
    rw [hlog] at h; linarith only [h]
  have hcomb1 : 2 * (cutRateExponent x α + binaryEntropy (δ * x)) + binaryEntropy x ≤
      (α + 2 * δ) * (-(x * Real.log x)) +
        x * (5 / 16 + (8 * Real.log 2) * α + (10 * Real.log 2 - 2 * Real.log 3) * δ) := by
    have hlin : 2 * α - 2 * α * Real.log α + 2 * δ - 2 * δ * Real.log δ ≤
        5 / 16 + (8 * Real.log 2) * α + (10 * Real.log 2 - 2 * Real.log 3) * δ := by
      linarith only [ha_tan, hd_tan]
    have hxlin := mul_le_mul_of_nonneg_left hlin hx0.le
    linarith only [h2F_le, hHδ, hxlin]
  have hxlogx : -(x * Real.log x) ≤ binaryEntropy x - x / 2 := by
    rw [binaryEntropy_def]
    have hlog1x : Real.log (1 - x) ≤ -x := by
      linarith only [Real.log_le_sub_one_of_pos h1mx]
    have hmul : (1 - x) * Real.log (1 - x) ≤ -x / 2 := by
      calc (1 - x) * Real.log (1 - x) ≤ (1 - x) * (-x) :=
            mul_le_mul_of_nonneg_left hlog1x h1mx.le
        _ ≤ (1 / 2 : ℝ) * (-x) :=
            mul_le_mul_of_nonpos_right (by linarith only [hx1]) (by linarith only [hx0])
        _ = -x / 2 := by ring
    linarith only [hmul]
  let Cx : ℝ :=
    5 / 16 + (8 * Real.log 2 - 1 / 2) * α + (10 * Real.log 2 - 2 * Real.log 3 - 1) * δ
  have hCx_pos1 : 0 ≤ 8 * Real.log 2 - 1 / 2 := by linarith only [Real.log_two_gt_d9]
  have hCx_pos2 : 0 ≤ 10 * Real.log 2 - 2 * Real.log 3 - 1 := by
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hCx_nonneg : 0 ≤ Cx := by dsimp only [Cx]; nlinarith only [hα0, hδ0, hCx_pos1, hCx_pos2]
  have hcomb2 : 2 * (cutRateExponent x α + binaryEntropy (δ * x)) + binaryEntropy x ≤
      (α + 2 * δ) * binaryEntropy x + x * Cx := by
    have h1 := mul_le_mul_of_nonneg_left hxlogx (by linarith only [hα0, hδ0] : 0 ≤ α + 2 * δ)
    have heq : (α + 2 * δ) * (binaryEntropy x - x / 2) +
        x * (5 / 16 + (8 * Real.log 2) * α + (10 * Real.log 2 - 2 * Real.log 3) * δ) =
        (α + 2 * δ) * binaryEntropy x + x * Cx := by dsimp only [Cx]; ring
    linarith only [hcomb1, h1, heq]
  have hxH : (2 * Real.log 2) * x ≤ binaryEntropy x :=
    two_mul_log_two_mul_le_binaryEntropy hx0.le hx1
  have hlog2_pos : 0 < 2 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hH_nonneg : 0 ≤ binaryEntropy x := binaryEntropy_nonneg hx0.le (by linarith only [hx1])
  have hmul2log2 : (2 * Real.log 2) *
      (2 * (cutRateExponent x α + binaryEntropy (δ * x)) + binaryEntropy x) ≤
      (2 * Real.log 2) * ((14 / 15 : ℝ) * binaryEntropy x) := by
    have hstep1 : (2 * Real.log 2) * ((α + 2 * δ) * binaryEntropy x + x * Cx) ≤
        ((2 * Real.log 2) * (α + 2 * δ) + Cx) * binaryEntropy x := by
      have hxc := mul_le_mul_of_nonneg_right hxH hCx_nonneg
      linarith only [hxc, show (2 * Real.log 2) * ((α + 2 * δ) * binaryEntropy x + x * Cx) =
        (2 * Real.log 2) * (α + 2 * δ) * binaryEntropy x + ((2 * Real.log 2) * x) * Cx by ring]
    have hcoeff_le : (2 * Real.log 2) * (α + 2 * δ) + Cx ≤ (2 * Real.log 2) * (14 / 15) := by
      have heq : (2 * Real.log 2) * (α + 2 * δ) + Cx =
          5 / 16 + (10 * Real.log 2 - 1 / 2) * α + (14 * Real.log 2 - 2 * Real.log 3 - 1) * δ := by
        dsimp only [Cx]; ring
      have hαδ_cmp : 10 * Real.log 2 - 1 / 2 ≤ 14 * Real.log 2 - 2 * Real.log 3 - 1 := by
        linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
      have hδ_nonneg : 0 ≤ 14 * Real.log 2 - 2 * Real.log 3 - 1 := by
        linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
      have hlin1 : 5 / 16 + (10 * Real.log 2 - 1 / 2) * α +
          (14 * Real.log 2 - 2 * Real.log 3 - 1) * δ ≤
          5 / 16 + (14 * Real.log 2 - 2 * Real.log 3 - 1) * (α + δ) := by
        nlinarith only [hα0, hαδ_cmp]
      have hlin2 : 5 / 16 + (14 * Real.log 2 - 2 * Real.log 3 - 1) * (α + δ) ≤
          5 / 16 + (14 * Real.log 2 - 2 * Real.log 3 - 1) * (3 / 20) := by
        nlinarith only [hsum, hδ_nonneg]
      have hnum : 5 / 16 + (14 * Real.log 2 - 2 * Real.log 3 - 1) * (3 / 20) ≤
          (2 * Real.log 2) * (14 / 15) := by
        linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]
      linarith only [heq, hlin1, hlin2, hnum]
    have hstep2 := mul_le_mul_of_nonneg_right hcoeff_le hH_nonneg
    have hstep0 := mul_le_mul_of_nonneg_left hcomb2 hlog2_pos.le
    linarith only [hstep0, hstep1, hstep2]
  have hfinal : 2 * (cutRateExponent x α + binaryEntropy (δ * x)) + binaryEntropy x ≤
      (14 / 15 : ℝ) * binaryEntropy x :=
    le_of_mul_le_mul_left hmul2log2 hlog2_pos
  linarith only [hfinal]

end CycleCutsAndEntropy

/-! ### 4. Union Bound and Bollobás's Existence Theorem -/

section UnionBoundAndExistence

private def BadExpander {n : ℕ} [NeZero n] (C : Configuration (unitDeg n)) : Prop :=
  AvoidsCycle C ∧ ¬ (cyclePlusConfig C).IsEdgeExpander (3 / 20)

private lemma badExpander_imp_exists_cut {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {C : Configuration (unitDeg n)} (hbad : BadExpander C) :
    ∃ s ∈ Finset.Icc 14 (n / 2), ∃ c ∈ Finset.Icc 2 (3 * s / 20),
      ∃ r ∈ Finset.Icc 0 (3 * s / 20 - c),
        ∃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦
          #S = s ∧ simpleCutCount (cycleGraph n) S = c), cutStubCount C S = r := by
  obtain ⟨havoid, hnotexp⟩ := hbad
  rw [isEdgeExpander_iff] at hnotexp
  push Not at hnotexp
  obtain ⟨S, hS1, hS2, hlt⟩ := hnotexp
  rw [Fintype.card_fin] at hS2
  have hsplit := card_edgeBoundaryFinset_cyclePlusConfig havoid S
  set s := #S; set c := simpleCutCount (cycleGraph n) S; set r := cutStubCount C S
  have hc_ge : 2 ≤ c := two_le_simpleCutCount_cycleGraph (by omega) hS1 (by omega)
  have hlt_nat : 20 * (c + r) < 3 * s := by
    have hlt' : ((c + r : ℕ) : ℝ) < (3 / 20 : ℝ) * (s : ℝ) := by
      simpa [hsplit, Nat.cast_add] using hlt
    exact_mod_cast (by linarith only [hlt'] : (20 : ℝ) * ((c + r : ℕ) : ℝ) < 3 * (s : ℝ))
  have hs_ge : 14 ≤ s := by omega
  have hcr_le : c + r ≤ 3 * s / 20 := (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr (by omega)
  exact ⟨s, Finset.mem_Icc.mpr ⟨hs_ge, by omega⟩, c, Finset.mem_Icc.mpr ⟨hc_ge, by omega⟩,
    r, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, S,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩

private lemma configProb_badExpander_sum_le {n : ℕ} [NeZero n] (hn : 100 ≤ n)
    (heven : Even n) :
    let _ : DecidablePred (BadExpander (n := n)) := Classical.decPred _
    configProb (unitDeg n) BadExpander ≤
      ∑ s ∈ Finset.Icc 14 (n / 2), 6 * (s : ℝ) ^ 3 *
        Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ))) := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hm_eq : degreeSequenceSum (unitDeg n) = 2 * m := by rw [unitDeg_sum]; omega
  let Sset (s c : ℕ) : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) ↦ #S = s ∧ simpleCutCount (cycleGraph n) S = c
  have hmono : configProb (unitDeg n) BadExpander ≤
      configProb (unitDeg n) (fun C ↦ ∃ s ∈ Finset.Icc 14 (n / 2),
        ∃ c ∈ Finset.Icc 2 (3 * s / 20), ∃ r ∈ Finset.Icc 0 (3 * s / 20 - c),
          ∃ S ∈ Sset s c, cutStubCount C S = r) := by
    have hmono' := configProb_mono (d := unitDeg n) (P := BadExpander)
      (Q := fun C ↦ ∃ s ∈ Finset.Icc 14 (n / 2), ∃ c ∈ Finset.Icc 2 (3 * s / 20),
        ∃ r ∈ Finset.Icc 0 (3 * s / 20 - c), ∃ S ∈ Sset s c, cutStubCount C S = r)
      fun _ hC ↦ badExpander_imp_exists_cut (by omega) hC
    convert hmono'
  have hbi1 := configProb_biUnion_le (Finset.Icc 14 (n / 2)) (unitDeg n)
    (fun s C ↦ ∃ c ∈ Finset.Icc 2 (3 * s / 20),
      ∃ r ∈ Finset.Icc 0 (3 * s / 20 - c), ∃ S ∈ Sset s c, cutStubCount C S = r)
  have hmono1 : configProb (unitDeg n) BadExpander ≤
      ∑ s ∈ Finset.Icc 14 (n / 2), configProb (unitDeg n) (fun C ↦
        ∃ c ∈ Finset.Icc 2 (3 * s / 20), ∃ r ∈ Finset.Icc 0 (3 * s / 20 - c),
          ∃ S ∈ Sset s c, cutStubCount C S = r) :=
    hmono.trans (by convert hbi1)
  refine hmono1.trans (Finset.sum_le_sum fun s hs ↦ ?_)
  obtain ⟨hs14, hsn⟩ := Finset.mem_Icc.mp hs
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbi2 := configProb_biUnion_le (Finset.Icc 2 (3 * s / 20)) (unitDeg n)
    (fun c C ↦ ∃ r ∈ Finset.Icc 0 (3 * s / 20 - c), ∃ S ∈ Sset s c, cutStubCount C S = r)
  have hsub1 : configProb (unitDeg n) (fun C ↦ ∃ c ∈ Finset.Icc 2 (3 * s / 20),
      ∃ r ∈ Finset.Icc 0 (3 * s / 20 - c), ∃ S ∈ Sset s c, cutStubCount C S = r) ≤
      ∑ c ∈ Finset.Icc 2 (3 * s / 20), ∑ r ∈ Finset.Icc 0 (3 * s / 20 - c),
        ∑ S ∈ Sset s c, configProb (unitDeg n) (fun C ↦ cutStubCount C S = r) := by
    refine (by convert hbi2 : _ ≤ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    have hbi3 := configProb_biUnion_le (Finset.Icc 0 (3 * s / 20 - c)) (unitDeg n)
      (fun r C ↦ ∃ S ∈ Sset s c, cutStubCount C S = r)
    refine (by convert hbi3 : _ ≤ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    convert configProb_biUnion_le (Sset s c) (unitDeg n) (fun S C ↦ cutStubCount C S = r)
  refine hsub1.trans ?_
  have hinner : ∀ c ∈ Finset.Icc 2 (3 * s / 20), ∀ r ∈ Finset.Icc 0 (3 * s / 20 - c),
      ∑ S ∈ Sset s c, configProb (unitDeg n) (fun C ↦ cutStubCount C S = r) ≤
        6 * Real.sqrt (s : ℝ) *
          Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ))) := by
    intro c hc r hr
    obtain ⟨_, hcs⟩ := Finset.mem_Icc.mp hc; obtain ⟨_, hrs⟩ := Finset.mem_Icc.mp hr
    have hterm : ∀ S ∈ Sset s c,
        configProb (unitDeg n) (fun C ↦ cutStubCount C S = r) ≤
          3 * Real.sqrt (s : ℝ) * Real.exp ((n : ℝ) *
            cutRateExponent ((s : ℝ) / (n : ℝ)) ((r : ℝ) / (s : ℝ))) := fun S hS ↦ by
      have hScard : #S = s := (Finset.mem_filter.mp hS).2.1
      have hvol : stubVolume (unitDeg n) S = s := by rw [stubVolume_unitDeg, hScard]
      have hcut := configProb_cutStubCount_eq_le hm_eq S (by rw [hvol]; omega)
        (by rw [unitDeg_sum, hvol]; omega) (r := r) (by rw [hvol]; omega)
      simpa only [unitDeg_sum, hvol] using hcut
    have hS_cnt : (#(Sset s c) : ℝ) ≤ 2 * (n.choose c : ℝ) := by
      have hsub : Sset s c ⊆ Finset.univ.filter fun S : Finset (Fin n) ↦
          simpleCutCount (cycleGraph n) S = c := fun S hS ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans
        (card_filter_simpleCutCount_cycleGraph_le (by omega) c)
    have hchoose := choose_le_exp_binaryEntropy (by omega : 1 ≤ n) (by omega : c ≤ n)
    have hkl : cutRateExponent ((s : ℝ) / (n : ℝ)) ((r : ℝ) / (s : ℝ)) +
        binaryEntropy ((c : ℝ) / (n : ℝ)) ≤
        -(1 / 30 : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)) := by
      have hx1 : (s : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos two_pos]; exact_mod_cast (by omega : s * 2 ≤ 1 * n)
      have hsum_ad : (r : ℝ) / (s : ℝ) + (c : ℝ) / (s : ℝ) ≤ 3 / 20 := by
        rw [← add_div, div_le_iff₀ hs_pos]
        have h20 : (20 : ℝ) * ((r + c : ℕ) : ℝ) ≤ 3 * (s : ℝ) := by
          exact_mod_cast (by omega : 20 * (r + c) ≤ 3 * s)
        push_cast at h20; linarith only [h20]
      have hδx : (c : ℝ) / (s : ℝ) * ((s : ℝ) / (n : ℝ)) = (c : ℝ) / (n : ℝ) := by
        field_simp [hs_pos.ne']
      simpa only [hδx] using cutRateExponent_add_binaryEntropy_le (div_pos hs_pos hn_pos) hx1
        (by positivity) (by positivity) hsum_ad
    have hmul_kl : (n : ℝ) * (cutRateExponent ((s : ℝ) / (n : ℝ)) ((r : ℝ) / (s : ℝ)) +
        binaryEntropy ((c : ℝ) / (n : ℝ))) ≤
        -(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hkl hn_pos.le; linarith only [hm]
    calc ∑ S ∈ Sset s c, configProb (unitDeg n) (fun C ↦ cutStubCount C S = r)
        ≤ (#(Sset s c) : ℝ) * (3 * Real.sqrt (s : ℝ) * Real.exp ((n : ℝ) *
            cutRateExponent ((s : ℝ) / (n : ℝ)) ((r : ℝ) / (s : ℝ)))) :=
          (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (2 * Real.exp ((n : ℝ) * binaryEntropy ((c : ℝ) / (n : ℝ)))) *
            (3 * Real.sqrt (s : ℝ) * Real.exp ((n : ℝ) *
              cutRateExponent ((s : ℝ) / (n : ℝ)) ((r : ℝ) / (s : ℝ)))) := by
          gcongr; exact hS_cnt.trans (mul_le_mul_of_nonneg_left hchoose (by norm_num))
      _ = 6 * Real.sqrt (s : ℝ) * Real.exp ((n : ℝ) *
            (cutRateExponent ((s : ℝ) / (n : ℝ)) ((r : ℝ) / (s : ℝ)) +
              binaryEntropy ((c : ℝ) / (n : ℝ)))) := by rw [mul_add, Real.exp_add]; ring
      _ ≤ 6 * Real.sqrt (s : ℝ) *
            Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ))) := by gcongr
  have houter : ∑ c ∈ Finset.Icc 2 (3 * s / 20), ∑ r ∈ Finset.Icc 0 (3 * s / 20 - c),
      ∑ S ∈ Sset s c, configProb (unitDeg n) (fun C ↦ cutStubCount C S = r) ≤
      (#(Finset.Icc 2 (3 * s / 20)) : ℝ) * (s : ℝ) * (6 * Real.sqrt (s : ℝ) *
        Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)))) := by
    have hr_step : ∀ c ∈ Finset.Icc 2 (3 * s / 20),
        ∑ r ∈ Finset.Icc 0 (3 * s / 20 - c), ∑ S ∈ Sset s c,
          configProb (unitDeg n) (fun C ↦ cutStubCount C S = r) ≤
          (s : ℝ) * (6 * Real.sqrt (s : ℝ) *
            Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)))) := by
      intro c hc
      have hcard_r : (#(Finset.Icc 0 (3 * s / 20 - c)) : ℝ) ≤ s := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : 3 * s / 20 - c + 1 - 0 ≤ s)
      calc ∑ r ∈ Finset.Icc 0 (3 * s / 20 - c), ∑ S ∈ Sset s c,
              configProb (unitDeg n) (fun C ↦ cutStubCount C S = r)
          ≤ (#(Finset.Icc 0 (3 * s / 20 - c)) : ℝ) * (6 * Real.sqrt (s : ℝ) *
              Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)))) :=
            (Finset.sum_le_sum (hinner c hc)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (s : ℝ) * _ := mul_le_mul_of_nonneg_right hcard_r (by positivity)
    exact (Finset.sum_le_sum hr_step).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  refine houter.trans ?_
  have hc_cnt : (#(Finset.Icc 2 (3 * s / 20)) : ℝ) ≤ s := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : 3 * s / 20 + 1 - 2 ≤ s)
  have hs1_r : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hsqrt_le : Real.sqrt (s : ℝ) ≤ s :=
    (Real.sqrt_le_sqrt (by nlinarith only [hs1_r] : (s : ℝ) ≤ (s : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq hs_pos.le)
  calc (#(Finset.Icc 2 (3 * s / 20)) : ℝ) * (s : ℝ) * (6 * Real.sqrt (s : ℝ) *
          Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ))))
      ≤ (s : ℝ) * (s : ℝ) * (6 * (s : ℝ) *
          Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)))) := by gcongr
    _ = 6 * (s : ℝ) ^ 3 *
          Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ))) := by ring

private lemma n_mul_binaryEntropy_ge_of_sq_le {n s : ℕ} (hs1 : 1 ≤ s) (hsq : s ^ 2 ≤ n) :
    ((s : ℝ) / 2) * Real.log (n : ℝ) ≤
      (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by nlinarith)
  have hsn : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by
    exact_mod_cast (by nlinarith : s ≤ n))
  have hH := neg_mul_log_le_binaryEntropy (by positivity : 0 ≤ (s : ℝ) / (n : ℝ)) hsn
  have hsq_r : (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq
  have hdiv_sq : (n : ℝ) ≤ ((n : ℝ) / (s : ℝ)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hs_pos)]; nlinarith only [hsq_r, hs_pos]
  have hlog : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / (s : ℝ)) := by
    have h2 : Real.log (n : ℝ) ≤ Real.log (((n : ℝ) / (s : ℝ)) ^ 2) :=
      Real.log_le_log hn_pos hdiv_sq
    rw [Real.log_pow] at h2; push_cast at h2; linarith only [h2]
  have hlog_eq : -((s : ℝ) / (n : ℝ) * Real.log ((s : ℝ) / (n : ℝ))) =
      ((s : ℝ) / (n : ℝ)) * Real.log ((n : ℝ) / (s : ℝ)) := by
    rw [Real.log_div hs_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hs_pos.ne']; ring
  calc ((s : ℝ) / 2) * Real.log (n : ℝ)
      = (s : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
    _ ≤ (s : ℝ) * Real.log ((n : ℝ) / (s : ℝ)) := mul_le_mul_of_nonneg_left hlog hs_pos.le
    _ = (n : ℝ) * (((s : ℝ) / (n : ℝ)) * Real.log ((n : ℝ) / (s : ℝ))) := by field_simp
    _ ≤ (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)) := by
        rw [← hlog_eq]; exact mul_le_mul_of_nonneg_left hH hn_pos.le

private lemma configProb_badExpander_lt {n : ℕ} [NeZero n] (hn : 10 ^ 60 ≤ n) (heven : Even n) :
    let _ : DecidablePred (BadExpander (n := n)) := Classical.decPred _
    configProb (unitDeg n) BadExpander < 1 / 10 := by
  classical
  have hn100 : 100 ≤ n := le_trans (by norm_num) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hn_cast : (10 ^ 60 : ℝ) ≤ n := by exact_mod_cast hn
  let term : ℕ → ℝ := fun s ↦ 6 * (s : ℝ) ^ 3 *
    Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)))
  have hterm_nonneg : ∀ s, 0 ≤ term s := fun s ↦ by positivity
  let s1 := Finset.Icc 14 200
  let s2 := Finset.Icc 201 (Nat.sqrt n)
  let s3 := Finset.Icc (Nat.sqrt n + 1) (n / 2)
  have h200_sqrt : 200 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (le_trans (by norm_num) hn)
  have hsplit : Finset.Icc 14 (n / 2) ⊆ s1 ∪ s2 ∪ s3 := fun s hs ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
    simp only [Finset.mem_union, Finset.mem_Icc, s1, s2, s3]; omega
  have hdisj12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun s h1 h2 ↦ by
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  have hdisj123 : Disjoint (s1 ∪ s2) s3 := Finset.disjoint_left.mpr fun s h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_Icc, s1, s2, s3] at h1 h2; omega
  have hsum_split : ∑ s ∈ Finset.Icc 14 (n / 2), term s ≤
      ∑ s ∈ s1, term s + ∑ s ∈ s2, term s + ∑ s ∈ s3, term s := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsplit fun s _ _ ↦ hterm_nonneg s).trans_eq ?_
    rw [Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  have h1 : ∑ s ∈ s1, term s < 1 / 30 := by
    let c12 : ℝ := 10 ^ 12
    have hlog_pow : Real.exp (-(1 / 5 : ℝ) * Real.log (n : ℝ)) ≤ c12⁻¹ := by
      have hpow : c12 ^ (5 : ℕ) ≤ n := by dsimp only [c12]; linarith only [hn_cast]
      have hlog : (5 : ℝ) * Real.log c12 ≤ Real.log (n : ℝ) := by
        calc (5 : ℝ) * Real.log c12 = ((5 : ℕ) : ℝ) * Real.log c12 := by norm_num
          _ = Real.log (c12 ^ (5 : ℕ)) := (Real.log_pow c12 5).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpow
      have hneg : -(1 / 5 : ℝ) * Real.log (n : ℝ) ≤ -Real.log c12 :=
        (mul_le_mul_of_nonpos_left hlog (by norm_num)).trans_eq (by ring)
      exact (Real.exp_le_exp.mpr hneg).trans_eq (by rw [Real.exp_neg, Real.exp_log (by positivity)])
    have hterm1 : ∀ s ∈ s1, term s ≤ 6 * (200 : ℝ) ^ 3 * c12⁻¹ := fun s hs ↦ by
      obtain ⟨hs14, hs200⟩ := Finset.mem_Icc.mp hs
      have hsq : s ^ 2 ≤ n := le_trans (Nat.pow_le_pow_left hs200 2) (le_trans (by norm_num) hn)
      have hEnt := n_mul_binaryEntropy_ge_of_sq_le (by omega) hsq
      have hs_r : (14 : ℝ) ≤ s := Nat.cast_le.mpr hs14
      have hs200_r : (s : ℝ) ≤ 200 := Nat.cast_le.mpr hs200
      have hexp_le : -(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)) ≤
          -(1 / 5 : ℝ) * Real.log (n : ℝ) := by
        have h1' : (1 / 5 : ℝ) * Real.log (n : ℝ) ≤ ((s : ℝ) / 60) * Real.log (n : ℝ) := by
          nlinarith only [hs_r, hlog_nonneg]
        linarith only [hEnt, h1']
      calc term s ≤ 6 * (200 : ℝ) ^ 3 * Real.exp (-(1 / 5 : ℝ) * Real.log (n : ℝ)) := by
            dsimp only [term]; gcongr
        _ ≤ 6 * (200 : ℝ) ^ 3 * c12⁻¹ := mul_le_mul_of_nonneg_left hlog_pow (by norm_num)
    have hcnt : (#s1 : ℝ) ≤ 200 := by rw [Nat.card_Icc]; norm_num
    calc ∑ s ∈ s1, term s ≤ (#s1 : ℝ) * (6 * (200 : ℝ) ^ 3 * c12⁻¹) :=
          (Finset.sum_le_sum hterm1).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ 200 * (6 * (200 : ℝ) ^ 3 * c12⁻¹) := by gcongr
      _ < 1 / 30 := by dsimp only [c12]; norm_num
  have h2 : ∑ s ∈ s2, term s < 1 / 30 := by
    have hterm2 : ∀ s ∈ s2,
        term s ≤ 6 * (Nat.sqrt n : ℝ) ^ 3 * Real.exp (-(67 / 20 : ℝ) * Real.log (n : ℝ)) := by
      intro s hs; obtain ⟨hs201, hs_sq⟩ := Finset.mem_Icc.mp hs
      have hsq : s ^ 2 ≤ n := (Nat.pow_le_pow_left hs_sq 2).trans (by
        simpa [sq] using Nat.sqrt_le n)
      have hEnt := n_mul_binaryEntropy_ge_of_sq_le (by omega) hsq
      have hs_r : (201 : ℝ) ≤ s := Nat.cast_le.mpr hs201
      have hsq_r : (s : ℝ) ≤ Nat.sqrt n := Nat.cast_le.mpr hs_sq
      have hexp_le : -(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)) ≤
          -(67 / 20 : ℝ) * Real.log (n : ℝ) := by
        have h1' : (67 / 20 : ℝ) * Real.log (n : ℝ) ≤ ((s : ℝ) / 60) * Real.log (n : ℝ) := by
          nlinarith only [hs_r, hlog_nonneg]
        linarith only [hEnt, h1']
      dsimp only [term]; gcongr
    have hcnt2 : (#s2 : ℝ) ≤ Nat.sqrt n := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : Nat.sqrt n + 1 - 201 ≤ Nat.sqrt n)
    have hsqrt4 : (Nat.sqrt n : ℝ) ^ 4 ≤ Real.exp (2 * Real.log (n : ℝ)) := by
      have hnat : (Nat.sqrt n) ^ 4 ≤ n ^ 2 := by
        calc (Nat.sqrt n) ^ 4 = (Nat.sqrt n * Nat.sqrt n) ^ 2 := by ring
          _ ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le n) 2
      have hreal : (Nat.sqrt n : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
      have hexp2 : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hn_pos]
      exact hreal.trans_eq hexp2
    calc ∑ s ∈ s2, term s
        ≤ (#s2 : ℝ) * (6 * (Nat.sqrt n : ℝ) ^ 3 *
            Real.exp (-(67 / 20 : ℝ) * Real.log (n : ℝ))) :=
          (Finset.sum_le_sum hterm2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (Nat.sqrt n : ℝ) * (6 * (Nat.sqrt n : ℝ) ^ 3 *
            Real.exp (-(67 / 20 : ℝ) * Real.log (n : ℝ))) := by gcongr
      _ = 6 * (Nat.sqrt n : ℝ) ^ 4 * Real.exp (-(67 / 20 : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ 6 * Real.exp (2 * Real.log (n : ℝ)) *
            Real.exp (-(67 / 20 : ℝ) * Real.log (n : ℝ)) := by gcongr
      _ = 6 * Real.exp (-(27 / 20 : ℝ) * Real.log (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 6 * Real.exp (-Real.log (n : ℝ)) := by gcongr; linarith only [hlog_nonneg]
      _ = 6 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, div_eq_mul_inv]
      _ ≤ 6 / (10 ^ 60 : ℝ) := by gcongr
      _ < 1 / 30 := by norm_num
  have h3 : ∑ s ∈ s3, term s < 1 / 30 := by
    let u : ℝ := (1 / 30 : ℝ) * Real.sqrt (n : ℝ)
    have hpow_exp : u ^ 10 / (Nat.factorial 10 : ℝ) ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u) 11
      exact (Finset.single_le_sum (f := fun k ↦ u ^ k / (k.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 10 < 11))).trans hsum
    have hu10_eq : u ^ 10 = (1 / 30 : ℝ) ^ 10 * (n : ℝ) ^ 5 := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le
      calc u ^ 10 = (1 / 30 : ℝ) ^ 10 * ((Real.sqrt (n : ℝ) ^ 2) ^ 5) := by dsimp only [u]; ring
        _ = (1 / 30 : ℝ) ^ 10 * (n : ℝ) ^ 5 := by rw [hsq]
    have hexp_u : Real.exp (-u) ≤ ((Nat.factorial 10 : ℝ) * 30 ^ 10) / (n : ℝ) ^ 5 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
      calc 1 * (n : ℝ) ^ 5
          = (Nat.factorial 10 : ℝ) * 30 ^ 10 * (u ^ 10 / (Nat.factorial 10 : ℝ)) := by
            rw [hu10_eq]; field_simp
        _ ≤ (Nat.factorial 10 : ℝ) * 30 ^ 10 * Real.exp u :=
            mul_le_mul_of_nonneg_left hpow_exp (by positivity)
    have hterm3 : ∀ s ∈ s3, term s ≤
        6 * (n : ℝ) ^ 3 * (((Nat.factorial 10 : ℝ) * 30 ^ 10) / (n : ℝ) ^ 5) := by
      intro s hs; obtain ⟨hs_gt, hs_half⟩ := Finset.mem_Icc.mp hs
      have hs_le_n : (s : ℝ) ≤ n := by exact_mod_cast (by omega : s ≤ n)
      have hx0 : 0 < (s : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
      have hx1 : (s : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos two_pos]; exact_mod_cast (by omega : s * 2 ≤ 1 * n)
      have hEnt := two_mul_log_two_mul_le_binaryEntropy hx0.le hx1
      have hsqrt_lt : Real.sqrt (n : ℝ) ≤ s := by
        rw [Real.sqrt_le_iff]; refine ⟨Nat.cast_nonneg s, ?_⟩
        have hlt_sq : n ≤ (Nat.sqrt n + 1) ^ 2 := by
          rw [sq, ← Nat.succ_eq_add_one]; exact (Nat.lt_succ_sqrt n).le
        exact_mod_cast hlt_sq.trans (Nat.pow_le_pow_left hs_gt 2)
      have hexp_arg : u ≤ (1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)) := by
        have h1' : (n : ℝ) * (2 * Real.log 2 * ((s : ℝ) / (n : ℝ))) = 2 * Real.log 2 * (s : ℝ) := by
          field_simp [hn_pos.ne']
        have h2' : (s : ℝ) ≤ 2 * Real.log 2 * (s : ℝ) := by
          nlinarith only [half_le_log_two, Nat.cast_nonneg (α := ℝ) s]
        calc u = (1 / 30 : ℝ) * Real.sqrt (n : ℝ) := rfl
          _ ≤ (1 / 30 : ℝ) * (s : ℝ) := by gcongr
          _ ≤ (1 / 30 : ℝ) * (2 * Real.log 2 * (s : ℝ)) := by gcongr
          _ = (1 / 30 : ℝ) * ((n : ℝ) * (2 * Real.log 2 * ((s : ℝ) / (n : ℝ)))) := by rw [h1']
          _ ≤ (1 / 30 : ℝ) * ((n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ))) := by gcongr
          _ = (1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ)) := by ring
      have hexp_le : Real.exp (-(1 / 30 : ℝ) * (n : ℝ) * binaryEntropy ((s : ℝ) / (n : ℝ))) ≤
          Real.exp (-u) := Real.exp_le_exp.mpr (by linarith only [hexp_arg])
      calc term s ≤ 6 * (n : ℝ) ^ 3 * Real.exp (-u) := by dsimp only [term]; gcongr
        _ ≤ 6 * (n : ℝ) ^ 3 * (((Nat.factorial 10 : ℝ) * 30 ^ 10) / (n : ℝ) ^ 5) :=
            mul_le_mul_of_nonneg_left hexp_u (by positivity)
    have hcnt3 : (#s3 : ℝ) ≤ n := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : n / 2 + 1 - (Nat.sqrt n + 1) ≤ n)
    calc ∑ s ∈ s3, term s
        ≤ (#s3 : ℝ) * (6 * (n : ℝ) ^ 3 *
            (((Nat.factorial 10 : ℝ) * 30 ^ 10) / (n : ℝ) ^ 5)) :=
          (Finset.sum_le_sum hterm3).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (n : ℝ) * (6 * (n : ℝ) ^ 3 *
            (((Nat.factorial 10 : ℝ) * 30 ^ 10) / (n : ℝ) ^ 5)) := by gcongr
      _ = (6 * (Nat.factorial 10 : ℝ) * 30 ^ 10) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ (6 * (Nat.factorial 10 : ℝ) * 30 ^ 10) / (10 ^ 60 : ℝ) := by gcongr
      _ < 1 / 30 := by norm_num [Nat.factorial]
  have hprob := configProb_badExpander_sum_le hn100 heven
  linarith only [hprob, hsum_split, h1, h2, h3]

/-- **Bollobás (1988) cubic edge-expander existence**: for all sufficiently large even `n`, there
exists a `3`-regular simple graph on `Fin n` that is a `(3 / 20)`-edge-expander. -/
theorem exists_cubic_three_twentieths_edgeExpander :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree 3 ∧ G.IsEdgeExpander (3 / 20) := by
  refine ⟨10 ^ 60, fun n hn heven ↦ ?_⟩
  have : NeZero n := ⟨by have : 3 ≤ n := le_trans (by norm_num) hn; omega⟩
  classical
  let Pgood : Configuration (unitDeg n) → Prop :=
    fun C ↦ AvoidsCycle C ∧ (cyclePlusConfig C).IsEdgeExpander (3 / 20)
  have hdisj : configProb (unitDeg n) AvoidsCycle ≤
      configProb (unitDeg n) Pgood + configProb (unitDeg n) BadExpander := by
    have hmono := configProb_mono (d := unitDeg n) (P := AvoidsCycle)
      (Q := fun C ↦ Pgood C ∨ BadExpander C) fun C hC ↦ by
      by_cases hexp : (cyclePlusConfig C).IsEdgeExpander (3 / 20)
      · exact Or.inl ⟨hC, hexp⟩
      · exact Or.inr ⟨hC, hexp⟩
    exact hmono.trans (configProb_union_le (unitDeg n) Pgood BadExpander)
  have hgood_pos : 0 < configProb (unitDeg n) Pgood := by
    have h1 : 1 / 10 ≤ configProb (unitDeg n) AvoidsCycle := by
      have h := configProb_avoidsCycle_ge (le_trans (by norm_num) hn) heven; convert h
    have h2 : configProb (unitDeg n) BadExpander < 1 / 10 := by
      have h := configProb_badExpander_lt hn heven; convert h
    linarith only [hdisj, h1, h2]
  have hcard_pos : 0 < #(Finset.univ.filter Pgood) := by
    by_contra h0
    have hcard0 : #(Finset.univ.filter Pgood) = 0 := by omega
    rw [configProb_def, hcard0, Nat.cast_zero, zero_div] at hgood_pos
    exact lt_irrefl _ hgood_pos
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨havoid, hexp⟩ := (Finset.mem_filter.mp hC).2
  have hreg := cyclePlusConfig_isRegularOfDegree_three (le_trans (by norm_num) hn) havoid
  exact ⟨cyclePlusConfig C, instDecidableRelCyclePlusConfigAdj C, hreg, by convert hexp⟩

/-- Universe-polymorphic existence of cubic `(3 / 20)`-edge-expanders on any finite vertex type
`V` of sufficiently large even cardinality. -/
theorem exists_cubic_three_twentieths_edgeExpander_card.{u} :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → Even (Fintype.card V) →
      ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree 3 ∧ G.IsEdgeExpander (3 / 20) := by
  obtain ⟨N₀, hN₀⟩ := exists_cubic_three_twentieths_edgeExpander
  refine ⟨N₀, fun V _ _ hcard heven ↦ ?_⟩
  obtain ⟨G₀, _, hreg₀, hexp₀⟩ := hN₀ (Fintype.card V) hcard heven
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ G₀.Adj (e.symm u) (e.symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ G₀.ne_of_adj h rfl⟩ }
  let instDec : DecidableRel G.Adj := fun u v ↦ inferInstanceAs (Decidable (G₀.Adj _ _))
  let φ : G₀ ≃g G := { toEquiv := e, map_rel_iff' := by intro a b; simp [G] }
  have hreg : G.IsRegularOfDegree 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, ← hreg₀ (e.symm v), ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
    · intro w hw; rw [mem_neighborFinset] at hw ⊢; exact hw
    · intro x hx; rw [mem_neighborFinset] at hx
      exact ⟨e x, (mem_neighborFinset G v (e x)).mpr (by simpa [G] using hx), e.symm_apply_apply x⟩
  exact ⟨G, instDec, hreg, φ.isEdgeExpander hexp₀⟩

/-- Non-vacuity witness: the complete graph `K₄` on `Fin 4` is `3`-regular and a
`(3 / 20)`-edge-expander. -/
theorem top_fin_four_isRegularOfDegree_three_and_isEdgeExpander :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (⊤ : SimpleGraph (Fin 4)).IsEdgeExpander (3 / 20) :=
  ⟨by simpa using (IsRegularOfDegree.top (V := Fin 4)),
    (isEdgeExpander_top (V := Fin 4) (by decide)).mono (by norm_num)⟩

/-- Negative witness: `cycleGraph 4` is `2`-regular, hence not `3`-regular. -/
theorem not_isRegularOfDegree_three_cycleGraph_four :
    ¬ (cycleGraph 4).IsRegularOfDegree 3 := fun h ↦ by
  have h0 := h 0; rw [cycleGraph_degree_three_le] at h0; omega

/-- Parity sharpness witness: no finite graph on an odd number of vertices is `3`-regular. -/
theorem not_isRegularOfDegree_three_of_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hodd : Odd (Fintype.card V)) :
    ¬ G.IsRegularOfDegree 3 := fun hreg ↦ by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hdeg] at hsum; obtain ⟨k, hk⟩ := hodd; omega

/-- Sharpness witness: for every `n ≥ 28`, the `2`-regular cycle `cycleGraph n` fails
`(3 / 20)`-edge-expansion (so random matching superposition is essential). -/
theorem not_isEdgeExpander_three_twentieths_cycleGraph {n : ℕ} (hn : 28 ≤ n) :
    ¬ (cycleGraph n).IsEdgeExpander (3 / 20) := fun hexp ↦ by
  have : NeZero n := ⟨by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.val < 14
  have hScard : #S = 14 := by
    have hbij : #(Finset.range 14) = #S := by
      refine Finset.card_bij (fun k hk ↦ ⟨k, by have := Finset.mem_range.mp hk; omega⟩) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩
      · intro _ _ _ _ h; exact congrArg Fin.val h
      · intro v hv; exact ⟨v.val, Finset.mem_range.mpr (Finset.mem_filter.mp hv).2, Fin.ext rfl⟩
    rw [← hbij, Finset.card_range]
  have hcut := (isEdgeExpander_iff.mp hexp) S (by omega) (by rw [Fintype.card_fin]; omega)
  have hbound : #((cycleGraph n).edgeBoundaryFinset S) ≤ 2 := by
    rw [card_edgeBoundaryFinset_eq_simpleCutCount,
      simpleCutCount_cycleGraph_eq_card_boundaryFlipFinset (by omega)]
    let v₁ : Fin n := ⟨13, by omega⟩; let v₂ : Fin n := ⟨n - 1, by omega⟩
    have hsub : boundaryFlipFinset S ⊆ {v₁, v₂} := fun v hv ↦ by
      rw [boundaryFlipFinset, Finset.mem_filter] at hv
      have hne : (v ∈ S) ≠ (v + 1 ∈ S) := by simpa [decide_eq_decide] using hv.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hne
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v₁, v₂]
      have hval1 : (v + 1).val = (v.val + 1) % n := by
        change (v.val + 1 % n) % n = (v.val + 1) % n; rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hvlt : v.val < n := v.isLt
      by_cases hlast : v.val = n - 1
      · exact Or.inr hlast
      · rw [hval1, Nat.mod_eq_of_lt (by omega)] at hne
        by_cases hv14 : v.val < 14 <;> by_cases hv1 : v.val + 1 < 14
        · exact absurd (propext ⟨fun _ ↦ hv1, fun _ ↦ hv14⟩) hne
        · left; omega
        · left; omega
        · exact absurd (propext ⟨fun h ↦ absurd h hv14, fun h ↦ absurd h hv1⟩) hne
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hcut_r : (3 / 20 : ℝ) * 14 ≤ 2 := by
    have h1 : ((#((cycleGraph n).edgeBoundaryFinset S) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hbound
    rw [hScard] at hcut; linarith only [hcut, h1]
  norm_num at hcut_r

end UnionBoundAndExistence

end CubicProof

end SimpleGraph
