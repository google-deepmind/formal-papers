module

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.InformationTheory.Entropy.Polymatroid
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Independent Set Bounds for Regular Graphs (Kahn and Zhao)

Entropy and bipartite-swapping upper bounds for the number of independent sets in finite regular
simple graphs on canonical Mathlib `SimpleGraph` and `PaperLib` `SimpleGraph.indepSets`
carriers.

## Main declarations

- **Bipartite double cover**: `SimpleGraph.IsRegularOfDegree.bipartiteDoubleCover`,
  `SimpleGraph.disjSum_mem_bipartiteDoubleCover_indepSets_iff`.
- **Zhao's bipartite-swapping injection**:
  `SimpleGraph.sq_card_indepSets_le_card_indepSets_bipartiteDoubleCover`.
- **Kahn's bound for regular bipartite graphs**:
  `SimpleGraph.IsRegularOfDegree.card_indepSets_pow_le_of_isBipartiteWith`,
  `SimpleGraph.IsRegularOfDegree.card_indepSets_pow_le_of_isBipartite`,
  `SimpleGraph.IsRegularOfDegree.card_indepSets_le_rpow_of_isBipartite`.
- **Zhao's bound for general regular graphs**:
  `SimpleGraph.IsRegularOfDegree.card_indepSets_pow_two_mul_le`,
  `SimpleGraph.IsRegularOfDegree.card_indepSets_le_rpow`.
- **Nontrivial witnesses**: `SimpleGraph.card_indepSets_top_eq_succ`,
  `SimpleGraph.card_indepSets_top_fin_two_pow_eq`,
  `SimpleGraph.card_indepSets_top_fin_three_pow_lt`,
  `SimpleGraph.not_card_indepSets_le_rpow_bot_fin_two`.

## References

* Joonkyung Lee, Jaeseong Oh, Jaehyeon Seo, *Counting homomorphisms in antiferromagnetic graphs
  via Lorentzian polynomials*, arXiv:2506.13659 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory InformationTheory

namespace SimpleGraph

/-! ### 1. Bipartite Double Cover Regularity and Independent Sets -/

section BipartiteDoubleCover

/-- The bipartite double cover `G.bipartiteDoubleCover` of a `d`-regular graph is `d`-regular. -/
theorem IsRegularOfDegree.bipartiteDoubleCover {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] [G.bipartiteDoubleCover.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.bipartiteDoubleCover.IsRegularOfDegree d := by
  rintro (v | v)
  · rw [← card_neighborSet_eq_degree, ← hreg v, ← card_neighborSet_eq_degree]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | .inr w, hw => ⟨w, hw⟩
          | .inl _, hw => False.elim hw
        invFun := fun ⟨w, hw⟩ ↦ ⟨.inr w, hw⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> [exact False.elim hx; rfl]
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  · rw [← card_neighborSet_eq_degree, ← hreg v, ← card_neighborSet_eq_degree]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | .inl w, hw => ⟨w, hw⟩
          | .inr _, hw => False.elim hw
        invFun := fun ⟨w, hw⟩ ↦ ⟨.inl w, hw⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> [rfl; exact False.elim hx]
        right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- A disjoint sum `S.disjSum T` is an independent set of `G.bipartiteDoubleCover` if and only if
no vertex of `S` is adjacent in `G` to any vertex of `T`. -/
theorem disjSum_mem_bipartiteDoubleCover_indepSets_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S T : Finset V} :
    S.disjSum T ∈ G.bipartiteDoubleCover.indepSets ↔ ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v := by
  rw [mem_indepSets_iff]
  constructor
  · intro hind u hu v hv hadj
    exact hind (Finset.mem_coe.mpr (Finset.inl_mem_disjSum.mpr hu))
      (Finset.mem_coe.mpr (Finset.inr_mem_disjSum.mpr hv)) (by simp) hadj
  · intro h x hx y hy _ hadj
    rw [Finset.mem_coe] at hx hy
    rcases x with u | u <;> rcases y with v | v
    · exact hadj
    · exact h u (Finset.inl_mem_disjSum.mp hx) v (Finset.inr_mem_disjSum.mp hy) hadj
    · exact h v (Finset.inl_mem_disjSum.mp hy) u (Finset.inr_mem_disjSum.mp hx) hadj.symm
    · exact hadj

end BipartiteDoubleCover

/-! ### 2. Zhao's Bipartite-Swapping Injection -/

section ZhaoSwapping

private lemma adj_iff_not_mem_left {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hA : A ∈ G.indepSets) (hB : B ∈ G.indepSets) {u v : V}
    (hu : u ∈ A ∪ B) (hv : v ∈ A ∪ B) (hadj : G.Adj u v) :
    (u ∈ A ↔ v ∉ A) ∧ (u ∈ B ↔ v ∉ B) ∧ (u ∈ A ↔ u ∉ B) := by
  rw [mem_indepSets_iff] at hA hB
  have hne : u ≠ v := hadj.ne
  have hAA : ¬ (u ∈ A ∧ v ∈ A) := fun ⟨h1, h2⟩ ↦ hA h1 h2 hne hadj
  have hBB : ¬ (u ∈ B ∧ v ∈ B) := fun ⟨h1, h2⟩ ↦ hB h1 h2 hne hadj
  rw [Finset.mem_union] at hu hv
  tauto

private noncomputable def compFinset {V : Type*} (G : SimpleGraph V) (U : Finset V)
    (x : ↥(U : Set V)) : Finset V := by
  classical
  exact U.filter fun v ↦ ∃ hv : v ∈ U, (G.induce (U : Set V)).Reachable x ⟨v, hv⟩

private lemma mem_compFinset_iff {V : Type*} (G : SimpleGraph V) (U : Finset V)
    (x : ↥(U : Set V)) (v : V) :
    v ∈ compFinset G U x ↔ ∃ hv : v ∈ U, (G.induce (U : Set V)).Reachable x ⟨v, hv⟩ := by
  classical
  simp only [compFinset, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun ⟨hv, _⟩ ↦ hv

private lemma compFinset_nonempty {V : Type*} (G : SimpleGraph V) (U : Finset V)
    (x : ↥(U : Set V)) : (compFinset G U x).Nonempty :=
  ⟨x.val, (mem_compFinset_iff G U x x.val).mpr ⟨x.property, Reachable.refl x⟩⟩

private lemma compFinset_eq_of_reachable {V : Type*} (G : SimpleGraph V) (U : Finset V)
    {x y : ↥(U : Set V)} (hxy : (G.induce (U : Set V)).Reachable x y) :
    compFinset G U x = compFinset G U y := by
  ext v
  simp only [mem_compFinset_iff]
  exact ⟨fun ⟨hv, hx⟩ ↦ ⟨hv, hxy.symm.trans hx⟩, fun ⟨hv, hy⟩ ↦ ⟨hv, hxy.trans hy⟩⟩

private noncomputable def compRep {V : Type*} (G : SimpleGraph V) (U : Finset V)
    (x : ↥(U : Set V)) : V :=
  (compFinset_nonempty G U x).choose

private lemma compRep_spec {V : Type*} (G : SimpleGraph V) (U : Finset V)
    (x : ↥(U : Set V)) :
    ∃ hv : compRep G U x ∈ U, (G.induce (U : Set V)).Reachable x ⟨compRep G U x, hv⟩ :=
  (mem_compFinset_iff G U x _).mp (compFinset_nonempty G U x).choose_spec

private lemma compRep_eq_of_reachable {V : Type*} (G : SimpleGraph V) (U : Finset V)
    {x y : ↥(U : Set V)} (hxy : (G.induce (U : Set V)).Reachable x y) :
    compRep G U x = compRep G U y := by
  have heq : compFinset G U x = compFinset G U y := compFinset_eq_of_reachable G U hxy
  have hfn : ∀ (C₁ C₂ : Finset V) (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty),
      C₁ = C₂ → h₁.choose = h₂.choose := by
    rintro C _ h₁ h₂ rfl; rfl
  exact hfn _ _ (compFinset_nonempty G U x) (compFinset_nonempty G U y) heq

private lemma compRep_congr {V : Type*} (G : SimpleGraph V) {U₁ U₂ : Finset V} (hU : U₁ = U₂)
    {v : V} (hv₁ : v ∈ U₁) (hv₂ : v ∈ U₂) :
    compRep G U₁ ⟨v, hv₁⟩ = compRep G U₂ ⟨v, hv₂⟩ := by
  subst hU; rfl

private lemma walk_mem_iff_of_indepSets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U A₁ B₁ A₂ B₂ : Finset V}
    (hA₁ : A₁ ∈ G.indepSets) (hB₁ : B₁ ∈ G.indepSets)
    (hA₂ : A₂ ∈ G.indepSets) (hB₂ : B₂ ∈ G.indepSets)
    (hU₁ : A₁ ∪ B₁ = U) (hU₂ : A₂ ∪ B₂ = U)
    {x y : ↥(U : Set V)} (p : (G.induce (U : Set V)).Walk x y) :
    (x.val ∈ A₁ ↔ x.val ∈ A₂) → (y.val ∈ A₁ ↔ y.val ∈ A₂) := by
  induction p with
  | nil => exact id
  | @cons u w z hadj p' ih =>
    intro hu
    have h1 := (adj_iff_not_mem_left hA₁ hB₁ (hU₁ ▸ u.property) (hU₁ ▸ w.property) hadj).1
    have h2 := (adj_iff_not_mem_left hA₂ hB₂ (hU₂ ▸ u.property) (hU₂ ▸ w.property) hadj).1
    exact ih (by tauto)

/-- **Zhao's bipartite-swapping injection** (cardinality form): for every finite simple graph `G`,
the square of the number of independent sets of `G` is at most the number of independent sets of
its bipartite double cover `G.bipartiteDoubleCover`. -/
theorem sq_card_indepSets_le_card_indepSets_bipartiteDoubleCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.indepSets.card ^ 2 ≤ G.bipartiteDoubleCover.indepSets.card := by
  classical
  let swapS (A B : Finset V) : Finset V :=
    (A ∪ B).filter fun v ↦
      ∃ hv : v ∈ A ∪ B,
        if ∃ w ∈ A ∪ B, G.Adj v w then compRep G (A ∪ B) ⟨v, hv⟩ ∈ A else v ∈ A
  let swapT (A B : Finset V) : Finset V :=
    (A ∪ B).filter fun v ↦
      ∃ hv : v ∈ A ∪ B,
        if ∃ w ∈ A ∪ B, G.Adj v w then compRep G (A ∪ B) ⟨v, hv⟩ ∉ A else v ∈ B
  have hmemS : ∀ A B v, v ∈ swapS A B ↔
      ∃ hv : v ∈ A ∪ B,
        if ∃ w ∈ A ∪ B, G.Adj v w then compRep G (A ∪ B) ⟨v, hv⟩ ∈ A else v ∈ A := by
    intro A B v
    simp only [swapS, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun ⟨hv, _⟩ ↦ hv
  have hmemT : ∀ A B v, v ∈ swapT A B ↔
      ∃ hv : v ∈ A ∪ B,
        if ∃ w ∈ A ∪ B, G.Adj v w then compRep G (A ∪ B) ⟨v, hv⟩ ∉ A else v ∈ B := by
    intro A B v
    simp only [swapT, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun ⟨hv, _⟩ ↦ hv
  have hunion : ∀ A B, swapS A B ∪ swapT A B = A ∪ B := by
    intro A B; ext v
    rw [Finset.mem_union, hmemS, hmemT]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      by_cases hn : ∃ w ∈ A ∪ B, G.Adj v w
      · by_cases hr : compRep G (A ∪ B) ⟨v, hv⟩ ∈ A
        · exact Or.inl ⟨hv, by rw [ite_eq_left hn]; exact hr⟩
        · exact Or.inr ⟨hv, by rw [ite_eq_left hn]; exact hr⟩
      · rcases Finset.mem_union.mp hv with hA | hB
        · exact Or.inl ⟨hv, by rw [ite_eq_right hn]; exact hA⟩
        · exact Or.inr ⟨hv, by rw [ite_eq_right hn]; exact hB⟩
  let φ : Finset V × Finset V → Finset (V ⊕ V) := fun p ↦ (swapS p.1 p.2).disjSum (swapT p.1 p.2)
  have hsq : G.indepSets.card ^ 2 = (G.indepSets ×ˢ G.indepSets).card := by
    rw [Finset.card_product, sq]
  rw [hsq]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · rintro ⟨A, B⟩ _
    rw [Finset.mem_coe, disjSum_mem_bipartiteDoubleCover_indepSets_iff]
    intro u hu v hv hadj
    obtain ⟨huU, huP⟩ := (hmemS A B u).mp hu
    obtain ⟨hvU, hvP⟩ := (hmemT A B v).mp hv
    have hnu : ∃ w ∈ A ∪ B, G.Adj u w := ⟨v, hvU, hadj⟩
    have hnv : ∃ w ∈ A ∪ B, G.Adj v w := ⟨u, huU, hadj.symm⟩
    rw [ite_eq_left hnu] at huP
    rw [ite_eq_left hnv] at hvP
    have hreach : (G.induce ((A ∪ B : Finset V) : Set V)).Reachable ⟨u, huU⟩ ⟨v, hvU⟩ :=
      Adj.reachable hadj
    rw [compRep_eq_of_reachable G (A ∪ B) hreach] at huP
    exact hvP huP
  · rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hφ
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hS : swapS A₁ B₁ = swapS A₂ B₂ := by
      ext v
      have := congrArg (fun I : Finset (V ⊕ V) ↦ Sum.inl v ∈ I) hφ
      simpa only [φ, Finset.inl_mem_disjSum, eq_iff_iff] using this
    have hT : swapT A₁ B₁ = swapT A₂ B₂ := by
      ext v
      have := congrArg (fun I : Finset (V ⊕ V) ↦ Sum.inr v ∈ I) hφ
      simpa only [φ, Finset.inr_mem_disjSum, eq_iff_iff] using this
    have hU : A₁ ∪ B₁ = A₂ ∪ B₂ := by rw [← hunion A₁ B₁, hS, hT, hunion A₂ B₂]
    set U : Finset V := A₁ ∪ B₁
    have hA_eq : A₁ = A₂ := by
      ext v
      by_cases hv : v ∈ U
      · have hv₁ : v ∈ A₁ ∪ B₁ := hv
        have hv₂ : v ∈ A₂ ∪ B₂ := hU ▸ hv
        by_cases hn : ∃ w ∈ U, G.Adj v w
        · have hn₁ : ∃ w ∈ A₁ ∪ B₁, G.Adj v w := hn
          have hn₂ : ∃ w ∈ A₂ ∪ B₂, G.Adj v w := hU ▸ hn
          have hrep : compRep G U ⟨v, hv⟩ ∈ A₁ ↔ compRep G U ⟨v, hv⟩ ∈ A₂ := by
            have h1 : compRep G U ⟨v, hv⟩ ∈ A₁ ↔ v ∈ swapS A₁ B₁ := by
              rw [hmemS]
              exact ⟨fun h ↦ ⟨hv₁, by rw [ite_eq_left hn₁]; exact h⟩,
                fun ⟨_, h⟩ ↦ by rw [ite_eq_left hn₁] at h; exact h⟩
            have h2 : compRep G U ⟨v, hv⟩ ∈ A₂ ↔ v ∈ swapS A₂ B₂ := by
              rw [hmemS]
              exact ⟨fun h ↦ ⟨hv₂, by
                  rw [ite_eq_left hn₂, ← compRep_congr G hU hv₁ hv₂]; exact h⟩,
                fun ⟨_, h⟩ ↦ by
                  rw [ite_eq_left hn₂, ← compRep_congr G hU hv₁ hv₂] at h; exact h⟩
            rw [h1, hS, ← h2]
          obtain ⟨hrU, hreach⟩ := compRep_spec G U ⟨v, hv⟩
          obtain ⟨p⟩ := hreach.symm
          exact walk_mem_iff_of_indepSets h₁.1 h₁.2 h₂.1 h₂.2 rfl hU.symm p hrep
        · have hn₁ : ¬ ∃ w ∈ A₁ ∪ B₁, G.Adj v w := hn
          have hn₂ : ¬ ∃ w ∈ A₂ ∪ B₂, G.Adj v w := hU ▸ hn
          have h1 : v ∈ A₁ ↔ v ∈ swapS A₁ B₁ := by
            rw [hmemS]
            exact ⟨fun h ↦ ⟨hv₁, by rw [ite_eq_right hn₁]; exact h⟩,
              fun ⟨_, h⟩ ↦ by rw [ite_eq_right hn₁] at h; exact h⟩
          have h2 : v ∈ A₂ ↔ v ∈ swapS A₂ B₂ := by
            rw [hmemS]
            exact ⟨fun h ↦ ⟨hv₂, by rw [ite_eq_right hn₂]; exact h⟩,
              fun ⟨_, h⟩ ↦ by rw [ite_eq_right hn₂] at h; exact h⟩
          rw [h1, hS, ← h2]
      · have h1 : v ∉ A₁ := fun h ↦ hv (Finset.mem_union_left B₁ h)
        have h2 : v ∉ A₂ := fun h ↦ hv (hU ▸ Finset.mem_union_left B₂ h)
        exact iff_of_false h1 h2
    have hB_eq : B₁ = B₂ := by
      ext v
      by_cases hv : v ∈ U
      · by_cases hn : ∃ w ∈ U, G.Adj v w
        · obtain ⟨w, hw, hadj⟩ := hn
          have h1 := (adj_iff_not_mem_left h₁.1 h₁.2 hv hw hadj).2.2
          have h2 := (adj_iff_not_mem_left h₂.1 h₂.2 (hU ▸ hv) (hU ▸ hw) hadj).2.2
          rw [hA_eq] at h1
          tauto
        · have hv₁ : v ∈ A₁ ∪ B₁ := hv
          have hv₂ : v ∈ A₂ ∪ B₂ := hU ▸ hv
          have hn₁ : ¬ ∃ w ∈ A₁ ∪ B₁, G.Adj v w := hn
          have hn₂ : ¬ ∃ w ∈ A₂ ∪ B₂, G.Adj v w := hU ▸ hn
          have h1 : v ∈ B₁ ↔ v ∈ swapT A₁ B₁ := by
            rw [hmemT]
            exact ⟨fun h ↦ ⟨hv₁, by rw [ite_eq_right hn₁]; exact h⟩,
              fun ⟨_, h⟩ ↦ by rw [ite_eq_right hn₁] at h; exact h⟩
          have h2 : v ∈ B₂ ↔ v ∈ swapT A₂ B₂ := by
            rw [hmemT]
            exact ⟨fun h ↦ ⟨hv₂, by rw [ite_eq_right hn₂]; exact h⟩,
              fun ⟨_, h⟩ ↦ by rw [ite_eq_right hn₂] at h; exact h⟩
          rw [h1, hT, ← h2]
      · have h1 : v ∉ B₁ := fun h ↦ hv (Finset.mem_union_right A₁ h)
        have h2 : v ∉ B₂ := fun h ↦ hv (hU ▸ Finset.mem_union_right A₂ h)
        exact iff_of_false h1 h2
    exact Prod.ext hA_eq hB_eq

end ZhaoSwapping

/-! ### 3. Kahn's Entropy Upper Bound for Regular Bipartite Graphs -/

section KahnBipartite

private lemma polymatroid_union_sub_le_sum_insert_sub {W : Type*} [DecidableEq W]
    {f : Finset W → ℝ} (hf : IsPolymatroidRank f) (A B : Finset W) (N : W → Finset W)
    (hN : ∀ b ∈ B, N b ⊆ A) :
    f (A ∪ B) - f A ≤ ∑ b ∈ B, (f (insert b (N b)) - f (N b)) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B' hb ih =>
    rw [Finset.sum_insert hb, Finset.union_insert]
    have hNb : N b ⊆ A ∪ B' := (hN b (Finset.mem_insert_self b B')).trans Finset.subset_union_left
    have hstep := hf.insert_sub_le_insert_sub hNb b
    have hih := ih fun b' hb' ↦ hN b' (Finset.mem_insert_of_mem hb')
    linarith

private lemma pmfShannonEntropyReal_add_mul_log_two_le {α : Type*} [Fintype α]
    (q : PMF α) (y₀ : α) {d : ℕ} (hcard : Fintype.card α = 2 ^ d) :
    pmfShannonEntropyReal q + (d : ℝ) * (q y₀).toReal * Real.log 2 ≤
      Real.log ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by
  classical
  have hpow_ge : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hW_nat : (2 ^ (d + 1) - 1 : ℕ) = 2 ^ d + (2 ^ d - 1) := by
    rw [pow_succ, mul_two]; omega
  set W : ℝ := ((2 ^ (d + 1) - 1 : ℕ) : ℝ)
  have hW_pos : 0 < W := by
    have : 0 < 2 ^ (d + 1) - 1 := by omega
    exact Nat.cast_pos.mpr this
  let w : α → ℝ := fun y ↦ if y = y₀ then (2 : ℝ) ^ d else 1
  have hw_pos : ∀ y : α, 0 < w y := fun y ↦ by
    dsimp only [w]; split_ifs <;> positivity
  have hsum_w : ∑ y : α, w y = W := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
    have herase : ∑ y ∈ Finset.univ.erase y₀, w y = ((Fintype.card α - 1 : ℕ) : ℝ) := by
      have hconst : ∀ y ∈ Finset.univ.erase y₀, w y = 1 := fun y hy ↦ by
        simp [w, (Finset.mem_erase.mp hy).1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [herase, hcard]
    simp only [w, ↓reduceIte, W, hW_nat]
    push_cast
    rfl
  have hlog_w : ∑ y : α, (q y).toReal * Real.log (w y) =
      (d : ℝ) * (q y₀).toReal * Real.log 2 := by
    rw [Finset.sum_eq_single y₀]
    · simp only [w, ↓reduceIte, Real.log_pow]; ring
    · intro y _ hy; simp [w, hy]
    · simp
  have hlog_W : ∑ y : α, (q y).toReal * Real.log W = Real.log W := by
    rw [← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
  have hpoint : ∀ y : α,
      Real.negMulLog (q y).toReal + (q y).toReal * Real.log (w y) -
        (q y).toReal * Real.log W ≤ w y / W - (q y).toReal := fun y ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q y)) with hq0 | hq_pos
    · rw [← hq0]; simp only [Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
      exact div_nonneg (hw_pos y).le hW_pos.le
    · let r : ℝ := w y / (W * (q y).toReal)
      have hr_pos : 0 < r := div_pos (hw_pos y) (mul_pos hW_pos hq_pos)
      have hlog_r := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr_pos) hq_pos.le
      have hlog_eq : Real.log r =
          Real.log (w y) - Real.log W - Real.log (q y).toReal := by
        dsimp only [r]
        rw [Real.log_div (hw_pos y).ne' (mul_pos hW_pos hq_pos).ne',
          Real.log_mul hW_pos.ne' hq_pos.ne']
        ring
      have hrhs : (q y).toReal * (r - 1) = w y / W - (q y).toReal := by
        dsimp only [r]; field_simp [hq_pos.ne', hW_pos.ne']
      rw [Real.negMulLog]
      rw [hlog_eq] at hlog_r
      linarith
  have hsum_le := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpoint y
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def, hlog_w, hlog_W,
    Finset.sum_sub_distrib, ← Finset.sum_div, hsum_w, div_self hW_pos.ne', q.sum_toReal_eq_one,
    sub_self] at hsum_le
  linarith

private noncomputable def indepUniformPMF {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) : PMF (W → Bool) :=
  have _ : Nonempty ↥H.indepSets := ⟨⟨∅, H.empty_mem_indepSets⟩⟩
  (PMF.uniformFintype ↥H.indepSets).map fun S w ↦ decide (w ∈ S.val)

private lemma kahn_local_cond_bound {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [H.LocallyFinite] (b : W) :
    subsetEntropyReal (indepUniformPMF H).toMeasure (insert b (H.neighborFinset b)) -
        subsetEntropyReal (indepUniformPMF H).toMeasure (H.neighborFinset b) ≤
      (((indepUniformPMF H).map (H.neighborFinset b).restrict) (fun _ ↦ false)).toReal *
        Real.log 2 := by
  let p : PMF (W → Bool) := indepUniformPMF H
  let S : Finset W := H.neighborFinset b
  let y₀ : ↥S → Bool := fun _ ↦ false
  have hmeas : ∀ T : Finset W, Measurable (T.restrict : (W → Bool) → (↥T → Bool)) :=
    fun T ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hS_ent : subsetEntropyReal p.toMeasure S = pmfShannonEntropyReal (p.map S.restrict) := by
    rw [subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map _ p (hmeas S),
      shannonEntropyReal_toMeasure]
  have hSb_ent : subsetEntropyReal p.toMeasure (insert b S) =
      pmfShannonEntropyReal (p.map (insert b S).restrict) := by
    rw [subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map _ p (hmeas (insert b S)),
      shannonEntropyReal_toMeasure]
  let qSb : PMF (↥(insert b S) → Bool) := p.map (insert b S).restrict
  let qS : PMF (↥S → Bool) := p.map S.restrict
  let π : (↥(insert b S) → Bool) → (↥S → Bool) :=
    Finset.restrict₂ (π := fun _ : W ↦ Bool) (Finset.subset_insert b S)
  have hmap_π : qSb.map π = qS := by
    simp only [qSb, qS, PMF.map_comp]; rfl
  change subsetEntropyReal p.toMeasure (insert b S) - subsetEntropyReal p.toMeasure S ≤
    (qS y₀).toReal * Real.log 2
  rw [hSb_ent, hS_ent]
  have hgroup := pmfShannonEntropyReal_grouping qSb π
  have hgroup_ent : pmfShannonEntropyReal (qSb.map π) = pmfShannonEntropyReal qS := by
    rw [hmap_π]
  have hdiff : pmfShannonEntropyReal qSb - pmfShannonEntropyReal qS =
      ∑ y : ↥S → Bool, if hy : qS y ≠ 0 then
        (qS y).toReal * pmfShannonEntropyReal (qSb.fiberCond π y (hmap_π.symm ▸ hy))
      else 0 := by
    have : (∑ y : ↥S → Bool, if hy : qS y ≠ 0 then
        (qS y).toReal * pmfShannonEntropyReal (qSb.fiberCond π y (hmap_π.symm ▸ hy)) else 0) =
        ∑ y : ↥S → Bool, if hy : qSb.map π y ≠ 0 then
          (qSb.map π y).toReal * pmfShannonEntropyReal (qSb.fiberCond π y hy) else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : qS y ≠ 0
      · have hy' : qSb.map π y ≠ 0 := hmap_π.symm ▸ hy
        rw [dite_eq_left hy, dite_eq_left hy']
        congr 1
        rw [hmap_π]
      · have hy' : ¬ qSb.map π y ≠ 0 := by rwa [hmap_π]
        rw [dite_eq_right hy, dite_eq_right hy']
    linarith [hgroup, hgroup_ent]
  rw [hdiff]
  have hzero : ∀ y : ↥S → Bool, y ≠ y₀ →
      (if hy : qS y ≠ 0 then
        (qS y).toReal * pmfShannonEntropyReal (qSb.fiberCond π y (hmap_π.symm ▸ hy))
      else 0) = 0 := by
    intro y hy_ne
    split_ifs with hy
    · have hex : ∃ v : ↥S, y v = true := by
        by_contra hnot
        apply hy_ne; funext v
        cases hvv : y v
        · rfl
        · exact False.elim (hnot ⟨v, hvv⟩)
      obtain ⟨v, hv⟩ := hex
      let c := qSb.fiberCond π y (hmap_π.symm ▸ hy)
      have hfalse : ∀ z ∈ c.support, z ⟨b, Finset.mem_insert_self b S⟩ = false := by
        intro z hz
        rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hz
        obtain ⟨hπz, hzq⟩ := hz
        have hne : Nonempty ↥H.indepSets := ⟨⟨∅, H.empty_mem_indepSets⟩⟩
        have hzq' : z ∈ ((PMF.uniformFintype ↥H.indepSets).map
            ((insert b S).restrict ∘ fun I w ↦ decide (w ∈ I.val))).support := by
          simpa only [qSb, p, indepUniformPMF, PMF.map_comp] using hzq
        obtain ⟨I, _, hIz⟩ := (PMF.mem_support_map_iff _ _ z).mp hzq'
        have hvI : v.val ∈ I.val := by
          have h1 : decide (v.val ∈ I.val) = y v := by
            have := congrFun hπz v
            rw [← hIz] at this
            simpa [π] using this
          rw [hv] at h1
          exact of_decide_eq_true h1
        have hbv : H.Adj b v.val := (mem_neighborFinset H b v.val).mp v.property
        have hbI : b ∉ I.val := fun hbI ↦
          (mem_indepSets_iff.mp I.property) hbI hvI hbv.ne hbv
        rw [← hIz]
        simp [hbI]
      have hinj : Set.InjOn (fun _ : ↥(insert b S) → Bool ↦ ()) c.support := by
        intro z₁ hz₁ z₂ hz₂ _
        have hz₁π : π z₁ = y := (PMF.support_fiberCond _ _ _ _ ▸ hz₁).1
        have hz₂π : π z₂ = y := (PMF.support_fiberCond _ _ _ _ ▸ hz₂).1
        funext ⟨w, hw⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · rw [hfalse z₁ hz₁, hfalse z₂ hz₂]
        · have h1 := congrFun hz₁π ⟨w, hwS⟩
          have h2 := congrFun hz₂π ⟨w, hwS⟩
          simpa [π] using h1.trans h2.symm
      have hc0 : pmfShannonEntropyReal c = 0 := by
        have hle : pmfShannonEntropyReal c ≤ 0 := by
          rw [← (pmfShannonEntropyReal_map_eq_iff c (fun _ ↦ ())).mpr hinj]
          simpa using pmfShannonEntropyReal_le_log_card (c.map fun _ ↦ ())
        exact le_antisymm hle (pmfShannonEntropyReal_nonneg c)
      rw [hc0, mul_zero]
    · rfl
  rw [Finset.sum_eq_single y₀ (fun y _ hy ↦ hzero y hy)
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  split_ifs with hy₀
  · let c₀ := qSb.fiberCond π y₀ (hmap_π.symm ▸ hy₀)
    let evalB : (↥(insert b S) → Bool) → Bool := fun z ↦ z ⟨b, Finset.mem_insert_self b S⟩
    have hinj : Set.InjOn evalB c₀.support := by
      intro z₁ hz₁ z₂ hz₂ heval
      have hz₁π : π z₁ = y₀ := (PMF.support_fiberCond _ _ _ _ ▸ hz₁).1
      have hz₂π : π z₂ = y₀ := (PMF.support_fiberCond _ _ _ _ ▸ hz₂).1
      funext ⟨w, hw⟩
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact heval
      · have h1 := congrFun hz₁π ⟨w, hwS⟩
        have h2 := congrFun hz₂π ⟨w, hwS⟩
        simpa [π] using h1.trans h2.symm
    have hcle : pmfShannonEntropyReal c₀ ≤ Real.log 2 := by
      rw [← (pmfShannonEntropyReal_map_eq_iff c₀ evalB).mpr hinj]
      simpa using pmfShannonEntropyReal_le_log_card (c₀.map evalB)
    exact mul_le_mul_of_nonneg_left hcle ENNReal.toReal_nonneg
  · exact mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))

private lemma exists_balanced_bipartition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) (hd : 1 ≤ d) :
    ∃ A B : Finset V, G.IsBipartiteWith A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
      Fintype.card V = 2 * B.card := by
  classical
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  let A : Finset V := s.toFinset
  let B : Finset V := t.toFinset
  have hAB : G.IsBipartiteWith A B := by simpa [A, B] using hst
  have hcov : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
    simp only [A, B, Set.mem_toFinset]
    have hdeg_pos : 0 < G.degree v := by rw [hreg v]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rwa [G.card_neighborFinset_eq_degree])
    exact isBipartiteWith_support_subset hst ⟨w, (mem_neighborFinset G v w).mp hw⟩
  have hcard_eq : A.card = B.card := by
    have hsum := isBipartiteWith_sum_degrees_eq hAB
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul,
      Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul] at hsum
    exact Nat.eq_of_mul_eq_mul_right (by omega) hsum
  have hcov_union : A ∪ B = Finset.univ := by
    ext v; simp [hcov v]
  have hcard_univ : Fintype.card V = 2 * B.card := by
    have hunion := congrArg Finset.card hcov_union
    rw [Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hAB.disjoint), Finset.card_univ,
      hcard_eq, ← two_mul] at hunion
    exact hunion.symm
  exact ⟨A, B, hAB, hcov, hcard_univ⟩

/-- **Kahn's entropy upper bound** for a `d`-regular bipartite graph with explicit bipartition
covering `V`: `G.indepSets.card ^ d ≤ (2 ^ (d + 1) - 1) ^ B.card`. -/
theorem IsRegularOfDegree.card_indepSets_pow_le_of_isBipartiteWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {A B : Finset V} (hAB : G.IsBipartiteWith A B) (hcov : ∀ v : V, v ∈ A ∨ v ∈ B) :
    G.indepSets.card ^ d ≤ (2 ^ (d + 1) - 1) ^ B.card := by
  classical
  have hcov_union : A ∪ B = Finset.univ := by ext v; simp [hcov v]
  have hdeg : ∀ v : V, (G.neighborFinset v).card = d := fun v ↦ by
    have h1 := hreg v
    rw [← card_neighborSet_eq_degree] at h1
    rw [card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree]
    convert h1
  have _ : Nonempty ↥G.indepSets := ⟨⟨∅, G.empty_mem_indepSets⟩⟩
  let ind : ↥G.indepSets → (V → Bool) := fun S v ↦ decide (v ∈ S.val)
  have hind_inj : Function.Injective ind := fun S₁ S₂ h ↦ Subtype.ext <| by
    ext v
    have hv := congrFun h v
    simpa [ind] using hv
  let p : PMF (V → Bool) := indepUniformPMF G
  let μ : Measure (V → Bool) := p.toMeasure
  let f : Finset V → ℝ := subsetEntropyReal μ
  have hf : IsPolymatroidRank f := isPolymatroidRank_subsetEntropyReal μ
  have hf_univ : f Finset.univ = Real.log G.indepSets.card := by
    have hp_eq : p = (PMF.uniformFintype ↥G.indepSets).map ind := rfl
    simp only [f, subsetEntropyReal_univ, μ, shannonEntropyReal_toMeasure, hp_eq,
      pmfShannonEntropyReal_map_of_injective _ hind_inj,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_coe]
  have hsubmod : f Finset.univ - f A ≤
      ∑ b ∈ B, (f (insert b (G.neighborFinset b)) - f (G.neighborFinset b)) := by
    rw [← hcov_union]
    exact polymatroid_union_sub_le_sum_insert_sub hf A B (fun b ↦ G.neighborFinset b)
      fun b hb ↦ isBipartiteWith_neighborFinset_subset' hAB hb
  have hshearer : (d : ℝ) * f A ≤ ∑ b ∈ B, f (G.neighborFinset b) := by
    let g : Finset ↥A → ℝ := fun S ↦ f (S.image Subtype.val)
    have hg : IsPolymatroidRank g := hf.subtype A
    let NA : V → Finset ↥A := fun b ↦ Finset.univ.filter fun a : ↥A ↦ a.val ∈ G.neighborFinset b
    have hNA_img : ∀ b ∈ B, (NA b).image Subtype.val = G.neighborFinset b := fun b hb ↦ by
      ext v
      simp only [Finset.mem_image, NA, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨w, _, hw, hweq⟩ ↦ hweq ▸ hw,
        fun hv ↦ ⟨v, isBipartiteWith_neighborFinset_subset' hAB hb hv, hv, rfl⟩⟩
    have hcovA : ∀ a : ↥A, d ≤ (B.filter fun b ↦ a ∈ NA b).card := fun a ↦ by
      have hfilt : B.filter (fun b ↦ a ∈ NA b) = G.neighborFinset a.val := by
        rw [isBipartiteWith_neighborFinset hAB a.property]
        ext b
        simp [NA, mem_neighborFinset, adj_comm]
      rw [hfilt, hdeg a.val]
    have hsh := hg.natCast_mul_univ_le_sum B NA hcovA
    rw [show g Finset.univ = f A by simp [g]] at hsh
    refine hsh.trans_eq (Finset.sum_congr rfl fun b hb ↦ ?_)
    simp [g, hNA_img b hb]
  have hlocal : ∀ b ∈ B,
      f (G.neighborFinset b) +
          (d : ℝ) * (f (insert b (G.neighborFinset b)) - f (G.neighborFinset b)) ≤
        Real.log ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := fun b _ ↦ by
    let S : Finset V := G.neighborFinset b
    let y₀ : ↥S → Bool := fun _ ↦ false
    have hmeas : Measurable (S.restrict : (V → Bool) → (↥S → Bool)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    have hfS : f S = pmfShannonEntropyReal (p.map S.restrict) := by
      simp only [f, subsetEntropyReal_eq_shannonEntropyReal, μ, PMF.toMeasure_map _ p hmeas,
        shannonEntropyReal_toMeasure]
    have hcond : f (insert b S) - f S ≤ ((p.map S.restrict) y₀).toReal * Real.log 2 :=
      kahn_local_cond_bound G b
    have hmul : (d : ℝ) * (f (insert b S) - f S) ≤
        (d : ℝ) * ((p.map S.restrict) y₀).toReal * Real.log 2 := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hcond (Nat.cast_nonneg d)
    have hcardS : Fintype.card (↥S → Bool) = 2 ^ d := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hdeg b]
    have hgibbs := pmfShannonEntropyReal_add_mul_log_two_le (p.map S.restrict) y₀ hcardS
    linarith
  have hlog : (d : ℝ) * Real.log G.indepSets.card ≤
      (B.card : ℝ) * Real.log ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by
    have hstep1 : (d : ℝ) * f Finset.univ ≤
        ∑ b ∈ B, (f (G.neighborFinset b) +
          (d : ℝ) * (f (insert b (G.neighborFinset b)) - f (G.neighborFinset b))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hmul_sub := mul_le_mul_of_nonneg_left hsubmod (Nat.cast_nonneg d)
      linarith
    have hstep2 : (∑ b ∈ B, (f (G.neighborFinset b) +
        (d : ℝ) * (f (insert b (G.neighborFinset b)) - f (G.neighborFinset b)))) ≤
        (B.card : ℝ) * Real.log ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by
      calc ∑ b ∈ B, (f (G.neighborFinset b) +
              (d : ℝ) * (f (insert b (G.neighborFinset b)) - f (G.neighborFinset b)))
          ≤ ∑ _b ∈ B, Real.log ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := Finset.sum_le_sum hlocal
        _ = (B.card : ℝ) * Real.log ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hf_univ]
    exact hstep1.trans hstep2
  have hcard_pos : (0 : ℝ) < G.indepSets.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, G.empty_mem_indepSets⟩)
  have hbase_pos : (0 : ℝ) < ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by
    have : 0 < 2 ^ (d + 1) - 1 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ, mul_two]; omega
    exact Nat.cast_pos.mpr this
  have hexp := Real.exp_le_exp.mpr hlog
  rw [← Real.log_pow, Real.exp_log (pow_pos hcard_pos d),
    ← Real.log_pow, Real.exp_log (pow_pos hbase_pos B.card)] at hexp
  exact_mod_cast hexp

/-- **Kahn's entropy upper bound** for a `d`-regular bipartite graph (exact natural-power form):
`G.indepSets.card ^ d ≤ (2 ^ (d + 1) - 1) ^ (Fintype.card V / 2)`. -/
theorem IsRegularOfDegree.card_indepSets_pow_le_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hbip : G.IsBipartite) :
    G.indepSets.card ^ d ≤ (2 ^ (d + 1) - 1) ^ (Fintype.card V / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨A, B, hAB, hcov, hcard_univ⟩ := exists_balanced_bipartition hreg hbip hd
    have hdiv : Fintype.card V / 2 = B.card := by rw [hcard_univ]; omega
    rw [hdiv]
    exact hreg.card_indepSets_pow_le_of_isBipartiteWith hAB hcov

/-- **Kahn's entropy upper bound** for a `d`-regular bipartite graph (`Real.rpow` form, `1 ≤ d`):
`(G.indepSets.card : ℝ) ≤ ((2 ^ (d + 1) - 1 : ℕ) : ℝ) ^ ((Fintype.card V : ℝ) / (2 * d : ℝ))`. -/
theorem IsRegularOfDegree.card_indepSets_le_rpow_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hbip : G.IsBipartite) (hd : 1 ≤ d) :
    (G.indepSets.card : ℝ) ≤
      ((2 ^ (d + 1) - 1 : ℕ) : ℝ) ^ ((Fintype.card V : ℝ) / (2 * d : ℝ)) := by
  obtain ⟨A, B, hAB, hcov, hcard_univ⟩ := exists_balanced_bipartition hreg hbip hd
  have hreal : (G.indepSets.card : ℝ) ^ d ≤ ((2 ^ (d + 1) - 1 : ℕ) : ℝ) ^ B.card := by
    exact_mod_cast hreg.card_indepSets_pow_le_of_isBipartiteWith hAB hcov
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) d) hreal
    (inv_nonneg.mpr hd_pos.le)
  rw [← Real.rpow_natCast (G.indepSets.card : ℝ) d,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hd_pos.ne', Real.rpow_one,
    ← Real.rpow_natCast ((2 ^ (d + 1) - 1 : ℕ) : ℝ) B.card,
    ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
  refine hpow.trans_eq ?_
  congr 1
  rw [hcard_univ, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hd_pos.ne']

end KahnBipartite

/-! ### 4. Zhao's Upper Bound for General Regular Graphs -/

section ZhaoGeneral

/-- **Zhao's upper bound** for arbitrary finite `d`-regular graphs (exact natural-power form):
`G.indepSets.card ^ (2 * d) ≤ (2 ^ (d + 1) - 1) ^ Fintype.card V`. -/
theorem IsRegularOfDegree.card_indepSets_pow_two_mul_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.indepSets.card ^ (2 * d) ≤ (2 ^ (d + 1) - 1) ^ Fintype.card V := by
  classical
  have hreg2 : G.bipartiteDoubleCover.IsRegularOfDegree d := hreg.bipartiteDoubleCover
  let A : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inl
  let B : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inr
  have hAB : G.bipartiteDoubleCover.IsBipartiteWith A B := by
    have h := G.isBipartiteWith_bipartiteDoubleCover
    have hA : (A : Set (V ⊕ V)) = {x | x.isLeft} := by ext (v | v) <;> simp [A]
    have hB : (B : Set (V ⊕ V)) = {x | x.isRight} := by ext (v | v) <;> simp [B]
    rwa [hA, hB]
  have hcov : ∀ x : V ⊕ V, x ∈ A ∨ x ∈ B := by rintro (v | v) <;> simp [A, B]
  have hBcard : B.card = Fintype.card V := by simp [B]
  have hkahn : G.bipartiteDoubleCover.indepSets.card ^ d ≤ (2 ^ (d + 1) - 1) ^ Fintype.card V :=
    hBcard ▸ hreg2.card_indepSets_pow_le_of_isBipartiteWith hAB hcov
  have hzhao : G.indepSets.card ^ 2 ≤ G.bipartiteDoubleCover.indepSets.card :=
    sq_card_indepSets_le_card_indepSets_bipartiteDoubleCover G
  calc G.indepSets.card ^ (2 * d)
      = (G.indepSets.card ^ 2) ^ d := by rw [pow_mul]
    _ ≤ G.bipartiteDoubleCover.indepSets.card ^ d := Nat.pow_le_pow_left hzhao d
    _ ≤ (2 ^ (d + 1) - 1) ^ Fintype.card V := hkahn

/-- **Zhao's upper bound** for arbitrary finite `d`-regular graphs (`Real.rpow` form, `1 ≤ d`):
`(G.indepSets.card : ℝ) ≤ ((2 ^ (d + 1) - 1 : ℕ) : ℝ) ^ ((Fintype.card V : ℝ) / (2 * d : ℝ))`. -/
theorem IsRegularOfDegree.card_indepSets_le_rpow {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    (G.indepSets.card : ℝ) ≤
      ((2 ^ (d + 1) - 1 : ℕ) : ℝ) ^ ((Fintype.card V : ℝ) / (2 * d : ℝ)) := by
  have hreal : (G.indepSets.card : ℝ) ^ (2 * d) ≤
      ((2 ^ (d + 1) - 1 : ℕ) : ℝ) ^ Fintype.card V := by
    exact_mod_cast hreg.card_indepSets_pow_two_mul_le
  have h2d_pos : (0 : ℝ) < (2 * d : ℝ) := by positivity
  have h2d_nat : ((2 * d : ℕ) : ℝ) = (2 * d : ℝ) := by push_cast; rfl
  have hpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) (2 * d)) hreal
    (inv_nonneg.mpr h2d_pos.le)
  rw [← Real.rpow_natCast (G.indepSets.card : ℝ) (2 * d), h2d_nat,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ h2d_pos.ne', Real.rpow_one,
    ← Real.rpow_natCast ((2 ^ (d + 1) - 1 : ℕ) : ℝ) (Fintype.card V),
    ← Real.rpow_mul (Nat.cast_nonneg _), ← div_eq_mul_inv] at hpow
  exact hpow

end ZhaoGeneral

/-! ### 5. Nontrivial Witnesses (Equality, Strict Inequality, and Sharpness) -/

section Witnesses

/-- The complete graph `⊤` on a finite type `V` has exactly `Fintype.card V + 1` independent sets
(namely `∅` and the singletons `{v}`). -/
theorem card_indepSets_top_eq_succ (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).indepSets.card = Fintype.card V + 1 := by
  classical
  have hset : (⊤ : SimpleGraph V).indepSets =
      insert ∅ (Finset.univ.image fun v : V ↦ ({v} : Finset V)) := by
    ext S
    rw [mem_indepSets_iff, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hS
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨v, Finset.mem_univ v, ?_⟩
        ext w
        simp only [Finset.mem_singleton]
        exact ⟨fun hw ↦ hw ▸ hv, fun hw ↦ by
          by_contra hne
          exact hS hw hv hne hne⟩
    · rintro (rfl | ⟨v, _, rfl⟩)
      · simp [IsIndepSet]
      · simp [IsIndepSet]
  rw [hset, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- Exact equality witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`, `1`-regular bipartite):
`3 ^ 2 = (2 ^ 2 - 1) ^ 2`. -/
theorem card_indepSets_top_fin_two_pow_eq :
    (⊤ : SimpleGraph (Fin 2)).indepSets.card ^ (2 * 1) =
      (2 ^ (1 + 1) - 1) ^ Fintype.card (Fin 2) := by
  rw [card_indepSets_top_eq_succ, Fintype.card_fin]
  norm_num

/-- Strict inequality witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`, `2`-regular non-bipartite):
`4 ^ 4 = 256 < 343 = 7 ^ 3`. -/
theorem card_indepSets_top_fin_three_pow_lt :
    (⊤ : SimpleGraph (Fin 3)).indepSets.card ^ (2 * 2) <
      (2 ^ (2 + 1) - 1) ^ Fintype.card (Fin 3) := by
  rw [card_indepSets_top_eq_succ, Fintype.card_fin]
  norm_num

/-- Sharpness witness for the `1 ≤ d` hypothesis in `IsRegularOfDegree.card_indepSets_le_rpow`:
the `0`-regular empty graph `⊥ : SimpleGraph (Fin 2)` has `4` independent sets, exceeding the
totalized `d = 0` right-hand side `1`. -/
theorem not_card_indepSets_le_rpow_bot_fin_two :
    ¬ (((⊥ : SimpleGraph (Fin 2)).indepSets.card : ℝ) ≤
      ((2 ^ (0 + 1) - 1 : ℕ) : ℝ) ^ ((Fintype.card (Fin 2) : ℝ) / (2 * (0 : ℕ) : ℝ))) := by
  have hbot : (⊥ : SimpleGraph (Fin 2)).indepSets = Finset.univ := by
    ext S; simp [IsIndepSet, Set.Pairwise]
  rw [hbot, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  norm_num

end Witnesses

end SimpleGraph
