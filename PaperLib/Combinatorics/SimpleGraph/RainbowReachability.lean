module

public import PaperLib.Combinatorics.EdgeColoring.RainbowCycle
public import PaperLib.Combinatorics.SimpleGraph.SublinearExpander
public import PaperLib.Probability.ProbabilityMassFunction.ProductChain

import PaperLib.Combinatorics.SimpleGraph.BipartiteSampling

/-!
# Rainbow Walk Reachability and Step-by-2 Expectation Growth

This module develops palette-restricted rainbow walk reachability `SimpleGraph.rainbowReachable` on
finite edge-colored simple graphs and proves the step-by-2 truncated expectation recurrence
(Alon–Bucić–Sauermann–Zakharov–Zamir, *Proc. London Math. Soc.* (3) 130 (2025), e70010, Lemma 6.1
and Claims 7.1–7.3) for properly edge-colored robust sublinear expanders:

1. **Palette-restricted rainbow reachability (`SimpleGraph.rainbowReachable`)**: defines the finset
   of vertices reachable from a base vertex `x` by rainbow walks whose edge colors lie in
   `A: Set α`, together with base-vertex membership, palette monotonicity, single-color blocking,
   single-edge extension, disjoint-palette closed-walk concatenation
   (`hasRainbowCycle_of_mem_rainbowReachable_inter`), and a concrete `K_3` witness.
2. **Step-by-2 recurrence (`IsRobustSublinearExpander.le_rainbowReachable_step_by_two`)**:
   combines the red/blue boundary dichotomy
   (`IsRobustSublinearExpander.exists_bipartite_red_or_blue_subset`), unclustered bipartite edge
   sampling (`le_distProb_exists_unclustered_bipartite_subset`), and nested random color chains
   (`nestedChainWeight`) to establish Claims 7.1–7.3 and Lemma 6.1.

## Main declarations

* `SimpleGraph.rainbowReachable`
* `SimpleGraph.rainbowReachable_def`
* `SimpleGraph.mem_rainbowReachable_iff`
* `SimpleGraph.mem_rainbowReachable_self`
* `SimpleGraph.card_rainbowReachable_pos`
* `SimpleGraph.rainbowReachable_mono`
* `SimpleGraph.notMem_rainbowReachable_of_subset_diff`
* `SimpleGraph.mem_rainbowReachable_of_adj_of_mem_diff`
* `SimpleGraph.hasRainbowCycle_of_mem_rainbowReachable_inter`
* `SimpleGraph.exists_nontrivial_rainbowReachable_witness`
* `SimpleGraph.IsRobustSublinearExpander.le_rainbowReachable_step_by_two`

## Source correspondence

*
  `SimpleGraph.IsRobustSublinearExpander.le_rainbowReachable_step_by_two`
  (Alon–Bucić–Sauermann–Zakharov–Zamir, *Proc. London Math. Soc.* (3) 130 (2025), e70010,
  Lemma 6.1 and Claims 7.1–7.3).
-/

@[expose] public section

open scoped Finset
open ProbabilityTheory PaperLib.ProbabilityTheory

namespace SimpleGraph

/-! ### 1. Palette-Restricted Rainbow Walk Reachability -/

section WalkAlgebra

variable {V α : Type*}

/-- For a finite simple graph `G`, edge labeling `c : G.EdgeLabeling α`, base vertex `x : V`, and
color subset `A : Set α`, `G.rainbowReachable c x A` is the finset of vertices `v : V` reachable
from `x` by a rainbow walk `p : G.Walk x v` whose edge colors all lie in `A`. -/
noncomputable def rainbowReachable [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling α)
    (x : V) (A : Set α) : Finset V :=
  @Finset.filter V
    (fun v ↦ ∃ p : G.Walk x v, p.IsRainbow c ∧ ∀ e ∈ p.edgeList, c e ∈ A)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `SimpleGraph.rainbowReachable`. -/
theorem rainbowReachable_def [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling α)
    (x : V) (A : Set α) :
    G.rainbowReachable c x A =
      @Finset.filter V
        (fun v ↦ ∃ p : G.Walk x v, p.IsRainbow c ∧ ∀ e ∈ p.edgeList, c e ∈ A)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `SimpleGraph.rainbowReachable`. -/
@[simp, grind =]
theorem mem_rainbowReachable_iff [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling α}
    {x v : V} {A : Set α} :
    v ∈ G.rainbowReachable c x A ↔
      ∃ p : G.Walk x v, p.IsRainbow c ∧ ∀ e ∈ p.edgeList, c e ∈ A := by
  simp [rainbowReachable]

/-- The base vertex `x` always belongs to `G.rainbowReachable c x A` via the empty walk. -/
theorem mem_rainbowReachable_self [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling α)
    (x : V) (A : Set α) : x ∈ G.rainbowReachable c x A :=
  mem_rainbowReachable_iff.mpr ⟨Walk.nil, Walk.isRainbow_nil c, by simp [Walk.edgeList_nil]⟩

/-- The rainbow-reachable vertex set is nonempty (`1 ≤ #...`) for every palette `A`. -/
theorem card_rainbowReachable_pos [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling α)
    (x : V) (A : Set α) : 1 ≤ #(G.rainbowReachable c x A) :=
  Finset.card_pos.mpr ⟨x, G.mem_rainbowReachable_self c x A⟩

/-- Monotonicity of `SimpleGraph.rainbowReachable` with respect to color-palette inclusion. -/
theorem rainbowReachable_mono [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling α} {x : V}
    {A B : Set α} (hAB : A ⊆ B) :
    G.rainbowReachable c x A ⊆ G.rainbowReachable c x B := by
  intro v hv
  obtain ⟨p, hpR, hpA⟩ := mem_rainbowReachable_iff.mp hv
  exact mem_rainbowReachable_iff.mpr ⟨p, hpR, fun e he ↦ hAB (hpA e he)⟩

/-- **Color-drop blocking**: if `v` is not reachable using `A \ {col}` and `A' ⊆ A \ {col}`, then
`v` is not reachable using `A'`. -/
theorem notMem_rainbowReachable_of_subset_diff [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {x v : V} {A A' : Set α} {col : α}
    (hv : v ∉ G.rainbowReachable c x (A \ {col})) (hsub : A' ⊆ A \ {col}) :
    v ∉ G.rainbowReachable c x A' :=
  fun hmem ↦ hv (rainbowReachable_mono hsub hmem)

/-- **Single-edge rainbow extension**: if `h : G.Adj v v'`, `v` is rainbow-reachable using
`A \ {c ⟨s(v, v'), h⟩}`, `A \ {c ⟨s(v, v'), h⟩} ⊆ A'`, and `c ⟨s(v, v'), h⟩ ∈ A'`, then `v'` is
rainbow-reachable using `A'`. -/
theorem mem_rainbowReachable_of_adj_of_mem_diff [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {x v v' : V} {A A' : Set α} (h : G.Adj v v')
    (hv : v ∈ G.rainbowReachable c x (A \ {c ⟨s(v, v'), h⟩}))
    (hsub : A \ {c ⟨s(v, v'), h⟩} ⊆ A') (hcol : c ⟨s(v, v'), h⟩ ∈ A') :
    v' ∈ G.rainbowReachable c x A' := by
  obtain ⟨p, hpR, hpA⟩ := mem_rainbowReachable_iff.mp hv
  refine mem_rainbowReachable_iff.mpr ⟨p.concat h, ?_, ?_⟩
  · rw [Walk.isRainbow_iff, Walk.edgeList_concat, List.concat_eq_append, List.map_append,
      List.map_singleton, List.nodup_append']
    refine ⟨hpR, List.nodup_singleton _, ?_⟩
    rw [List.disjoint_right]
    intro col' hcol' hmem_map
    rw [List.mem_singleton] at hcol'
    subst hcol'
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem_map
    exact (hpA e he).2 (Set.mem_singleton_iff.mpr heq)
  · intro e he
    rw [Walk.edgeList_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hsub (hpA e he)
    · exact hcol

/-- **Disjoint-palette closed-walk concatenation**: if some `v ≠ x` belongs to both
`G.rainbowReachable c x A` and `G.rainbowReachable c x Aᶜ`, then `G` contains a rainbow cycle
under `c`. -/
theorem hasRainbowCycle_of_mem_rainbowReachable_inter [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {x v : V} {A : Set α} (hne : v ≠ x)
    (h₁ : v ∈ G.rainbowReachable c x A) (h₂ : v ∈ G.rainbowReachable c x Aᶜ) :
    PaperLib.SimpleGraph.HasRainbowCycle G c := by
  obtain ⟨p₁, hp₁R, hp₁A⟩ := mem_rainbowReachable_iff.mp h₁
  obtain ⟨p₂, hp₂R, hp₂A⟩ := mem_rainbowReachable_iff.mp h₂
  rw [PaperLib.SimpleGraph.hasRainbowCycle_iff_exists_closed_not_nil]
  refine ⟨x, p₁.append p₂.reverse, ?_, ?_⟩
  · intro hnil
    cases p₁ with
    | nil => exact hne rfl
    | cons _ _ => cases hnil
  · rw [Walk.isRainbow_append]
    refine ⟨hp₁R, hp₂R.reverse, ?_⟩
    rw [List.disjoint_left]
    intro col hcol₁ hcol₂
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hcol₁
    rw [Walk.edgeList_reverse, List.map_reverse, List.mem_reverse] at hcol₂
    obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp hcol₂
    exact hp₂A e₂ he₂ (heq ▸ hp₁A e₁ he₁)

/-- Concrete non-vacuity and non-tautology witness for `SimpleGraph.rainbowReachable` on `K_3`
under `topFinThreeEdgeColoring`: the empty palette reaches only `{0}` (`# = 1`), whereas the
two-color palette `{1, 2}` reaches all `3` vertices. -/
theorem exists_nontrivial_rainbowReachable_witness :
    #((⊤ : SimpleGraph (Fin 3)).rainbowReachable topFinThreeEdgeColoring 0 ∅) = 1 ∧
      #((⊤ : SimpleGraph (Fin 3)).rainbowReachable topFinThreeEdgeColoring 0
        ({1, 2} : Set (Fin 3))) = 3 := by
  constructor
  · have heq : (⊤ : SimpleGraph (Fin 3)).rainbowReachable topFinThreeEdgeColoring 0 ∅ = {0} := by
      ext v
      simp only [mem_rainbowReachable_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨p, -, hp⟩
        cases p with
        | nil => rfl
        | cons h _ =>
          exact (hp ⟨s(0, _), h⟩ (by simp [Walk.edgeList_cons])).elim
      · rintro rfl
        exact ⟨Walk.nil, Walk.isRainbow_nil _, by simp [Walk.edgeList_nil]⟩
    rw [heq, Finset.card_singleton]
  · refine le_antisymm (Finset.card_le_univ _) ?_
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆
        (⊤ : SimpleGraph (Fin 3)).rainbowReachable topFinThreeEdgeColoring 0
          ({1, 2} : Set (Fin 3)) := by
      intro v _
      fin_cases v
      · exact mem_rainbowReachable_self _ _ 0 _
      · refine mem_rainbowReachable_iff.mpr
          ⟨(by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1).toWalk, Walk.isRainbow_toWalk _ _, ?_⟩
        intro e he
        simp only [Adj.toWalk, Walk.edgeList_cons, Walk.edgeList_nil, List.mem_singleton] at he
        subst he
        change topFinThreeEdgeColoring.get 0 1 (by decide) ∈ ({1, 2} : Set (Fin 3))
        rw [topFinThreeEdgeColoring_get]
        decide
      · refine mem_rainbowReachable_iff.mpr
          ⟨(by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2).toWalk, Walk.isRainbow_toWalk _ _, ?_⟩
        intro e he
        simp only [Adj.toWalk, Walk.edgeList_cons, Walk.edgeList_nil, List.mem_singleton] at he
        subst he
        change topFinThreeEdgeColoring.get 0 2 (by decide) ∈ ({1, 2} : Set (Fin 3))
        rw [topFinThreeEdgeColoring_get]
        decide
    exact Finset.card_le_card hsub

end WalkAlgebra

/-! ### 2. Fiber Decomposition and Bipartite Star Helpers -/

section Helpers

private lemma distProb_mono_support {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) {P Q : Ω → Prop} (h : ∀ ω, p ω ≠ 0 → P ω → Q ω) :
    distProb p P ≤ distProb p Q := by
  classical
  rw [distProb_def, distProb_def]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h0 : p ω = 0
  · simp [h0]
  · by_cases hP : P ω
    · rw [ite_eq_left hP, ite_eq_left (h ω h0 hP)]
    · rw [ite_eq_right hP]
      split_ifs
      · exact hp.nonneg ω
      · exact le_rfl

private lemma distExpect_le_support {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) {X Y : Ω → ℝ} (h : ∀ ω, p ω ≠ 0 → X ω ≤ Y ω) :
    distExpect p X ≤ distExpect p Y := by
  rw [distExpect_def, distExpect_def]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h0 : p ω = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h ω h0) (hp.nonneg ω)

private lemma distExpect_const {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p) (c : ℝ) :
    distExpect p (fun _ ↦ c) = c := by
  rw [distExpect_def, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

private lemma distExpect_add {Ω : Type*} [Fintype Ω] (p X Y : Ω → ℝ) :
    distExpect p (fun ω ↦ X ω + Y ω) = distExpect p X + distExpect p Y := by
  simp only [distExpect_def, mul_add, Finset.sum_add_distrib]

private lemma distExpect_sub {Ω : Type*} [Fintype Ω] (p X Y : Ω → ℝ) :
    distExpect p (fun ω ↦ X ω - Y ω) = distExpect p X - distExpect p Y := by
  simp only [distExpect_def, mul_sub, Finset.sum_sub_distrib]

private lemma distExpect_const_mul {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (c : ℝ) (X : Ω → ℝ) :
    distExpect p (fun ω ↦ c * X ω) = c * distExpect p X := by
  rw [distExpect_def, distExpect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma distExpect_card_filter_eq_sum_distProb {Ω V : Type*} [Fintype Ω]
    (p : Ω → ℝ) (S : Finset V) (P : V → Ω → Prop) [∀ v ω, Decidable (P v ω)] :
    distExpect p (fun ω ↦ (#(S.filter fun v ↦ P v ω) : ℝ)) =
      ∑ v ∈ S, distProb p (P v) := by
  rw [distExpect_def]
  have hcard : ∀ ω : Ω, (#(S.filter fun v ↦ P v ω) : ℝ) =
      ∑ v ∈ S, @ite ℝ (P v ω) (Classical.propDecidable _) 1 0 := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : P v ω
    · simp only [hv, ↓reduceIte, Nat.cast_one]
    · simp only [hv, ↓reduceIte, Nat.cast_zero]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [distProb_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hv : P v ω
  · rw [ite_eq_left hv, ite_eq_left hv, mul_one]
  · rw [ite_eq_right hv, ite_eq_right hv, mul_zero]

private lemma mem_fiber_of_piWeight_condCoordWeight_ne_zero {ι S : Type*} [Fintype ι]
    [Fintype S] {w : ι → S → ℝ} {A : ι → S → Prop} {ω : ι → S}
    (hne : piWeight (fun i ↦ condCoordWeight (w i) (A i)) ω ≠ 0) (i : ι) :
    A i (ω i) := by
  by_contra hnot
  apply hne
  rw [piWeight_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [condCoordWeight_def, ite_eq_right hnot])

private lemma distProb_le_of_fiber_cond {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i))
    (fib : S → Bool) {E : (ι → S) → Prop} {C : ℝ}
    (hpos : ∀ (B : ι → Bool) (i : ι), 0 < distProb (w i) (fun s ↦ fib s = B i))
    (hcond : ∀ B : ι → Bool,
      distProb (piWeight fun i ↦ condCoordWeight (w i) (fun s ↦ fib s = B i)) E ≤ C) :
    distProb (piWeight w) E ≤ C := by
  have hpartition : ∀ (F : (ι → S) → Prop),
      (∑ B : ι → Bool, distProb (piWeight w) (fun ω ↦ (∀ i, fib (ω i) = B i) ∧ F ω)) =
        distProb (piWeight w) F := by
    intro F
    simp only [distProb_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    let B₀ : ι → Bool := fun i ↦ fib (ω i)
    have hpt : ∀ B : ι → Bool,
        (@ite ℝ ((∀ i, fib (ω i) = B i) ∧ F ω) (Classical.propDecidable _) (piWeight w ω) 0) =
          if B = B₀ then
            @ite ℝ (F ω) (Classical.propDecidable _) (piWeight w ω) 0
          else 0 := by
      intro B
      by_cases hB : B = B₀
      · subst hB
        by_cases hF : F ω
        · have hall : (∀ i, fib (ω i) = B₀ i) ∧ F ω := ⟨fun _ ↦ rfl, hF⟩
          rw [ite_eq_left hall, ite_eq_left rfl, ite_eq_left hF]
        · have hnall : ¬ ((∀ i, fib (ω i) = B₀ i) ∧ F ω) := fun h ↦ hF h.2
          rw [ite_eq_right hnall, ite_eq_left rfl, ite_eq_right hF]
      · have hnall : ¬ ((∀ i, fib (ω i) = B i) ∧ F ω) := by
          intro h
          exact hB (funext fun i ↦ (h.1 i).symm)
        rw [ite_eq_right hnall, ite_eq_right hB]
    simp_rw [hpt]
    rw [Finset.sum_ite_eq' Finset.univ B₀]
    simp
  have hsum_one : (∑ B : ι → Bool, distProb (piWeight w) (fun ω ↦ ∀ i, fib (ω i) = B i)) = 1 := by
    have hp := hpartition (fun _ ↦ True)
    simp only [and_true] at hp
    rw [hp, distProb_def]
    simp only [↓reduceIte]
    exact (isProbDist_piWeight hw).sum_eq_one
  rw [← hpartition E]
  calc (∑ B : ι → Bool, distProb (piWeight w) (fun ω ↦ (∀ i, fib (ω i) = B i) ∧ E ω))
      = ∑ B : ι → Bool,
          distProb (piWeight fun i ↦ condCoordWeight (w i) (fun s ↦ fib s = B i)) E *
            distProb (piWeight w) (fun ω ↦ ∀ i, fib (ω i) = B i) := by
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        exact (distProb_condCoordWeight_mul hw (hpos B) E).symm
    _ ≤ ∑ B : ι → Bool, C * distProb (piWeight w) (fun ω ↦ ∀ i, fib (ω i) = B i) := by
        refine Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_right (hcond B)
          (IsProbDist.distProb_nonneg (isProbDist_piWeight hw) _)
    _ = C := by rw [← Finset.mul_sum, hsum_one, mul_one]

private lemma sum_ite_fiber_nonneg_of_cond_nonneg {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i))
    (fib : S → Bool × Bool) (Good : (ι → Bool × Bool) → Prop) (Y : (ι → S) → ℝ)
    (hpos : ∀ B : ι → Bool × Bool, Good B → ∀ i, 0 < distProb (w i) (fun s ↦ fib s = B i))
    (hcond : ∀ B : ι → Bool × Bool, Good B →
      0 ≤ distExpect (piWeight fun i ↦ condCoordWeight (w i) (fun s ↦ fib s = B i)) Y) :
    0 ≤ ∑ ω : ι → S,
      @ite ℝ (Good (fun i ↦ fib (ω i))) (Classical.propDecidable _) (piWeight w ω * Y ω) 0 := by
  classical
  have hdecomp : (∑ ω : ι → S,
        @ite ℝ (Good (fun i ↦ fib (ω i))) (Classical.propDecidable _) (piWeight w ω * Y ω) 0) =
      ∑ B ∈ Finset.univ.filter Good,
        ∑ ω : ι → S,
          @ite ℝ (∀ i, fib (ω i) = B i) (Classical.propDecidable _) (piWeight w ω * Y ω) 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    let B₀ : ι → Bool × Bool := fun i ↦ fib (ω i)
    have hpt : ∀ B : ι → Bool × Bool,
        (@ite ℝ (∀ i, fib (ω i) = B i) (Classical.propDecidable _) (piWeight w ω * Y ω) 0) =
          if B = B₀ then piWeight w ω * Y ω else 0 := by
      intro B
      by_cases hB : B = B₀
      · subst hB
        have hall : ∀ i, fib (ω i) = B₀ i := fun _ ↦ rfl
        rw [ite_eq_left hall, ite_eq_left rfl]
      · have hnall : ¬ ∀ i, fib (ω i) = B i := fun h ↦ hB (funext fun i ↦ (h i).symm)
        rw [ite_eq_right hnall, ite_eq_right hB]
    simp_rw [hpt]
    rw [Finset.sum_ite_eq' (Finset.univ.filter Good) B₀]
    by_cases hG : Good B₀
    · have hmem : B₀ ∈ Finset.univ.filter Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩
      rw [ite_eq_left hG, ite_eq_left hmem]
    · have hnmem : B₀ ∉ Finset.univ.filter Good := fun hm ↦ hG (Finset.mem_filter.mp hm).2
      rw [ite_eq_right hG, ite_eq_right hnmem]
  rw [hdecomp]
  refine Finset.sum_nonneg fun B hB ↦ ?_
  have hGB : Good B := (Finset.mem_filter.mp hB).2
  have hsum_eq : (∑ ω : ι → S,
        @ite ℝ (∀ i, fib (ω i) = B i) (Classical.propDecidable _) (piWeight w ω * Y ω) 0) =
      distExpect (piWeight fun i ↦ condCoordWeight (w i) (fun s ↦ fib s = B i)) Y *
        distProb (piWeight w) (fun ω ↦ ∀ i, fib (ω i) = B i) := by
    rw [distExpect_condCoordWeight_mul hw (hpos B hGB) Y]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ∀ i, fib (ω i) = B i <;> simp [hω]
  rw [hsum_eq]
  exact mul_nonneg (hcond B hGB) (IsProbDist.distProb_nonneg (isProbDist_piWeight hw) _)

private lemma injOn_edgeColor_filter {V α : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) (a₀ : α)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (v : V) :
    Set.InjOn (fun e ↦ if h : e ∈ G.edgeSet then c ⟨e, h⟩ else a₀)
      (F.filter (fun e ↦ v ∈ e) : Set (Sym2 V)) := by
  intro e₁ he₁ e₂ he₂ hcol
  by_contra hne
  have ⟨he₁F, hv₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
  have ⟨he₂F, hv₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
  have hm₁ : e₁ ∈ G.edgeSet := mem_edgeFinset.mp (hF he₁F)
  have hm₂ : e₂ ∈ G.edgeSet := mem_edgeFinset.mp (hF he₂F)
  simp only [hm₁, hm₂, ↓reduceDIte] at hcol
  have hadj : G.lineGraph.Adj ⟨e₁, hm₁⟩ ⟨e₂, hm₂⟩ :=
    lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), v, hv₁, hv₂⟩
  exact hc hadj hcol

private lemma sum_left_stars_eq_card {V : Type*} [DecidableEq V] (U : Finset V)
    (F : Finset (Sym2 V)) (hbdry : ∀ e ∈ F, ∃ u ∈ U, ∃ w ∉ U, e = s(u, w)) :
    (∑ u ∈ U, (#(F.filter fun e ↦ u ∈ e) : ℝ)) = (#F : ℝ) := by
  have hdisj : (U : Set V).PairwiseDisjoint (fun u ↦ F.filter fun e ↦ u ∈ e) := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (F.filter fun e ↦ u₁ ∈ e) (F.filter fun e ↦ u₂ ∈ e)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have ⟨heF, h₁⟩ := Finset.mem_filter.mp he₁
    have ⟨_, h₂⟩ := Finset.mem_filter.mp he₂
    obtain ⟨u, _, w, hwU, rfl⟩ := hbdry e heF
    have hu₁_eq : u₁ = u := by
      rcases Sym2.mem_iff.mp h₁ with rfl | rfl
      · rfl
      · exact (hwU hu₁).elim
    have hu₂_eq : u₂ = u := by
      rcases Sym2.mem_iff.mp h₂ with rfl | rfl
      · rfl
      · exact (hwU hu₂).elim
    exact hne (hu₁_eq.trans hu₂_eq.symm)
  have hbi : U.biUnion (fun u ↦ F.filter fun e ↦ u ∈ e) = F := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun ⟨_, _, heF, _⟩ ↦ heF, fun heF ↦ ?_⟩
    obtain ⟨u, huU, w, _, rfl⟩ := hbdry e heF
    exact ⟨u, huU, heF, Sym2.mem_mk_left u w⟩
  have hnat : (∑ u ∈ U, #(F.filter fun e ↦ u ∈ e)) = #F := by
    rw [← Finset.card_biUnion hdisj, hbi]
  exact_mod_cast hnat

private lemma sum_right_stars_eq_card {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V)
    (F : Finset (Sym2 V)) (hbdry : ∀ e ∈ F, ∃ u ∈ U, ∃ w ∉ U, e = s(u, w)) :
    (∑ w ∈ Finset.univ \ U, (#(F.filter fun e ↦ w ∈ e) : ℝ)) = (#F : ℝ) := by
  have hbdry' : ∀ e ∈ F, ∃ w ∈ Finset.univ \ U, ∃ u ∉ Finset.univ \ U, e = s(w, u) := by
    intro e he
    obtain ⟨u, huU, w, hwU, rfl⟩ := hbdry e he
    refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩, u, ?_, Sym2.eq_swap⟩
    intro hu'
    exact (Finset.mem_sdiff.mp hu').2 huU
  exact sum_left_stars_eq_card (Finset.univ \ U) F hbdry'

end Helpers

/-! ### 3. Step-by-2 Truncated Expectation Growth (ABSZZ Lemma 6.1 and Claims 7.1–7.3) -/

section StepByTwo

private def setOfBool {α : Type*} (B : α → Bool) : Set α :=
  {a | B a = true}

private def chainSet {α : Type*} {T : ℕ} (m : ℕ) (ω : α → Fin (T + 2)) : Set α :=
  {a | m < (ω a).val}

private lemma chainSet_eq_setOfBool {α : Type*} {T : ℕ} (m : ℕ) (ω : α → Fin (T + 2)) :
    chainSet m ω = setOfBool (fun a ↦ decide (m < (ω a).val)) := by
  ext a
  simp [chainSet, setOfBool]

private lemma chainSet_anti {α : Type*} {T : ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (ω : α → Fin (T + 2)) : chainSet m₂ ω ⊆ chainSet m₁ ω :=
  fun _ ha ↦ lt_of_le_of_lt h ha

private def badPairEvent {V α : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.EdgeLabeling α) (x : V) (col : Sym2 V → α) (ε : ℝ) (L D : ℕ)
    (B₁ B₂ : α → Bool) : Prop :=
  let U := G.rainbowReachable c x (setOfBool B₂)
  (∃ Fblue ⊆ G.edgeFinset,
      (∀ e ∈ Fblue, ∃ u ∈ U, ∃ w ∉ U,
        e = s(u, w) ∧ u ∈ G.rainbowReachable c x (setOfBool B₂ \ {col e})) ∧
      (ε / 7) * G.avgDegree * (#U : ℝ) ≤ (#Fblue : ℝ) ∧
      ∀ w ∉ U, #(Fblue.filter fun e ↦ w ∈ e) ≤ D) ∧
    ¬ ∃ F' ⊆ G.edgeFinset,
      (∀ e ∈ F', ∃ u ∈ U, ∃ w ∉ U,
        e = s(u, w) ∧ u ∈ G.rainbowReachable c x (setOfBool B₂ \ {col e}) ∧
        B₁ (col e) = true) ∧
      (ε / 100) * (L : ℝ) * (#U : ℝ) ≤ (#F' : ℝ) ∧
      ∀ w ∉ U, #(F'.filter fun e ↦ w ∈ e) ≤ 2 * L

private lemma stepRetention_bounds {T : ℕ} (hT : 2 ≤ T) :
    (0 : ℝ) < (T : ℝ) ∧ 0 < 1 - 1 / (T : ℝ) ∧ 1 - 1 / (T : ℝ) < 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h1 : 0 < 1 / (T : ℝ) := by positivity
  have h2 : 1 / (T : ℝ) < 1 := (div_lt_one hT_pos).mpr (by exact_mod_cast (by omega : 1 < T))
  exact ⟨hT_pos, by linarith, by linarith⟩

private lemma one_sub_pow_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * t ≤ (1 - t) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_pow_ge ht0 ht1 k
    have h1mt : 0 ≤ 1 - t := by linarith
    calc 1 - ((k + 1 : ℕ) : ℝ) * t
        = (1 - (k : ℝ) * t) * (1 - t) - (k : ℝ) * t ^ 2 := by push_cast; ring
      _ ≤ (1 - (k : ℝ) * t) * (1 - t) := by
        have : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
        linarith
      _ ≤ (1 - t) ^ k * (1 - t) := mul_le_mul_of_nonneg_right ih h1mt
      _ = (1 - t) ^ (k + 1) := (pow_succ (1 - t) k).symm

private lemma pow_pred_ge_third {T : ℕ} {p : ℝ} (hT : 2 ≤ T) (hp_lb : 1 - 1 / (T : ℝ) ≤ p) :
    (1 / 3 : ℝ) ≤ p ^ (T - 1) := by
  have hn_pos : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < T - 1)
  have hT_eq : (T : ℝ) = ((T - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : T = T - 1 + 1)
  have hbase_pos : 0 < 1 + 1 / ((T - 1 : ℕ) : ℝ) := by positivity
  have hexp_le : (1 + 1 / ((T - 1 : ℕ) : ℝ)) ^ (T - 1) ≤ Real.exp 1 := by
    have hstep : 1 + 1 / ((T - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((T - 1 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / ((T - 1 : ℕ) : ℝ))]
    calc (1 + 1 / ((T - 1 : ℕ) : ℝ)) ^ (T - 1)
        ≤ (Real.exp (1 / ((T - 1 : ℕ) : ℝ))) ^ (T - 1) :=
          pow_le_pow_left₀ hbase_pos.le hstep _
      _ = Real.exp (((T - 1 : ℕ) : ℝ) * (1 / ((T - 1 : ℕ) : ℝ))) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hn_pos.ne']
  have hle3 : (1 + 1 / ((T - 1 : ℕ) : ℝ)) ^ (T - 1) ≤ 3 := by
    have hbound := Real.exp_bound (x := 1) (by norm_num) (by norm_num : 0 < 3)
    have hsum : ∑ m ∈ Finset.range 3, (1 : ℝ) ^ m / m.factorial = 5 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hbound
    have hle := (abs_le.mp hbound).2
    norm_num [Nat.factorial] at hle
    exact hexp_le.trans (by linarith)
  have hinv_eq : (1 + 1 / ((T - 1 : ℕ) : ℝ))⁻¹ = 1 - 1 / (T : ℝ) := by
    rw [hT_eq]
    field_simp [hn_pos.ne']
    ring
  have hpow_pos : 0 < (1 + 1 / ((T - 1 : ℕ) : ℝ)) ^ (T - 1) := pow_pos hbase_pos _
  have hthird_le : (1 / 3 : ℝ) ≤ (1 - 1 / (T : ℝ)) ^ (T - 1) := by
    rw [← hinv_eq, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le hpow_pos hle3
  exact hthird_le.trans (pow_le_pow_left₀ (stepRetention_bounds hT).2.1.le hp_lb _)

private lemma one_sub_pow_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k : ℕ, (k : ℝ) * (1 - p) * p ^ (k - 1) ≤ 1 - p ^ k ∧ 1 - p ^ k ≤ (k : ℝ) * (1 - p)
  | 0 => by simp
  | k + 1 => by
    obtain ⟨ih_lb, ih_ub⟩ := one_sub_pow_bounds hp0 hp1 k
    have h1mp : 0 ≤ 1 - p := by linarith
    have hpk_le : p ^ k ≤ 1 := pow_le_one₀ hp0 hp1
    have hstep_lb : (k : ℝ) * (1 - p) * p ^ k ≤ 1 - p ^ k := by
      cases k with
      | zero => simp
      | succ m =>
        have hpow_le : p ^ (m + 1) ≤ p ^ m := by
          simpa [pow_succ] using mul_le_of_le_one_right (pow_nonneg hp0 m) hp1
        have hcoef : 0 ≤ ((m + 1 : ℕ) : ℝ) * (1 - p) := by positivity
        exact (mul_le_mul_of_nonneg_left hpow_le hcoef).trans ih_lb
    refine ⟨?_, ?_⟩
    · calc ((k + 1 : ℕ) : ℝ) * (1 - p) * p ^ (k + 1 - 1)
          = (k : ℝ) * (1 - p) * p ^ k + (1 - p) * p ^ k := by
            rw [Nat.add_sub_cancel]; push_cast; ring
        _ ≤ (1 - p ^ k) + (1 - p) * p ^ k := add_le_add_left hstep_lb _
        _ = 1 - p ^ (k + 1) := by rw [pow_succ]; ring
    · calc 1 - p ^ (k + 1)
          = (1 - p ^ k) + (1 - p) * p ^ k := by rw [pow_succ]; ring
        _ ≤ (k : ℝ) * (1 - p) + (1 - p) * 1 :=
          add_le_add ih_ub (mul_le_mul_of_nonneg_left hpk_le h1mp)
        _ = ((k + 1 : ℕ) : ℝ) * (1 - p) := by push_cast; ring

private lemma le_condProb_nestedChain_left {T : ℕ} {p : ℝ} {i j : ℕ}
    (hT : 2 ≤ T) (hp_lb : 1 - 1 / (T : ℝ) ≤ p) (hp1 : p < 1)
    (hij : i ≤ j) (hjT : j ≤ T) (b : Bool) :
    0 < distProb (nestedChainWeight T (1 / 2) p)
        (fun r : Fin (T + 2) ↦ decide (j < r.val) = b) ∧
      ((j - i : ℕ) : ℝ) * (1 - p) / 6 ≤
        distProb (condCoordWeight (nestedChainWeight T (1 / 2) p)
          (fun r ↦ decide (j < r.val) = b)) (fun r ↦ i < r.val) := by
  have hp0 : 0 < p := lt_of_lt_of_le (stepRetention_bounds hT).2.1 hp_lb
  have hpos : 0 < distProb (nestedChainWeight T (1 / 2) p)
      (fun r : Fin (T + 2) ↦ decide (j < r.val) = b) := by
    rw [distProb_nestedChainWeight_decide T (1 / 2) p hjT b]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpj : p ^ j ≤ 1 := pow_le_one₀ hp0.le hp1.le
      linarith
    · simp only [↓reduceIte]
      positivity
  refine ⟨hpos, ?_⟩
  rw [condProb_nestedChainWeight_gt_given_decide hij hjT b hpos]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · simp
    · have hthird : (1 / 3 : ℝ) ≤ p ^ (T - 1) := pow_pred_ge_third hT hp_lb
      have hp_mono : p ^ (T - 1) ≤ p ^ (j - 1) :=
        pow_le_pow_of_le_one hp0.le hp1.le (by omega : j - 1 ≤ T - 1)
      have hthird_j : (1 / 3 : ℝ) ≤ p ^ (j - 1) := hthird.trans hp_mono
      have hsub_lb := (one_sub_pow_bounds hp0.le hp1.le (j - i)).1
      have hmul_pi : ((j - i : ℕ) : ℝ) * (1 - p) * p ^ (j - 1) ≤ p ^ i - p ^ j := by
        have h1 : p ^ i * (((j - i : ℕ) : ℝ) * (1 - p) * p ^ (j - i - 1)) ≤
            p ^ i * (1 - p ^ (j - i)) :=
          mul_le_mul_of_nonneg_left hsub_lb (pow_nonneg hp0.le i)
        have hp1_eq : p ^ i * p ^ (j - i - 1) = p ^ (j - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hp2_eq : p ^ i * p ^ (j - i) = p ^ j := by
          rw [← pow_add]
          congr 1
          omega
        calc ((j - i : ℕ) : ℝ) * (1 - p) * p ^ (j - 1)
            = p ^ i * (((j - i : ℕ) : ℝ) * (1 - p) * p ^ (j - i - 1)) := by
              rw [← hp1_eq]; ring
          _ ≤ p ^ i * (1 - p ^ (j - i)) := h1
          _ = p ^ i - p ^ j := by rw [mul_sub, mul_one, hp2_eq]
      have hcoef_nn : 0 ≤ ((j - i : ℕ) : ℝ) * (1 - p) := by
        have : 0 ≤ 1 - p := by linarith
        positivity
      have hthird_mul : ((j - i : ℕ) : ℝ) * (1 - p) / 3 ≤
          ((j - i : ℕ) : ℝ) * (1 - p) * p ^ (j - 1) := by
        calc ((j - i : ℕ) : ℝ) * (1 - p) / 3
            = ((j - i : ℕ) : ℝ) * (1 - p) * (1 / 3 : ℝ) := by ring
          _ ≤ ((j - i : ℕ) : ℝ) * (1 - p) * p ^ (j - 1) :=
            mul_le_mul_of_nonneg_left hthird_j hcoef_nn
      have hnum_le : ((j - i : ℕ) : ℝ) * (1 - p) / 6 ≤ (1 / 2 : ℝ) * (p ^ i - p ^ j) := by
        linarith
      have hden_pos : 0 < 1 - (1 / 2 : ℝ) * p ^ j := by
        have hpj : p ^ j ≤ 1 := pow_le_one₀ hp0.le hp1.le
        linarith
      have hden_le : 1 - (1 / 2 : ℝ) * p ^ j ≤ 1 := by
        have : 0 ≤ (1 / 2 : ℝ) * p ^ j := by positivity
        linarith
      have hnum_nn : 0 ≤ (1 / 2 : ℝ) * (p ^ i - p ^ j) := by
        have : p ^ j ≤ p ^ i := pow_le_pow_of_le_one hp0.le hp1.le hij
        linarith
      exact hnum_le.trans (le_div_iff₀ hden_pos |>.mpr (mul_le_of_le_one_right hnum_nn hden_le))
  · simp only [↓reduceIte]
    have hT_pos : (0 : ℝ) < (T : ℝ) := (stepRetention_bounds hT).1
    have h1mp : 1 - p ≤ 1 / (T : ℝ) := by linarith
    have hji_le : ((j - i : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : j - i ≤ T)
    have hmul : ((j - i : ℕ) : ℝ) * (1 - p) ≤ (T : ℝ) * (1 / (T : ℝ)) :=
      mul_le_mul hji_le h1mp (by linarith) hT_pos.le
    rw [mul_one_div_cancel hT_pos.ne'] at hmul
    linarith

private lemma le_condProb_nestedChain_mid {T : ℕ} {p : ℝ} {i j : ℕ}
    (hT : 2 ≤ T) (hp_lb : 1 - 1 / (T : ℝ) ≤ p) (hp1 : p < 1)
    (hij : i < j) (hjT : j ≤ T) (hspan : 2 * (j - i + 1) ≤ T) (b₂ : Bool) :
    0 < distProb (nestedChainWeight T (1 / 2) p)
        (fun r : Fin (T + 2) ↦ i < r.val ∧ decide (j < r.val) = b₂) ∧
      ((T : ℝ) / ((j - i : ℕ) : ℝ)) * (1 - p) / 2 ≤
        distProb (condCoordWeight (nestedChainWeight T (1 / 2) p)
          (fun r ↦ i < r.val ∧ decide (j < r.val) = b₂)) (fun r ↦ j - 1 < r.val) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := (stepRetention_bounds hT).1
  have hp0 : 0 < p := lt_of_lt_of_le (stepRetention_bounds hT).2.1 hp_lb
  have hfun : (fun r : Fin (T + 2) ↦ i < r.val ∧ decide (j < r.val) = b₂) =
      (fun r ↦ decide (i < r.val) = true ∧ decide (j < r.val) = b₂) := funext fun r ↦ by simp
  have hpos : 0 < distProb (nestedChainWeight T (1 / 2) p)
      (fun r : Fin (T + 2) ↦ i < r.val ∧ decide (j < r.val) = b₂) := by
    rw [hfun, distProb_nestedChainWeight_pair T (1 / 2) p hij.le hjT true b₂]
    cases b₂
    · simp only [↓reduceIte, Bool.false_eq_true]
      have hpow_lt : p ^ j < p ^ i := pow_lt_pow_right_of_lt_one₀ hp0 hp1 hij
      linarith
    · simp only [↓reduceIte]
      positivity
  refine ⟨hpos, ?_⟩
  rw [condProb_nestedChainWeight_pred_gt_given_pair hij hjT b₂ hpos]
  have h1mp : 1 - p ≤ 1 / (T : ℝ) := by linarith
  have hji_pos : (0 : ℝ) < ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - i)
  have hT1mp : (T : ℝ) * (1 - p) ≤ 1 := by
    calc (T : ℝ) * (1 - p) ≤ (T : ℝ) * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_left h1mp hT_pos.le
      _ = 1 := mul_one_div_cancel hT_pos.ne'
  have hLHS_le : ((T : ℝ) / ((j - i : ℕ) : ℝ)) * (1 - p) / 2 ≤ 1 / (2 * ((j - i : ℕ) : ℝ)) := by
    have heq : ((T : ℝ) / ((j - i : ℕ) : ℝ)) * (1 - p) / 2 =
        ((T : ℝ) * (1 - p)) / (2 * ((j - i : ℕ) : ℝ)) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right hT1mp (by positivity)
  cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpow_ge : (1 / 2 : ℝ) ≤ p ^ (j - i - 1) := by
      have h1 : (1 - 1 / (T : ℝ)) ^ (j - i - 1) ≤ p ^ (j - i - 1) :=
        pow_le_pow_left₀ (stepRetention_bounds hT).2.1.le hp_lb _
      have h2 : 1 - ((j - i - 1 : ℕ) : ℝ) * (1 / (T : ℝ)) ≤ (1 - 1 / (T : ℝ)) ^ (j - i - 1) :=
        one_sub_pow_ge (by positivity) (by linarith [(stepRetention_bounds hT).2.1]) _
      have h3 : 2 * ((j - i - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (by omega : 2 * (j - i - 1) ≤ T)
      have h4 : ((j - i - 1 : ℕ) : ℝ) * (1 / (T : ℝ)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hT_pos]
        linarith
      linarith
    have h_ub : 1 - p ^ (j - i) ≤ ((j - i : ℕ) : ℝ) * (1 - p) :=
      (one_sub_pow_bounds hp0.le hp1.le (j - i)).2
    have hden_pos : 0 < 1 - p ^ (j - i) := by
      have hlt : p ^ (j - i) < 1 := pow_lt_one₀ hp0.le hp1 (by omega : j - i ≠ 0)
      linarith
    have h1mp_pos : 0 < 1 - p := by linarith
    have hstep1 : 1 / (2 * ((j - i : ℕ) : ℝ)) =
        ((1 - p) * (1 / 2 : ℝ)) / (((j - i : ℕ) : ℝ) * (1 - p)) := by
      field_simp [h1mp_pos.ne', hji_pos.ne']
    have hstep2 : ((1 - p) * (1 / 2 : ℝ)) / (((j - i : ℕ) : ℝ) * (1 - p)) ≤
        ((1 - p) * p ^ (j - i - 1)) / (((j - i : ℕ) : ℝ) * (1 - p)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge h1mp_pos.le) (by positivity)
    have hstep3 : ((1 - p) * p ^ (j - i - 1)) / (((j - i : ℕ) : ℝ) * (1 - p)) ≤
        ((1 - p) * p ^ (j - i - 1)) / (1 - p ^ (j - i)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos h_ub
    exact hLHS_le.trans (hstep1 ▸ hstep2.trans hstep3)
  · simp only [↓reduceIte]
    have h12 : 1 / (2 * ((j - i : ℕ) : ℝ)) ≤ 1 := by
      have h1le : (1 : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - i)
      rw [div_le_one (by positivity)]
      linarith
    exact hLHS_le.trans h12

private lemma le_condProb_nestedChain_not_succ {T : ℕ} {p : ℝ} {i j : ℕ} {b₁ b₂ : Bool}
    (hp0 : 0 < p) (hp1 : p < 1) (hij : i < j) (hjT : j < T) (himp : b₂ = true → b₁ = true) :
    0 < distProb (nestedChainWeight T (1 / 2) p)
        (fun r : Fin (T + 2) ↦ decide (i < r.val) = b₁ ∧ decide (j < r.val) = b₂) ∧
      1 - p ≤ distProb (condCoordWeight (nestedChainWeight T (1 / 2) p)
          (fun r ↦ decide (i < r.val) = b₁ ∧ decide (j < r.val) = b₂))
        (fun r ↦ ¬ (j + 1 < r.val)) := by
  have hpos : 0 < distProb (nestedChainWeight T (1 / 2) p)
      (fun r : Fin (T + 2) ↦ decide (i < r.val) = b₁ ∧ decide (j < r.val) = b₂) := by
    rw [distProb_nestedChainWeight_pair T (1 / 2) p hij.le hjT.le b₁ b₂]
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpi : p ^ i ≤ 1 := pow_le_one₀ hp0.le hp1.le
      linarith
    · exact absurd (himp rfl) (by decide)
    · simp only [↓reduceIte, Bool.false_eq_true]
      have hpow_lt : p ^ j < p ^ i := pow_lt_pow_right_of_lt_one₀ hp0 hp1 hij
      linarith
    · simp only [↓reduceIte]
      positivity
  refine ⟨hpos, ?_⟩
  rw [condProb_nestedChainWeight_not_succ_given_pair hij hjT hpos]
  cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  · simp only [↓reduceIte]
    exact le_rfl

private lemma claim_7_1_badPairEvent_prob {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) (x : V) (a₀ : α)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {L D T i₀ m : ℕ}
    (hT : 2 ≤ T) (hL1 : 1 ≤ L) (hLD : L ≤ D) (hi₀m : i₀ ≤ m) (hmT : m ≤ T)
    (hgap : L ≤ 2 * (m - i₀)) (h12T : 12 * (T : ℝ) ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (15 / 14 : ℝ) * G.avgDegree) :
    let p := 1 - 1 / (T : ℝ)
    let col : Sym2 V → α := fun e ↦ if h : e ∈ G.edgeSet then c ⟨e, h⟩ else a₀
    distProb (piWeight fun _ : α ↦ nestedChainWeight T (1 / 2) p)
      (fun ω ↦ badPairEvent G c x col ε L D
        (fun a ↦ decide (i₀ < (ω a).val)) (fun a ↦ decide (m < (ω a).val))) ≤
      15 * Real.exp (-ε * (L : ℝ) / 128) := by
  intro p col
  have ⟨hT_pos, hp_pos, hp_lt⟩ : (0 : ℝ) < (T : ℝ) ∧ 0 < p ∧ p < 1 := stepRetention_bounds hT
  have hw : ∀ _ : α, IsProbDist (nestedChainWeight T (1 / 2) p) :=
    fun _ ↦ isProbDist_nestedChainWeight (by norm_num) (by norm_num) hp_pos.le hp_lt.le
  refine distProb_le_of_fiber_cond hw (fun r : Fin (T + 2) ↦ decide (m < r.val))
    (fun B₂ a ↦ (le_condProb_nestedChain_left hT le_rfl hp_lt hi₀m hmT (B₂ a)).1) ?_
  intro B₂
  let w_cond : α → Fin (T + 2) → ℝ :=
    fun a ↦ condCoordWeight (nestedChainWeight T (1 / 2) p) (fun r ↦ decide (m < r.val) = B₂ a)
  have hw_cond : ∀ a, IsProbDist (w_cond a) := fun a ↦
    isProbDist_condCoordWeight (hw a)
      (le_condProb_nestedChain_left hT le_rfl hp_lt hi₀m hmT (B₂ a)).1
  let U := G.rainbowReachable c x (setOfBool B₂)
  by_cases hclause1 : ∃ Fblue ⊆ G.edgeFinset,
      (∀ e ∈ Fblue, ∃ u ∈ U, ∃ w ∉ U,
        e = s(u, w) ∧ u ∈ G.rainbowReachable c x (setOfBool B₂ \ {col e})) ∧
      (ε / 7) * G.avgDegree * (#U : ℝ) ≤ (#Fblue : ℝ) ∧
      ∀ w ∉ U, #(Fblue.filter fun e ↦ w ∈ e) ≤ D
  · obtain ⟨Fblue, hFb_sub, hFb_bdry, hFb_card, hFb_deg⟩ := hclause1
    have hbdry_plain : ∀ e ∈ Fblue, ∃ u ∈ U, ∃ w ∉ U, e = s(u, w) := by
      intro e he
      obtain ⟨u, hu, w, hw', heq, -⟩ := hFb_bdry e he
      exact ⟨u, hu, w, hw', heq⟩
    have hFb_card' : (ε / 8) * (D : ℝ) * (#U : ℝ) ≤ (#Fblue : ℝ) := by
      have h1 : (ε / 8) * (D : ℝ) ≤ (ε / 7) * G.avgDegree := by nlinarith
      calc (ε / 8) * (D : ℝ) * (#U : ℝ)
          ≤ ((ε / 7) * G.avgDegree) * (#U : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = (ε / 7) * G.avgDegree * (#U : ℝ) := by ring
        _ ≤ (#Fblue : ℝ) := hFb_card
    have hprob_lb : ∀ e ∈ Fblue,
        (L : ℝ) / (D : ℝ) ≤ distProb (w_cond (col e)) (fun r ↦ i₀ < r.val) := by
      intro e _
      have hc_lb := (le_condProb_nestedChain_left hT le_rfl hp_lt hi₀m hmT (B₂ (col e))).2
      have h1mp : 1 - p = 1 / (T : ℝ) := by dsimp [p]; ring
      have hgap_real : (L : ℝ) ≤ 2 * ((m - i₀ : ℕ) : ℝ) := by exact_mod_cast hgap
      have hstep : (L : ℝ) / (D : ℝ) ≤ ((m - i₀ : ℕ) : ℝ) * (1 - p) / 6 := by
        rw [h1mp]
        calc (L : ℝ) / (D : ℝ)
            ≤ (L : ℝ) / (12 * (T : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h12T
          _ ≤ (2 * ((m - i₀ : ℕ) : ℝ)) / (12 * (T : ℝ)) :=
              div_le_div_of_nonneg_right hgap_real (by positivity)
          _ = ((m - i₀ : ℕ) : ℝ) * (1 / (T : ℝ)) / 6 := by ring
      exact hstep.trans hc_lb
    have hinj := injOn_edgeColor_filter hc a₀ hFb_sub
    have hsamp := le_distProb_exists_unclustered_bipartite_subset hw_cond
      (ε := ε / 8) (by linarith) (by linarith) hL1 hLD U Fblue hbdry_plain hFb_card' hFb_deg
      col hinj (fun _ r ↦ i₀ < r.val) hprob_lb
    have hnot_bad : distProb (piWeight w_cond)
        (fun ω ↦ badPairEvent G c x col ε L D
          (fun a ↦ decide (i₀ < (ω a).val)) (fun a ↦ decide (m < (ω a).val))) ≤
        distProb (piWeight w_cond) (fun ω ↦ ¬ ∃ F' ⊆ Fblue,
          ((ε / 8) / 12) * (L : ℝ) * (#U : ℝ) ≤ (#F' : ℝ) ∧
          (∀ e ∈ F', i₀ < (ω (col e)).val) ∧
          ∀ v ∉ U, #(F'.filter fun e ↦ v ∈ e) ≤ 2 * L) := by
      refine distProb_mono_support (isProbDist_piWeight hw_cond) fun ω h0 hbad ⟨F', hF'sub,
          hF'card, hF'act, hF'deg⟩ ↦ ?_
      have hfib_eq : (fun a ↦ decide (m < (ω a).val)) = B₂ :=
        funext fun a ↦ mem_fiber_of_piWeight_condCoordWeight_ne_zero h0 a
      rw [hfib_eq] at hbad
      refine hbad.2 ⟨F', hF'sub.trans hFb_sub, ?_, ?_, hF'deg⟩
      · intro e he
        obtain ⟨u, hu, w, hw', heq, hreach⟩ := hFb_bdry e (hF'sub he)
        exact ⟨u, hu, w, hw', heq, hreach, decide_eq_true (hF'act e he)⟩
      · have : (ε / 100) * (L : ℝ) * (#U : ℝ) ≤ ((ε / 8) / 12) * (L : ℝ) * (#U : ℝ) := by
          have : 0 ≤ (L : ℝ) * (#U : ℝ) := by positivity
          nlinarith
        exact this.trans hF'card
    rw [IsProbDist.distProb_not (isProbDist_piWeight hw_cond)] at hnot_bad
    have hexp_eq : -(ε / 8) * (L : ℝ) / 16 = -ε * (L : ℝ) / 128 := by ring
    rw [hexp_eq] at hsamp
    linarith
  · have hzero : distProb (piWeight w_cond)
        (fun ω ↦ badPairEvent G c x col ε L D
          (fun a ↦ decide (i₀ < (ω a).val)) (fun a ↦ decide (m < (ω a).val))) = 0 := by
      refine le_antisymm ?_ (IsProbDist.distProb_nonneg (isProbDist_piWeight hw_cond) _)
      have hle0 : distProb (piWeight w_cond) (fun _ ↦ False) = 0 := by simp [distProb_def]
      rw [← hle0]
      refine distProb_mono_support (isProbDist_piWeight hw_cond) fun ω h0 hbad ↦ ?_
      have hfib_eq : (fun a ↦ decide (m < (ω a).val)) = B₂ :=
        funext fun a ↦ mem_fiber_of_piWeight_condCoordWeight_ne_zero h0 a
      rw [hfib_eq] at hbad
      exact hclause1 hbad.1
    rw [hzero]
    positivity

private lemma claim_7_2_fiber_nonneg {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRobustSublinearExpander) {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c)
    (x : V) (a₀ : α) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {L T i₀ m : ℕ}
    (hT : 2 ≤ T) (hL1 : 1 ≤ L) (hi₀m : i₀ < m) (hmT : m < T)
    (hgap_ub : m - i₀ ≤ L) (hspan : 2 * (m - i₀ + 1) ≤ T)
    (h12T : 12 * (T : ℝ) ≤ (⌈G.avgDegree⌉₊ : ℝ))
    (hD_ub : (⌈G.avgDegree⌉₊ : ℝ) ≤ (15 / 14 : ℝ) * G.avgDegree)
    (hd_pos : 0 < G.avgDegree) {B₁ B₂ : α → Bool}
    (hvalid : ∀ a, B₂ a = true → B₁ a = true)
    (hsmall : (#(G.rainbowReachable c x (setOfBool B₁)) : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε))
    (hnot_bad : ¬ badPairEvent G c x
      (fun e ↦ if h : e ∈ G.edgeSet then c ⟨e, h⟩ else a₀) ε L ⌈G.avgDegree⌉₊ B₁ B₂) :
    let p := 1 - 1 / (T : ℝ)
    let w_cond : α → Fin (T + 2) → ℝ := fun a ↦
      condCoordWeight (nestedChainWeight T (1 / 2) p)
        (fun r ↦ decide (i₀ < r.val) = B₁ a ∧ decide (m < r.val) = B₂ a)
    0 ≤ distExpect (piWeight w_cond) (fun ω ↦
      (#(G.rainbowReachable c x (chainSet (m - 1) ω)) : ℝ) -
        (1 + ε / 400) * (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ)) := by
  intro p w_cond
  let D : ℕ := ⌈G.avgDegree⌉₊
  let col : Sym2 V → α := fun e ↦ if h : e ∈ G.edgeSet then c ⟨e, h⟩ else a₀
  have ⟨hT_pos, hp_pos, hp_lt⟩ : (0 : ℝ) < (T : ℝ) ∧ 0 < p ∧ p < 1 := stepRetention_bounds hT
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le hd_pos (Nat.le_ceil _)
  have hw_cond : ∀ a, IsProbDist (w_cond a) := fun a ↦
    isProbDist_condCoordWeight
      (isProbDist_nestedChainWeight (by norm_num) (by norm_num) hp_pos.le hp_lt.le)
      (le_condProb_nestedChain_not_succ hp_pos hp_lt hi₀m hmT (hvalid a)).1
  have hdist := isProbDist_piWeight hw_cond
  let U := G.rainbowReachable c x (setOfBool B₂)
  have hB₂_sub_B₁ : setOfBool B₂ ⊆ setOfBool B₁ := fun a ha ↦ hvalid a ha
  have hU_le : (#U : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε) :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card (rainbowReachable_mono hB₂_sub_B₁))) hsmall
  let isRed : Sym2 V → Prop := fun e ↦
    ∃ u ∈ U, ∃ w ∉ U, e = s(u, w) ∧ u ∉ G.rainbowReachable c x (setOfBool B₂ \ {col e})
  rcases hG.exists_bipartite_red_or_blue_subset hε0 hε1 U hU_le isRed with
    ⟨Fred, hFred_sub, hFred_prop, hFred_card, hFred_deg⟩ |
    ⟨Fblue, hFblue_sub, hFblue_prop, hFblue_card, hFblue_deg⟩
  · have hbdry_red : ∀ e ∈ Fred, ∃ u ∈ U, ∃ w ∉ U, e = s(u, w) :=
      fun e he ↦ (hFred_prop e he).2
    have hinj := injOn_edgeColor_filter hc a₀ hFred_sub
    have hdrop_u : ∀ u ∈ U,
        (#(Fred.filter fun e ↦ u ∈ e) : ℝ) / (2 * (D : ℝ)) ≤
          distProb (piWeight w_cond)
            (fun ω ↦ u ∉ G.rainbowReachable c x (chainSet (m + 1) ω)) := by
      intro u huU
      let Su := Fred.filter fun e ↦ u ∈ e
      let Ju := Su.image col
      have hinj_u : Set.InjOn col (Su : Set (Sym2 V)) := hinj u
      have hcard_Ju : #Ju = #Su := Finset.card_image_of_injOn hinj_u
      have hSu_le_D : (#Ju : ℝ) ≤ (D : ℝ) := by
        rw [hcard_Ju]
        exact_mod_cast hFred_deg u huU
      have hp_prod : (1 / (D : ℝ)) * (#Ju : ℝ) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hD_pos]
        exact hSu_le_D
      have hcoord_drop : ∀ i ∈ Ju,
          1 / (D : ℝ) ≤ distProb (w_cond i) (fun r ↦ ¬ (m + 1 < r.val)) := by
        intro i _
        have hns := (le_condProb_nestedChain_not_succ hp_pos hp_lt hi₀m hmT (hvalid i)).2
        have h1mp : 1 - p = 1 / (T : ℝ) := by dsimp [p]; ring
        have hTD : (T : ℝ) ≤ (D : ℝ) := by linarith
        have hstep : 1 / (D : ℝ) ≤ 1 - p := by
          rw [h1mp]
          exact one_div_le_one_div_of_le hT_pos hTD
        exact hstep.trans hns
      have hdisj := IsProbDist.le_distProb_exists_mem_of_piWeight hw_cond Ju
        (fun _ r ↦ ¬ (m + 1 < r.val)) (by positivity) hp_prod hcoord_drop
      have himp : distProb (piWeight w_cond) (fun ω ↦ ∃ i ∈ Ju, ¬ (m + 1 < (ω i).val)) ≤
          distProb (piWeight w_cond)
            (fun ω ↦ u ∉ G.rainbowReachable c x (chainSet (m + 1) ω)) := by
        refine distProb_mono_support hdist fun ω h0 ⟨i, hiJu, hdrop⟩ ↦ ?_
        obtain ⟨e, heSu, rfl⟩ := Finset.mem_image.mp hiJu
        have ⟨heFred, hue⟩ := Finset.mem_filter.mp heSu
        obtain ⟨⟨u', hu'U, w', hw'U, he_eq, hu'_not⟩, _⟩ := hFred_prop e heFred
        have hu_eq : u = u' := by
          rw [he_eq] at hue
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · rfl
          · exact (hw'U huU).elim
        subst hu_eq
        have hsub : chainSet (m + 1) ω ⊆ setOfBool B₂ \ {col e} := by
          intro a ha
          have hfib_a : decide (i₀ < (ω a).val) = B₁ a ∧ decide (m < (ω a).val) = B₂ a :=
            mem_fiber_of_piWeight_condCoordWeight_ne_zero h0 a
          have hm_lt : m < (ω a).val := by change m + 1 < (ω a).val at ha; omega
          have hB₂a : B₂ a = true := by rw [← hfib_a.2]; exact decide_eq_true hm_lt
          refine ⟨hB₂a, ?_⟩
          intro hameq
          rw [Set.mem_singleton_iff] at hameq
          subst hameq
          exact hdrop ha
        exact notMem_rainbowReachable_of_subset_diff hu'_not hsub
      have hrewrite : (1 / (D : ℝ)) * (#Ju : ℝ) / 2 = (#Su : ℝ) / (2 * (D : ℝ)) := by
        rw [hcard_Ju]
        ring
      exact (hrewrite ▸ hdisj).trans himp
    have hsum_drop : (ε / 15) * (#U : ℝ) ≤
        distExpect (piWeight w_cond)
          (fun ω ↦ (#(U.filter fun u ↦ u ∉ G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ)) := by
      classical
      rw [distExpect_card_filter_eq_sum_distProb]
      have h1 : (∑ u ∈ U, (#(Fred.filter fun e ↦ u ∈ e) : ℝ) / (2 * (D : ℝ))) ≤
          ∑ u ∈ U, distProb (piWeight w_cond)
            (fun ω ↦ u ∉ G.rainbowReachable c x (chainSet (m + 1) ω)) :=
        Finset.sum_le_sum hdrop_u
      rw [← Finset.sum_div, sum_left_stars_eq_card U Fred hbdry_red] at h1
      have h2 : (ε / 15) * (#U : ℝ) ≤ (#Fred : ℝ) / (2 * (D : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h2D : (ε / 15) * (2 * (D : ℝ)) ≤ (ε / 7) * G.avgDegree := by nlinarith
        have hmul : (ε / 15) * (#U : ℝ) * (2 * (D : ℝ)) ≤
            (ε / 7) * G.avgDegree * (#U : ℝ) := by
          calc (ε / 15) * (#U : ℝ) * (2 * (D : ℝ))
              = ((ε / 15) * (2 * (D : ℝ))) * (#U : ℝ) := by ring
            _ ≤ ((ε / 7) * G.avgDegree) * (#U : ℝ) :=
              mul_le_mul_of_nonneg_right h2D (Nat.cast_nonneg _)
            _ = (ε / 7) * G.avgDegree * (#U : ℝ) := by ring
        exact hmul.trans hFred_card
      exact h2.trans h1
    have hexp_mp1 : distExpect (piWeight w_cond)
        (fun ω ↦ (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ)) ≤
        (1 - ε / 15) * (#U : ℝ) := by
      classical
      have hsupp : distExpect (piWeight w_cond)
          (fun ω ↦ (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ)) ≤
          distExpect (piWeight w_cond) (fun ω ↦ (#U : ℝ) -
            (#(U.filter fun u ↦ u ∉ G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ)) := by
        refine distExpect_le_support hdist fun ω h0 ↦ ?_
        have hsub : G.rainbowReachable c x (chainSet (m + 1) ω) ⊆ U := by
          apply rainbowReachable_mono
          intro a ha
          have hfib_a := (mem_fiber_of_piWeight_condCoordWeight_ne_zero h0 a).2
          have hm_lt : m < (ω a).val := by change m + 1 < (ω a).val at ha; omega
          rw [setOfBool, Set.mem_ofPred_eq, ← hfib_a]
          exact decide_eq_true hm_lt
        have heq_in : U.filter (fun u ↦ u ∈ G.rainbowReachable c x (chainSet (m + 1) ω)) =
            G.rainbowReachable c x (chainSet (m + 1) ω) := by
          ext u
          simp only [Finset.mem_filter]
          exact ⟨fun h ↦ h.2, fun hu ↦ ⟨hsub hu, hu⟩⟩
        have hp_nat := Finset.card_filter_add_card_filter_not (s := U)
          (p := fun u ↦ u ∈ G.rainbowReachable c x (chainSet (m + 1) ω))
        rw [heq_in] at hp_nat
        have hp_real : (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ) +
            (#(U.filter fun u ↦ u ∉ G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ) =
            (#U : ℝ) := by exact_mod_cast hp_nat
        linarith
      rw [distExpect_sub, distExpect_const hdist] at hsupp
      linarith
    have hexp_mm1 : (#U : ℝ) ≤ distExpect (piWeight w_cond)
        (fun ω ↦ (#(G.rainbowReachable c x (chainSet (m - 1) ω)) : ℝ)) := by
      rw [← distExpect_const hdist (#U : ℝ)]
      refine distExpect_le_support hdist fun ω h0 ↦ ?_
      have hsub : U ⊆ G.rainbowReachable c x (chainSet (m - 1) ω) := by
        apply rainbowReachable_mono
        intro a ha
        have hfib_a := (mem_fiber_of_piWeight_condCoordWeight_ne_zero h0 a).2
        have hm_lt : m < (ω a).val := of_decide_eq_true (hfib_a.trans ha)
        change m - 1 < (ω a).val
        omega
      exact_mod_cast Finset.card_le_card hsub
    rw [distExpect_sub, distExpect_const_mul]
    have hprod_le : (1 + ε / 400) * ((1 - ε / 15) * (#U : ℝ)) ≤ (#U : ℝ) := by
      have hquad : (1 + ε / 400) * (1 - ε / 15) ≤ 1 := by nlinarith
      calc (1 + ε / 400) * ((1 - ε / 15) * (#U : ℝ))
          = ((1 + ε / 400) * (1 - ε / 15)) * (#U : ℝ) := by ring
        _ ≤ 1 * (#U : ℝ) := mul_le_mul_of_nonneg_right hquad (Nat.cast_nonneg _)
        _ = (#U : ℝ) := one_mul _
    have hmul_mp1 : (1 + ε / 400) * distExpect (piWeight w_cond)
        (fun ω ↦ (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ)) ≤
        (1 + ε / 400) * ((1 - ε / 15) * (#U : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_mp1 (by positivity)
    linarith
  · have hclause1 : ∃ Fb ⊆ G.edgeFinset,
        (∀ e ∈ Fb, ∃ u ∈ U, ∃ w ∉ U,
          e = s(u, w) ∧ u ∈ G.rainbowReachable c x (setOfBool B₂ \ {col e})) ∧
        (ε / 7) * G.avgDegree * (#U : ℝ) ≤ (#Fb : ℝ) ∧
        ∀ w ∉ U, #(Fb.filter fun e ↦ w ∈ e) ≤ D := by
      refine ⟨Fblue, hFblue_sub, fun e he ↦ ?_, hFblue_card, hFblue_deg⟩
      obtain ⟨hnot_red, u, huU, w, hwU, he_eq⟩ := hFblue_prop e he
      refine ⟨u, huU, w, hwU, he_eq, ?_⟩
      by_contra hnot_reach
      exact hnot_red ⟨u, huU, w, hwU, he_eq, hnot_reach⟩
    have hclause2 : ∃ F' ⊆ G.edgeFinset,
        (∀ e ∈ F', ∃ u ∈ U, ∃ w ∉ U,
          e = s(u, w) ∧ u ∈ G.rainbowReachable c x (setOfBool B₂ \ {col e}) ∧
          B₁ (col e) = true) ∧
        (ε / 100) * (L : ℝ) * (#U : ℝ) ≤ (#F' : ℝ) ∧
        ∀ w ∉ U, #(F'.filter fun e ↦ w ∈ e) ≤ 2 * L := by
      by_contra hno
      exact hnot_bad ⟨hclause1, hno⟩
    obtain ⟨F', hF'_sub, hF'_prop, hF'_card, hF'_deg⟩ := hclause2
    have hbdry_F' : ∀ e ∈ F', ∃ u ∈ U, ∃ w ∉ U, e = s(u, w) := by
      intro e he
      obtain ⟨u, huU, w, hwU, heq, -, -⟩ := hF'_prop e he
      exact ⟨u, huU, w, hwU, heq⟩
    have hinj := injOn_edgeColor_filter hc a₀ hF'_sub
    have hgain_w : ∀ w ∈ Finset.univ \ U,
        (#(F'.filter fun e ↦ w ∈ e) : ℝ) / (4 * (L : ℝ)) ≤
          distProb (piWeight w_cond)
            (fun ω ↦ w ∈ G.rainbowReachable c x (chainSet (m - 1) ω)) := by
      intro w hw_sdiff
      have hwU : w ∉ U := (Finset.mem_sdiff.mp hw_sdiff).2
      let Sw := F'.filter fun e ↦ w ∈ e
      let Jw := Sw.image col
      have hinj_w : Set.InjOn col (Sw : Set (Sym2 V)) := hinj w
      have hcard_Jw : #Jw = #Sw := Finset.card_image_of_injOn hinj_w
      have hJw_le : (#Jw : ℝ) ≤ 2 * (L : ℝ) := by
        rw [hcard_Jw]
        exact_mod_cast hF'_deg w hwU
      have hp_prod : (1 / (2 * (L : ℝ))) * (#Jw : ℝ) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (by positivity)]
        exact hJw_le
      have hcoord_gain : ∀ i ∈ Jw,
          1 / (2 * (L : ℝ)) ≤ distProb (w_cond i) (fun r ↦ m - 1 < r.val) := by
        intro i hiJw
        obtain ⟨e, heSw, rfl⟩ := Finset.mem_image.mp hiJw
        have ⟨heF', _⟩ := Finset.mem_filter.mp heSw
        obtain ⟨_, _, _, _, _, _, hB₁_true⟩ := hF'_prop e heF'
        have hmid := (le_condProb_nestedChain_mid hT le_rfl hp_lt hi₀m hmT.le hspan
          (B₂ (col e))).2
        have h1mp : 1 - p = 1 / (T : ℝ) := by dsimp [p]; ring
        have hji_pos : (0 : ℝ) < ((m - i₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - i₀)
        have hji_le : ((m - i₀ : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hgap_ub
        have hstep : 1 / (2 * (L : ℝ)) ≤
            ((T : ℝ) / ((m - i₀ : ℕ) : ℝ)) * (1 - p) / 2 := by
          rw [h1mp]
          have hsimp : ((T : ℝ) / ((m - i₀ : ℕ) : ℝ)) * (1 / (T : ℝ)) / 2 =
              1 / (2 * ((m - i₀ : ℕ) : ℝ)) := by
            field_simp [hT_pos.ne', hji_pos.ne']
          rw [hsimp]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hprop_eq : (fun r : Fin (T + 2) ↦
              decide (i₀ < r.val) = B₁ (col e) ∧ decide (m < r.val) = B₂ (col e)) =
            (fun r : Fin (T + 2) ↦ i₀ < r.val ∧ decide (m < r.val) = B₂ (col e)) := by
          funext r
          simp [hB₁_true]
        have heq_cond : w_cond (col e) = condCoordWeight (nestedChainWeight T (1 / 2) p)
            (fun r ↦ i₀ < r.val ∧ decide (m < r.val) = B₂ (col e)) :=
          congrArg (condCoordWeight (nestedChainWeight T (1 / 2) p)) hprop_eq
        rw [heq_cond]
        exact hstep.trans hmid
      have hdisj := IsProbDist.le_distProb_exists_mem_of_piWeight hw_cond Jw
        (fun _ r ↦ m - 1 < r.val) (by positivity) hp_prod hcoord_gain
      have himp : distProb (piWeight w_cond) (fun ω ↦ ∃ i ∈ Jw, m - 1 < (ω i).val) ≤
          distProb (piWeight w_cond)
            (fun ω ↦ w ∈ G.rainbowReachable c x (chainSet (m - 1) ω)) := by
        refine distProb_mono_support hdist fun ω h0 ⟨i, hiJw, hact⟩ ↦ ?_
        obtain ⟨e, heSw, rfl⟩ := Finset.mem_image.mp hiJw
        have ⟨heF', hwe⟩ := Finset.mem_filter.mp heSw
        obtain ⟨u', hu'U, w', _, he_eq, hu'_reach, -⟩ := hF'_prop e heF'
        have hw_eq : w = w' := by
          rw [he_eq] at hwe
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact (hwU hu'U).elim
          · rfl
        subst hw_eq
        have heG : e ∈ G.edgeSet := mem_edgeFinset.mp (hF'_sub heF')
        have hadj : G.Adj u' w := by rwa [he_eq] at heG
        have hcol_eq : col e = c ⟨s(u', w), hadj⟩ := by
          dsimp [col]
          rw [dite_eq_left heG]
          congr 1
          exact Subtype.ext he_eq
        rw [hcol_eq] at hu'_reach hact
        have hsub : setOfBool B₂ \ {c ⟨s(u', w), hadj⟩} ⊆ chainSet (m - 1) ω := by
          intro a ⟨hB₂a, _⟩
          have hfib_a := (mem_fiber_of_piWeight_condCoordWeight_ne_zero h0 a).2
          have hm_lt : m < (ω a).val := of_decide_eq_true (hfib_a.trans hB₂a)
          change m - 1 < (ω a).val
          omega
        exact mem_rainbowReachable_of_adj_of_mem_diff hadj hu'_reach hsub hact
      have hrewrite : (1 / (2 * (L : ℝ))) * (#Jw : ℝ) / 2 = (#Sw : ℝ) / (4 * (L : ℝ)) := by
        rw [hcard_Jw]
        ring
      exact (hrewrite ▸ hdisj).trans himp
    have hsum_gain : (ε / 400) * (#U : ℝ) ≤
        distExpect (piWeight w_cond)
          (fun ω ↦ (#((Finset.univ \ U).filter
            fun w ↦ w ∈ G.rainbowReachable c x (chainSet (m - 1) ω)) : ℝ)) := by
      classical
      rw [distExpect_card_filter_eq_sum_distProb]
      have h1 : (∑ w ∈ Finset.univ \ U, (#(F'.filter fun e ↦ w ∈ e) : ℝ) / (4 * (L : ℝ))) ≤
          ∑ w ∈ Finset.univ \ U, distProb (piWeight w_cond)
            (fun ω ↦ w ∈ G.rainbowReachable c x (chainSet (m - 1) ω)) :=
        Finset.sum_le_sum hgain_w
      rw [← Finset.sum_div, sum_right_stars_eq_card U F' hbdry_F'] at h1
      have h2 : (ε / 400) * (#U : ℝ) ≤ (#F' : ℝ) / (4 * (L : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : (ε / 400) * (#U : ℝ) * (4 * (L : ℝ)) =
            (ε / 100) * (L : ℝ) * (#U : ℝ) := by ring
        rw [hmul]
        exact hF'_card
      exact h2.trans h1
    have hexp_mm1 : (1 + ε / 400) * (#U : ℝ) ≤ distExpect (piWeight w_cond)
        (fun ω ↦ (#(G.rainbowReachable c x (chainSet (m - 1) ω)) : ℝ)) := by
      classical
      have hsupp : distExpect (piWeight w_cond) (fun ω ↦ (#U : ℝ) +
          (#((Finset.univ \ U).filter
            fun w ↦ w ∈ G.rainbowReachable c x (chainSet (m - 1) ω)) : ℝ)) ≤
          distExpect (piWeight w_cond)
            (fun ω ↦ (#(G.rainbowReachable c x (chainSet (m - 1) ω)) : ℝ)) := by
        refine distExpect_le_support hdist fun ω h0 ↦ ?_
        let W := G.rainbowReachable c x (chainSet (m - 1) ω)
        have hsub : U ⊆ W := by
          apply rainbowReachable_mono
          intro a ha
          have hfib_a := (mem_fiber_of_piWeight_condCoordWeight_ne_zero h0 a).2
          have hm_lt : m < (ω a).val := of_decide_eq_true (hfib_a.trans ha)
          change m - 1 < (ω a).val
          omega
        have hextra_eq : ((Finset.univ \ U).filter fun w ↦ w ∈ W) = W \ U := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, and_comm]
        rw [hextra_eq]
        have hnat : #U + #(W \ U) = #W := by
          have hs := Finset.card_sdiff_of_subset hsub
          have hle := Finset.card_le_card hsub
          omega
        exact_mod_cast hnat.le
      rw [distExpect_add, distExpect_const hdist] at hsupp
      linarith
    have hexp_mp1 : distExpect (piWeight w_cond)
        (fun ω ↦ (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ)) ≤ (#U : ℝ) := by
      rw [← distExpect_const hdist (#U : ℝ)]
      refine distExpect_le_support hdist fun ω h0 ↦ ?_
      have hsub : G.rainbowReachable c x (chainSet (m + 1) ω) ⊆ U := by
        apply rainbowReachable_mono
        intro a ha
        have hfib_a := (mem_fiber_of_piWeight_condCoordWeight_ne_zero h0 a).2
        have hm_lt : m < (ω a).val := by change m + 1 < (ω a).val at ha; omega
        rw [setOfBool, Set.mem_ofPred_eq, ← hfib_a]
        exact decide_eq_true hm_lt
      exact_mod_cast Finset.card_le_card hsub
    rw [distExpect_sub, distExpect_const_mul]
    have hmul_mp1 : (1 + ε / 400) * distExpect (piWeight w_cond)
        (fun ω ↦ (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ)) ≤
        (1 + ε / 400) * (#U : ℝ) :=
      mul_le_mul_of_nonneg_left hexp_mp1 (by positivity)
    linarith

/-- **Step-by-2 truncated expectation recurrence for rainbow reachability**
(Alon–Bucić–Sauermann–Zakharov–Zamir, *Proc. London Math. Soc.* (3) 130 (2025), e70010, Lemma 6.1):
on the event `Ev` that `#(G.rainbowReachable c x A_{i₀}) < n ^ (1 - ε)`, the truncated expectations
at indices `m - 1` and `m + 1` under `nestedChainWeight T (1 / 2) (1 - 1 / T)` satisfy
`EE[1_Ev * #U(A_{m-1})] - (1 + ε / 400) * EE[1_Ev * #U(A_{m+1})] ≥
-15 * (ε / 400) * n * exp(-ε * L / 128)`. -/
theorem IsRobustSublinearExpander.le_rainbowReachable_step_by_two
    {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRobustSublinearExpander)
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) (x : V)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {L T i₀ m : ℕ}
    (hT : 2 ≤ T) (hL1 : 1 ≤ L) (hLD : L ≤ ⌈G.avgDegree⌉₊)
    (hi₀m : i₀ < m) (hmT : m < T) (hgap_lb : L ≤ 2 * (m - i₀))
    (hgap_ub : m - i₀ ≤ L) (hspan : 2 * (m - i₀ + 1) ≤ T)
    (h12T : 12 * (T : ℝ) ≤ (⌈G.avgDegree⌉₊ : ℝ))
    (hD_ub : (⌈G.avgDegree⌉₊ : ℝ) ≤ (15 / 14 : ℝ) * G.avgDegree)
    (hd_pos : 0 < G.avgDegree) :
    let w0 : α → Fin (T + 2) → ℝ := fun _ ↦ nestedChainWeight T (1 / 2) (1 - 1 / (T : ℝ));
    let Ev : (α → Fin (T + 2)) → Prop := fun ω ↦
      (#(G.rainbowReachable c x {a | i₀ < (ω a).val}) : ℝ) < (Fintype.card V : ℝ) ^ (1 - ε);
    -(15 * (ε / 400) * (Fintype.card V : ℝ) * Real.exp (-ε * (L : ℝ) / 128)) ≤
      distExpect (piWeight w0) (fun ω ↦
        @ite ℝ (Ev ω) (Classical.propDecidable _)
          (#(G.rainbowReachable c x {a | m - 1 < (ω a).val}) : ℝ) 0) -
      (1 + ε / 400) * distExpect (piWeight w0) (fun ω ↦
        @ite ℝ (Ev ω) (Classical.propDecidable _)
          (#(G.rainbowReachable c x {a | m + 1 < (ω a).val}) : ℝ) 0) := by
  intro w0 Ev
  have hed_ne : G.edgeFinset.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hcard0 : #G.edgeFinset = 0 := by omega
    have hc_mul := G.card_mul_avgDegree
    have hhand : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hG.1
    rw [hhand, hcard0, Nat.cast_zero, mul_zero] at hc_mul
    nlinarith
  obtain ⟨e₀, he₀⟩ := hed_ne
  let a₀ : α := c ⟨e₀, mem_edgeFinset.mp he₀⟩
  let col : Sym2 V → α := fun e ↦ if h : e ∈ G.edgeSet then c ⟨e, h⟩ else a₀
  let D : ℕ := ⌈G.avgDegree⌉₊
  let p : ℝ := 1 - 1 / (T : ℝ)
  have ⟨hT_pos, hp_pos, hp_lt⟩ : (0 : ℝ) < (T : ℝ) ∧ 0 < p ∧ p < 1 := stepRetention_bounds hT
  have hw0 : ∀ a, IsProbDist (w0 a) :=
    fun _ ↦ isProbDist_nestedChainWeight (by norm_num) (by norm_num) hp_pos.le hp_lt.le
  have hW : IsProbDist (piWeight w0) := isProbDist_piWeight hw0
  let fib : Fin (T + 2) → Bool × Bool := fun s ↦ (decide (i₀ < s.val), decide (m < s.val))
  let Good : (α → Bool × Bool) → Prop := fun B ↦
    (∀ a, (B a).2 = true → (B a).1 = true) ∧
      (#(G.rainbowReachable c x (setOfBool fun a ↦ (B a).1)) : ℝ) <
        (Fintype.card V : ℝ) ^ (1 - ε) ∧
      ¬ badPairEvent G c x col ε L D (fun a ↦ (B a).1) (fun a ↦ (B a).2)
  let Y : (α → Fin (T + 2)) → ℝ := fun ω ↦
    (#(G.rainbowReachable c x (chainSet (m - 1) ω)) : ℝ) -
      (1 + ε / 400) * (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ)
  have hgood_nonneg : 0 ≤ ∑ ω : α → Fin (T + 2),
      @ite ℝ (Good (fun a ↦ fib (ω a))) (Classical.propDecidable _)
        (piWeight w0 ω * Y ω) 0 := by
    refine sum_ite_fiber_nonneg_of_cond_nonneg hw0 fib Good Y ?_ ?_
    · intro B hGB a
      have heq_pred : (fun s : Fin (T + 2) ↦ fib s = B a) =
          (fun s : Fin (T + 2) ↦
            decide (i₀ < s.val) = (B a).1 ∧ decide (m < s.val) = (B a).2) := by
        funext s
        simp [fib, Prod.ext_iff]
      rw [heq_pred]
      exact (le_condProb_nestedChain_not_succ hp_pos hp_lt hi₀m hmT (hGB.1 a)).1
    · intro B hGB
      have heq_w : (fun a ↦ condCoordWeight (w0 a) (fun s ↦ fib s = B a)) =
          (fun a ↦ condCoordWeight (nestedChainWeight T (1 / 2) p)
            (fun r ↦ decide (i₀ < r.val) = (B a).1 ∧ decide (m < r.val) = (B a).2)) := by
        funext a s
        simp [w0, condCoordWeight_def, distProb_def, fib, Prod.ext_iff, p]
      rw [heq_w]
      exact claim_7_2_fiber_nonneg hG hc x a₀ hε0 hε1 hT hL1 hi₀m hmT hgap_ub hspan
        h12T hD_ub hd_pos hGB.1 hGB.2.1.le hGB.2.2
  let BadEv : (α → Fin (T + 2)) → Prop := fun ω ↦
    badPairEvent G c x col ε L D
      (fun a ↦ decide (i₀ < (ω a).val)) (fun a ↦ decide (m < (ω a).val))
  have hbad_prob : distProb (piWeight w0) BadEv ≤ 15 * Real.exp (-ε * (L : ℝ) / 128) :=
    claim_7_1_badPairEvent_prob hc x a₀ hε0 hε1 hT hL1 hLD hi₀m.le hmT.le hgap_lb h12T hD_ub
  have hY_lb : ∀ ω, -(ε / 400) * (Fintype.card V : ℝ) ≤ Y ω := by
    intro ω
    have hsub := rainbowReachable_mono (chainSet_anti (by omega : m - 1 ≤ m + 1) ω)
      (G := G) (c := c) (x := x)
    have hle1 : (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ) ≤
        (#(G.rainbowReachable c x (chainSet (m - 1) ω)) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hle2 : (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    dsimp [Y]
    nlinarith
  have hsplit :
      distExpect (piWeight w0) (fun ω ↦
        @ite ℝ (Ev ω) (Classical.propDecidable _)
          (#(G.rainbowReachable c x (chainSet (m - 1) ω)) : ℝ) 0) -
      (1 + ε / 400) * distExpect (piWeight w0) (fun ω ↦
        @ite ℝ (Ev ω) (Classical.propDecidable _)
          (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ) 0) =
      (∑ ω : α → Fin (T + 2),
        @ite ℝ (Good (fun a ↦ fib (ω a))) (Classical.propDecidable _)
          (piWeight w0 ω * Y ω) 0) +
      (∑ ω : α → Fin (T + 2),
        @ite ℝ (Ev ω ∧ BadEv ω) (Classical.propDecidable _)
          (piWeight w0 ω * Y ω) 0) := by
    rw [← distExpect_const_mul, ← distExpect_sub, distExpect_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have himp_ω : ∀ a, decide (m < (ω a).val) = true → decide (i₀ < (ω a).val) = true := by
      intro a hm_tr
      exact decide_eq_true (lt_trans hi₀m (of_decide_eq_true hm_tr))
    have hEv_iff : (#(G.rainbowReachable c x
        (setOfBool fun a ↦ (fib (ω a)).1)) : ℝ) < (Fintype.card V : ℝ) ^ (1 - ε) ↔ Ev ω := by
      dsimp [fib, Ev]
      rw [← chainSet_eq_setOfBool]
      rfl
    have hGood_iff : Good (fun a ↦ fib (ω a)) ↔ Ev ω ∧ ¬ BadEv ω := by
      dsimp [Good, BadEv, fib]
      exact ⟨fun h ↦ ⟨hEv_iff.mp h.2.1, h.2.2⟩,
        fun ⟨hE, hnB⟩ ↦ ⟨himp_ω, hEv_iff.mpr hE, hnB⟩⟩
    by_cases hE : Ev ω
    · by_cases hB : BadEv ω
      · have hnG : ¬ Good (fun a ↦ fib (ω a)) := fun hg ↦ (hGood_iff.mp hg).2 hB
        have hEB : Ev ω ∧ BadEv ω := ⟨hE, hB⟩
        rw [ite_eq_left hE, ite_eq_left hE, ite_eq_right hnG, ite_eq_left hEB]
        dsimp [Y]
        ring
      · have hG' : Good (fun a ↦ fib (ω a)) := hGood_iff.mpr ⟨hE, hB⟩
        have hnEB : ¬ (Ev ω ∧ BadEv ω) := fun h ↦ hB h.2
        rw [ite_eq_left hE, ite_eq_left hE, ite_eq_left hG', ite_eq_right hnEB]
        dsimp [Y]
        ring
    · have hnG : ¬ Good (fun a ↦ fib (ω a)) := fun hg ↦ hE (hGood_iff.mp hg).1
      have hnEB : ¬ (Ev ω ∧ BadEv ω) := fun h ↦ hE h.1
      rw [ite_eq_right hE, ite_eq_right hE, ite_eq_right hnG, ite_eq_right hnEB]
      ring
  have hbad_sum_lb : -(ε / 400) * (Fintype.card V : ℝ) * distProb (piWeight w0) BadEv ≤
      ∑ ω : α → Fin (T + 2),
        @ite ℝ (Ev ω ∧ BadEv ω) (Classical.propDecidable _) (piWeight w0 ω * Y ω) 0 := by
    rw [distProb_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases hB : BadEv ω
    · rw [ite_eq_left hB]
      by_cases hE : Ev ω
      · have hEB : Ev ω ∧ BadEv ω := ⟨hE, hB⟩
        rw [ite_eq_left hEB]
        have := hY_lb ω
        have hw_nn := hW.nonneg ω
        nlinarith
      · have hnEB : ¬ (Ev ω ∧ BadEv ω) := fun h ↦ hE h.1
        rw [ite_eq_right hnEB]
        have hw_nn := hW.nonneg ω
        have hprod_nn : 0 ≤ (ε / 400) * (Fintype.card V : ℝ) * piWeight w0 ω := by positivity
        linarith
    · have hnEB : ¬ (Ev ω ∧ BadEv ω) := fun h ↦ hB h.2
      rw [ite_eq_right hB, ite_eq_right hnEB, mul_zero]
  change _ ≤ distExpect (piWeight w0) (fun ω ↦
      @ite ℝ (Ev ω) (Classical.propDecidable _)
        (#(G.rainbowReachable c x (chainSet (m - 1) ω)) : ℝ) 0) -
    (1 + ε / 400) * distExpect (piWeight w0) (fun ω ↦
      @ite ℝ (Ev ω) (Classical.propDecidable _)
        (#(G.rainbowReachable c x (chainSet (m + 1) ω)) : ℝ) 0)
  rw [hsplit]
  have hcoef_nn : 0 ≤ (ε / 400) * (Fintype.card V : ℝ) := by positivity
  have hmul_bad := mul_le_mul_of_nonneg_left hbad_prob hcoef_nn
  have heq_lhs : (ε / 400) * (Fintype.card V : ℝ) * (15 * Real.exp (-ε * (L : ℝ) / 128)) =
      15 * (ε / 400) * (Fintype.card V : ℝ) * Real.exp (-ε * (L : ℝ) / 128) := by ring
  linarith

end StepByTwo

end SimpleGraph
