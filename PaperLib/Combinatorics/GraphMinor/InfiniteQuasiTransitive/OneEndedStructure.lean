module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles
public import Mathlib.Combinatorics.SimpleGraph.Metric

import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# One-Ended Locally Finite Vertex-Transitive Graph Structure

Under standard Lean axioms, structural foundations for locally finite, vertex-transitive,
one-ended simple graphs:

1. **Metric balls, König ray construction, and unique infinite component**: containment of finite
   sets in graph balls (`SimpleGraph.exists_subset_ball_of_finite`), existence of a ray from any
   vertex in an infinite connected locally finite graph (`SimpleGraph.exists_ray_of_inf_conn`), and
   the unique infinite component `SimpleGraph.uniqueInfiniteComp` of $G - S$ for every finite
   $S \subseteq V$.
2. **Bounded cut-off lemma** (`SimpleGraph.exists_bounded_cutoff_of_isOneEnded`): for every $k$,
   there is $M$ such that deleting any finite set $S$ of size $\le k$ cuts off at most $M$ vertices
   outside `SimpleGraph.uniqueInfiniteComp`.
3. **Thick end ($N$ disjoint rays avoiding any finite set)**
   (`SimpleGraph.exists_disjoint_rays_avoiding`): via finite Menger on concentric shells and König
   diagonal compactness.

## Main declarations

* `SimpleGraph.lfInduce`, `SimpleGraph.adj_mem_ball_add_one`,
  `SimpleGraph.exists_subset_ball_of_finite`
* `SimpleGraph.exists_ray_of_inf_conn`
* `SimpleGraph.uniqueInfiniteComp`, `SimpleGraph.uniqueInfiniteComp_infinite`,
  `SimpleGraph.uniqueInfiniteComp_connected`, `SimpleGraph.finite_compl_union_uniqueInfiniteComp`
* `SimpleGraph.exists_bounded_cutoff_of_isOneEnded`
* `SimpleGraph.exists_disjoint_rays_avoiding`
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Metric Balls, König Ray Construction, and Unique Infinite Component -/

section BallsAndKonig

variable {V : Type*}

/-- Every induced subgraph of a locally finite simple graph is locally finite. -/
@[instance_reducible]
noncomputable def lfInduce (G : SimpleGraph V) [G.LocallyFinite] (S : Set V) :
    (G.induce S).LocallyFinite := fun v ↦ by
  classical
  have hinj : Function.Injective
      (fun w : (G.induce S).neighborSet v ↦ (⟨w.val.val, w.property⟩ : G.neighborSet v.val)) := by
    intro a b h
    have h1 : a.val.val = b.val.val := congrArg (Subtype.val : G.neighborSet v.val → V) h
    exact Subtype.ext (Subtype.ext h1)
  let _ : Finite ((G.induce S).neighborSet v) := Finite.of_injective _ hinj
  exact Fintype.ofFinite _

/-- Every neighbor of a vertex in `G.ball v r` lies in `G.ball v (r + 1)`. -/
theorem adj_mem_ball_add_one {G : SimpleGraph V} {v x y : V} {r : ENat}
    (hx : x ∈ G.ball v r) (hxy : G.Adj x y) : y ∈ G.ball v (r + 1) := by
  rw [mem_ball] at hx ⊢
  calc G.edist y v ≤ G.edist y x + G.edist x v := G.edist_triangle
    _ = 1 + G.edist x v := by rw [edist_eq_one_iff_adj.mpr hxy.symm]
    _ = G.edist x v + 1 := add_comm _ _
    _ < r + 1 := WithTop.add_lt_add_right ENat.one_ne_top hx

/-- In any connected graph, every finite subset is contained in a ball around any base vertex. -/
theorem exists_subset_ball_of_finite {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ : V) {S : Set V} (hS : S.Finite) : ∃ r : ℕ, S ⊆ G.ball v₀ r := by
  classical
  let f : V → ℕ := fun w ↦ (hconn.preconnected v₀ w).some.length
  have hfin : (f '' S).Finite := hS.image f
  rcases hfin.bddAbove with ⟨r, hr⟩
  refine ⟨r + 1, fun w hw ↦ mem_ball.mpr ?_⟩
  rw [edist_comm]
  have h1 : G.edist v₀ w ≤ f w := edist_le (hconn.preconnected v₀ w).some
  have h2 : (f w : ENat) < ((r + 1 : ℕ) : ENat) :=
    Nat.cast_lt.mpr (Nat.lt_succ_of_le (hr ⟨w, hw, rfl⟩))
  exact h1.trans_lt h2

/-- Every connected component of `G - K` is connected as an induced subgraph of `G`. -/
theorem connected_induce_componentCompl {G : SimpleGraph V} {K : Set V}
    (C : G.ComponentCompl K) : (G.induce (C : Set V)).Connected := by
  classical
  obtain ⟨⟨u, hu⟩, hCu⟩ := C.exists_rep
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨u, hu, hCu⟩⟩⟩
  obtain ⟨hxK, hCx⟩ := hx
  obtain ⟨hyK, hCy⟩ := hy
  obtain ⟨p⟩ := ConnectedComponent.exact (hCx.trans hCy.symm)
  refine ⟨(p.map (Embedding.induce Kᶜ).toHom).induce (C : Set V) fun z hz ↦ ?_⟩
  rw [Walk.support_map] at hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  refine ⟨w.property, ?_⟩
  have hreach : (G.induce Kᶜ).Reachable ⟨x, hxK⟩ w := ⟨p.takeUntil w hw⟩
  exact (ConnectedComponent.sound hreach).symm.trans hCx

/-- No edge of `G` connects a vertex in `C : G.ComponentCompl K` to a vertex outside `K ∪ C`. -/
theorem not_adj_of_mem_componentCompl_of_notMem {G : SimpleGraph V} {K : Set V}
    {C : G.ComponentCompl K} {u v : V} (hu : u ∈ C) (hvK : v ∉ K) (hvC : v ∉ C) :
    ¬ G.Adj u v :=
  fun huv ↦ hvC (C.mem_of_adj _ _ hu hvK huv)

private lemma exists_neighbor_infinite_componentCompl {G : SimpleGraph V} [G.LocallyFinite]
    {K : Set V} {C : G.ComponentCompl K} (hC_inf : (C : Set V).Infinite) {v : V} (hv : v ∈ C) :
    ∃ (w : V) (hw : w ∉ K ∪ {v}), G.Adj v w ∧
      ((G.componentComplMk hw : G.ComponentCompl (K ∪ {v})) : Set V).Infinite := by
  classical
  let K' : Set V := K ∪ {v}
  let S : Set V := {u : V | G.Adj v u ∧ u ∉ K'}
  have hS_fin : S.Finite :=
    (G.neighborFinset v).finite_toSet.subset fun u hu ↦ by simpa [mem_neighborFinset] using hu.1
  let compOf : V → Set V := fun u ↦
    if hu : u ∉ K' then ((G.componentComplMk hu : G.ComponentCompl K') : Set V) else ∅
  have hcov : (C : Set V) \ {v} ⊆ ⋃ u ∈ S, compOf u := by
    intro x ⟨hxC, hxv⟩
    have hxK' : x ∉ K' := fun h ↦ h.elim hxC.1 fun heq ↦ hxv (Set.mem_singleton_iff.mp heq)
    have hconn := connected_induce_componentCompl C
    obtain ⟨p⟩ := hconn.preconnected ⟨v, hv⟩ ⟨x, hxC⟩
    have hq_path : p.bypass.IsPath := p.bypass_isPath
    cases hq : p.bypass with
    | nil => exact absurd rfl hxv
    | @cons _ w _ hvw tail =>
      rw [hq] at hq_path
      have hw_ne_v : w.val ≠ v := (show G.Adj v w.val from hvw).ne.symm
      have hwK' : w.val ∉ K' := fun h ↦
        h.elim w.property.1 fun heq ↦ hw_ne_v (Set.mem_singleton_iff.mp heq)
      refine Set.mem_biUnion (show w.val ∈ S from ⟨hvw, hwK'⟩) ?_
      simp only [compOf, dite_eq_left hwK']
      refine ⟨hxK', ?_⟩
      have hreach : (G.induce K'ᶜ).Reachable ⟨w.val, hwK'⟩ ⟨x, hxK'⟩ := by
        refine ⟨(tail.map (Embedding.induce (C : Set V)).toHom).induce K'ᶜ fun z hz ↦ ?_⟩
        rw [Walk.support_map] at hz
        obtain ⟨a, ha_tail, rfl⟩ := List.mem_map.mp hz
        intro haK'
        rcases haK' with haK | hav
        · exact a.property.1 haK
        · have ha_eq : a = ⟨v, hv⟩ := Subtype.ext (Set.mem_singleton_iff.mp hav)
          exact ((Walk.cons_isPath_iff _ _).mp hq_path).2 (ha_eq ▸ ha_tail)
      exact (ConnectedComponent.sound hreach).symm
  have hdiff_inf : ((C : Set V) \ {v}).Infinite := hC_inf.sdiff (Set.finite_singleton v)
  by_contra hnot
  push Not at hnot
  have hfin_uni : (⋃ u ∈ S, compOf u).Finite := by
    refine hS_fin.biUnion fun u hu ↦ ?_
    simp only [compOf, dite_eq_left hu.2]
    exact hnot u hu.2 hu.1
  exact hdiff_inf (hfin_uni.subset hcov)

/-- **König's ray lemma**: in any infinite, connected, locally finite simple graph, every vertex is
the starting vertex of a ray. -/
theorem exists_ray_of_inf_conn {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) [Infinite V] (v₀ : V) :
    ∃ r : G.Ray, r.val 0 = v₀ := by
  classical
  let State (n : ℕ) :=
    { d : Fin (n + 1) → V //
      d 0 = v₀ ∧
      Function.Injective d ∧
      (∀ i : Fin n, G.Adj (d i.castSucc) (d i.succ)) ∧
      let K : Set V := {x | ∃ i : Fin n, d i.castSucc = x}
      ∃ hlast : d (Fin.last n) ∉ K,
        ((G.componentComplMk hlast : G.ComponentCompl K) : Set V).Infinite }
  have h0 : State 0 := by
    refine ⟨fun _ ↦ v₀, rfl, fun i j _ ↦ Fin.ext (by omega), fun i ↦ i.elim0, ?_⟩
    refine ⟨by simp, ?_⟩
    have hfull : ((G.componentComplMk (K := {x : V | ∃ i : Fin 0, v₀ = x})
        (v := v₀) (by simp) : G.ComponentCompl _) : Set V) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      refine ⟨by simp, ?_⟩
      obtain ⟨p⟩ := hconn.preconnected x v₀
      exact ConnectedComponent.sound ⟨p.induce _ fun _ _ ↦ by simp⟩
    rw [hfull]
    exact Set.infinite_univ
  have hstep : ∀ n (s : State n),
      { s' : State (n + 1) // ∀ i : Fin (n + 1), s'.val i.castSucc = s.val i } := by
    intro n s
    let d := s.val
    have hd0 : d 0 = v₀ := s.property.1
    have hdinj : Function.Injective d := s.property.2.1
    have hdadj : ∀ i : Fin n, G.Adj (d i.castSucc) (d i.succ) := s.property.2.2.1
    have hlast : d (Fin.last n) ∉ ({x | ∃ i : Fin n, d i.castSucc = x} : Set V) :=
      s.property.2.2.2.choose
    have hinf : ((G.componentComplMk hlast :
        G.ComponentCompl {x | ∃ i : Fin n, d i.castSucc = x}) : Set V).Infinite :=
      s.property.2.2.2.choose_spec
    let K : Set V := {x | ∃ i : Fin n, d i.castSucc = x}
    let C : G.ComponentCompl K := G.componentComplMk hlast
    have hvC : d (Fin.last n) ∈ C := G.componentComplMk_mem hlast
    have hex := exists_neighbor_infinite_componentCompl hinf hvC
    let w := hex.choose
    have hwK' : w ∉ K ∪ {d (Fin.last n)} := hex.choose_spec.choose
    have hvw : G.Adj (d (Fin.last n)) w := hex.choose_spec.choose_spec.1
    have hwinf : ((G.componentComplMk hwK' :
        G.ComponentCompl (K ∪ {d (Fin.last n)})) : Set V).Infinite :=
      hex.choose_spec.choose_spec.2
    let d' : Fin (n + 2) → V := Fin.snoc d w
    have hK' : {x : V | ∃ i : Fin (n + 1), d' i.castSucc = x} = K ∪ {d (Fin.last n)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, K]
      constructor
      · rintro ⟨i, rfl⟩
        induction i using Fin.lastCases with
        | last => exact .inr (by simp [d'])
        | cast j => exact .inl ⟨j, by simp [d']⟩
      · rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, by simp [d']⟩
        · exact ⟨Fin.last n, by simp [d']⟩
    have hw_not_mem : ∀ i : Fin (n + 1), d i ≠ w := fun i hi ↦ by
      induction i using Fin.lastCases with
      | last => exact hwK' (.inr (Set.mem_singleton_iff.mpr hi.symm))
      | cast j => exact hwK' (.inl ⟨j, hi⟩)
    refine ⟨⟨d', ?_, ?_, ?_, ?_⟩, fun i ↦ by simp [d', d]⟩
    · simpa [d'] using hd0
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [d', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact (hw_not_mem j hij.symm).elim
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [d', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact (hw_not_mem i hij).elim
        | cast j =>
          simp only [d', Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hdinj hij)
    · intro i
      induction i using Fin.lastCases with
      | last =>
        have h1 : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
        rw [h1]
        simpa [d'] using hvw
      | cast j =>
        have h1 : (j.castSucc : Fin (n + 1)).succ = j.succ.castSucc := Fin.ext rfl
        rw [h1]
        simp only [d', Fin.snoc_castSucc]
        exact hdadj j
    · refine ⟨by rw [hK']; simpa [d'] using hwK', ?_⟩
      have hset : ∀ {S₁ S₂ : Set V} (_ : S₁ = S₂) {x y : V} (_ : x = y)
          (hx₁ : x ∉ S₁) (hy₂ : y ∉ S₂),
          (G.componentComplMk hx₁ : Set V) = (G.componentComplMk hy₂ : Set V) := by
        rintro S _ rfl x _ rfl _ _; rfl
      rw [hset hK' (by simp [d'] : d' (Fin.last (n + 1)) = w) _ hwK']
      exact hwinf
  let seq : ∀ n, State n := Nat.rec h0 fun n s ↦ (hstep n s).val
  have hcompat : ∀ n (i : Fin (n + 1)), (seq (n + 1)).val i.castSucc = (seq n).val i :=
    fun n i ↦ (hstep n (seq n)).property i
  have hcompat_le : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin (m + 1)),
      (seq n).val (Fin.castLE (Nat.add_le_add_right h 1) i) = (seq m).val i := by
    intro m n h
    induction h with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      have := hcompat k (Fin.castLE (Nat.add_le_add_right hmk 1) i)
      simpa using this.trans (ih i)
  let rfun : ℕ → V := fun n ↦ (seq n).val (Fin.last n)
  refine ⟨⟨rfun, ?_, ?_⟩, (seq 0).property.1⟩
  · intro m n hmn
    wlog hle : m ≤ n generalizing m n
    · exact (this hmn.symm (le_of_not_ge hle)).symm
    have h1 : (seq n).val (Fin.castLE (Nat.add_le_add_right hle 1) (Fin.last m)) = rfun m :=
      hcompat_le hle (Fin.last m)
    have h2 : (seq n).val (Fin.castLE (Nat.add_le_add_right hle 1) (Fin.last m)) =
        (seq n).val (Fin.last n) := h1.trans hmn
    have hfin := (seq n).property.2.1 h2
    exact congrArg Fin.val hfin
  · intro n
    have hprev : (seq (n + 1)).val (Fin.last n).castSucc = rfun n := hcompat n (Fin.last n)
    have hadj := (seq (n + 1)).property.2.2.1 (Fin.last n)
    simpa [rfun, hprev] using hadj

/-- Every one-ended simple graph has an infinite vertex type. -/
theorem infinite_of_isOneEnded {G : SimpleGraph V} (h1 : G.IsOneEnded) : Infinite V := by
  by_contra hnot
  rw [not_infinite_iff_finite] at hnot
  exact not_isOneEnded_of_finite G h1

/-- The unique infinite connected component of `G - S` in a one-ended graph `G`, for finite `S`. -/
noncomputable def uniqueInfiniteComp (G : SimpleGraph V) (h1 : G.IsOneEnded)
    (S : Set V) (hS : S.Finite) : Set V :=
  (((Classical.choice h1).default.endComponent hS : G.ComponentCompl S) : Set V)

/-- Definitional expansion of `SimpleGraph.uniqueInfiniteComp`. -/
lemma uniqueInfiniteComp_def (G : SimpleGraph V) (h1 : G.IsOneEnded) (S : Set V) (hS : S.Finite) :
    uniqueInfiniteComp G h1 S hS =
      (((Classical.choice h1).default.endComponent hS : G.ComponentCompl S) : Set V) := rfl

/-- `uniqueInfiniteComp G h1 S hS` is disjoint from `S`. -/
theorem uniqueInfiniteComp_disjoint {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {S : Set V} (hS : S.Finite) : Disjoint S (uniqueInfiniteComp G h1 S hS) := by
  rw [Set.disjoint_left]
  intro x hxS hxU
  exact hxU.1 hxS

/-- `uniqueInfiniteComp G h1 S hS` induces a connected subgraph of `G`. -/
theorem uniqueInfiniteComp_connected {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {S : Set V} (hS : S.Finite) : (G.induce (uniqueInfiniteComp G h1 S hS)).Connected :=
  connected_induce_componentCompl ((Classical.choice h1).default.endComponent hS)

/-- `uniqueInfiniteComp G h1 S hS` is infinite. -/
theorem uniqueInfiniteComp_infinite {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {S : Set V} (hS : S.Finite) : (uniqueInfiniteComp G h1 S hS).Infinite := by
  have hrep : ∃ r : G.Ray, r.toEnd = (Classical.choice h1).default := by
    induction (Classical.choice h1).default using GraphEnd.ind with
    | h r => exact ⟨r, rfl⟩
  obtain ⟨r, hr⟩ := hrep
  obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hS
  have hsub : Set.range (fun k : ℕ ↦ r.val (N + k)) ⊆ uniqueInfiniteComp G h1 S hS := by
    rintro _ ⟨k, rfl⟩
    rw [uniqueInfiniteComp_def, ← hr, GraphEnd.endComponent_toEnd]
    exact hN (N + k) (Nat.le_add_right N k)
  refine (Set.infinite_range_of_injective ?_).mono hsub
  intro a b hab
  have := r.injective hab
  omega

/-- In a locally finite one-ended graph, any infinite connected component of `G - S` equals
`uniqueInfiniteComp G h1 S hS`. -/
theorem componentCompl_eq_uniqueInfiniteComp_of_infinite {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {S : Set V} (hS : S.Finite) (C : G.ComponentCompl S)
    (hC_inf : (C : Set V).Infinite) :
    (C : Set V) = uniqueInfiniteComp G h1 S hS := by
  classical
  have hC_conn : (G.induce (C : Set V)).Connected := connected_induce_componentCompl C
  let _ : Infinite (C : Set V) := Set.infinite_coe_iff.mpr hC_inf
  let _ : (G.induce (C : Set V)).LocallyFinite := lfInduce G (C : Set V)
  obtain ⟨⟨v₀, hv₀⟩⟩ := hC_conn.nonempty
  obtain ⟨rC, -⟩ := exists_ray_of_inf_conn (G := G.induce (C : Set V)) hC_conn ⟨v₀, hv₀⟩
  let r : G.Ray := ⟨fun n ↦ (rC.val n).val,
    fun a b hab ↦ rC.injective (Subtype.ext hab),
    fun n ↦ rC.adj n⟩
  have hrend : r.endComponent hS = C := by
    rw [Ray.endComponent_eq_iff]
    exact ⟨0, fun n _ ↦ (rC.val n).property⟩
  have heq : r.toEnd = (Classical.choice h1).default := (Classical.choice h1).uniq r.toEnd
  have hcomp_eq : C = (Classical.choice h1).default.endComponent hS := by
    rw [← hrend, ← GraphEnd.endComponent_toEnd r hS, heq]
  rw [uniqueInfiniteComp_def, hcomp_eq]

/-- In a locally finite, connected, one-ended graph, `S ∪ uniqueInfiniteComp G h1 S hS` has finite
complement. -/
theorem finite_compl_union_uniqueInfiniteComp {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (h1 : G.IsOneEnded) {S : Set V} (hS : S.Finite) :
    (S ∪ uniqueInfiniteComp G h1 S hS)ᶜ.Finite := by
  classical
  let U := uniqueInfiniteComp G h1 S hS
  by_cases hSemp : S = ∅
  · subst hSemp
    have hfull : U = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨y, hyU⟩ := (uniqueInfiniteComp_infinite h1 Set.finite_empty).nonempty
      obtain ⟨p⟩ := hconn.preconnected y x
      have hreach : (G.induce (∅ : Set V)ᶜ).Reachable ⟨y, hyU.1⟩ ⟨x, Set.notMem_empty x⟩ :=
        ⟨p.induce _ fun _ _ ↦ Set.notMem_empty _⟩
      exact ⟨Set.notMem_empty x, (ConnectedComponent.sound hreach).symm.trans hyU.2⟩
    simp [U, hfull]
  · let N : Set V := (⋃ s ∈ S, G.neighborSet s) \ S
    have hN_fin : N.Finite :=
      (hS.biUnion fun s _ ↦ (G.neighborFinset s).finite_toSet.subset fun y hy ↦ by
        simpa [mem_neighborFinset] using hy).sdiff
    let compOf : V → Set V := fun w ↦
      if hw : w ∉ S then ((G.componentComplMk hw : G.ComponentCompl S) : Set V) else ∅
    let Nfin : Set V := {w ∈ N | (compOf w).Finite}
    have hcov : (S ∪ U)ᶜ ⊆ ⋃ w ∈ Nfin, compOf w := by
      intro x hx
      have hxS : x ∉ S := fun h ↦ hx (.inl h)
      have hxU : x ∉ U := fun h ↦ hx (.inr h)
      let C : G.ComponentCompl S := G.componentComplMk hxS
      have hC_fin : (C : Set V).Finite := by
        by_contra hC_inf
        have hCU := componentCompl_eq_uniqueInfiniteComp_of_infinite h1 hS C hC_inf
        have hxmem : x ∈ uniqueInfiniteComp G h1 S hS := hCU ▸ G.componentComplMk_mem hxS
        exact hxU hxmem
      obtain ⟨s₀, hs₀⟩ := Set.ne_empty_iff_nonempty.mp hSemp
      obtain ⟨p⟩ := hconn.preconnected x s₀
      have hex_edge : ∃ w ∈ (C : Set V), ∃ s ∈ S, G.Adj w s := by
        suffices ∀ {a b : V} (q : G.Walk a b), a ∈ C → b ∈ S →
            ∃ w ∈ (C : Set V), ∃ s ∈ S, G.Adj w s from
          this p (G.componentComplMk_mem hxS) hs₀
        intro a b q
        induction q with
        | @nil u => intro huC huS; exact (huC.1 huS).elim
        | @cons u v z huv tail ih =>
          intro huC hzS
          by_cases hvS : v ∈ S
          · exact ⟨u, huC, v, hvS, huv⟩
          · exact ih (C.mem_of_adj _ _ huC hvS huv) hzS
      obtain ⟨w, hwC, s, hsS, hws⟩ := hex_edge
      have hwS : w ∉ S := hwC.1
      have hwN : w ∈ N := ⟨Set.mem_biUnion hsS hws.symm, hwS⟩
      have hCw : compOf w = (C : Set V) := by
        simp only [compOf, dite_eq_left hwS]
        rw [hwC.2]
      refine Set.mem_biUnion ⟨hwN, hCw ▸ hC_fin⟩ ?_
      rw [hCw]
      exact G.componentComplMk_mem hxS
    have hNfin_fin : Nfin.Finite := hN_fin.subset fun _ h ↦ h.1
    exact (hNfin_fin.biUnion fun _ hw ↦ hw.2).subset hcov

/-- No edge of `G` joins `uniqueInfiniteComp G h1 S hS` to
`(S ∪ uniqueInfiniteComp G h1 S hS)ᶜ`. -/
theorem not_adj_uniqueInfiniteComp_compl {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {S : Set V} (hS : S.Finite) {u v : V}
    (hu : u ∈ uniqueInfiniteComp G h1 S hS)
    (hv : v ∈ (S ∪ uniqueInfiniteComp G h1 S hS)ᶜ) : ¬ G.Adj u v :=
  not_adj_of_mem_componentCompl_of_notMem hu (fun h ↦ hv (.inl h)) (fun h ↦ hv (.inr h))

/-- Every connected subset of `G - S` meeting `uniqueInfiniteComp` is contained in it. -/
theorem subset_uniqueInfiniteComp_of_connected {G : SimpleGraph V} (h1 : G.IsOneEnded)
    {S A : Set V} (hS : S.Finite) (hdisj : Disjoint A S)
    (hconn : (G.induce A).Connected) {a : V} (ha : a ∈ A)
    (haU : a ∈ uniqueInfiniteComp G h1 S hS) :
    A ⊆ uniqueInfiniteComp G h1 S hS := by
  intro x hx
  have hxS : x ∉ S := Set.disjoint_left.mp hdisj hx
  obtain ⟨p⟩ := hconn.preconnected ⟨a, ha⟩ ⟨x, hx⟩
  have hreach : (G.induce Sᶜ).Reachable ⟨a, haU.1⟩ ⟨x, hxS⟩ := by
    refine ⟨(p.map (Embedding.induce A).toHom).induce Sᶜ fun z hz ↦ ?_⟩
    rw [Walk.support_map] at hz
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
    exact Set.disjoint_left.mp hdisj w.property
  exact ⟨hxS, (ConnectedComponent.sound hreach).symm.trans haU.2⟩

/-- Every infinite connected subset of `G - S` is contained in `uniqueInfiniteComp G h1 S hS`. -/
theorem subset_uniqueInfiniteComp_of_infinite_connected {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {S A : Set V} (hS : S.Finite) (hdisj : Disjoint A S)
    (hconn : (G.induce A).Connected) (hinf : A.Infinite) :
    A ⊆ uniqueInfiniteComp G h1 S hS := by
  obtain ⟨a, ha⟩ := hinf.nonempty
  have haS : a ∉ S := Set.disjoint_left.mp hdisj ha
  let C : G.ComponentCompl S := G.componentComplMk haS
  have hAC : A ⊆ (C : Set V) := by
    intro x hx
    have hxS : x ∉ S := Set.disjoint_left.mp hdisj hx
    obtain ⟨p⟩ := hconn.preconnected ⟨a, ha⟩ ⟨x, hx⟩
    have hreach : (G.induce Sᶜ).Reachable ⟨a, haS⟩ ⟨x, hxS⟩ := by
      refine ⟨(p.map (Embedding.induce A).toHom).induce Sᶜ fun z hz ↦ ?_⟩
      rw [Walk.support_map] at hz
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
      exact Set.disjoint_left.mp hdisj w.property
    exact ⟨hxS, (ConnectedComponent.sound hreach).symm⟩
  have hCU := componentCompl_eq_uniqueInfiniteComp_of_infinite h1 hS C (hinf.mono hAC)
  exact hCU ▸ hAC

/-- In a vertex-transitive locally finite graph, every vertex has the same degree. -/
theorem degree_eq_of_isVertexTransitive {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (u v : V) : G.degree u = G.degree v := by
  obtain ⟨e, he⟩ := isVertexTransitive_iff.mp hvt u v
  rw [← he]
  exact (e.degree_eq u).symm

end BallsAndKonig

/-! ### 2. Bounded Cut-Off Lemma -/

section BoundedCutOff

variable {V : Type u}

/-- Any infinite set of natural numbers is enumerated by a strictly increasing sequence. -/
private lemma exists_strictMono_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, g n ∈ S := by
  classical
  have h0 : ∃ m, m ∈ S := hS.nonempty
  have hnext : ∀ m, ∃ k, k ∈ S ∧ m < k := fun m ↦ hS.exists_gt m
  let g : ℕ → ℕ := Nat.rec h0.choose fun _ prev ↦ (hnext prev).choose
  have hlt : ∀ n, g n < g (n + 1) := fun n ↦ (hnext (g n)).choose_spec.2
  have hmem : ∀ n, g n ∈ S := fun n ↦ by
    cases n with
    | zero => exact h0.choose_spec
    | succ k => exact (hnext (g k)).choose_spec.1
  exact ⟨g, strictMono_nat_of_lt_succ hlt, hmem⟩

/-- Subadditivity of `Set.ncard` over a `Finset`-indexed union. -/
private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Extracting an infinite subsequence of a sequence in a finite set that is constant. -/
private lemma exists_const_subseq_of_finite {α : Type*} {S : Set α} (hS : S.Finite)
    (f : ℕ → α) (hf : ∀ n, f n ∈ S) :
    ∃ (c : α) (g : ℕ → ℕ), StrictMono g ∧ ∀ j, f (g j) = c := by
  classical
  have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  have hcov : (Set.univ : Set ℕ) ⊆ ⋃ c ∈ S, {n : ℕ | f n = c} :=
    fun n _ ↦ Set.mem_biUnion (hf n) rfl
  have hex : ∃ c ∈ S, {n : ℕ | f n = c}.Infinite := by
    by_contra hnot
    push Not at hnot
    exact hinf ((hS.biUnion hnot).subset hcov)
  obtain ⟨c, -, hc_inf⟩ := hex
  obtain ⟨g, hg_mono, hg_mem⟩ := exists_strictMono_of_infinite hc_inf
  exact ⟨c, g, hg_mono, hg_mem⟩

/-- Diagonal step for a single sequence in a locally finite graph: either a subsequence is constant,
or the sequence eventually leaves every ball around `v₀`. -/
private lemma subseq_const_or_escape {G : SimpleGraph V} [G.LocallyFinite] (v₀ : V)
    (x : ℕ → V) :
    (∃ (w : V) (g : ℕ → ℕ), StrictMono g ∧ ∀ j, x (g j) = w) ∨
      (∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, x n ∉ G.ball v₀ r) := by
  classical
  by_cases hbdd : ∃ r : ℕ, {n : ℕ | x n ∈ G.ball v₀ r}.Infinite
  · left
    obtain ⟨r, hr_inf⟩ := hbdd
    obtain ⟨h, hh_mono, hh_mem⟩ := exists_strictMono_of_infinite hr_inf
    have hball_fin : (G.ball v₀ r).Finite :=
      SimpleGraph.finite_ball
        (fun v ↦ (G.neighborFinset v).finite_toSet.subset fun y hy ↦ by
          simpa [mem_neighborFinset] using hy) v₀ r
    obtain ⟨w, g', hg'_mono, hg'_eq⟩ :=
      exists_const_subseq_of_finite hball_fin (fun j ↦ x (h j)) hh_mem
    exact ⟨w, h ∘ g', hh_mono.comp hg'_mono, hg'_eq⟩
  · right
    push Not at hbdd
    intro r
    have hfin : {n : ℕ | x n ∈ G.ball v₀ r}.Finite := hbdd r
    obtain ⟨N, hN⟩ := hfin.bddAbove
    exact ⟨N + 1, fun n hn hmem ↦ by have := hN hmem; omega⟩

/-- Simultaneous extraction for `k` sequences in a locally finite graph. -/
private lemma exists_stabilized_subseq {G : SimpleGraph V} [G.LocallyFinite] (v₀ : V)
    (k : ℕ) (f : ℕ → Fin k → V) :
    ∃ (g : ℕ → ℕ) (T : Set V),
      StrictMono g ∧ T.Finite ∧
      (∀ w ∈ T, ∀ j, ∃ i : Fin k, f (g j) i = w) ∧
      (∀ r : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ i : Fin k,
        f (g j) i ∈ G.ball v₀ r → f (g j) i ∈ T) := by
  induction k with
  | zero =>
    exact ⟨id, ∅, strictMono_id, Set.finite_empty, fun _ h ↦ h.elim,
      fun _ ↦ ⟨0, fun _ _ i ↦ i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨g₁, T₁, hg₁_mono, hT₁_fin, hT₁_all, hT₁_esc⟩ :=
      ih (fun n i ↦ f n i.castSucc)
    rcases subseq_const_or_escape (G := G) v₀ (fun j ↦ f (g₁ j) (Fin.last k)) with
      ⟨w, g₂, hg₂_mono, hg₂_eq⟩ | hesc
    · refine ⟨g₁ ∘ g₂, insert w T₁, hg₁_mono.comp hg₂_mono, hT₁_fin.insert w, ?_, ?_⟩
      · intro x hx j
        rcases Set.mem_insert_iff.mp hx with rfl | hxT₁
        · exact ⟨Fin.last k, hg₂_eq j⟩
        · obtain ⟨i, hi⟩ := hT₁_all x hxT₁ (g₂ j)
          exact ⟨i.castSucc, hi⟩
      · intro r
        obtain ⟨J, hJ⟩ := hT₁_esc r
        refine ⟨J, fun j hj i hball ↦ ?_⟩
        induction i using Fin.lastCases with
        | last =>
          rw [Function.comp_apply, hg₂_eq j]
          exact Set.mem_insert w T₁
        | cast i' =>
          have hj' : J ≤ g₂ j := hj.trans (hg₂_mono.id_le j)
          exact Set.mem_insert_of_mem w (hJ (g₂ j) hj' i' hball)
    · refine ⟨g₁, T₁, hg₁_mono, hT₁_fin, ?_, ?_⟩
      · intro x hx j
        obtain ⟨i, hi⟩ := hT₁_all x hx j
        exact ⟨i.castSucc, hi⟩
      · intro r
        obtain ⟨J₁, hJ₁⟩ := hT₁_esc r
        obtain ⟨J₂, hJ₂⟩ := hesc r
        refine ⟨max J₁ J₂, fun j hj i hball ↦ ?_⟩
        induction i using Fin.lastCases with
        | last =>
          exact (hJ₂ j ((le_max_right J₁ J₂).trans hj) hball).elim
        | cast i' =>
          exact hJ₁ j ((le_max_left J₁ J₂).trans hj) i' hball

/-- **Bounded Cut-Off Lemma**: in a locally finite, vertex-transitive, one-ended simple graph, for
every `k : ℕ`, there is a uniform bound `M : ℕ` on the number of vertices separated from the unique
infinite component by any finite separator of size at most `k`. -/
theorem exists_bounded_cutoff_of_isOneEnded {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded) (k : ℕ) :
    ∃ M : ℕ, ∀ (S : Set V) (hS : S.Finite), S.ncard ≤ k →
      (S ∪ uniqueInfiniteComp G h1 S hS)ᶜ.ncard ≤ M := by
  classical
  have hconn : G.Connected := hvt.connected_of_isOneEnded h1
  obtain ⟨v₀⟩ := hconn.nonempty
  let d := G.degree v₀
  have hdeg : ∀ v : V, G.degree v = d := fun v ↦ degree_eq_of_isVertexTransitive hvt v v₀
  by_contra hnot
  push Not at hnot
  have hex_comp : ∀ n : ℕ, ∃ (Sn Bn Un : Set V),
      Sn.Finite ∧ Sn.ncard ≤ k ∧
      Bn.Finite ∧ n < Bn.ncard ∧ (G.induce Bn).Connected ∧
      Un.Infinite ∧ (G.induce Un).Connected ∧
      Disjoint Sn Bn ∧ Disjoint Sn Un ∧ Disjoint Bn Un ∧
      (∀ b ∈ Bn, ∀ y, G.Adj b y → y ∈ Bn ∨ y ∈ Sn) ∧
      (∀ u ∈ Un, ∀ y, G.Adj u y → y ∈ Un ∨ y ∈ Sn) ∧
      (∀ s ∈ Sn, (∃ b ∈ Bn, G.Adj s b) ∧ (∃ u ∈ Un, G.Adj s u)) ∧
      Sn.Nonempty := by
    intro n
    obtain ⟨S, hS_fin, hS_card, hW_gt⟩ := hnot ((n + 1) * (k * d + 1))
    let U := uniqueInfiniteComp G h1 S hS_fin
    let W := (S ∪ U)ᶜ
    let T : Set V := {s ∈ S | ∃ u ∈ U, G.Adj s u}
    have hT_sub : T ⊆ S := fun _ h ↦ h.1
    have hT_fin : T.Finite := hS_fin.subset hT_sub
    have hT_card : T.ncard ≤ k := (Set.ncard_le_ncard hT_sub hS_fin).trans hS_card
    have hU_disj_T : Disjoint T U := (uniqueInfiniteComp_disjoint h1 hS_fin).mono_left hT_sub
    have hU_closed : ∀ u ∈ U, ∀ y, G.Adj u y → y ∈ U ∨ y ∈ T := by
      intro u hu y huy
      by_cases hyU : y ∈ U
      · exact .inl hyU
      · right
        have hyS : y ∈ S := by
          by_contra hyS
          exact not_adj_uniqueInfiniteComp_compl h1 hS_fin hu (fun h ↦ h.elim hyS hyU) huy
        exact ⟨hyS, u, hu, huy.symm⟩
    let NT : Set V := (⋃ t ∈ T, G.neighborSet t) \ (T ∪ U)
    have hNT_fin : NT.Finite :=
      (hT_fin.biUnion fun t _ ↦ (G.neighborFinset t).finite_toSet.subset fun y hy ↦ by
        simpa [mem_neighborFinset] using hy).sdiff
    have hNT_card : NT.ncard ≤ k * d := by
      have h1' : NT ⊆ ⋃ t ∈ T, G.neighborSet t := Set.sdiff_subset
      have hfin_uni : (⋃ t ∈ T, G.neighborSet t).Finite :=
        hT_fin.biUnion fun t _ ↦ (G.neighborFinset t).finite_toSet.subset fun y hy ↦ by
          simpa [mem_neighborFinset] using hy
      calc NT.ncard ≤ (⋃ t ∈ T, G.neighborSet t).ncard := Set.ncard_le_ncard h1' hfin_uni
        _ ≤ ∑ t ∈ hT_fin.toFinset, (G.neighborSet t).ncard := by
            have heq : (⋃ t ∈ T, G.neighborSet t) = ⋃ t ∈ hT_fin.toFinset, G.neighborSet t := by
              simp [Set.Finite.mem_toFinset]
            rw [heq]
            exact ncard_biUnion_finset_le hT_fin.toFinset (fun t ↦ G.neighborSet t)
        _ = ∑ t ∈ hT_fin.toFinset, d := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hns : G.neighborSet t = (G.neighborFinset t : Set V) := by
              ext y; simp
            rw [hns, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hdeg t]
        _ = hT_fin.toFinset.card * d := by simp
        _ ≤ k * d := by
            have : hT_fin.toFinset.card = T.ncard := (Set.ncard_eq_toFinset_card T hT_fin).symm
            rw [this]
            exact Nat.mul_le_mul_right d hT_card
    let compT : V → Set V := fun w ↦
      if hw : w ∉ T then ((G.componentComplMk hw : G.ComponentCompl T) : Set V) else ∅
    have hwalk_U : ∀ {a b : (Tᶜ : Set V)} (q : (G.induce Tᶜ).Walk a b), a.val ∈ U → b.val ∈ U := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons u v z huv tail ih =>
        intro huU
        exact ih ((hU_closed u.val huU v.val huv).resolve_right v.property)
    have hW_cov : W ⊆ ⋃ w ∈ NT, compT w := by
      intro x hxW
      have hxS : x ∉ S := fun h ↦ hxW (.inl h)
      have hxT : x ∉ T := fun h ↦ hxS (hT_sub h)
      have hxU : x ∉ U := fun h ↦ hxW (.inr h)
      let C : G.ComponentCompl T := G.componentComplMk hxT
      have hCU_disj : Disjoint (C : Set V) U := by
        rw [Set.disjoint_left]
        intro z hzC hzU
        obtain ⟨p⟩ := ConnectedComponent.exact hzC.2
        exact hxU (hwalk_U p hzU)
      obtain ⟨u₀, hu₀⟩ := (uniqueInfiniteComp_infinite h1 hS_fin).nonempty
      obtain ⟨p⟩ := hconn.preconnected x u₀
      have hex_edge : ∃ w ∈ (C : Set V), ∃ t ∈ T, G.Adj w t := by
        suffices ∀ {a b : V} (q : G.Walk a b), a ∈ C → b ∈ U →
            ∃ w ∈ (C : Set V), ∃ t ∈ T, G.Adj w t from
          this p (G.componentComplMk_mem hxT) hu₀
        intro a b q
        induction q with
        | nil => intro haC haU; exact (Set.disjoint_left.mp hCU_disj haC haU).elim
        | @cons a c b hac tail ih =>
          intro haC hbU
          by_cases hcT : c ∈ T
          · exact ⟨a, haC, c, hcT, hac⟩
          · exact ih (C.mem_of_adj _ _ haC hcT hac) hbU
      obtain ⟨w, hwC, t, htT, hwt⟩ := hex_edge
      have hwT : w ∉ T := hwC.1
      have hwU : w ∉ U := Set.disjoint_left.mp hCU_disj hwC
      have hwNT : w ∈ NT := ⟨Set.mem_biUnion htT hwt.symm, fun h ↦ h.elim hwT hwU⟩
      refine Set.mem_biUnion hwNT ?_
      simp only [compT, dite_eq_left hwT]
      rw [hwC.2]
      exact G.componentComplMk_mem hxT
    have hcomp_disj_U : ∀ w ∈ NT, Disjoint (compT w) U := by
      intro w hwNT
      have hwT : w ∉ T := fun h ↦ hwNT.2 (.inl h)
      have hwU : w ∉ U := fun h ↦ hwNT.2 (.inr h)
      simp only [compT, dite_eq_left hwT]
      rw [Set.disjoint_left]
      intro z hzC hzU
      obtain ⟨p⟩ := ConnectedComponent.exact hzC.2
      exact hwU (hwalk_U p hzU)
    have hcomp_fin : ∀ w ∈ NT, (compT w).Finite := by
      intro w hwNT
      have hwT : w ∉ T := fun h ↦ hwNT.2 (.inl h)
      have hU_sub : U ⊆ uniqueInfiniteComp G h1 T hT_fin :=
        subset_uniqueInfiniteComp_of_infinite_connected h1 hT_fin hU_disj_T.symm
          (uniqueInfiniteComp_connected h1 hS_fin) (uniqueInfiniteComp_infinite h1 hS_fin)
      have hC_sub : compT w ⊆ (T ∪ uniqueInfiniteComp G h1 T hT_fin)ᶜ := by
        intro z hz
        simp only [compT, dite_eq_left hwT] at hz
        intro hmem
        rcases hmem with hzT | hzUT
        · exact hz.1 hzT
        · have hC_eq : ((G.componentComplMk hwT : G.ComponentCompl T) : Set V) =
              uniqueInfiniteComp G h1 T hT_fin := by
            ext y
            constructor
            · intro hy; exact ⟨hy.1, hy.2.trans (hz.2.symm.trans hzUT.2)⟩
            · intro hy; exact ⟨hy.1, hy.2.trans (hzUT.2.symm.trans hz.2)⟩
          obtain ⟨u₀, hu₀⟩ := (uniqueInfiniteComp_infinite h1 hS_fin).nonempty
          have hu₀C : u₀ ∈ compT w := by
            simp only [compT, dite_eq_left hwT]
            rw [hC_eq]
            exact hU_sub hu₀
          exact Set.disjoint_left.mp (hcomp_disj_U w hwNT) hu₀C hu₀
      exact (finite_compl_union_uniqueInfiniteComp hconn h1 hT_fin).subset hC_sub
    have hex_w : ∃ w ∈ NT, n < (compT w).ncard := by
      by_contra hle
      push Not at hle
      have hsum : W.ncard ≤ NT.ncard * n := by
        have hfin_uni : (⋃ w ∈ NT, compT w).Finite := hNT_fin.biUnion hcomp_fin
        calc W.ncard ≤ (⋃ w ∈ NT, compT w).ncard := Set.ncard_le_ncard hW_cov hfin_uni
          _ ≤ ∑ w ∈ hNT_fin.toFinset, (compT w).ncard := by
              have heq : (⋃ w ∈ NT, compT w) = ⋃ w ∈ hNT_fin.toFinset, compT w := by
                simp [Set.Finite.mem_toFinset]
              rw [heq]
              exact ncard_biUnion_finset_le hNT_fin.toFinset compT
          _ ≤ ∑ _w ∈ hNT_fin.toFinset, n :=
              Finset.sum_le_sum fun w hw ↦ hle w (hNT_fin.mem_toFinset.mp hw)
          _ = hNT_fin.toFinset.card * n := by simp
          _ = NT.ncard * n := by rw [Set.ncard_eq_toFinset_card NT hNT_fin]
      have hbound : NT.ncard * n ≤ (n + 1) * (k * d + 1) := by
        calc NT.ncard * n ≤ (k * d) * n := Nat.mul_le_mul_right n hNT_card
          _ ≤ (k * d + 1) * (n + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
          _ = (n + 1) * (k * d + 1) := Nat.mul_comm _ _
      exact absurd (hsum.trans hbound) (not_le_of_gt hW_gt)
    obtain ⟨w₀, hw₀NT, hB_gt⟩ := hex_w
    have hw₀T : w₀ ∉ T := fun h ↦ hw₀NT.2 (.inl h)
    let C₀ : G.ComponentCompl T := G.componentComplMk hw₀T
    let B : Set V := (C₀ : Set V)
    have hB_eq : B = compT w₀ := by
      dsimp [compT]
      rw [dite_eq_left hw₀T]
    let Sstar : Set V := {t ∈ T | ∃ b ∈ B, G.Adj t b}
    have hSstar_sub : Sstar ⊆ T := fun _ h ↦ h.1
    have hSstar_fin : Sstar.Finite := hT_fin.subset hSstar_sub
    have hSstar_card : Sstar.ncard ≤ k := (Set.ncard_le_ncard hSstar_sub hT_fin).trans hT_card
    have hB_closed : ∀ b ∈ B, ∀ y, G.Adj b y → y ∈ B ∨ y ∈ Sstar := by
      intro b hb y hby
      by_cases hyT : y ∈ T
      · exact .inr ⟨hyT, b, hb, hby.symm⟩
      · exact .inl (C₀.mem_of_adj _ _ hb hyT hby)
    obtain ⟨u₀, hu₀⟩ := (uniqueInfiniteComp_infinite h1 hS_fin).nonempty
    have hu₀_not_Sstar : u₀ ∉ Sstar := fun h ↦
      Set.disjoint_left.mp hU_disj_T (hSstar_sub h) hu₀
    let C_U : G.ComponentCompl Sstar := G.componentComplMk hu₀_not_Sstar
    let Ustar : Set V := (C_U : Set V)
    have hU_sub_Ustar : U ⊆ Ustar := by
      intro u hu
      have huSstar : u ∉ Sstar := fun h ↦ Set.disjoint_left.mp hU_disj_T (hSstar_sub h) hu
      obtain ⟨p⟩ := (uniqueInfiniteComp_connected h1 hS_fin).preconnected ⟨u₀, hu₀⟩ ⟨u, hu⟩
      have hreach : (G.induce Sstarᶜ).Reachable ⟨u₀, hu₀_not_Sstar⟩ ⟨u, huSstar⟩ := by
        refine ⟨(p.map (Embedding.induce U).toHom).induce Sstarᶜ fun z hz ↦ ?_⟩
        rw [Walk.support_map] at hz
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hz
        exact fun h ↦ Set.disjoint_left.mp hU_disj_T (hSstar_sub h) a.property
      exact ⟨huSstar, (ConnectedComponent.sound hreach).symm⟩
    have hB_disj_Sstar : Disjoint Sstar B := by
      rw [Set.disjoint_left]
      intro s hs hsB
      exact hsB.1 (hSstar_sub hs)
    have hB_disj_Ustar : Disjoint B Ustar := by
      rw [Set.disjoint_left]
      intro x hxB hxUstar
      obtain ⟨p⟩ := ConnectedComponent.exact hxUstar.2
      suffices ∀ {a b : (Sstarᶜ : Set V)} (q : (G.induce Sstarᶜ).Walk a b),
          a.val ∈ B → b.val ∈ B from
        Set.disjoint_left.mp (hB_eq ▸ hcomp_disj_U w₀ hw₀NT) (this p hxB) hu₀
      intro a b q
      induction q with
      | nil => exact id
      | @cons u v z huv tail ih =>
        intro huB
        exact ih ((hB_closed u.val huB v.val huv).resolve_right v.property)
    have hSstar_nonempty : Sstar.Nonempty := by
      obtain ⟨p⟩ := hconn.preconnected w₀ u₀
      suffices ∀ {a b : V} (q : G.Walk a b), a ∈ B → b ∈ Ustar → Sstar.Nonempty from
        this p (G.componentComplMk_mem hw₀T) (hU_sub_Ustar hu₀)
      intro a b q
      induction q with
      | nil => intro haB haU; exact (Set.disjoint_left.mp hB_disj_Ustar haB haU).elim
      | @cons a c b hac tail ih =>
        intro haB hbU
        rcases hB_closed a haB c hac with hcB | hcS
        · exact ih hcB hbU
        · exact ⟨c, hcS⟩
    refine ⟨Sstar, B, Ustar, hSstar_fin, hSstar_card, hB_eq ▸ hcomp_fin w₀ hw₀NT,
      hB_eq ▸ hB_gt, connected_induce_componentCompl C₀,
      (uniqueInfiniteComp_infinite h1 hS_fin).mono hU_sub_Ustar,
      connected_induce_componentCompl C_U,
      hB_disj_Sstar, ?_, hB_disj_Ustar, hB_closed, ?_, ?_, hSstar_nonempty⟩
    · rw [Set.disjoint_left]; intro s hs hsU; exact hsU.1 hs
    · intro u hu y huy
      by_cases hyS : y ∈ Sstar
      · exact .inr hyS
      · exact .inl (C_U.mem_of_adj _ _ hu hyS huy)
    · intro s hs
      refine ⟨hs.2, ?_⟩
      obtain ⟨u, huU, hsu⟩ := hs.1.2
      exact ⟨u, hU_sub_Ustar huU, hsu⟩
  have hex_v0 : ∀ n : ℕ, ∃ (Sn Bn Un : Set V),
      Sn.Finite ∧ Sn.ncard ≤ k ∧ v₀ ∈ Sn ∧
      Bn.Finite ∧ n < Bn.ncard ∧ (G.induce Bn).Connected ∧
      Un.Infinite ∧ (G.induce Un).Connected ∧
      Disjoint Sn Bn ∧ Disjoint Sn Un ∧ Disjoint Bn Un ∧
      (∀ b ∈ Bn, ∀ y, G.Adj b y → y ∈ Bn ∨ y ∈ Sn) ∧
      (∀ u ∈ Un, ∀ y, G.Adj u y → y ∈ Un ∨ y ∈ Sn) ∧
      (∀ s ∈ Sn, (∃ b ∈ Bn, G.Adj s b) ∧ (∃ u ∈ Un, G.Adj s u)) := by
    intro n
    obtain ⟨Sn, Bn, Un, hSfin, hScard, hBfin, hBgt, hBconn, hUinf, hUconn,
      hSB, hSU, hBU, hBcl, hUcl, hSadj, ⟨s₀, hs₀⟩⟩ := hex_comp n
    obtain ⟨e, he⟩ := isVertexTransitive_iff.mp hvt s₀ v₀
    let mapB : G.induce Bn →g G.induce (e '' Bn) :=
      { toFun := fun x ↦ ⟨e x.val, x.val, x.property, rfl⟩
        map_rel' := fun {x y} h ↦ e.map_rel_iff.mpr h }
    let mapU : G.induce Un →g G.induce (e '' Un) :=
      { toFun := fun x ↦ ⟨e x.val, x.val, x.property, rfl⟩
        map_rel' := fun {x y} h ↦ e.map_rel_iff.mpr h }
    refine ⟨e '' Sn, e '' Bn, e '' Un, hSfin.image e, ?_, ⟨s₀, hs₀, he⟩,
      hBfin.image e, ?_, ?_, hUinf.image e.injective.injOn, ?_,
      Set.disjoint_image_of_injective e.injective hSB,
      Set.disjoint_image_of_injective e.injective hSU,
      Set.disjoint_image_of_injective e.injective hBU, ?_, ?_, ?_⟩
    · rw [Set.ncard_image_of_injective _ e.injective]; exact hScard
    · rw [Set.ncard_image_of_injective _ e.injective]; exact hBgt
    · refine (connected_iff _).mpr ⟨fun ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ ↦ ?_,
        let ⟨⟨a, ha⟩⟩ := hBconn.nonempty; ⟨⟨e a, a, ha, rfl⟩⟩⟩
      obtain ⟨p⟩ := hBconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨p.map mapB⟩
    · refine (connected_iff _).mpr ⟨fun ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ ↦ ?_,
        let ⟨⟨a, ha⟩⟩ := hUconn.nonempty; ⟨⟨e a, a, ha, rfl⟩⟩⟩
      obtain ⟨p⟩ := hUconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨p.map mapU⟩
    · rintro _ ⟨b, hb, rfl⟩ y hby
      have h1' : G.Adj b (e.symm y) := by simpa using e.symm.map_rel_iff.mpr hby
      rcases hBcl b hb (e.symm y) h1' with hyB | hyS
      · exact .inl ⟨e.symm y, hyB, e.apply_symm_apply y⟩
      · exact .inr ⟨e.symm y, hyS, e.apply_symm_apply y⟩
    · rintro _ ⟨u, hu, rfl⟩ y huy
      have h1' : G.Adj u (e.symm y) := by simpa using e.symm.map_rel_iff.mpr huy
      rcases hUcl u hu (e.symm y) h1' with hyU | hyS
      · exact .inl ⟨e.symm y, hyU, e.apply_symm_apply y⟩
      · exact .inr ⟨e.symm y, hyS, e.apply_symm_apply y⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨⟨b, hb, hsb⟩, ⟨u, hu, hsu⟩⟩ := hSadj s hs
      exact ⟨⟨e b, ⟨b, hb, rfl⟩, e.map_rel_iff.mpr hsb⟩,
        ⟨e u, ⟨u, hu, rfl⟩, e.map_rel_iff.mpr hsu⟩⟩
  let Sn (n : ℕ) := (hex_v0 n).choose
  let Bn (n : ℕ) := (hex_v0 n).choose_spec.choose
  let Un (n : ℕ) := (hex_v0 n).choose_spec.choose_spec.choose
  have hspec (n : ℕ) := (hex_v0 n).choose_spec.choose_spec.choose_spec
  let bSeq (n : ℕ) : V := ((hspec n).2.2.2.2.2.2.2.2.2.2.2.2.2 v₀ (hspec n).2.2.1).1.choose
  have hbSeq_mem (n : ℕ) : bSeq n ∈ Bn n :=
    ((hspec n).2.2.2.2.2.2.2.2.2.2.2.2.2 v₀ (hspec n).2.2.1).1.choose_spec.1
  have hbSeq_adj (n : ℕ) : G.Adj v₀ (bSeq n) :=
    ((hspec n).2.2.2.2.2.2.2.2.2.2.2.2.2 v₀ (hspec n).2.2.1).1.choose_spec.2
  let uSeq (n : ℕ) : V := ((hspec n).2.2.2.2.2.2.2.2.2.2.2.2.2 v₀ (hspec n).2.2.1).2.choose
  have huSeq_mem (n : ℕ) : uSeq n ∈ Un n :=
    ((hspec n).2.2.2.2.2.2.2.2.2.2.2.2.2 v₀ (hspec n).2.2.1).2.choose_spec.1
  have huSeq_adj (n : ℕ) : G.Adj v₀ (uSeq n) :=
    ((hspec n).2.2.2.2.2.2.2.2.2.2.2.2.2 v₀ (hspec n).2.2.1).2.choose_spec.2
  have hN0_fin : (G.neighborSet v₀ ×ˢ G.neighborSet v₀).Finite :=
    ((G.neighborFinset v₀).finite_toSet.subset fun y hy ↦ by
      simpa [mem_neighborFinset] using hy).prod
      ((G.neighborFinset v₀).finite_toSet.subset fun y hy ↦ by
        simpa [mem_neighborFinset] using hy)
  obtain ⟨⟨b₀, u₀⟩, g₀, hg₀_mono, hg₀_eq⟩ := exists_const_subseq_of_finite hN0_fin
    (fun n ↦ (bSeq n, uSeq n)) (fun n ↦ ⟨hbSeq_adj n, huSeq_adj n⟩)
  have henum : ∀ j, ∃ f : Fin k → V, Set.range f = Sn (g₀ j) := by
    intro j
    have hfin := (hspec (g₀ j)).1
    have hcard := (hspec (g₀ j)).2.1
    let fs := hfin.toFinset
    have hfs_card : fs.card ≤ k := by rwa [← Set.ncard_eq_toFinset_card _ hfin]
    let e := fs.equivFin
    refine ⟨fun i ↦ if hi : i.val < fs.card then (e.symm ⟨i.val, hi⟩).val else v₀, ?_⟩
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      split_ifs with hi
      · exact hfin.mem_toFinset.mp (e.symm ⟨i.val, hi⟩).property
      · exact (hspec (g₀ j)).2.2.1
    · intro hx
      have hx' : x ∈ fs := hfin.mem_toFinset.mpr hx
      let idx := e ⟨x, hx'⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hfs_card⟩, ?_⟩
      simp only [dite_eq_left idx.isLt]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx'⟩)
  let fEnum (j : ℕ) : Fin k → V := (henum j).choose
  have hfEnum (j : ℕ) : Set.range (fEnum j) = Sn (g₀ j) := (henum j).choose_spec
  obtain ⟨g₁, T, hg₁_mono, hT_fin, hT_all, hT_esc⟩ :=
    exists_stabilized_subseq (G := G) v₀ k fEnum
  let g : ℕ → ℕ := g₀ ∘ g₁
  have hg_mono : StrictMono g := hg₀_mono.comp hg₁_mono
  have hT_sub : ∀ j, T ⊆ Sn (g j) := fun j w hw ↦ by
    obtain ⟨i, hi⟩ := hT_all w hw j
    rw [← hfEnum (g₁ j)]
    exact ⟨i, hi⟩
  have hb₀_mem : ∀ j, b₀ ∈ Bn (g j) := fun j ↦ by
    have h1' : bSeq (g j) = b₀ := congrArg Prod.fst (hg₀_eq (g₁ j))
    rw [← h1']; exact hbSeq_mem (g j)
  have hu₀_mem : ∀ j, u₀ ∈ Un (g j) := fun j ↦ by
    have h1' : uSeq (g j) = u₀ := congrArg Prod.snd (hg₀_eq (g₁ j))
    rw [← h1']; exact huSeq_mem (g j)
  have hb₀_notT : b₀ ∉ T := fun h ↦
    Set.disjoint_left.mp (hspec (g 0)).2.2.2.2.2.2.2.2.1 (hT_sub 0 h) (hb₀_mem 0)
  have hu₀_notT : u₀ ∉ T := fun h ↦
    Set.disjoint_left.mp (hspec (g 0)).2.2.2.2.2.2.2.2.2.1 (hT_sub 0 h) (hu₀_mem 0)
  have hb₀_adj : G.Adj v₀ b₀ := by
    have h1' : bSeq (g₀ 0) = b₀ := congrArg Prod.fst (hg₀_eq 0)
    rw [← h1']; exact hbSeq_adj (g₀ 0)
  have hsep : (G.componentComplMk hb₀_notT : G.ComponentCompl T) ≠ G.componentComplMk hu₀_notT := by
    intro heq
    obtain ⟨p⟩ := ConnectedComponent.exact heq
    let q : G.Walk b₀ u₀ := p.map (Embedding.induce Tᶜ).toHom
    have hball : ∀ z ∈ q.support, z ∈ G.ball v₀ ((q.length + 2 : ℕ) : ENat) := by
      intro z hz
      have hlen : (q.takeUntil z hz).length ≤ q.length := Walk.length_takeUntil_le_length q hz
      rw [mem_ball, edist_comm]
      have hed := G.edist_le (Walk.cons hb₀_adj (q.takeUntil z hz))
      simp only [Walk.length_cons] at hed
      have hlt : ((q.takeUntil z hz).length + 1 : ℕ) < q.length + 2 := by omega
      exact hed.trans_lt (Nat.cast_lt.mpr hlt)
    obtain ⟨J, hJ⟩ := hT_esc (q.length + 2)
    have hq_avoids : ∀ z ∈ q.support, z ∉ Sn (g J) := by
      intro z hz hzS
      rw [← hfEnum (g₁ J)] at hzS
      obtain ⟨i, rfl⟩ := hzS
      have hzT : fEnum (g₁ J) i ∈ T := hJ J le_rfl i (hball _ hz)
      have hz' : fEnum (g₁ J) i ∈ (p.map (Embedding.induce Tᶜ).toHom).support := hz
      rw [Walk.support_map] at hz'
      obtain ⟨a, -, ha⟩ := List.mem_map.mp hz'
      change a.val = fEnum (g₁ J) i at ha
      exact a.property (ha.symm ▸ hzT)
    have hstay : ∀ {a c : V} (w : G.Walk a c),
        a ∈ Bn (g J) → (∀ z ∈ w.support, z ∉ Sn (g J)) → c ∈ Bn (g J) := by
      intro a c w
      induction w with
      | nil => intro ha _; exact ha
      | @cons a x c hax tail ih =>
        intro ha hnot
        have hxS : x ∉ Sn (g J) := hnot x (List.mem_cons_of_mem a (Walk.start_mem_support tail))
        have hxB : x ∈ Bn (g J) :=
          ((hspec (g J)).2.2.2.2.2.2.2.2.2.2.2.1 a ha x hax).resolve_right hxS
        exact ih hxB fun z hz ↦ hnot z (List.mem_cons_of_mem a hz)
    exact Set.disjoint_left.mp (hspec (g J)).2.2.2.2.2.2.2.2.2.2.1
      (hstay q (hb₀_mem J) hq_avoids) (hu₀_mem J)
  let Cb : G.ComponentCompl T := G.componentComplMk hb₀_notT
  let Cu : G.ComponentCompl T := G.componentComplMk hu₀_notT
  have hCb_inf : (Cb : Set V).Infinite := by
    intro hfin
    let m := (Cb : Set V).ncard
    have hsub : Bn (g m) ⊆ (Cb : Set V) := by
      intro x hx
      have hxT : x ∉ T := fun h ↦
        Set.disjoint_left.mp (hspec (g m)).2.2.2.2.2.2.2.2.1 (hT_sub m h) hx
      obtain ⟨p⟩ := (hspec (g m)).2.2.2.2.2.1.preconnected ⟨b₀, hb₀_mem m⟩ ⟨x, hx⟩
      have hreach : (G.induce Tᶜ).Reachable ⟨b₀, hb₀_notT⟩ ⟨x, hxT⟩ := by
        refine ⟨(p.map (Embedding.induce (Bn (g m))).toHom).induce Tᶜ fun z hz ↦ ?_⟩
        rw [Walk.support_map] at hz
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hz
        exact fun h ↦ Set.disjoint_left.mp (hspec (g m)).2.2.2.2.2.2.2.2.1 (hT_sub m h) a.property
      exact ⟨hxT, (ConnectedComponent.sound hreach).symm⟩
    have hle := Set.ncard_le_ncard hsub hfin
    have hgt : m < (Bn (g m)).ncard := (hg_mono.id_le m).trans_lt (hspec (g m)).2.2.2.2.1
    omega
  have hCu_inf : (Cu : Set V).Infinite := by
    have hsub : Un (g 0) ⊆ (Cu : Set V) := by
      intro x hx
      have hxT : x ∉ T := fun h ↦
        Set.disjoint_left.mp (hspec (g 0)).2.2.2.2.2.2.2.2.2.1 (hT_sub 0 h) hx
      obtain ⟨p⟩ := (hspec (g 0)).2.2.2.2.2.2.2.1.preconnected ⟨u₀, hu₀_mem 0⟩ ⟨x, hx⟩
      have hreach : (G.induce Tᶜ).Reachable ⟨u₀, hu₀_notT⟩ ⟨x, hxT⟩ := by
        refine ⟨(p.map (Embedding.induce (Un (g 0))).toHom).induce Tᶜ fun z hz ↦ ?_⟩
        rw [Walk.support_map] at hz
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hz
        exact fun h ↦ Set.disjoint_left.mp (hspec (g 0)).2.2.2.2.2.2.2.2.2.1 (hT_sub 0 h) a.property
      exact ⟨hxT, (ConnectedComponent.sound hreach).symm⟩
    exact (hspec (g 0)).2.2.2.2.2.2.1.mono hsub
  have hCb_eq := componentCompl_eq_uniqueInfiniteComp_of_infinite h1 hT_fin Cb hCb_inf
  have hCu_eq := componentCompl_eq_uniqueInfiniteComp_of_infinite h1 hT_fin Cu hCu_inf
  have hb₀_in_Cu : b₀ ∈ (Cu : Set V) := by
    rw [hCu_eq, ← hCb_eq]
    exact G.componentComplMk_mem hb₀_notT
  exact hsep hb₀_in_Cu.2

end BoundedCutOff

/-! ### 3. Thick End: Arbitrarily Many Disjoint Rays Avoiding Any Finite Set -/

section DisjointRays

variable {V : Type u}

/-- Every infinite set contains a finite subset of cardinality `n`. -/
private lemma exists_subset_ncard_eq_of_infinite {S : Set V} (hS : S.Infinite) (n : ℕ) :
    ∃ A : Set V, A ⊆ S ∧ A.Finite ∧ A.ncard = n := by
  induction n with
  | zero => exact ⟨∅, Set.empty_subset S, Set.finite_empty, Set.ncard_empty V⟩
  | succ n ih =>
    obtain ⟨A, hAS, hAfin, hAcard⟩ := ih
    obtain ⟨x, hxS, hxA⟩ := (hS.sdiff hAfin).nonempty
    refine ⟨insert x A, Set.insert_subset hxS hAS, hAfin.insert x, ?_⟩
    rw [Set.ncard_insert_of_notMem hxA hAfin, hAcard]

/-- Concentric expansion layers around a finite base set `D₀`. -/
private def layerSet (G : SimpleGraph V) (D₀ : Set V) : ℕ → Set V
  | 0 => D₀
  | m + 1 => layerSet G D₀ m ∪ ⋃ x ∈ layerSet G D₀ m, G.neighborSet x

private lemma layerSet_finite {G : SimpleGraph V} [G.LocallyFinite] {D₀ : Set V}
    (hD₀ : D₀.Finite) : ∀ m, (layerSet G D₀ m).Finite
  | 0 => hD₀
  | m + 1 =>
    (layerSet_finite hD₀ m).union ((layerSet_finite hD₀ m).biUnion fun x _ ↦
      (G.neighborFinset x).finite_toSet.subset fun y hy ↦ by simpa [mem_neighborFinset] using hy)

private lemma layerSet_mono {G : SimpleGraph V} {D₀ : Set V} {m n : ℕ} (h : m ≤ n) :
    layerSet G D₀ m ⊆ layerSet G D₀ n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private lemma adj_mem_layerSet_succ {G : SimpleGraph V} {D₀ : Set V} {m : ℕ} {x y : V}
    (hx : x ∈ layerSet G D₀ m) (hxy : G.Adj x y) : y ∈ layerSet G D₀ (m + 1) :=
  .inr (Set.mem_biUnion hx hxy)

private lemma walk_end_mem_layerSet {G : SimpleGraph V} {D₀ : Set V} {a b : V}
    (p : G.Walk a b) {m : ℕ} (ha : a ∈ layerSet G D₀ m) :
    b ∈ layerSet G D₀ (m + p.length) := by
  induction p generalizing m with
  | nil => simpa using ha
  | @cons u v z huv tail ih =>
    have hv : v ∈ layerSet G D₀ (m + 1) := adj_mem_layerSet_succ ha huv
    have hz := ih hv
    simpa [Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using hz

/-- **Thick end (Menger + König compactness)**: in a locally finite, vertex-transitive, one-ended
simple graph, for every finite set `F` and every `N : ℕ`, there exist `N` pairwise vertex-disjoint
rays avoiding `F`. -/
theorem exists_disjoint_rays_avoiding {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded) (F : Set V) (hF : F.Finite) (N : ℕ) :
    ∃ R : Fin N → G.Ray,
      (∀ i n, (R i).val n ∉ F) ∧
      Pairwise (fun i j ↦ Disjoint (Set.range (R i).val) (Set.range (R j).val)) := by
  classical
  have hconn : G.Connected := hvt.connected_of_isOneEnded h1
  let _ : Infinite V := infinite_of_isOneEnded h1
  obtain ⟨M₀, hM₀⟩ := exists_bounded_cutoff_of_isOneEnded hvt h1 (F.ncard + N)
  have hFc_inf : Fᶜ.Infinite := by simpa [Set.compl_eq_univ_sdiff] using Set.infinite_univ.sdiff hF
  obtain ⟨A₀, hA₀_sub, hA₀_fin, hA₀_card⟩ :=
    exists_subset_ncard_eq_of_infinite hFc_inf (M₀ + N + 1)
  let D₀ : Set V := F ∪ A₀
  have hD₀_fin : D₀.Finite := hF.union hA₀_fin
  -- For every `m`, finite Menger yields `N` disjoint paths in `G - F` from `A₀` to `L_m`.
  have hex_paths : ∀ m : ℕ, ∃ (a b : Fin N → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A₀) ∧ (∀ i, b i ∈ layerSet G D₀ (m + 1) \ layerSet G D₀ m) ∧
      (∀ i, (P i).IsPath) ∧ (∀ i z, z ∈ (P i).support → z ∉ F) ∧
      Pairwise (fun i j ↦ (P i).support.Disjoint (P j).support) := by
    intro m
    let W : Set V := layerSet G D₀ (m + 1) \ F
    have hW_fin : W.Finite := (layerSet_finite hD₀_fin (m + 1)).sdiff
    let _ : Finite W := hW_fin.to_subtype
    let hA_sub_W : A₀ ⊆ W := fun x hx ↦
      ⟨layerSet_mono (Nat.zero_le (m + 1)) (.inr hx), hA₀_sub hx⟩
    let L : Set V := layerSet G D₀ (m + 1) \ layerSet G D₀ m
    have hL_sub_W : L ⊆ W := fun x hx ↦
      ⟨hx.1, fun hxF ↦ hx.2 (layerSet_mono (Nat.zero_le m) (.inl hxF))⟩
    let Afin : Finset W := (hA₀_fin.preimage Subtype.val_injective.injOn).toFinset
    have hL_fin : L.Finite := (layerSet_finite hD₀_fin (m + 1)).sdiff
    let Bfin : Finset W := (hL_fin.preimage Subtype.val_injective.injOn).toFinset
    have hmemA : ∀ x : W, x ∈ Afin ↔ x.val ∈ A₀ := fun x ↦ by
      simp [Afin, Set.Finite.mem_toFinset]
    have hmemB : ∀ x : W, x ∈ Bfin ↔ x.val ∈ L := fun x ↦ by
      simp [Bfin, L, Set.Finite.mem_toFinset]
    have hmenger := (forall_exists_walk_iff_exists_paths (G := G.induce W) Afin Bfin N).mp
    have hcond : ∀ X : Finset W, X.card < N →
        ∃ a ∈ Afin, ∃ b ∈ Bfin, ∃ p : (G.induce W).Walk a b, ∀ v ∈ p.support, v ∉ X := by
      intro X hXcard
      let XV : Set V := Subtype.val '' (X : Set W)
      have hXV_fin : XV.Finite := X.finite_toSet.image Subtype.val
      have hXV_card : XV.ncard = X.card := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
      let S : Set V := F ∪ XV
      have hS_fin : S.Finite := hF.union hXV_fin
      have hS_card : S.ncard ≤ F.ncard + N := by
        calc S.ncard ≤ F.ncard + XV.ncard := Set.ncard_union_le F XV
          _ = F.ncard + X.card := by rw [hXV_card]
          _ ≤ F.ncard + N := Nat.add_le_add_left (le_of_lt hXcard) _
      let U := uniqueInfiniteComp G h1 S hS_fin
      have hcut : (S ∪ U)ᶜ.ncard ≤ M₀ := hM₀ S hS_fin hS_card
      have hcut_fin : (S ∪ U)ᶜ.Finite := finite_compl_union_uniqueInfiniteComp hconn h1 hS_fin
      -- `A₀` must meet `U` since `A₀ ∩ F = ∅` and `|A₀| = M₀ + N + 1 > |(S ∪ U)ᶜ| + |XV|`.
      have hex_a : ∃ a ∈ A₀, a ∈ U := by
        by_contra hnot
        push Not at hnot
        have hsub : A₀ ⊆ XV ∪ (S ∪ U)ᶜ := by
          intro x hx
          by_cases hxXV : x ∈ XV
          · exact .inl hxXV
          · refine .inr fun hmem ↦ ?_
            rcases hmem with (hxF | hxXV') | hxU
            · exact hA₀_sub hx hxF
            · exact hxXV hxXV'
            · exact hnot x hx hxU
        have hle := Set.ncard_le_ncard hsub (hXV_fin.union hcut_fin)
        have hle2 := hle.trans (Set.ncard_union_le XV (S ∪ U)ᶜ)
        omega
      obtain ⟨a, haA₀, haU⟩ := hex_a
      obtain ⟨z, hzU, hz_notD⟩ := ((uniqueInfiniteComp_infinite h1 hS_fin).sdiff
        (layerSet_finite (G := G) hD₀_fin m)).nonempty
      obtain ⟨pU⟩ := (uniqueInfiniteComp_connected h1 hS_fin).preconnected ⟨a, haU⟩ ⟨z, hzU⟩
      let q : G.Walk a z := pU.map (Embedding.induce U).toHom
      have hqU : ∀ v ∈ q.support, v ∈ U := by
        intro v hv
        have hv' : v ∈ (pU.map (Embedding.induce U).toHom).support := hv
        rw [Walk.support_map] at hv'
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv'
        exact y.property
      -- Find the first vertex of `q` outside `layerSet G D₀ m`.
      have hfirst : ∀ {u v : V} (w : G.Walk u v), u ∈ layerSet G D₀ m → v ∉ layerSet G D₀ m →
          (∀ y ∈ w.support, y ∈ U) →
          ∃ b ∈ L, ∃ r : G.Walk u b, ∀ y ∈ r.support, y ∈ layerSet G D₀ (m + 1) ∧ y ∈ U := by
        intro u v w
        induction w with
        | nil => intro hu hv _; exact (hv hu).elim
        | @cons u x v hux tail ih =>
          intro huD hvD hwU
          have huU : u ∈ U := hwU u (Walk.start_mem_support _)
          have hxU : x ∈ U := hwU x (List.mem_cons_of_mem u (Walk.start_mem_support tail))
          by_cases hxD : x ∈ layerSet G D₀ m
          · obtain ⟨b, hbL, r, hr⟩ := ih hxD hvD fun y hy ↦ hwU y (List.mem_cons_of_mem u hy)
            refine ⟨b, hbL, Walk.cons hux r, fun y hy ↦ ?_⟩
            rcases List.mem_cons.mp hy with rfl | hyr
            · exact ⟨layerSet_mono (Nat.le_succ m) huD, huU⟩
            · exact hr y hyr
          · refine ⟨x, ⟨adj_mem_layerSet_succ huD hux, hxD⟩, Walk.cons hux .nil, fun y hy ↦ ?_⟩
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hy
            rcases hy with rfl | rfl
            · exact ⟨layerSet_mono (Nat.le_succ m) huD, huU⟩
            · exact ⟨adj_mem_layerSet_succ huD hux, hxU⟩
      obtain ⟨b, hbL, r, hr⟩ := hfirst q (layerSet_mono (Nat.zero_le m) (.inr haA₀)) hz_notD hqU
      refine ⟨⟨a, hA_sub_W haA₀⟩, (hmemA _).mpr haA₀, ⟨b, hL_sub_W hbL⟩, (hmemB _).mpr hbL,
        r.induce W fun y hy ↦ ⟨(hr y hy).1, fun hyF ↦
          Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 hS_fin) (.inl hyF) (hr y hy).2⟩,
        fun v hv hvX ↦ ?_⟩
      have hv_supp : v.val ∈ r.support := by
        have hsupp : ∀ {x y : V} (w : G.Walk x y) (hw : ∀ z ∈ w.support, z ∈ W),
            ∀ u ∈ (w.induce W hw).support, u.val ∈ w.support := by
          intro x y w hw u hu
          induction w with
          | nil =>
            simp only [Walk.induce_nil, Walk.support_nil, List.mem_singleton] at hu
            subst hu; exact Walk.start_mem_support _
          | cons hadj tail ih =>
            simp only [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact Walk.start_mem_support _
            · exact List.mem_cons_of_mem _ (ih _ hu)
        exact hsupp r _ v hv
      exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 hS_fin)
        (.inr ⟨v, hvX, rfl⟩) (hr v.val hv_supp).2
    obtain ⟨aW, bW, PW, haW, hbW, hPW_path, -, hPW_disj⟩ := hmenger hcond
    let ι : G.induce W →g G := { toFun := Subtype.val, map_rel' := id }
    refine ⟨fun i ↦ (aW i).val, fun i ↦ (bW i).val,
      fun i ↦ (PW i).map ι,
      fun i ↦ (hmemA _).mp (haW i),
      fun i ↦ (hmemB _).mp (hbW i),
      fun i ↦ (hPW_path i).map Subtype.val_injective,
      fun i z hz ↦ ?_,
      fun i j hij ↦ ?_⟩
    · dsimp only at hz
      rw [Walk.support_map] at hz
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
      exact y.property.2
    · dsimp only
      rw [List.disjoint_left]
      intro z hz₁ hz₂
      rw [Walk.support_map] at hz₁ hz₂
      obtain ⟨y₁, hy₁, rfl⟩ := List.mem_map.mp hz₁
      obtain ⟨y₂, hy₂, heq⟩ := List.mem_map.mp hz₂
      exact List.disjoint_left.mp (hPW_disj hij) hy₁ (Subtype.ext heq ▸ hy₂)
  let aP (m : ℕ) := (hex_paths m).choose
  let bP (m : ℕ) := (hex_paths m).choose_spec.choose
  let PP (m : ℕ) := (hex_paths m).choose_spec.choose_spec.choose
  have hPspec (m : ℕ) := (hex_paths m).choose_spec.choose_spec.choose_spec
  have hPlen : ∀ m (i : Fin N), m + 1 ≤ (PP m i).length := by
    intro m i
    by_contra hlt
    push Not at hlt
    have haD : aP m i ∈ layerSet G D₀ 0 := .inr ((hPspec m).1 i)
    have hbD := walk_end_mem_layerSet (PP m i) haD
    rw [Nat.zero_add] at hbD
    exact ((hPspec m).2.1 i).2 (layerSet_mono (Nat.lt_succ_iff.mp hlt) hbD)
  -- König diagonal extraction of `N` disjoint rays via `Walk.getVert`.
  let State (t : ℕ) :=
    { d : (Fin (t + 1) → Fin N → V) × Set ℕ //
      d.2.Infinite ∧
      ∀ m ∈ d.2, t ≤ m ∧ ∀ k : Fin (t + 1), ∀ i : Fin N, (PP m i).getVert k.val = d.1 k i }
  have hA₀N_fin : ({f : Fin N → V | ∀ i, f i ∈ A₀} : Set (Fin N → V)).Finite := by
    simpa [Set.pi] using Set.Finite.pi fun (_ : Fin N) ↦ hA₀_fin
  have h0 : State 0 := by
    have hex0 := exists_const_subseq_of_finite hA₀N_fin
      (fun m i ↦ (PP m i).getVert 0) (fun m i ↦ by simpa using (hPspec m).1 i)
    let f₀ := hex0.choose
    let g := hex0.choose_spec.choose
    have hg_mono := hex0.choose_spec.choose_spec.1
    have hg_eq := hex0.choose_spec.choose_spec.2
    refine ⟨(fun _ ↦ f₀, Set.range g), Set.infinite_range_of_injective hg_mono.injective, ?_⟩
    rintro _ ⟨j, rfl⟩
    refine ⟨Nat.zero_le _, fun k i ↦ ?_⟩
    have hk : k.val = 0 := by omega
    rw [hk]
    exact congrFun (hg_eq j) i
  have hstep : ∀ t (s : State t),
      { s' : State (t + 1) // ∀ k : Fin (t + 1), s'.val.1 k.castSucc = s.val.1 k } := by
    intro t s
    let S' : Set ℕ := {m ∈ s.val.2 | t + 1 ≤ m}
    have hS'_inf : S'.Infinite := by
      have hsub : s.val.2 \ Set.Iio (t + 1) ⊆ S' := fun m ⟨hm, hge⟩ ↦ ⟨hm, not_lt.mp hge⟩
      exact (s.property.1.sdiff (Set.finite_Iio (t + 1))).mono hsub
    have hexg := exists_strictMono_of_infinite hS'_inf
    let g := hexg.choose
    have hg_mono := hexg.choose_spec.1
    have hg_mem := hexg.choose_spec.2
    let nbrs : Set (Fin N → V) := {f | ∀ i, f i ∈ G.neighborSet (s.val.1 (Fin.last t) i)}
    have hnbrs_fin : nbrs.Finite := by
      have hfin : ∀ i : Fin N, (G.neighborSet (s.val.1 (Fin.last t) i)).Finite := fun i ↦ by
        rw [← coe_neighborFinset]; exact (G.neighborFinset _).finite_toSet
      simpa [nbrs, Set.pi] using Set.Finite.pi hfin
    have hstep_mem : ∀ j, (fun i ↦ (PP (g j) i).getVert (t + 1)) ∈ nbrs := by
      intro j i
      have hmS := (hg_mem j).1
      have htm : t + 1 ≤ g j := (hg_mem j).2
      have hprev : (PP (g j) i).getVert t = s.val.1 (Fin.last t) i :=
        (s.property.2 (g j) hmS).2 (Fin.last t) i
      rw [← hprev]
      exact (PP (g j) i).adj_getVert_succ (lt_of_lt_of_le (by omega) (hPlen (g j) i))
    have hex := exists_const_subseq_of_finite hnbrs_fin
      (fun j i ↦ (PP (g j) i).getVert (t + 1)) hstep_mem
    let fnext := hex.choose
    let g₂ := hex.choose_spec.choose
    have hg₂_mono := hex.choose_spec.choose_spec.1
    have hg₂_eq := hex.choose_spec.choose_spec.2
    let r' : Fin (t + 2) → Fin N → V := Fin.snoc s.val.1 fnext
    refine ⟨⟨(r', Set.range (g ∘ g₂)),
      Set.infinite_range_of_injective (hg_mono.comp hg₂_mono).injective, ?_⟩,
      fun k ↦ by simp [r']⟩
    rintro _ ⟨j, rfl⟩
    have hmS : g (g₂ j) ∈ s.val.2 := (hg_mem (g₂ j)).1
    refine ⟨(hg_mem (g₂ j)).2, fun k i ↦ ?_⟩
    induction k using Fin.lastCases with
    | last =>
      simp only [r', Fin.snoc_last, Fin.val_last]
      exact congrFun (hg₂_eq j) i
    | cast k' =>
      simp only [r', Fin.snoc_castSucc, Fin.val_castSucc]
      exact (s.property.2 (g (g₂ j)) hmS).2 k' i
  let seq : ∀ t, State t := Nat.rec h0 fun t s ↦ (hstep t s).val
  have hcompat : ∀ t (k : Fin (t + 1)), (seq (t + 1)).val.1 k.castSucc = (seq t).val.1 k :=
    fun t k ↦ (hstep t (seq t)).property k
  have hcompat_le : ∀ {s t : ℕ} (h : s ≤ t) (k : Fin (s + 1)),
      (seq t).val.1 (Fin.castLE (Nat.add_le_add_right h 1) k) = (seq s).val.1 k := by
    intro s t h
    induction h with
    | refl => intro k; rfl
    | @step u hsu ih =>
      intro k
      have := hcompat u (Fin.castLE (Nat.add_le_add_right hsu 1) k)
      simpa using this.trans (ih k)
  let rfun (i : Fin N) (t : ℕ) : V := (seq t).val.1 (Fin.last t) i
  have hmatch : ∀ {s t : ℕ} (hst : s ≤ t) (m : ℕ), m ∈ (seq t).val.2 →
      ∀ i : Fin N, (PP m i).getVert s = rfun i s := by
    intro s t hst m hm i
    let k : Fin (t + 1) := Fin.castLE (Nat.add_le_add_right hst 1) (Fin.last s)
    have h1' : (PP m i).getVert s = (seq t).val.1 k i := (seq t).property.2 m hm |>.2 k i
    have h2' : (seq t).val.1 k i = rfun i s := congrFun (hcompat_le hst (Fin.last s)) i
    exact h1'.trans h2'
  refine ⟨fun i ↦ ⟨rfun i, ?_, ?_⟩, ?_, ?_⟩
  · intro s t hst
    wlog hle : s ≤ t generalizing s t
    · exact (this hst.symm (le_of_not_ge hle)).symm
    obtain ⟨m, hm⟩ := (seq t).property.1.nonempty
    have htm : t ≤ m := ((seq t).property.2 m hm).1
    have hlen : t < (PP m i).length := lt_of_le_of_lt htm (hPlen m i)
    rw [← hmatch hle m hm i, ← hmatch le_rfl m hm i] at hst
    have hnodup : (PP m i).support.Nodup := ((hPspec m).2.2.1 i).support_nodup
    have hget : ∀ (u : ℕ) (hu : u ≤ (PP m i).length),
        (PP m i).support[u]'(by rw [Walk.length_support]; exact Nat.lt_succ_of_le hu) =
          (PP m i).getVert u :=
      fun u hu ↦ (Walk.getVert_eq_support_getElem (PP m i) hu).symm
    have heq_idx : s = t := by
      have := (List.Nodup.getElem_inj_iff hnodup).mp
        (show (PP m i).support[s]'(by rw [Walk.length_support]; omega) =
            (PP m i).support[t]'(by rw [Walk.length_support]; omega) by
          rw [hget s (by omega), hget t (by omega)]; exact hst)
      exact this
    exact heq_idx
  · intro t
    obtain ⟨m, hm⟩ := (seq (t + 1)).property.1.nonempty
    have htm : t + 1 ≤ m := ((seq (t + 1)).property.2 m hm).1
    rw [← hmatch (Nat.le_succ t) m hm i, ← hmatch (t := t + 1) le_rfl m hm i]
    exact (PP m i).adj_getVert_succ (lt_of_lt_of_le (by omega) (hPlen m i))
  · intro i t
    change rfun i t ∉ F
    obtain ⟨m, hm⟩ := (seq t).property.1.nonempty
    rw [← hmatch le_rfl m hm i]
    exact (hPspec m).2.2.2.1 i _ (Walk.getVert_mem_support (PP m i) t)
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, heq⟩
    change rfun j t = rfun i s at heq
    let u := max s t
    obtain ⟨m, hm⟩ := (seq u).property.1.nonempty
    have hs : rfun i s ∈ (PP m i).support := by
      rw [← hmatch (le_max_left s t) m hm i]
      exact Walk.getVert_mem_support (PP m i) s
    have ht : rfun j t ∈ (PP m j).support := by
      rw [← hmatch (le_max_right s t) m hm j]
      exact Walk.getVert_mem_support (PP m j) t
    exact List.disjoint_left.mp ((hPspec m).2.2.2.2 hij) hs (heq ▸ ht)

end DisjointRays

end SimpleGraph
