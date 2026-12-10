/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar's Lean formalization in lefttosolve2/open-math-agents, PR 88555,
including components by yuka30240, dk8827 and AttaQ. Changes include generalization to
arbitrary universes, cardinal bounds, modularization and adaptation to Lean 4.36.
Authors: Chunqing Liu, Chuyu Liu
Authorship is for the adaptation and new contributions in this revision,
not the pre-existing formalization credited above.
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.Menger.WaveLimits
import Mathlib.Tactic.Choose

/-!
# Stationary families and induction over infinite cardinals

Part of the proof of the undirected infinite Menger theorem of Aharoni and Berger
(*Inventiones Mathematicae* 176 (2009), 1–62). For the statement see
`PaperLib.SimpleGraph.infiniteMenger` in `InfiniteMatching.InfiniteMenger`.
-/

universe z

public section

noncomputable section
open Function (Injective Surjective)
open Subtype (val val_injective)
open SimpleGraph

namespace PaperLib.Menger
variable {V : Type z} {G : SimpleGraph V} {A B : Set V}

namespace Web

namespace CardinalInduction
open Set Cardinal

private lemma exists_pairwise_disjoint_of_avoidance {I : Type z} {κ : Cardinal.{z}}
    (m : Cardinal.aleph0 ≤ κ) (g : #I ≤ κ) (L : I → Type z) (b : ∀ i, L i → Finset V)
    (a : I → Finset V) (p : Pairwise fun i j => Disjoint (a i) (a j))
    (r : ∀ i (D : Set V), #D ≤ κ → ∃ w : L i, ∀ z ∈ b i w, z ∈ D → z ∈ a i) :
    ∃ w : ∀ i, L i, Pairwise fun i j => Disjoint (b i (w i)) (b j (w j)) := by
  have ⟨t, v, _⟩ := Cardinal.exists_ord_eq_type_lt I
  let := t
  let := v
  let c (i : I) (f : ∀ j, j < i → L j) :=
    (⋃ i, (a i : Set V)) ∪ ⋃ j : Iio i, (b j.1 (f j.1 j.2))
  have l i f : #(c i f) ≤ κ :=
    mk_union_le_of_bounded m
      (mk_iUnion_le_of_bounded m g _ fun i =>
        (Cardinal.le_aleph0_iff_set_countable.2 (a i).finite_toSet.countable).trans m)
      (mk_iUnion_le_of_bounded m ((Cardinal.mk_set_le _).trans g) _ fun j =>
        (Cardinal.le_aleph0_iff_set_countable.2
              (b j.1 (f j.1 j.2)).finite_toSet.countable).trans
          m)
  choose n rule using r
  let d i f := n i _ (l i f)
  let w := wellFounded_lt.fix (C := L) d
  have o i z (y : z ∈ b i (w i)) (h : z ∈ c i (fun j _ => w j)) : z ∈ a i := by
    let e := fun j (_ : j < i) => w j
    have eq := wellFounded_lt.fix_eq d i
    grind (splits := 3)
  have s {i j : I} (lt : i < j) {z} (hi : z ∈ b i (w i)) (u : z ∈ b j (w j)) : False := by
    have h := o j z u (Or.inr (Set.mem_iUnion.2 ⟨⟨i, lt⟩, hi⟩))
    exact Finset.disjoint_left.1 (p lt.ne) (o i z hi (Or.inl (Set.mem_iUnion.2 ⟨j, h⟩))) h
  exact
    ⟨w, fun {i j} ne =>
      Finset.disjoint_left.2 fun _ hi u =>
        (lt_or_gt_of_ne ne).elim (fun h => s h hi u) (fun h => s h u hi)⟩

/-- Every dart of the walk respects the prescribed direction. -/
@[expose] def Follows (dir : VertexRelation V) {u v} (p : SimpleGraph.Walk G u v) : Prop :=
  ∀ d ∈ p.darts, dir d.fst d.snd

lemma exists_last_hit_dropUntil [DecidableEq V] {S : Set V} {u v}
    (p : SimpleGraph.Walk G u v) (b : p.IsPath)
    (c : ∃ z ∈ SimpleGraph.Walk.support p, z ∈ S) :
    ∃ x ∈ S,
      ∃ h : x ∈ SimpleGraph.Walk.support p,
        ∀ z ∈ SimpleGraph.Walk.support (p.dropUntil x h), z ∈ S → z = x := by
  induction p with
  | nil =>
    have ⟨z, h, d⟩ := c
    obtain rfl := List.mem_singleton.1 h
    exact ⟨_, d, SimpleGraph.Walk.nil.start_mem_support, by simp⟩
  | @cons u v w adj q
    ih =>
    by_cases a : ∃ z ∈ SimpleGraph.Walk.support q, z ∈ S
    · have f := (SimpleGraph.Walk.cons_isPath_iff adj q).1 b
      have ⟨x, i, h, only⟩ := ih f.1 a
      have ne : u ≠ x := fun e => f.2 (e ▸ h)
      exact ⟨x, i, List.mem_cons_of_mem _ h, by simpa [Walk.dropUntil, ne] using only⟩
    · have ⟨z, h, d⟩ := c
      refine
        ⟨u, ((List.mem_cons.1 h).resolve_right fun h => a ⟨z, h, d⟩) ▸ d,
          (q.cons adj).start_mem_support, ?_⟩
      rw [Walk.dropUntil_first]
      intro z g d
      exact (List.mem_cons.1 g).resolve_right fun h => a ⟨z, h, d⟩

/-- A directed walk to the target can avoid any set of size at most κ off its start. -/
def RobustReachable (G : SimpleGraph V) (dir : VertexRelation V) (C : Set V)
    (κ : Cardinal.{z}) (v : V) :=
  ∀ D : Set V,
    #D ≤ κ →
      ∃ b ∈ C,
        ∃ p : SimpleGraph.Walk G v b,
          Follows dir p ∧ ∀ z ∈ SimpleGraph.Walk.support p, z ∈ D → z = v

private lemma exists_small_closure_robustReachable {κ : Cardinal.{z}} (c : Cardinal.aleph0 ≤ κ)
    (G : SimpleGraph V) (dir : VertexRelation V) (C a : Set V) (e : #a ≤ κ) :
    ∃ U : Set V,
      a ⊆ U ∧
        #U ≤ κ ∧
          ∀ v ∈ U,
            ∀ b ∈ C,
              ∀ p : SimpleGraph.Walk G v b,
                Follows dir p →
                  (∀ z ∈ SimpleGraph.Walk.support p, z ∈ U → z = v) →
                    RobustReachable G dir C κ v := by
  have i (v : V) :
    ∃ D : Set V,
      #D ≤ κ ∧
        ∀ b ∈ C,
          ∀ p : SimpleGraph.Walk G v b,
            Follows dir p →
              (∀ z ∈ SimpleGraph.Walk.support p, z ∈ D → z = v) →
                RobustReachable G dir C κ v :=
    by grind [RobustReachable]
  choose D size rule using i
  let U : ℕ → Set V := Nat.rec a (fun _ s => s ∪ ⋃ v ∈ s, D v)
  refine
    ⟨_, Set.subset_iUnion U 0,
      mk_iUnion_nat_le_of_bounded c U
        (fun (n : ℕ) => by
          induction n with
          | zero => exact e
          | succ n
            ih =>
            have eq : (⋃ v ∈ U n, D v) = ⋃ v : U n, D v.1 := by
              ext
              simp
            apply mk_union_le_of_bounded c ih
            rw [eq]
            exact mk_iUnion_le_of_bounded c ih _ fun v => size v.1),
      ?_⟩
  intro v l b hb p f only
  have ⟨n, m⟩ := Set.mem_iUnion.1 l
  exact
    rule v b hb p f
      (fun z j k => only z j (Set.mem_iUnion.2 ⟨n + 1, Or.inr (mem_iUnion₂.2 ⟨v, m, k⟩)⟩))

open scoped Classical in
private lemma exists_small_exception_for_disjoint_rerouting {α : Type z} {κ : Cardinal.{z}}
    (t : Cardinal.aleph0 ≤ κ) (m : #α ≤ κ) (G : SimpleGraph V) (dir : VertexRelation V)
    (X : α → Set V) (C : Set V) :
    ∃ U : Set V,
      #U ≤ κ ∧
        ∀ c ∈ C,
          c ∉ U →
            ∀ I : Set α,
              ∀ s : I → V,
                ∀ p : ∀ i, SimpleGraph.Walk G (s i) c,
                  (∀ i, s i ∈ X i.1) →
                    (∀ i, (p i).IsPath ∧ Follows dir (p i)) →
                      (∀ i j,
                          i ≠ j →
                            ∀ z ∈ SimpleGraph.Walk.support (p i),
                              z ∈ SimpleGraph.Walk.support (p j) → z = c) →
                        ∃ (a b : I → V) (q : ∀ i, SimpleGraph.Walk G (a i) (b i)),
                          (∀ i, a i ∈ X i.1 ∧ b i ∈ C ∧ Follows dir (q i)) ∧
                            DisjointWalks q := by
  let f (l : α) := (a : X l) × (b : C) × { p : SimpleGraph.Walk G a.1 b.1 // Follows dir p }
  let g (l : α) :=
    ∀ D : Set V, #D ≤ κ → ∃ r : f l, ∀ z ∈ SimpleGraph.Walk.support r.2.2.1, z ∉ D
  have K (l : α) :
    ∃ E : Set V,
      #E ≤ κ ∧ (¬g l → ∀ r : f l, ∃ z ∈ SimpleGraph.Walk.support r.2.2.1, z ∈ E) := by
    by_cases h : g l
    · exact ⟨∅, by simp, fun hn => (hn h).elim⟩
    change
      ¬(∀ D : Set V, #D ≤ κ → ∃ r : f l, ∀ z ∈ SimpleGraph.Walk.support r.2.2.1, z ∉ D) at h
    push Not at h
    have ⟨E, M, n⟩ := h
    exact ⟨E, M, fun _ => n⟩
  choose E small blocked using K
  have ⟨U, F, A, y⟩ :=
    exists_small_closure_robustReachable t G dir C _ (mk_iUnion_le_of_bounded t m E small)
  refine ⟨U, A, fun c hc out I s p hs hp fan => ?_⟩
  have o (i : I) :
    ∃ D : Finset V,
      (∀ z ∈ D, z ∈ SimpleGraph.Walk.support (p i) ∧ z ≠ c) ∧
        ∀ T : Set V,
          #T ≤ κ → ∃ r : f i.1, ∀ z ∈ SimpleGraph.Walk.support r.2.2.1, z ∈ T → z ∈ D := by
    by_cases h : g i.1
    · refine ⟨∅, by simp, fun T ht => ?_⟩
      have ⟨r, u⟩ := h T ht
      exact ⟨r, fun z hz hT => (u z hz hT).elim⟩
    have ⟨x, O, M⟩ := blocked i.1 h (⟨⟨s i, hs i⟩, ⟨c, hc⟩, p i, (hp i).2⟩)
    have ⟨v, N, mem, only⟩ :=
      exists_last_hit_dropUntil (p i) (hp i).1 ⟨x, O, F (Set.mem_iUnion.2 ⟨i.1, M⟩)⟩
    let k := (p i).takeUntil v mem
    refine
      ⟨_, fun z hz =>
        ⟨(p i).support_takeUntil_subset_support mem (List.mem_toFinset.1 hz), fun eq =>
          Walk.endpoint_notMem_support_takeUntil (hp i).1 mem (fun e => out (e ▸ N))
            (Eq.subst (motive := fun z => z ∈ SimpleGraph.Walk.support k) eq
              (List.mem_toFinset.1 hz))⟩,
        fun T ht => ?_⟩
    have ⟨b, hb, q, H, P⟩ :=
      (y v N c hc ((p i).dropUntil v mem)
          (fun d L => (hp i).2 d ((p i).darts_dropUntil_subset_darts mem L)) only)
        T ht
    refine ⟨⟨⟨s i, hs i⟩, ⟨b, hb⟩, k.append q, ?_⟩, fun z hz hT => ?_⟩
    · intro d L
      rw [SimpleGraph.Walk.darts_append, List.mem_append] at L
      exact L.elim (fun h => (hp i).2 d ((p i).darts_takeUntil_subset_darts mem h)) (H d)
    · rcases (SimpleGraph.Walk.mem_support_append_iff ..).1 hz with h | h
      · exact List.mem_toFinset.2 h
      · exact
          Eq.subst (motive := fun v => v ∈ (SimpleGraph.Walk.support k).toFinset)
            (P z h hT).symm (List.mem_toFinset.2 k.end_mem_support)
  choose D mem chooseR using o
  have ⟨q, J⟩ :=
    exists_pairwise_disjoint_of_avoidance t ((Cardinal.mk_set_le I).trans m)
      (fun i : I => f i.1) (fun _ r => (SimpleGraph.Walk.support r.2.2.1).toFinset) D
      (fun {i j} ne =>
        Finset.disjoint_left.2 fun z hi hj =>
          (mem i z hi).2 (fan i j ne z (mem i z hi).1 (mem j z hj).1))
      (fun i T ht => by
        have ⟨r, h⟩ := chooseR i T ht
        exact ⟨r, fun z hz => h z (List.mem_toFinset.1 hz)⟩)
  exact
    ⟨fun i => (q i).1.1, fun i => (q i).2.1.1, fun i => (q i).2.2.1, fun i =>
      ⟨(q i).1.2, (q i).2.1.2, (q i).2.2.2⟩, fun {i j} ne =>
      Set.disjoint_left.mpr fun _ hi hj =>
        Finset.disjoint_left.1 (J ne) (List.mem_toFinset.2 hi) (List.mem_toFinset.2 hj)⟩
open Order

lemma cof_le_mk_of_stationary {α : Type z} [LinearOrder α] {S : Set α}
    (h : IsStationary S) : cof α ≤ #S :=
  Order.cof_le
    (fun i => by
      have ⟨x, a, hi⟩ := h (isClub_Ici i)
      exact ⟨x, a, hi⟩)

lemma not_stationary_range_of_regressive_injection {α I : Type z} [LinearOrder α]
    [WellFoundedLT α] [IsRegularCardinalOrder α] (h : Cardinal.aleph0 < cof α)
    (src f : I → α) (l : Function.Injective f) (k : ∀ i, f i < src i) :
    ¬IsStationary (Set.range src) := by
  intro g
  let c (a : Set.range src) := f a.2.choose
  have ⟨b, e⟩ :=
    exists_stationary_fiber_of_regressive h g c (fun a => a.2.choose_spec ▸ k _)
  have j : ({x | ∃ a : Set.range src, a.1 = x ∧ c a = b}).Subsingleton := by
    rintro _ ⟨u, rfl, hu⟩ _ ⟨v, rfl, hv⟩
    grind (splits := 3)
  exact
    h.not_ge
      ((cof_le_mk_of_stationary e).trans
        (Cardinal.le_aleph0_iff_set_countable.2 j.countable))

/-- A stationary family of directed paths meets only at the common endpoint. -/
def HasStationaryFan {α : Type z} [LinearOrder α] (G : SimpleGraph V)
    (dir : VertexRelation V) (X : α → Set V) (c : V) :=
  ∃ I : Set α,
    IsStationary I ∧
      ∃ (s : I → V) (p : ∀ i, SimpleGraph.Walk G (s i) c),
        (∀ i, s i ∈ X i.1) ∧
          (∀ i, (p i).IsPath ∧ Follows dir (p i)) ∧
            ∀ i j,
              i ≠ j →
                ∀ z ∈ SimpleGraph.Walk.support (p i),
                  z ∈ SimpleGraph.Walk.support (p j) → z = c

/-- Disjoint directed walks link stationarily many indexed sets to the target. -/
@[expose] def HasStationaryLinkage {α : Type z} [LinearOrder α] (G : SimpleGraph V)
    (dir : VertexRelation V) (X : α → Set V) (C : Set V) :=
  ∃ I : Set α,
    IsStationary I ∧
      ∃ (a b : I → V) (p : ∀ i, SimpleGraph.Walk G (a i) (b i)),
        (∀ i, a i ∈ X i.1 ∧ b i ∈ C ∧ Follows dir (p i)) ∧ DisjointWalks p
variable {α : Type z} [LinearOrder α] {dir : VertexRelation V} {X : α → Set V}

/-- Stationarily many directed walks may meet only at a common terminal vertex. -/
def HasStationaryFamily (G : SimpleGraph V) (dir : VertexRelation V) (X : α → Set V)
    (C : Set V) :=
  ∃ I : Set α,
    IsStationary I ∧
      ∃ (a b : I → V) (p : ∀ i, SimpleGraph.Walk G (a i) (b i)),
        (∀ i, a i ∈ X i.1 ∧ b i ∈ C ∧ Follows dir (p i)) ∧
          ∀ i j,
            i ≠ j →
              ∀ z ∈ SimpleGraph.Walk.support (p i),
                z ∈ SimpleGraph.Walk.support (p j) → z = b i ∧ z = b j

private lemma stationaryLinkage_mono {C D : Set V} (h : HasStationaryLinkage G dir X C)
    (f : C ⊆ D) : HasStationaryLinkage G dir X D := by
  have ⟨I, e, a, b, p, c, d⟩ := h
  exact ⟨I, e, a, b, p, fun i => ⟨(c i).1, f (c i).2.1, (c i).2.2⟩, d⟩

open scoped Classical in
private lemma stationaryLinkage_of_no_stationaryFan [WellFoundedLT α] [IsRegularCardinalOrder α]
    (y : Cardinal.aleph0 < cof α) {C : Set V} (h : HasStationaryFamily G dir X C)
    (w : ∀ c ∈ C, ¬HasStationaryFan G dir X c) : HasStationaryLinkage G dir X C := by
  have ⟨I, v, a, b, p, g, o⟩ := h
  let F (c : Set.range b) := {l | ∃ i : I, i.1 = l ∧ b i = c.1}
  have ⟨f, H, A⟩ :=
    exists_choice_stationary_range y F
      (fun c => by
        have ⟨i, h⟩ := c.2
        exact ⟨i.1, i, rfl, h⟩)
      (fun (c : Set.range b) => by
        intro A
        have ⟨i, eq⟩ := c.2
        apply w c.1 (eq ▸ (g i).2.1)
        choose m label endEq using fun j : F c => j.2
        let q (j : F c) := (p (m j)).toPath.1.copy rfl (endEq j)
        have u (j) : SimpleGraph.Walk.support (q j) ⊆ SimpleGraph.Walk.support (p (m j)) := by
          rw [SimpleGraph.Walk.support_copy ..]
          exact (p _).support_toPath_subset_support
        refine ⟨F c, A, _, q, fun j => label j ▸ (g _).1, fun j => ⟨?_, ?_⟩, ?_⟩
        · exact (SimpleGraph.Walk.isPath_copy ..).2 (p _).toPath.2
        · intro d K
          exact
            (g _).2.2 d
              ((p _).darts_toPath_subset_darts (SimpleGraph.Walk.darts_copy .. ▸ K))
        · grind)
      (v.mono (fun l hl => Set.mem_iUnion.2 ⟨⟨_, _, rfl⟩, ⟨l, hl⟩, rfl, rfl⟩))
  choose m label dst using H
  let n (l : Set.range f) := m l.2.choose
  have r {l k : Set.range f} (ne : l ≠ k) : b (n l) ≠ b (n k) := by grind (splits := 4)
  refine
    ⟨_, A, _, _, _, fun l => ⟨(label l.2.choose).trans l.2.choose_spec ▸ (g _).1, (g _).2⟩,
      fun {l k} ne => Set.disjoint_left.mpr fun z hl D => ?_⟩
  have ⟨e, L⟩ := o _ _ (fun h => r ne (congrArg b h)) z hl D
  exact r ne (e.symm.trans L)

/-- These vertices have an allowed outgoing edge to the given set. -/
def predecessors (G : SimpleGraph V) (dir : VertexRelation V) (C : Set V) :=
  {v | ∃ c ∈ C, G.Adj v c ∧ dir v c}

private lemma stationaryFamily_of_linkage_to_predecessors {C D : Set V}
    (h : HasStationaryLinkage G dir X D) (l : D ⊆ predecessors G dir C) :
    HasStationaryFamily G dir X C := by
  have ⟨I, o, a, b, p, c, g⟩ := h
  choose dst inC edge allowed using fun i => l (c i).2.1
  let w i := (p i).append (edge i).toWalk
  have y (i) : Follows dir (w i) := by
    intro d m
    rw [SimpleGraph.Walk.darts_append .., List.mem_append] at m
    rcases m with h | h
    · exact (c i).2.2 d h
    · obtain rfl := List.mem_singleton.1 h
      exact allowed i
  have e (i) :
    ∃ v ∈ C,
      ∃ r : SimpleGraph.Walk G (a i) v,
        Follows dir r ∧
          (∀ z ∈ SimpleGraph.Walk.support r, z ∈ SimpleGraph.Walk.support (p i) ∨ z ∈ C) ∧
            ∀ z ∈ SimpleGraph.Walk.support r, z ∈ C → z = v := by
    have ⟨v, u, r, k, f, only⟩ := exists_first_hit_with_darts (w i) (inC i)
    refine ⟨v, u, r, fun d m => y i d (f m), ?_, only⟩
    intro z s
    rcases (SimpleGraph.Walk.mem_support_append_iff ..).1 (k s) with hp | hp
    · exact Or.inl hp
    · rcases List.mem_cons.1 hp with he | he
      · exact Or.inl (he ▸ (p i).end_mem_support)
      · exact Or.inr (List.mem_singleton.1 he ▸ inC i)
  choose t ht q fwd cases' only using e
  refine ⟨I, o, a, t, q, fun i => ⟨(c i).1, ht i, fwd i⟩, fun i j ne z hi hj => ?_⟩
  by_cases n : z ∈ C
  · grind
  · exact
      (Set.disjoint_left.mp (g ne) ((cases' i z hi).resolve_right n)
          ((cases' j z hj).resolve_right n)).elim

private lemma exists_stationaryLinkage_of_iUnion_nat {α : Type z} [LinearOrder α] [WellFoundedLT α]
    {dir : VertexRelation V} {X : α → Set V} (q : Cardinal.aleph0 < cof α) (C : ℕ → Set V)
    (h : HasStationaryLinkage G dir X (⋃ n, C n)) :
    ∃ n, HasStationaryLinkage G dir X (C n) := by
  have ⟨I, s, a, b, p, c, g⟩ := h
  let f n := {l | ∃ i : I, i.1 = l ∧ b i ∈ C n}
  have o : I ⊆ ⋃ n, f n := by
    intro l r
    have ⟨n, t⟩ := Set.mem_iUnion.1 (c ⟨l, r⟩).2.1
    exact Set.mem_iUnion.2 ⟨n, _, rfl, t⟩
  have ⟨n, m⟩ := (isStationary_iUnion_iff_of_countable q.ne').1 (s.mono o)
  choose d eq hc using fun l : f n => l.2
  exact
    ⟨n, f n, m, _, _, _, fun l => ⟨eq l ▸ (c _).1, hc l, (c _).2.2⟩, fun {i j} ne =>
      g
        (fun e =>
          ne
            (Subtype.ext
              ((eq i).symm.trans ((congrArg (fun k : I => k.1) e).trans (eq j)))))⟩

open scoped Classical in
lemma exists_separator_with_stationary_fans {α : Type z} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (r : Cardinal.aleph0 < cof α) (G : SimpleGraph V)
    (dir : VertexRelation V) (X : α → Set V) (Y : Set V) (m : Y → α)
    (E : Function.Injective m)
    (D :
      ∀ l u, u ∈ X l → ∀ y : Y, ∀ p : SimpleGraph.Walk G u y.1, Follows dir p → m y < l) :
    ∃ S : Set V,
      (∀ l u,
          u ∈ X l →
            ∀ y ∈ Y,
              ∀ p : SimpleGraph.Walk G u y,
                Follows dir p → ∃ z ∈ SimpleGraph.Walk.support p, z ∈ S) ∧
        ¬HasStationaryLinkage G dir X S ∧
          #(S \ ⋃ l, X l : Set V) ≤ #α ∧
            ∀ c ∈ S,
              c ∉ ⋃ l, X l →
                ∃ I : Set α,
                  IsStationary I ∧
                    ∃ (a : I → V) (p : ∀ i, SimpleGraph.Walk G (a i) c),
                      (∀ i,
                          a i ∈ X i.1 ∧
                            (p i).IsPath ∧
                              Follows dir (p i) ∧
                                ∀ v ∈ SimpleGraph.Walk.support (p i), v ∈ S → v = c) ∧
                        ∀ i j,
                          i ≠ j →
                            ∀ z ∈ SimpleGraph.Walk.support (p i),
                              z ∈ SimpleGraph.Walk.support (p j) → z = c := by
  let o := (⋃ l, X l) ∪ {v | HasStationaryFan G dir X v}
  let f : ℕ → Set V := Nat.rec Y (fun _ L => predecessors G dir (L \ o))
  have H (n) : ¬HasStationaryLinkage G dir X (f n) := by
    induction n with
    | zero =>
      exact
        (by
          rintro ⟨I, st, a, b, p, h, Ae⟩
          let q (i : I) : Y := ⟨b i, (h i).2.1⟩
          have B :=
            not_stationary_range_of_regressive_injection r _ _
              (E.comp
                (by
                  intro i j eq
                  by_contra ne
                  exact
                    Set.disjoint_left.mp (Ae ne) (p i).end_mem_support
                      (Eq.subst (motive := fun z => z ∈ SimpleGraph.Walk.support (p j))
                        (congrArg val eq).symm (p j).end_mem_support)))
              (fun i => D _ _ (h i).1 (q i) _ (h i).2.2)
          exact B (by simpa using st))
    | succ n ih =>
      intro h
      exact
        ih
          (stationaryLinkage_mono
            (stationaryLinkage_of_no_stationaryFan r
              (stationaryFamily_of_linkage_to_predecessors h
                (Subset.rfl : f (n + 1) ⊆ predecessors G dir (f n \ o)))
              (fun _ N fan => N.2 (Or.inr fan)))
            Set.sdiff_subset)
  let S := ⋃ n, f n ∩ o
  have k : ¬HasStationaryLinkage G dir X S := by
    grind [exists_stationaryLinkage_of_iUnion_nat, stationaryLinkage_mono]
  have x {u y : V} (p : SimpleGraph.Walk G u y) (J : y ∈ Y) (M : Follows dir p)
    (g : ∀ z ∈ SimpleGraph.Walk.support p, z ∉ S) : u ∈ f p.length \ o := by
    induction p with
    | nil =>
      exact
        ⟨J, fun F =>
          g _ SimpleGraph.Walk.nil.start_mem_support (Set.mem_iUnion.2 ⟨0, J, F⟩)⟩
    | @cons u v y e p
      ih =>
      have K : u ∈ f (p.length + 1) :=
        ⟨v,
          (ih J (fun d hd => M d (List.mem_cons_of_mem _ hd))
            (fun z hz => g z (List.mem_cons_of_mem _ hz))),
          e, M _ List.mem_cons_self⟩
      exact
        ⟨K, fun F =>
          g _ (p.cons e).start_mem_support (Set.mem_iUnion.2 ⟨p.length + 1, K, F⟩)⟩
  refine ⟨S, fun l u K y J p M => ?_, k, ?_, fun c hc ns => ?_⟩
  · by_contra! g
    exact (x p J M g).2 (Or.inl (Set.mem_iUnion.2 ⟨l, K⟩))
  · apply
      (Cardinal.mk_le_mk_of_subset (t := {c ∈ S | HasStationaryFan G dir X c}) ?_).trans
        ((by
          have ⟨U, e, a⟩ :=
            exists_small_exception_for_disjoint_rerouting
              (r.le.trans_eq Order.cof_eq_cardinalMk) le_rfl G dir X S
          apply (Cardinal.mk_le_mk_of_subset (t := U) ?_).trans e
          rintro c ⟨hc, I, hI, s, p, hs, hp, fan⟩
          by_contra g
          exact k ⟨I, hI, a c hc g I s p hs hp fan⟩))
    rintro c ⟨hc, ns⟩
    have ⟨n, _, F⟩ := Set.mem_iUnion.1 hc
    exact ⟨hc, F.resolve_left ns⟩
  · have ⟨n, _, F⟩ := Set.mem_iUnion.1 hc
    exact
      (by
        have ⟨I, C, a, p, ha, y, g⟩ := F.resolve_left ns
        let D :=
          {l | ∃ i : I, i.1 = l ∧ ∃ z ∈ SimpleGraph.Walk.support (p i), z ∈ S ∧ z ≠ c}
        have m : ¬IsStationary D := by
          intro o
          choose f eq b mem hS ne using fun l : D => l.2
          let q (l : D) := (p (f l)).takeUntil _ (mem l)
          refine
            k
              ⟨D, o, _, b, q, fun l =>
                ⟨eq l ▸ ha _, hS l, fun d hd =>
                  (y _).2 d ((p _).darts_takeUntil_subset_darts _ hd)⟩,
                ?_⟩
          intro i j A
          apply Set.disjoint_left.mpr
          intro z hi E
          have t : f i ≠ f j := fun e =>
            A
              (Subtype.ext
                ((eq i).symm.trans ((congrArg (fun k : I => k.1) e).trans (eq j))))
          have F :=
            g _ _ t z ((p _).support_takeUntil_subset_support _ hi)
              ((p _).support_takeUntil_subset_support _ E)
          exact
            Walk.endpoint_notMem_support_takeUntil (y _).1 _ (ne i).symm
              (Eq.subst (motive := fun z => z ∈ SimpleGraph.Walk.support (q i)) F hi)
        have x : I ⊆ (I \ D) ∪ D := by grind (splits := 4)
        have r := ((isStationary_union_iff r.ne').1 (C.mono x)).resolve_right m
        let f (l : ↥(I \ D)) : I := ⟨l.1, l.2.1⟩
        refine
          ⟨_, r, _, _, fun l =>
            ⟨ha (f l), (y (f l)).1, (y (f l)).2, fun z B hS =>
              Classical.byContradiction (fun ne => l.2.2 ⟨f l, rfl, z, B, hS, ne⟩)⟩,
            ?_⟩
        intro i j ne
        exact g _ _ (fun e => ne (Subtype.ext (congrArg (fun k : I => k.1) e))))
end CardinalInduction

namespace CardinalInduction
open Set

open scoped Classical in
lemma separates_from_nonterminal_of_path {dir : VertexRelation V} {S Y : Set V} {a c : V}
    (p : SimpleGraph.Walk G a c) (k : p.IsPath) (l : Follows dir p)
    (only : ∀ v ∈ SimpleGraph.Walk.support p, v ∈ S → v = c)
    (e :
      ∀ y ∈ Y,
        ∀ q : SimpleGraph.Walk G a y,
          Follows dir q → ∃ t ∈ SimpleGraph.Walk.support q, t ∈ S) :
    ∀ z ∈ SimpleGraph.Walk.support p,
      z ≠ c →
        z ∉ S ∧
          ∀ y ∈ Y,
            ∀ q : SimpleGraph.Walk G z y,
              Follows dir q → ∃ t ∈ SimpleGraph.Walk.support q, t ∈ S := by
  intro z g ne
  refine ⟨fun h => ne (only z g h), fun y hy q hq => ?_⟩
  let b := p.takeUntil z g
  have ⟨t, f, j⟩ :=
    e y hy (b.append q)
      (by
        intro d i
        rw [SimpleGraph.Walk.darts_append, List.mem_append] at i
        exact i.elim (fun h => l d (p.darts_takeUntil_subset_darts g h)) (hq d))
  rcases (SimpleGraph.Walk.mem_support_append_iff ..).1 f with f | f
  · exact
      (Walk.endpoint_notMem_support_takeUntil k g ne.symm
          (Eq.subst (motive := fun v => v ∈ SimpleGraph.Walk.support b)
            (only t (p.support_takeUntil_subset_support g f) j) f)).elim
  · exact ⟨t, f, j⟩
end CardinalInduction

section
open Set
end

namespace CardinalInduction
open Set Cardinal Order

lemma exists_club_avoiding_earlier_sets {α : Type z} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (r : Cardinal.aleph0 < cof α) {I : Set α} (P : I → Set V)
    (c : V) (p : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∈ P j → z = c) (W : α → Set V)
    (g : ∀ β, #(W β) < cof α) :
    ∃ C : Set α, IsClub C ∧ ∀ i : I, i.1 ∈ C → ∀ β < i.1, ∀ z ∈ P i, z ∈ W β → z = c := by
  let d : Set α := {l | ∃ i : I, i.1 = l ∧ ∃ β < l, ∃ z ∈ P i, z ∈ W β ∧ z ≠ c}
  suffices ns : ¬IsStationary d
    by
    have ⟨C, t, q⟩ := not_isStationary_iff.1 ns
    grind (splits := 3)
  intro h
  choose m label level reg z hp hw away using fun l : d => l.2
  have ⟨β, s⟩ := exists_stationary_fiber_of_regressive r h _ reg
  let F := {l | ∃ j : d, j.1 = l ∧ level j = β}
  choose a eq hit using fun l : F => l.2
  let f (l : F) : W β := ⟨_, hit l ▸ hw _⟩
  have o : Function.Injective f := by
    intro l k e
    grind (splits := 3)
  exact
    (g β).not_ge
      ((cof_le_mk_of_stationary (S := F) s).trans (Cardinal.mk_le_of_injective o))
end CardinalInduction

section
open Set

open scoped Classical in
lemma mem_roof_delete_iff {T X : Set V} (a : X ⊆ roofSet G B T) (z : ↥(Xᶜ)) :
    z ∈ roofSet (G.induce Xᶜ) (Set.preimage val B) (Set.preimage val T) ↔
      z.1 ∈ roofSet G B T := by
  rw [← mem_roofAfter_iff]
  constructor
  · intro h b hb p
    by_contra! c
    have ⟨t, e, f⟩ :=
      h b hb p
        (fun v (g : v ∈ SimpleGraph.Walk.support p) =>
          by
          intro i
          have ⟨t, e, f⟩ := a i b hb (p.dropUntil v g)
          exact c t (p.support_dropUntil_subset_support g e) f)
    exact c t e f
  · exact fun h b hb p _ => h b hb p

private lemma unhindered_remainder_of_delete {T X : Set V} (a : X ⊆ roofSet G B T)
    (c : IsFree (G.induce (roofSet G B T \ T)ᶜ) (Set.preimage val T) (Set.preimage val B)) :
    let H := G.induce Xᶜ;
    let C : Set ↥(Xᶜ) := Set.preimage val T;
    let i : Set ↥(Xᶜ) := Set.preimage val B
    IsFree (H.induce (roofSet H i C \ C)ᶜ) (Set.preimage val C) (Set.preimage val i) := by
  let R := (roofSet G B T \ T)ᶜ
  let D : Set R := Set.preimage val X
  let U :=
    (roofSet (G.induce Xᶜ) (Set.preimage val B) (Set.preimage val T) \ Set.preimage val T)ᶜ
  have b (z : ↥(Xᶜ)) : z ∈ U ↔ z.1 ∈ R :=
    not_congr (and_congr_left fun _ => mem_roof_delete_iff a z)
  let e : U ≃ ↥(Dᶜ) :=
    { toFun := fun z => ⟨⟨_, (b z.1).1 z.2⟩, z.1.2⟩
      invFun := fun z => ⟨⟨_, z.2⟩, (b _).2 z.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact
    IsFree.preimage_iso
      (c.induce_compl_of_subset_sources D
        (by
          intro z j
          by_contra f
          exact z.2 ⟨a j, f⟩))
      ⟨e, Iff.rfl⟩
end

namespace CardinalInduction
open Set Cardinal

/-- This set contains exactly the vertices on walks in the chosen batch. -/
@[expose] def batchSupport {Aa : A → V} (p : ∀ a : A, SimpleGraph.Walk G a.1 (Aa a)) (L : Set A) :
    Set V :=
  ⋃ a : L, {v | v ∈ SimpleGraph.Walk.support (p a.1)}

/-- A bounded batch reaches targets and the other sources reach a separator. -/
structure HalfwayLinkage (G : SimpleGraph V) (A B : Set V) (S : Set A)
    (κ : Cardinal.{z}) where
  /-- The bounded set of sources to complete includes all requested sources. -/
  batch : Set A
  contains : S ⊆ batch
  small : #batch ≤ κ
  /-- Every source has an assigned endpoint. -/
  endpoint : A → V
  /-- Disjoint paths link each source to its assigned endpoint. -/
  path : ∀ a : A, SimpleGraph.Walk G a.1 (endpoint a)
  simple : ∀ a, (path a).IsPath
  disjoint : (DisjointWalks path)
  done : ∀ a ∈ batch, endpoint a ∈ B
  /-- This separator receives the remaining sources after the batch is removed. -/
  boundary : Set V
  outside : Disjoint boundary (batchSupport path batch)
  cut : ∀ a : A, a ∉ batch → a.1 ∈ roofAfter G B (batchSupport path batch) boundary
  endpoint_mem_boundary : ∀ a : A, a ∉ batch → endpoint a ∈ boundary
  clean :
    ∀ a : A,
      a ∉ batch →
        ∀ z ∈ SimpleGraph.Walk.support (path a),
          z ∈ roofAfter G B (batchSupport path batch) boundary ∧
            (z ∈ boundary → z = endpoint a)
  free :
    let D := batchSupport path batch;
    let H := G.induce Dᶜ;
    let C := Set.preimage val boundary;
    let b := Set.preimage val B
    IsFree (H.induce (roofSet H b C \ C)ᶜ) (Set.preimage val C) (Set.preimage val b)
  altitude :
    ∃ Y : Set V,
      #Y ≤ κ ∧
        ∃ K, IsWave G (A ∪ Y) B K ∧ boundary ∪ batchSupport path batch ⊆ roofSet G B K

namespace HalfwayLinkage
variable {S : Set A} {κ : Cardinal.{z}} (h : HalfwayLinkage G A B S κ)

lemma notMem_batchSupport_of_notMem_batch {a : A} (ha : a ∉ h.batch) {z : V}
    (c : z ∈ SimpleGraph.Walk.support (h.path a)) : z ∉ batchSupport h.path h.batch := by
  intro b
  have ⟨i, hi⟩ := Set.mem_iUnion.1 b
  exact Set.disjoint_left.mp (h.disjoint (show a ≠ i.1 from fun e => ha (e ▸ i.2))) c hi

private lemma sources_subset_roof_boundary_union :
    A ⊆ roofSet G B (h.boundary ∪ batchSupport h.path h.batch) := by
  intro v g b hb p
  let a : A := ⟨v, g⟩
  by_cases c : ∃ z ∈ SimpleGraph.Walk.support p, z ∈ batchSupport h.path h.batch
  · grind
  have ⟨z, e, i⟩ :=
    h.cut a
      (fun ha =>
        c
          ⟨v, p.start_mem_support,
            Set.mem_iUnion.2 ⟨⟨a, ha⟩, (h.path a).start_mem_support⟩⟩)
      b hb p (fun z e f => c ⟨z, e, f⟩)
  exact ⟨z, e, Or.inl i⟩

private lemma hits_boundary_or_batchSupport {T : Set V}
    (b : roofSet G B (h.boundary ∪ batchSupport h.path h.batch) ⊆ roofSet G B T)
    (trim : T = essential G B T) :
    ∀ a ∈ A,
      ∀ t ∈ T,
        ∀ p : SimpleGraph.Walk G a t,
          ∃ z ∈ SimpleGraph.Walk.support p, z ∈ h.boundary ∪ batchSupport h.path h.batch :=
  (by
    intro a ha t l p
    by_contra! c
    have f :
      t ∈
        roofSet G B (h.boundary ∪ batchSupport h.path h.batch) \
          (h.boundary ∪ batchSupport h.path h.batch) := by
      refine ⟨?_, c _ p.end_mem_support⟩
      intro b hb q
      have ⟨z, k, j⟩ := h.sources_subset_roof_boundary_union ha b hb (p.append q)
      exact
        ⟨z,
          ((SimpleGraph.Walk.mem_support_append_iff ..).1 k).resolve_left
            (fun h => c z h j),
          j⟩
    have g := b.trans roof_subset_roof_essential
    exact (roof_sdiff_subset_of_essential g f).2 (trim ▸ l))
end HalfwayLinkage
end CardinalInduction

section
open Set

private lemma unhindered_of_delete_common_vertices {D : Set V} (h : D ⊆ A ∩ B)
    (u : IsFreeAfterDeleting G A B D) : IsFree G A B := by
  intro T s p K M clean Ae cut x H
  have l (d) (C : d ∈ D) : d ∈ T := by
    have ⟨z, w, E⟩ := cut d (h C).1 d (h C).2 .nil Walk.IsPath.nil
    exact List.mem_singleton.1 w ▸ E
  have start (d) (C : d ∈ D) : s ⟨d, l d C⟩ = d := by
    by_contra ne
    exact (clean _).1 d ((p _).end_mem_tail_support_of_ne ne) (h C).1
  by_cases o : x ∈ D
  · exact ⟨_, start x o⟩
  have ⟨i, _, eq⟩ :=
    exists_start_after_delete u s p K M clean Ae cut
      (fun (i : T) (off : i.1 ∉ D) z (m : z ∈ SimpleGraph.Walk.support (p i)) =>
        by
        intro hz
        exact
          Set.disjoint_left.mp (Ae (fun e => off ((congrArg val e).symm ▸ hz))) m
            (p ⟨z, l z hz⟩).end_mem_support)
      H o
  exact ⟨i, eq⟩
end

namespace CardinalInduction
open Set Cardinal

lemma HalfwayLinkage.exists_linkageStep {S : Set A} {κ : Cardinal.{z}}
    (h : HalfwayLinkage G A B S κ) :
    ∃ s : PartialLinkage G A B, ∀ a ∈ S, (s.endpoint a).1 ∈ B := by
  let D := batchSupport h.path h.batch
  let H := G.induce Dᶜ
  let C := (val ⁻¹' h.boundary : Set ↥(Dᶜ))
  let P := (val ⁻¹' B : Set ↥(Dᶜ))
  let U := (roofSet H P C \ C)ᶜ
  let M : Set U := {u | u.1 ∈ C ∧ u.1.1 ∉ Set.range h.endpoint}
  let g (z : ↥(Mᶜ)) := z.1.1.1
  have W : Function.Injective g := fun _ _ e => Subtype.ext (Subtype.ext (Subtype.ext e))
  have o (z : ↥(Mᶜ)) : g z ∉ D := z.1.1.2
  let R := Set.range h.endpoint ∪ Set.range g
  let f (a : A) : R := ⟨_, Or.inl ⟨a, rfl⟩⟩
  let F := (val ⁻¹' D : Set R)
  have c (a : A) (ha : a ∈ h.batch) : h.endpoint a ∈ D :=
    Set.mem_iUnion.2 ⟨⟨a, ha⟩, (h.path a).end_mem_support⟩
  have d (v : ↥(Fᶜ)) : ∃ z, g z = v.1.1 := by
    rcases v.1.2 with ⟨a, eq⟩ | hit
    · have Q :=
        eq ▸ h.endpoint_mem_boundary a (fun ha => v.2 (show v.1.1 ∈ D from eq ▸ c a ha))
      let t : U := ⟨⟨_, v.2⟩, fun he => he.2 Q⟩
      exact ⟨⟨t, fun L => L.2 ⟨a, eq⟩⟩, rfl⟩
    · exact hit
  let r (z : ↥(Mᶜ)) : ↥(Fᶜ) := ⟨⟨g z, Or.inr ⟨z, rfl⟩⟩, o z⟩
  let k : (G.induce R).induce Fᶜ ≃g (H.induce U).induce Mᶜ :=
    ⟨({ toFun := fun v => (d v).choose
        invFun := r
        left_inv := fun v => Subtype.ext (Subtype.ext (d v).choose_spec)
        right_inv := fun z => W (d (r z)).choose_spec }),
      by
      intro i j
      change G.Adj (g (d i).choose) (g (d j).choose) ↔ G.Adj i.1.1 j.1.1
      rw [(d i).choose_spec, (d j).choose_spec]⟩
  have y (v : ↥(Fᶜ)) : g (k v) = v.1.1 := (d v).choose_spec
  have w := IsFree.preimage_iso (h.free.induce_compl_of_subset_sources M (fun _ N => N.1)) k
  have K : k ⁻¹' (val ⁻¹' Set.preimage val C) = val ⁻¹' Set.range f := by
    ext v
    change g (k v) ∈ h.boundary ↔ ∃ a, f a = v.1
    constructor
    · intro Q
      have mem : g (k v) ∈ Set.range h.endpoint := by
        by_contra m
        exact (k v).2 ⟨Q, m⟩
      have ⟨a, ha⟩ := mem
      exact ⟨a, Subtype.ext (ha.trans (y v))⟩
    · rintro ⟨a, ha⟩
      have eq := congrArg val ha
      rw [y v, ← eq]
      exact h.endpoint_mem_boundary a (fun hb => v.2 (show v.1.1 ∈ D from eq ▸ c a hb))
  have x : k ⁻¹' (val ⁻¹' Set.preimage val P) = val ⁻¹' Set.preimage val B := by
    ext v
    change g (k v) ∈ B ↔ v.1.1 ∈ B
    rw [y]
  rw [K, x] at w
  refine
    ⟨⟨R, f, _, h.disjoint, ?_,
        unhindered_of_delete_common_vertices
          (by
            intro z N
            rcases z.2 with ⟨a, eq⟩ | ⟨v, eq⟩
            · exact
                ⟨⟨a, Subtype.ext eq⟩,
                  show z.1 ∈ B from
                    eq ▸
                      h.done a
                        ((by
                          by_contra O
                          exact
                            h.notMem_batchSupport_of_notMem_batch O
                              (h.path a).end_mem_support (eq ▸ N)))⟩
            · exact (o v (eq ▸ N)).elim)
          w⟩,
      fun a ha => h.done a (h.contains ha)⟩
  intro a z N T
  rcases T with ⟨b, eq⟩ | ⟨u, rfl⟩
  · by_cases q : a = b
    · exact eq.symm.trans (congrArg h.endpoint q.symm)
    · exact (Set.disjoint_left.mp (h.disjoint q) N (eq ▸ (h.path b).end_mem_support)).elim
  · have l := h.clean a (fun ha => o u (Set.mem_iUnion.2 ⟨⟨a, ha⟩, N⟩)) _ N
    exact
      l.2
        (by
          by_contra m
          exact u.1.2 ⟨(mem_roofAfter_iff _).1 l.1, m⟩)

/-- Every unhindered web admits a half linkage for batches of the given size. -/
@[expose] def HalfwayExistence (κ : Cardinal.{z}) : Prop :=
  ∀ (V) (G) (A B : Set V),
    IsFree G A B →
      ∀ S : Set A, max Cardinal.aleph0 (#S) = κ → Nonempty (HalfwayLinkage G A B S κ)

open scoped Classical in
lemma halfLinkage_of_roofed_paths {T : Set V} {S L : Set A} {κ : Cardinal.{z}} (f : S ⊆ L)
    (o : #L ≤ κ) (t : A → V) (p : ∀ a : A, SimpleGraph.Walk G a.1 (t a))
    (m : ∀ a, (p a).IsPath) (l : (DisjointWalks p)) (y : ∀ a ∈ L, t a ∈ B)
    (x : ∀ a ∉ L, t a ∈ T)
    (g :
      ∀ a ∉ L, ∀ z ∈ SimpleGraph.Walk.support (p a), z ∈ roofSet G B T ∧ (z ∈ T → z = t a))
    (d : batchSupport p L ⊆ roofSet G B T) (C : A ⊆ roofSet G B T)
    (w : IsFree (G.induce (roofSet G B T \ T)ᶜ) (Set.preimage val T) (Set.preimage val B))
    (j : ∃ Y : Set V, #Y ≤ κ ∧ ∃ K, IsWave G (A ∪ Y) B K ∧ T ⊆ roofSet G B K) :
    Nonempty (HalfwayLinkage G A B S κ) := by
  let D := batchSupport p L
  have n (a : A) (ha : a ∉ L) (z) (H : z ∈ SimpleGraph.Walk.support (p a)) : z ∉ D := by
    intro F
    have ⟨i, hi⟩ := Set.mem_iUnion.1 F
    exact Set.disjoint_left.mp (l (show a ≠ i.1 from fun e => ha (e ▸ i.2))) H hi
  have c {z} (M : z ∈ roofSet G B T) : z ∈ roofAfter G B D (T \ D) := by
    intro b hb q I
    have ⟨v, J, j⟩ := M b hb q
    exact ⟨v, J, j, I v J⟩
  have u : (val ⁻¹' (T \ D) : Set ↥(Dᶜ)) = val ⁻¹' T := by
    ext v
    exact ⟨fun h => h.1, fun h => ⟨h, v.2⟩⟩
  refine
    ⟨⟨L, f, o, t, p, m, l, y, T \ D, disjoint_sdiff_left, fun a _ => c (C a.2), fun a ha =>
        ⟨x a ha, n a ha _ (p a).end_mem_support⟩, fun a ha z H =>
        ⟨c (g a ha z H).1, fun j => (g a ha z H).2 j.1⟩, ?_, ?_⟩⟩
  · dsimp only
    rw [u]
    exact unhindered_remainder_of_delete d w
  · have ⟨Y, s, K, r, roof⟩ := j
    refine ⟨Y, s, K, r, fun z H b hb q => ?_⟩
    have ⟨v, J, j⟩ := (H.elim (fun j => subset_roof j.1) (fun hD => d hD)) b hb q
    have ⟨k, N, O⟩ := roof j b hb (q.dropUntil v J)
    exact ⟨k, q.support_dropUntil_subset_support J N, O⟩
end CardinalInduction

section
open Set

lemma roof_subset_of_greatest_roof {S T U K : Set V} (d : IsWave G S B T)
    (a : ∀ J, IsWave G S B J → roofSet G B J ⊆ roofSet G B T) (c : U ⊆ roofSet G B T)
    (e : IsWave G U B K) : roofSet G B K ⊆ roofSet G B T := by
  have f := d.sources_subset_roof
  have ⟨s, p, k, l, _, n, _⟩ := d
  let W : PathFamily G S := ⟨T, s, p, k, l, n⟩
  have ⟨N, eq, _, _⟩ := W.exists_extension_to_essential_union f e c
  have g := eq ▸ roof_subset_roof_essential
  have left : roofSet G B T ⊆ roofSet G B (T ∪ K) := by
    intro z h b hb q
    have ⟨v, i, j⟩ := h b hb q
    exact ⟨v, i, Or.inl j⟩
  apply Subset.trans _ (a N.ends (N.isWaveEnd (f.trans (left.trans g))))
  apply Subset.trans _ g
  intro z h b hb q
  have ⟨v, i, m⟩ := h b hb q
  exact ⟨v, i, Or.inr m⟩
end

namespace CardinalInduction
open Set Cardinal

lemma exists_small_closure_of_intersections {I : Type z} {κ : Cardinal.{z}}
    (b : Cardinal.aleph0 ≤ κ) (P Q : I → Set V) (g : ∀ i, #(P i) ≤ κ) (f : ∀ i, #(Q i) ≤ κ)
    (p : Pairwise fun i j => Disjoint (P i) (P j))
    (o : Pairwise fun i j => Disjoint (Q i) (Q j)) (E : Set I) (m : #E ≤ κ) :
    ∃ D : Set I, E ⊆ D ∧ #D ≤ κ ∧ ∀ i ∈ D, ∀ j ∉ D, Disjoint (P i ∪ Q i) (P j ∪ Q j) := by
  let d (i : I) := P i ∪ Q i
  let k (z : V) := {j : I | z ∈ P j} ∪ {j : I | z ∈ Q j}
  have q {F : I → Set V} (h : Pairwise fun i j => Disjoint (F i) (F j)) (z : V) :
    #({j : I | z ∈ F j} : Set I) ≤ κ := by
    have r : {j : I | z ∈ F j}.Subsingleton := fun _ hi _ t =>
      Classical.byContradiction fun ne => Set.disjoint_left.mp (h ne) hi t
    exact (Cardinal.le_aleph0_iff_set_countable.2 r.countable).trans b
  let next (s : Set I) := s ∪ ⋃ i : s, ⋃ v : d i.1, k v.1
  have l (s : Set I) (u : #s ≤ κ) : #(next s) ≤ κ :=
    mk_union_le_of_bounded b u
      (mk_iUnion_le_of_bounded b u _ fun i =>
        mk_iUnion_le_of_bounded b (mk_union_le_of_bounded b (g i.1) (f i.1)) _ fun v =>
          mk_union_le_of_bounded b (q p v.1) (q o v.1))
  let a (n : ℕ) := next^[n] E
  have c (n) : a (n + 1) = next (a n) := Function.iterate_succ_apply' ..
  refine
    ⟨_, Set.subset_iUnion a 0,
      mk_iUnion_nat_le_of_bounded b _
        (fun n => by
          induction n with
          | zero => exact m
          | succ n ih => exact c n ▸ l _ ih),
      ?_⟩
  intro i hi j t
  have ⟨n, w⟩ := Set.mem_iUnion.1 hi
  exact
    Set.disjoint_left.mpr fun z hz hz' =>
      t
        (Set.mem_iUnion.2
          ⟨n + 1,
            c n ▸ Or.inr (Set.mem_iUnion.2 ⟨⟨i, w⟩, Set.mem_iUnion.2 ⟨⟨z, hz⟩, hz'⟩⟩)⟩)

lemma exists_first_hit_takeUntil [DecidableEq V] {C : Set V} {a b : V}
    (p : SimpleGraph.Walk G a b) (d : ∃ z ∈ SimpleGraph.Walk.support p, z ∈ C) :
    ∃ t ∈ C,
      ∃ g : t ∈ SimpleGraph.Walk.support p,
        ∀ z ∈ SimpleGraph.Walk.support (p.takeUntil t g), z ∈ C → z = t := by
  induction p with
  | nil =>
    have ⟨z, i, h⟩ := d
    obtain rfl := List.mem_singleton.1 i
    exact ⟨z, h, SimpleGraph.Walk.nil.start_mem_support, by simp⟩
  | @cons a v b adj p ih =>
    by_cases ha : a ∈ C
    · exact ⟨a, ha, (p.cons adj).start_mem_support, by simp⟩
    have ⟨z, i, h⟩ := d
    have ⟨t, g, mem, only⟩ :=
      ih ⟨z, (List.mem_cons.1 i).resolve_left (fun e => ha (e ▸ h)), h⟩
    have ne : a ≠ t := fun e => ha (e ▸ g)
    refine ⟨t, g, List.mem_cons_of_mem _ mem, fun x hx hc => ?_⟩
    have f : x = a ∨ x ∈ SimpleGraph.Walk.support (p.takeUntil t mem) := by
      simpa [Walk.takeUntil, ne] using hx
    exact only x (f.resolve_left (fun e => ha (e ▸ hc))) hc

open scoped Classical in
lemma HalfwayLinkage.exists_rerouting_agreeing_off_small_set {T : Set V} {S : Set A}
    {κ : Cardinal.{z}} (h : HalfwayLinkage G A B S κ) (D : Cardinal.aleph0 ≤ κ)
    (H : roofSet G B (h.boundary ∪ batchSupport h.path h.batch) ⊆ roofSet G B T)
    (I : T = essential G B T) (b : A → V) (w : ∀ a : A, SimpleGraph.Walk G a.1 (b a))
    (o : ∀ a, (w a).IsPath) (Ae : (DisjointWalks w))
    (C : #({a : A | b a ∉ T} : Set A) ≤ κ) :
    ∃ h' : HalfwayLinkage G A B S κ,
      h'.batch = h.batch ∧
        h'.boundary = h.boundary ∧
          batchSupport h'.path h'.batch = batchSupport h.path h.batch ∧
            ∃ E : Set A,
              #E ≤ κ ∧
                h'.batch ⊆ E ∧
                  (∀ a ∉ E,
                      b a ∈ T ∧
                        ∃ tail : SimpleGraph.Walk G (h'.endpoint a) (b a),
                          (h'.path a).append tail = w a) ∧
                    ∀ a ∈ E,
                      ∀ j ∉ E,
                        Disjoint {z | z ∈ SimpleGraph.Walk.support (h'.path a)}
                          {z | z ∈ SimpleGraph.Walk.support (w j)} := by
  let P (a : A) := {z | z ∈ SimpleGraph.Walk.support (h.path a)}
  let Q (a : A) := {z | z ∈ SimpleGraph.Walk.support (w a)}
  let O := {a : A | b a ∉ T}
  have ⟨E, e, J, g⟩ :=
    exists_small_closure_of_intersections D P Q
      (fun a =>
        (Cardinal.le_aleph0_iff_set_countable.2
              (SimpleGraph.Walk.support (h.path a)).finite_toSet.countable).trans
          D)
      (fun a =>
        (Cardinal.le_aleph0_iff_set_countable.2
              (SimpleGraph.Walk.support (w a)).finite_toSet.countable).trans
          D)
      h.disjoint Ae _ (mk_union_le_of_bounded D h.small C)
  let X := batchSupport h.path h.batch
  have K (a : A) (ha : a ∉ E) {z} (i : z ∈ SimpleGraph.Walk.support (w a)) : z ∉ X := by
    intro W
    have ⟨c, hc⟩ := Set.mem_iUnion.1 W
    exact Set.disjoint_left.mp (g c.1 (e (Or.inl c.2)) a ha) (Or.inl hc) (Or.inr i)
  have x (a : A) (U : a ∉ E) :
    ∃ t ∈ h.boundary,
      ∃ r : SimpleGraph.Walk G a.1 t,
        r.IsPath ∧
          SimpleGraph.Walk.support r ⊆ SimpleGraph.Walk.support (w a) ∧
            (∃ tail : SimpleGraph.Walk G t (b a), r.append tail = w a) ∧
              ∀ z ∈ SimpleGraph.Walk.support r,
                z ∈ roofAfter G B X h.boundary ∧ (z ∈ h.boundary → z = t) := by
    have ⟨v, Z, W⟩ :=
      h.hits_boundary_or_batchSupport H I _ a.2 _
        (Classical.byContradiction fun hn => U (e (Or.inr hn))) (w a)
    have ⟨t, ht, s, only⟩ :=
      exists_first_hit_takeUntil _ ⟨v, Z, (W.resolve_right (K a U Z))⟩
    let q := (w a).takeUntil t s
    have L {z} (i : z ∈ SimpleGraph.Walk.support q) :=
      (w a).support_takeUntil_subset_support s i
    have l z (i : z ∈ SimpleGraph.Walk.support q) (W : z ∈ h.boundary ∪ X) :=
      only z i (W.resolve_right (K a U (L i)))
    refine
      ⟨t, ht, q, (o a).takeUntil s, fun _ i => L i, ⟨_, (w a).take_spec s⟩, fun z i =>
        ⟨?_, fun hC => l z i (Or.inl hC)⟩⟩
    intro y hy walk Y
    by_cases eq : z = t
    · exact ⟨z, walk.start_mem_support, eq ▸ ht⟩
    have ⟨v, Z, M⟩ :=
      (separates_from_nonterminal_of_path (dir := fun _ _ => True) q ((o a).takeUntil s)
            (fun _ _ => trivial) l
            (fun y (hy) p _ => h.sources_subset_roof_boundary_union a.2 y hy p) z i eq).2
        y hy walk (fun _ _ => trivial)
    exact ⟨v, Z, M.resolve_right (Y _ Z)⟩
  choose t ht q path sub suffix l using fun a : ↥(Eᶜ) => x a.1 a.2
  let f (a : A) : (z : V) × SimpleGraph.Walk G a.1 z :=
    if ha : _ then ⟨_, h.path a⟩ else ⟨_, q ⟨a, ha⟩⟩
  have n a (ha : a ∈ E) : f a = ⟨_, h.path a⟩ := dite_eq_left ha
  have d a (ha : a ∉ E) : f a = ⟨_, q ⟨a, ha⟩⟩ := dite_eq_right ha
  have batch a (ha : a ∈ h.batch) := n a (e (Or.inl ha))
  have m : batchSupport (fun a => (f a).2) h.batch = X := by grind [batchSupport]
  have u (a : A) {z} (i : z ∈ SimpleGraph.Walk.support (f a).2) :
    (a ∈ E ∧ z ∈ P a) ∨ (a ∉ E ∧ z ∈ Q a) := by
    by_cases ha : a ∈ E
    · grind
    · grind
  let U : HalfwayLinkage G A B S κ :=
    { batch := h.batch, contains := h.contains, small := h.small,
      endpoint := fun a => (f a).1
      path := fun a => (f a).2,
      simple :=
        (fun a => by
          by_cases ha : a ∈ E
          · rw [n a ha]
            exact h.simple a
          · rw [d a ha]
            exact path _),
      disjoint :=
        (by
          intro a c ne
          apply Set.disjoint_left.mpr
          intro z ha hc
          rcases u a ha with ⟨ea, pa⟩ | ⟨ea, qa⟩ <;> rcases u c hc with ⟨ec, pc⟩ | ⟨ec, qc⟩
          · exact Set.disjoint_left.mp (h.disjoint ne) pa pc
          · exact Set.disjoint_left.mp (g a ea c ec) (Or.inl pa) (Or.inr qc)
          · exact Set.disjoint_left.mp (g c ec a ea) (Or.inl pc) (Or.inr qa)
          · exact Set.disjoint_left.mp (Ae ne) qa qc)
      done := fun a ha => by
        rw [batch a ha]
        exact h.done a ha
      boundary := h.boundary, outside := m ▸ h.outside
      cut := m ▸ h.cut
      endpoint_mem_boundary := fun a ha =>
        by
        by_cases he : a ∈ E
        · rw [n a he]
          exact h.endpoint_mem_boundary a ha
        · rw [d a he]
          exact ht _
      clean := fun a ha => by
        rw [m]
        by_cases he : a ∈ E
        · rw [n a he]
          exact h.clean a ha
        · rw [d a he]
          exact l _
      free := m ▸ h.free
      altitude := m ▸ h.altitude }
  refine ⟨U, rfl, rfl, m, E, J, (fun _ ha => e (Or.inl ha)), ?_, ?_⟩
  · intro a ha
    refine ⟨Classical.byContradiction (fun hn => ha (e (Or.inr hn))), ?_⟩
    change ∃ tail : SimpleGraph.Walk G (f a).1 (b a), (f a).2.append tail = w a
    rw [d a ha]
    exact suffix _
  · intro a ha j hj
    change Disjoint {z | z ∈ SimpleGraph.Walk.support (f a).2} (Q j)
    rw [n a ha]
    exact (g a ha j hj).mono Set.subset_union_left Set.subset_union_right
end CardinalInduction

section
open Set

private lemma IsWave.of_remainder {T : Set V} (K : Set ↥((roofSet G B T \ T)ᶜ))
    (c :
      IsWave (G.induce (roofSet G B T \ T)ᶜ) (Set.preimage val T) (Set.preimage val B) K) :
    IsWave G T B (val '' K) := by
  let D := roofSet G B T \ T
  let R := Dᶜ
  let C := (val ⁻¹' T : Set R)
  have eq : val '' C = T := by
    ext z
    exact ⟨fun ⟨v, o, e⟩ => e ▸ o, fun h => ⟨⟨z, fun t => t.2 h⟩, h, rfl⟩⟩
  have f : D ⊆ roofSet G B (val '' C) := eq ▸ Set.sdiff_subset
  have d := roof_image_subset_of_delete f c.sources_subset_roof
  rw [eq] at d
  have ⟨s, p, A, _, _, t, _⟩ := c
  let F := val '' K
  let a (i : F) : K := ⟨i.2.choose, i.2.choose_spec.1⟩
  have val (i : F) : (a i).1.1 = i.1 := i.2.choose_spec.2
  let e : G.induce R ↪g G := SimpleGraph.Embedding.induce _
  let r (i : F) := ((p (a i)).map e.toHom).reverse.copy (val i) rfl
  have mem (i : F) {z} (x : z ∈ SimpleGraph.Walk.support (r i)) :
    ∃ v ∈ SimpleGraph.Walk.support (p (a i)), v.1 = z := by
    have u := SimpleGraph.Walk.support_copy .. ▸ x
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_map] at u
    exact List.mem_map.mp u
  apply isWaveEnd_of_reverse_linkage (fun _ ht b hb q _ => d (subset_roof ht) b hb q)
  refine ⟨_, r, fun i => A _, ?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  intro z hi E
  obtain ⟨v, o, rfl⟩ := mem i hi
  have ⟨w, y, m⟩ := mem j E
  exact
    Set.disjoint_left.mp
      (t
        (fun he =>
          ne
            (Subtype.ext
              ((val i).symm.trans ((congrArg (fun k : K => k.1.1) he).trans (val j))))))
      o (Subtype.ext m ▸ y)

lemma unhindered_remainder_of_greatest_roof {S T : Set V} (g : IsWave G S B T)
    (e : T ⊆ essential G B T) (c : ∀ J, IsWave G S B J → roofSet G B J ⊆ roofSet G B T) :
    IsFree (G.induce (roofSet G B T \ T)ᶜ) (Set.preimage val T) (Set.preimage val B) := by
  intro K s p n o clean Ae cut x i
  let w :
    IsWave (G.induce (roofSet G B T \ T)ᶜ) (Set.preimage val T) (Set.preimage val B) K :=
    ⟨s, p, n, o, clean, Ae, cut⟩
  have a := IsWave.of_remainder K w
  have d := roof_subset_of_greatest_roof g c subset_roof a
  have f : val '' K ⊆ T := by grind [subset_roof]
  have ⟨_, b, hb, q, only⟩ := e i
  have ⟨z, m, r⟩ := a.sources_subset_roof i b hb q
  have ⟨u, h, eq⟩ := r
  let k : K := ⟨x, Subtype.ext (eq.trans (only z m (f ⟨u, h, eq⟩))) ▸ h⟩
  refine ⟨k, ?_⟩
  by_contra ne
  exact (clean k).1 x ((p k).end_mem_tail_support_of_ne ne) i
open Compactness in
open scoped Classical in
private lemma hasMengerPair_of_linkable
    (Z : ∀ {U : Type z} (H : SimpleGraph U) (X Y : Set U), IsFree H X Y → HasLinkage H X Y)
    (G : SimpleGraph V) (A B : Set V) : DisjointPathsAndSeparator G A B := by
  obtain ⟨T, w, ess, dom⟩ := exists_essential_dominating_wave G A B
  let R := (roofSet G B T \ T)ᶜ
  let j (i : T) : (Set.preimage val T : Set R) := ⟨⟨i.1, fun h => h.2 i.2⟩, i.2⟩
  obtain ⟨b, q, hb, D⟩ :=
    Z _ _ _
      (unhindered_remainder_of_greatest_roof w ess (fun K e => (dom _ subset_rfl K e).1))
  obtain ⟨a, p, src, sp, _, dis, cut⟩ := w
  let f (i : T) : SimpleGraph.Walk G i.1 (b (j i)).1 :=
    (q (j i)).map (SimpleGraph.Embedding.induce R).toHom
  have mem (i : T) {z} (h : z ∈ SimpleGraph.Walk.support (f i)) :
    ∃ y ∈ SimpleGraph.Walk.support (q (j i)), y.1 = z := by
    change
      z ∈
        SimpleGraph.Walk.support ((q (j i)).map (SimpleGraph.Embedding.induce R).toHom) at h
    rw [SimpleGraph.Walk.support_map] at h
    exact List.mem_map.mp h
  have off : DisjointWalks f := by
    intro i k ne
    apply Set.disjoint_left.mpr
    intro z m n
    obtain ⟨x, mx, rfl⟩ := mem i m
    obtain ⟨y, my, h⟩ := mem k n
    exact
      Set.disjoint_left.mp
        (D (show j i ≠ j k from fun e => ne (Subtype.ext (congrArg (fun v => v.1.1) e)))) mx
        (Subtype.ext h ▸ my)
  let t (i : T) := (p i).append (f i)
  let P (i : T) := (t i).toPath.1
  have parts (i : T) {z} (h : z ∈ SimpleGraph.Walk.support (P i)) :=
    (SimpleGraph.Walk.mem_support_append_iff ..).mp ((t i).support_toPath_subset_support h)
  have right (i : T) {z} (h : z ∈ SimpleGraph.Walk.support (P i)) (r : z ∈ R) :
    z ∈ SimpleGraph.Walk.support (f i) := by
    rcases parts i h with m | m
    · have hit : z ∈ T :=
        Classical.byContradiction fun n =>
          r ⟨mem_roof_of_mem_wave_path src sp dis cut i m, n⟩
      have eq : (⟨z, hit⟩ : T) = i :=
        Classical.byContradiction fun n =>
          Set.disjoint_left.mp (dis n) (p ⟨z, hit⟩).end_mem_support m
      rw [show z = i.1 from congrArg val eq]
      exact (f i).start_mem_support
    · exact m
  have only (i : T) {z} (m : z ∈ T) (h : z ∈ SimpleGraph.Walk.support (P i)) : z = i.1 :=
    congrArg val
      (show (⟨z, m⟩ : T) = i from
        Classical.byContradiction fun ne =>
          Set.disjoint_left.mp (off ne) (f ⟨z, m⟩).start_mem_support
            (right i h (fun k => k.2 m)))
  have hit (i : T) : i.1 ∈ SimpleGraph.Walk.support (P i) := by
    obtain ⟨z, h, m⟩ := cut _ (src i) _ (hb _) _ (t i).toPath.2
    exact only i m h ▸ h
  refine
    ⟨T, a, _, P, T, src, fun i => hb _, fun i => (t i).toPath.2, ?_, fun v m =>
      ⟨⟨v, m⟩, hit _⟩, fun i => ⟨_, ⟨i.2, hit i⟩, fun v h => only i h.1 h.2⟩, cut⟩
  intro i k ne
  apply Set.disjoint_left.mpr
  intro z m n
  by_cases r : z ∈ R
  · exact Set.disjoint_left.mp (off ne) (right i m r) (right k n r)
  have left (i : T) (m : z ∈ SimpleGraph.Walk.support (P i)) :=
    (parts i m).resolve_right
      (fun h => by
        obtain ⟨y, _, rfl⟩ := mem i h
        exact r y.2)
  exact Set.disjoint_left.mp (dis ne) (left i m) (left k n)
end

namespace CardinalInduction
open Set Cardinal Order

open scoped Classical in
lemma cardinalInduction (b : Cardinal.{z} → Prop)
    (i :
      ∀ κ,
        b κ →
          ∀ (V : Type z) (G : SimpleGraph V) (A B : Set V),
            IsFree G A B →
              ∀ S : Set A,
                max Cardinal.aleph0 (#S) = κ →
                  ∃ s : PartialLinkage G A B, ∀ a ∈ S, (s.endpoint a).1 ∈ B)
    (j :
      ∀ (U : Type z) (H : SimpleGraph U) (X Y : Set U),
        IsFree H X Y → ∀ x : X, HasRemovablePath H X Y x)
    (m :
      ∀ κ,
        Cardinal.aleph0 < κ →
          κ.IsRegular →
            (∀ u, Cardinal.aleph0 ≤ u → u < κ → BatchRepair u ∧ b u) → BatchRepair κ)
    (f :
      ∀ κ,
        Cardinal.aleph0 ≤ κ →
          (∀ u, Cardinal.aleph0 ≤ u → u < κ → BatchRepair u ∧ b u) → BatchRepair κ → b κ) :
    ∀ (V : Type z) (G : SimpleGraph V) (A B : Set V),
      Compactness.DisjointPathsAndSeparator G A B := by
  have e (κ : Cardinal.{z}) : Cardinal.aleph0 ≤ κ → BatchRepair κ ∧ b κ := by
    induction κ using
      (wellFounded_lt :
          WellFounded ((· < ·) : Cardinal.{z} → Cardinal.{z} → Prop)).induction with
    | h κ ih =>
      intro g
      have c (u) (n : Cardinal.aleph0 ≤ u) (lt : u < κ) := ih u lt n
      suffices d : BatchRepair κ from ⟨d, f κ g c d⟩
      rcases g.eq_or_lt with eq | larger
      · intro V G A B free S size l
        apply linkable_of_countable_batch free S _ l j
        exact
          Cardinal.le_aleph0_iff_set_countable.1
            ((le_max_right ..).trans_eq (size.trans eq.symm))
      rcases isRegular_or_isSingular g with regularCard | sing
      · grind
      intro V G A B free S size l
      have card : #S = κ := by grind (splits := 4)
      apply linkable_of_singular_batch free S (card ▸ sing) l
      intro W H X Y _ _ o D lt
      let u := max Cardinal.aleph0 (#D)
      exact i u (c u (le_max_left ..) (max_lt larger (lt.trans_eq card))).2 W H X Y o D rfl
  intro t p r q
  apply hasMengerPair_of_linkable _ p r q
  intro V G A B free
  let S : Set A := univ
  apply (e _ (le_max_left Cardinal.aleph0 (#S))).1 V G A B free S rfl
  exact linkable_sdiff_all_sources G A B
end CardinalInduction
end Web
end PaperLib.Menger
end

end
