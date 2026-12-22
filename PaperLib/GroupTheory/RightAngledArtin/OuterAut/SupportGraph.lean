module

public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# SIL-Pairs, Support Graphs, and the Day--Wade Graph of a Right-Angled Artin Group

For a simple graph `Γ : SimpleGraph V` on an arbitrary vertex type `V`, this module introduces:

- separating intersections of links (`linkIntersectionCompl` and `IsSILPair`),
- support graphs `supportGraph Γ v` ($S_v^\Gamma$) and their component counts
  `supportGraphComponentCount Γ v` ($N(v)$),
- the Day--Wade graph `dayWadeGraph Γ` ($\Theta(\Gamma)$) on `DayWadeVertex Γ`, together with
  graph-isomorphism transport `supportGraphCongr` and `dayWadeGraphCongr`.

We prove the SIL-pair characterization via shared deleted-star components
`common_deletedStarComponentSet_iff_component_linkIntersectionCompl` and
`isSILPair_iff_exists_common_deletedStarComponentSet`, along with exact benchmarks for complete
graphs `⊤`, `⊥ : SimpleGraph (Fin 3)`, and `⊥ : SimpleGraph (Fin 4)`.

## Main declarations

- `SimpleGraph.RightAngledArtinGroup.linkIntersectionCompl`,
  `SimpleGraph.RightAngledArtinGroup.IsSILPair`,
  `SimpleGraph.RightAngledArtinGroup.isSILPair_iff_exists_common_deletedStarComponentSet`:
  SIL-pairs and their characterization as nonadjacent vertex pairs sharing a deleted-star
  component.
- `SimpleGraph.RightAngledArtinGroup.supportGraph`,
  `SimpleGraph.RightAngledArtinGroup.supportGraphComponentCount`,
  `SimpleGraph.RightAngledArtinGroup.supportGraphCongr`: support graph `S_v^Γ`, connected
  component count `N(v)`, and isomorphism transport.
- `SimpleGraph.RightAngledArtinGroup.DayWadeVertex`,
  `SimpleGraph.RightAngledArtinGroup.IsDayWadeSILObstruction`,
  `SimpleGraph.RightAngledArtinGroup.dayWadeGraph`,
  `SimpleGraph.RightAngledArtinGroup.dayWadeGraphCongr`: Day--Wade graph `Θ(Γ)` with Type I and
  Type II vertices, together with graph-isomorphism invariance.
- `SimpleGraph.RightAngledArtinGroup.isEmpty_deletedStar_top`,
  `SimpleGraph.RightAngledArtinGroup.isEmpty_dayWadeVertex_top`,
  `SimpleGraph.RightAngledArtinGroup.supportGraph_bot_fin3_equiv_top_fin2`,
  `SimpleGraph.RightAngledArtinGroup.isAcyclic_supportGraph_bot_fin3`,
  `SimpleGraph.RightAngledArtinGroup.dayWadeGraph_bot_fin3_equiv_bot_fin3`,
  `SimpleGraph.RightAngledArtinGroup.supportGraph_bot_fin4_equiv_top_fin3`,
  `SimpleGraph.RightAngledArtinGroup.not_isAcyclic_supportGraph_bot_fin4`: benchmarks for
  complete graphs, `bot_3`, and `bot_4`.

## References

* Manuel Wiedmer, *Right-angled Artin groups as finite-index subgroups of their outer
  automorphism groups*, arXiv:2209.02033 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace SimpleGraph

namespace RightAngledArtinGroup

section SILAndSupportGraph

variable {V : Type*}

/-- The induced subgraph `Γ - (lk(v) ∩ lk(w))` obtained by deleting common neighbors of `v` and
`w`. -/
def linkIntersectionCompl (Γ : SimpleGraph V) (v w : V) :
    SimpleGraph ((Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ : Set V) :=
  Γ.induce (Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.linkIntersectionCompl`. -/
theorem linkIntersectionCompl_def (Γ : SimpleGraph V) (v w : V) :
    linkIntersectionCompl Γ v w = Γ.induce (Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ := rfl

/-- Adjacency characterization for `linkIntersectionCompl`. -/
@[simp, grind =]
theorem linkIntersectionCompl_adj {Γ : SimpleGraph V} {v w : V}
    {x y : ((Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ : Set V)} :
    (linkIntersectionCompl Γ v w).Adj x y ↔ Γ.Adj x.val y.val := Iff.rfl

private lemma notMem_neighborSet_inter (Γ : SimpleGraph V) (v w : V) :
    v ∉ Γ.neighborSet v ∩ Γ.neighborSet w := fun h ↦ Γ.loopless.irrefl v h.1

/-- `(v, w)` is a separating intersection of links pair (`SIL`-pair) if `v ≠ w`, `¬Γ.Adj v w`,
and `Γ - (lk(v) ∩ lk(w))` has a connected component containing neither `v` nor `w`. -/
def IsSILPair (Γ : SimpleGraph V) (v w : V) : Prop :=
  v ≠ w ∧ ¬ Γ.Adj v w ∧
    ∃ C : (linkIntersectionCompl Γ v w).ConnectedComponent,
      ∀ x : ((Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ : Set V),
        (linkIntersectionCompl Γ v w).connectedComponentMk x = C → x.val ≠ v ∧ x.val ≠ w

/-- Definitional characterization of `IsSILPair`. -/
theorem isSILPair_iff {Γ : SimpleGraph V} {v w : V} :
    IsSILPair Γ v w ↔
      v ≠ w ∧ ¬ Γ.Adj v w ∧
        ∃ C : (linkIntersectionCompl Γ v w).ConnectedComponent,
          ∀ x : ((Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ : Set V),
            (linkIntersectionCompl Γ v w).connectedComponentMk x = C → x.val ≠ v ∧ x.val ≠ w :=
                Iff.rfl

/-- Distinctness of vertices in a `SIL`-pair. -/
theorem IsSILPair.ne {Γ : SimpleGraph V} {v w : V} (h : IsSILPair Γ v w) : v ≠ w := h.1

/-- Non-adjacency of vertices in a `SIL`-pair. -/
theorem IsSILPair.not_adj {Γ : SimpleGraph V} {v w : V} (h : IsSILPair Γ v w) : ¬ Γ.Adj v w :=
  h.2.1

/-- Symmetry of the `SIL`-pair relation. -/
theorem IsSILPair.symm {Γ : SimpleGraph V} {v w : V} (h : IsSILPair Γ v w) :
    IsSILPair Γ w v := by
  have heq : (Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ = (Γ.neighborSet w ∩ Γ.neighborSet v)ᶜ := by
    rw [Set.inter_comm]
  let e : linkIntersectionCompl Γ v w ≃g linkIntersectionCompl Γ w v :=
    { toFun := fun x ↦ ⟨x.val, heq ▸ x.property⟩
      invFun := fun y ↦ ⟨y.val, heq.symm ▸ y.property⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rcases h with ⟨hvw, hnadj, C, hC⟩
  refine ⟨hvw.symm, fun hadj ↦ hnadj hadj.symm, e.connectedComponentEquiv C, fun y hy ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hC ⟨y.val, heq.symm ▸ y.property⟩
    (e.connectedComponentEquiv.injective (by simpa [e] using hy))
  exact ⟨h2, h1⟩

/-- Commutativity of `IsSILPair Γ v w`. -/
@[grind =]
theorem isSILPair_comm {Γ : SimpleGraph V} (v w : V) :
    IsSILPair Γ v w ↔ IsSILPair Γ w v := ⟨IsSILPair.symm, IsSILPair.symm⟩

/-- The support graph `S_v^Γ` on the connected components of `deletedStar Γ v`. Two distinct
components `A ≠ B` are adjacent iff either some `b ∈ B` sees `A` as a component of `Γ - st(b)` or
some `a ∈ A` sees `B` as a component of `Γ - st(a)`. -/
def supportGraph (Γ : SimpleGraph V) (v : V) :
    SimpleGraph (deletedStar Γ v).ConnectedComponent where
  Adj A B :=
    A ≠ B ∧
      ((∃ b ∈ deletedStarComponentSet Γ v B, ∃ C : (deletedStar Γ b).ConnectedComponent,
          deletedStarComponentSet Γ b C = deletedStarComponentSet Γ v A) ∨
       (∃ a ∈ deletedStarComponentSet Γ v A, ∃ C : (deletedStar Γ a).ConnectedComponent,
          deletedStarComponentSet Γ a C = deletedStarComponentSet Γ v B))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `supportGraph Γ v`. -/
theorem supportGraph_def (Γ : SimpleGraph V) (v : V)
    (A B : (deletedStar Γ v).ConnectedComponent) :
    (supportGraph Γ v).Adj A B ↔
      A ≠ B ∧
        ((∃ b ∈ deletedStarComponentSet Γ v B, ∃ C : (deletedStar Γ b).ConnectedComponent,
            deletedStarComponentSet Γ b C = deletedStarComponentSet Γ v A) ∨
         (∃ a ∈ deletedStarComponentSet Γ v A, ∃ C : (deletedStar Γ a).ConnectedComponent,
            deletedStarComponentSet Γ a C = deletedStarComponentSet Γ v B)) := Iff.rfl

/-- Simp adjacency characterization for `supportGraph`. -/
@[simp, grind =]
theorem supportGraph_adj {Γ : SimpleGraph V} {v : V}
    {A B : (deletedStar Γ v).ConnectedComponent} :
    (supportGraph Γ v).Adj A B ↔
      A ≠ B ∧
        ((∃ b ∈ deletedStarComponentSet Γ v B, ∃ C : (deletedStar Γ b).ConnectedComponent,
            deletedStarComponentSet Γ b C = deletedStarComponentSet Γ v A) ∨
         (∃ a ∈ deletedStarComponentSet Γ v A, ∃ C : (deletedStar Γ a).ConnectedComponent,
            deletedStarComponentSet Γ a C = deletedStarComponentSet Γ v B)) := Iff.rfl

/-- Number `N(v)` of connected components of the support graph `supportGraph Γ v`. -/
def supportGraphComponentCount (Γ : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (supportGraph Γ v).ConnectedComponent

/-- Definitional unfolding of `supportGraphComponentCount`. -/
theorem supportGraphComponentCount_def (Γ : SimpleGraph V) (v : V) :
    supportGraphComponentCount Γ v = Nat.card (supportGraph Γ v).ConnectedComponent := rfl

/-- When `deletedStar Γ v` has no components, `supportGraphComponentCount Γ v = 0`. -/
theorem supportGraphComponentCount_eq_zero_of_isEmpty (Γ : SimpleGraph V) (v : V)
    (h : IsEmpty (deletedStar Γ v).ConnectedComponent) :
    supportGraphComponentCount Γ v = 0 := by
  have : IsEmpty (supportGraph Γ v).ConnectedComponent :=
    ⟨fun C ↦ by obtain ⟨a, _⟩ := C.exists_rep; exact h.false a⟩
  rw [supportGraphComponentCount_def, Nat.card_of_isEmpty]

/-- `supportGraphComponentCount Γ v = 1` iff `supportGraph Γ v` is connected. -/
theorem supportGraphComponentCount_eq_one_iff (Γ : SimpleGraph V) (v : V) :
    supportGraphComponentCount Γ v = 1 ↔ (supportGraph Γ v).Connected :=
  card_connectedComponent_eq_one_iff

/-- When `deletedStar Γ v` has a unique component, `supportGraphComponentCount Γ v = 1`. -/
theorem supportGraphComponentCount_eq_one_of_unique (Γ : SimpleGraph V) (v : V)
    [Unique (deletedStar Γ v).ConnectedComponent] :
    supportGraphComponentCount Γ v = 1 :=
  (supportGraphComponentCount_eq_one_iff Γ v).mpr SimpleGraph.Connected.of_subsingleton

end SILAndSupportGraph

section DayWadeGraph

variable {V : Type*}

/-- Vertex type of the Day--Wade graph `Θ(Γ)`, consisting of Type I vertices `α_e^v` indexed by
edges `e ∈ E(S_v^Γ)` and Type II vertices `β_i^v` indexed by `Fin (N(v) - 1)`. -/
inductive DayWadeVertex (Γ : SimpleGraph V) : Type _
  /-- Type I vertex `α_e^v` associated to `v : V` and an edge `e` of `supportGraph Γ v`. -/
  | typeI (v : V) (e : (supportGraph Γ v).edgeSet) : DayWadeVertex Γ
  /-- Type II vertex `β_i^v` associated to `v : V` and `i : Fin (N(v) - 1)`. -/
  | typeII (v : V) (i : Fin (supportGraphComponentCount Γ v - 1)) : DayWadeVertex Γ

private def dayWadeVertexEquivSum (Γ : SimpleGraph V) :
    DayWadeVertex Γ ≃
      (Σ v : V, (supportGraph Γ v).edgeSet) ⊕
        (Σ v : V, Fin (supportGraphComponentCount Γ v - 1)) where
  toFun
    | .typeI v e => Sum.inl ⟨v, e⟩
    | .typeII v i => Sum.inr ⟨v, i⟩
  invFun
    | Sum.inl ⟨v, e⟩ => .typeI v e
    | Sum.inr ⟨v, i⟩ => .typeII v i
  left_inv
    | .typeI _ _ => rfl
    | .typeII _ _ => rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

/-- On a finite vertex set `V`, `DayWadeVertex Γ` is finite. -/
instance instFiniteDayWadeVertex [Finite V] (Γ : SimpleGraph V) :
    Finite (DayWadeVertex Γ) :=
  Finite.of_equiv _ (dayWadeVertexEquivSum Γ).symm

/-- The SIL-pair non-adjacency condition between two Type I vertices `α_e^v` and `α_f^w`: `(v, w)`
is a SIL-pair and there is a shared deleted-star component `L` of `v` and `w` such that
`e = {[w]_v, L}` and `f = {[v]_w, L}`. -/
def IsDayWadeSILObstruction (Γ : SimpleGraph V) (v : V) (e : (supportGraph Γ v).edgeSet)
    (w : V) (f : (supportGraph Γ w).edgeSet) : Prop :=
  ∃ (hvw : v ≠ w) (hnadj : ¬ Γ.Adj v w),
    IsSILPair Γ v w ∧
    ∃ (L_v : (deletedStar Γ v).ConnectedComponent)
      (L_w : (deletedStar Γ w).ConnectedComponent),
      deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w ∧
      e.val = s(deletedStarComponent Γ v
        (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj), L_v) ∧
      f.val = s(deletedStarComponent Γ w
        (fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun hadj ↦ hnadj hadj.symm)), L_w)

/-- Definitional unfolding of `IsDayWadeSILObstruction`. -/
theorem isDayWadeSILObstruction_iff (Γ : SimpleGraph V) (v : V)
    (e : (supportGraph Γ v).edgeSet) (w : V) (f : (supportGraph Γ w).edgeSet) :
    IsDayWadeSILObstruction Γ v e w f ↔
      ∃ (hvw : v ≠ w) (hnadj : ¬ Γ.Adj v w),
        IsSILPair Γ v w ∧
        ∃ (L_v : (deletedStar Γ v).ConnectedComponent)
          (L_w : (deletedStar Γ w).ConnectedComponent),
          deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w ∧
          e.val = s(deletedStarComponent Γ v
            (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj), L_v) ∧
          f.val = s(deletedStarComponent Γ w
            (fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun hadj ↦ hnadj hadj.symm)), L_w) :=
  Iff.rfl

/-- Symmetry of `IsDayWadeSILObstruction`. -/
theorem IsDayWadeSILObstruction.symm {Γ : SimpleGraph V} {v w : V}
    {e : (supportGraph Γ v).edgeSet} {f : (supportGraph Γ w).edgeSet}
    (h : IsDayWadeSILObstruction Γ v e w f) :
    IsDayWadeSILObstruction Γ w f v e := by
  rcases h with ⟨hvw, hnadj, hsil, L_v, L_w, hL, he, hf⟩
  exact ⟨hvw.symm, fun h' ↦ hnadj h'.symm, hsil.symm, L_w, L_v, hL.symm, hf, he⟩

/-- Commutativity of `IsDayWadeSILObstruction`. -/
@[grind =]
theorem isDayWadeSILObstruction_comm {Γ : SimpleGraph V} (v : V)
    (e : (supportGraph Γ v).edgeSet) (w : V) (f : (supportGraph Γ w).edgeSet) :
    IsDayWadeSILObstruction Γ v e w f ↔ IsDayWadeSILObstruction Γ w f v e :=
  ⟨IsDayWadeSILObstruction.symm, IsDayWadeSILObstruction.symm⟩

/-- The Day--Wade graph `Θ(Γ)` on `DayWadeVertex Γ`: Type II vertices are adjacent to all other
vertices, and distinct Type I vertices are adjacent except across an `IsDayWadeSILObstruction`. -/
def dayWadeGraph (Γ : SimpleGraph V) : SimpleGraph (DayWadeVertex Γ) where
  Adj x y :=
    x ≠ y ∧
      match x, y with
      | .typeI v e, .typeI w f => ¬ IsDayWadeSILObstruction Γ v e w f
      | _, _ => True
  symm := ⟨by
    rintro (⟨v, e⟩ | ⟨v, i⟩) (⟨w, f⟩ | ⟨w, j⟩) ⟨hne, h⟩
    · exact ⟨hne.symm, fun h' ↦ h h'.symm⟩
    · exact ⟨hne.symm, trivial⟩
    · exact ⟨hne.symm, trivial⟩
    · exact ⟨hne.symm, trivial⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `dayWadeGraph`. -/
theorem dayWadeGraph_def (Γ : SimpleGraph V) (x y : DayWadeVertex Γ) :
    (dayWadeGraph Γ).Adj x y ↔
      x ≠ y ∧
        match x, y with
        | .typeI v e, .typeI w f => ¬ IsDayWadeSILObstruction Γ v e w f
        | _, _ => True := Iff.rfl

/-- Adjacency between two Type I vertices in `dayWadeGraph Γ`. -/
@[simp, grind =]
theorem dayWadeGraph_adj_typeI_typeI {Γ : SimpleGraph V} {v w : V}
    {e : (supportGraph Γ v).edgeSet} {f : (supportGraph Γ w).edgeSet} :
    (dayWadeGraph Γ).Adj (.typeI v e) (.typeI w f) ↔
      DayWadeVertex.typeI v e ≠ .typeI w f ∧ ¬ IsDayWadeSILObstruction Γ v e w f := Iff.rfl

/-- Every Type II vertex is adjacent to every other vertex in `dayWadeGraph Γ`. -/
@[simp, grind =]
theorem dayWadeGraph_adj_typeII_left {Γ : SimpleGraph V} {v : V}
    {i : Fin (supportGraphComponentCount Γ v - 1)} {y : DayWadeVertex Γ} :
    (dayWadeGraph Γ).Adj (.typeII v i) y ↔ DayWadeVertex.typeII v i ≠ y := by
  cases y <;> simp [dayWadeGraph_def]

/-- Every vertex is adjacent to every distinct Type II vertex in `dayWadeGraph Γ`. -/
@[simp, grind =]
theorem dayWadeGraph_adj_typeII_right {Γ : SimpleGraph V} {x : DayWadeVertex Γ} {w : V}
    {j : Fin (supportGraphComponentCount Γ w - 1)} :
    (dayWadeGraph Γ).Adj x (.typeII w j) ↔ x ≠ DayWadeVertex.typeII w j := by
  cases x <;> simp [dayWadeGraph_def]

end DayWadeGraph

section SILCharacterization

variable {V : Type*}

private lemma closedStarCompl_subset_linkIntersectionCompl (Γ : SimpleGraph V) (v w : V) :
    ((closedStar Γ v)ᶜ : Set V) ⊆ (Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ :=
  fun _ hu hmem ↦ hu (mem_closedStar_iff.mpr (Or.inr hmem.1))

private def deletedStarToLinkIntersectionComplHom (Γ : SimpleGraph V) (v w : V) :
    deletedStar Γ v →g linkIntersectionCompl Γ v w where
  toFun z := ⟨z.val, closedStarCompl_subset_linkIntersectionCompl Γ v w z.property⟩
  map_rel' hadj := hadj

private def walk_deletedStar_to_linkIntersectionCompl {Γ : SimpleGraph V} {v w : V}
    {x y : ((closedStar Γ v)ᶜ : Set V)} (p : (deletedStar Γ v).Walk x y) :
    (linkIntersectionCompl Γ v w).Walk
      ⟨x.val, closedStarCompl_subset_linkIntersectionCompl Γ v w x.property⟩
      ⟨y.val, closedStarCompl_subset_linkIntersectionCompl Γ v w y.property⟩ :=
  p.map (deletedStarToLinkIntersectionComplHom Γ v w)

private lemma linkIntersectionCompl_component_eq_deletedStarComponentSet
    {Γ : SimpleGraph V} (v w : V) {C : (linkIntersectionCompl Γ v w).ConnectedComponent}
    (havoid : ∀ z : ((Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ : Set V),
      (linkIntersectionCompl Γ v w).connectedComponentMk z = C → z.val ≠ v)
    {x₀ : V} {hx₀ : x₀ ∈ (Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ}
    (hx₀C : (linkIntersectionCompl Γ v w).connectedComponentMk ⟨x₀, hx₀⟩ = C) :
    ∃ (hx₀_v : x₀ ∉ closedStar Γ v),
      {u : V | ∃ hu : u ∈ (Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ,
        (linkIntersectionCompl Γ v w).connectedComponentMk ⟨u, hu⟩ = C} =
        deletedStarComponentSet Γ v (deletedStarComponent Γ v hx₀_v) := by
  have notMem_of_eq : ∀ z : ((Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ : Set V),
      (linkIntersectionCompl Γ v w).connectedComponentMk z = C → z.val ∉ closedStar Γ v := by
    intro z hz hcs
    rcases mem_closedStar_iff.mp hcs with heqv | hvz
    · exact havoid z hz heqv
    · have hadj : (linkIntersectionCompl Γ v w).Adj
          ⟨v, notMem_neighborSet_inter Γ v w⟩ z := hvz
      exact havoid _ ((ConnectedComponent.sound hadj.reachable).trans hz) rfl
  have walk_lift : ∀ {a b : ((Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ : Set V)}
      (_ : (linkIntersectionCompl Γ v w).Walk a b),
      (linkIntersectionCompl Γ v w).connectedComponentMk a = C →
      ∃ (ha' : a.val ∉ closedStar Γ v) (hb' : b.val ∉ closedStar Γ v),
        (deletedStar Γ v).Reachable ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact ⟨notMem_of_eq _ ha, notMem_of_eq _ ha, Reachable.refl _⟩
    | @cons x y z hxy rest ih =>
      intro ha
      have hyC : (linkIntersectionCompl Γ v w).connectedComponentMk y = C :=
        (ConnectedComponent.sound hxy.reachable).symm.trans ha
      obtain ⟨hy', hz', hreach⟩ := ih hyC
      have hadj : (deletedStar Γ v).Adj ⟨x.val, notMem_of_eq x ha⟩ ⟨y.val, hy'⟩ := hxy
      exact ⟨notMem_of_eq x ha, hz', Reachable.trans hadj.reachable hreach⟩
  have hx₀_v : x₀ ∉ closedStar Γ v := notMem_of_eq _ hx₀C
  refine ⟨hx₀_v, Set.ext fun u ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, mem_deletedStarComponentSet_iff, deletedStarComponent_def]
  constructor
  · rintro ⟨hu, huC⟩
    obtain ⟨p⟩ := ConnectedComponent.exact (hx₀C.trans huC.symm)
    obtain ⟨hx', hu', hreach⟩ := walk_lift p hx₀C
    exact ⟨hu', (ConnectedComponent.sound hreach).symm⟩
  · rintro ⟨hu, huC⟩
    refine ⟨closedStarCompl_subset_linkIntersectionCompl Γ v w hu, ?_⟩
    obtain ⟨p⟩ := ConnectedComponent.exact huC
    have hreach := (walk_deletedStar_to_linkIntersectionCompl (w := w) p).reachable
    exact (ConnectedComponent.sound hreach).trans hx₀C

/-- **SIL-Pair Component Characterization**: the subsets of `V` occurring as common connected
components of `Γ - st(v)` and `Γ - st(w)` coincide with the connected components of
`Γ - (lk(v) ∩ lk(w))` containing neither `v` nor `w`. -/
theorem common_deletedStarComponentSet_iff_component_linkIntersectionCompl
    {Γ : SimpleGraph V} (v w : V) (L : Set V) :
    (∃ (C₁ : (deletedStar Γ v).ConnectedComponent)
       (C₂ : (deletedStar Γ w).ConnectedComponent),
       L = deletedStarComponentSet Γ v C₁ ∧ L = deletedStarComponentSet Γ w C₂) ↔
      ∃ C : (linkIntersectionCompl Γ v w).ConnectedComponent,
        (∀ x : ((Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ : Set V),
          (linkIntersectionCompl Γ v w).connectedComponentMk x = C → x.val ≠ v ∧ x.val ≠ w) ∧
        L = {u : V | ∃ hu : u ∈ (Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ,
          (linkIntersectionCompl Γ v w).connectedComponentMk ⟨u, hu⟩ = C} := by
  constructor
  · rintro ⟨C₁, C₂, rfl, hL⟩
    obtain ⟨x₀, hx₀, hx₀C₁⟩ := deletedStarComponentSet_nonempty Γ v C₁
    let C := (linkIntersectionCompl Γ v w).connectedComponentMk
      ⟨x₀, closedStarCompl_subset_linkIntersectionCompl Γ v w hx₀⟩
    have walk_mem : ∀ {a b : ((Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ : Set V)}
        (_ : (linkIntersectionCompl Γ v w).Walk a b),
        a.val ∈ deletedStarComponentSet Γ v C₁ → b.val ∈ deletedStarComponentSet Γ v C₁ := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hxy rest ih =>
        intro hxL
        have hxy' : Γ.Adj x.val y.val := hxy
        have hxL' : x.val ∈ deletedStarComponentSet Γ w C₂ := hL ▸ hxL
        have hyv : y.val ≠ v := fun heq ↦
          notMem_closedStar_of_mem_deletedStarComponentSet hxL
            (mem_closedStar_iff.mpr (Or.inr
              (Eq.subst (motive := fun t ↦ Γ.Adj t x.val) heq hxy'.symm)))
        have hyw : y.val ≠ w := fun heq ↦
          notMem_closedStar_of_mem_deletedStarComponentSet hxL'
            (mem_closedStar_iff.mpr (Or.inr
              (Eq.subst (motive := fun t ↦ Γ.Adj t x.val) heq hxy'.symm)))
        have hyI : ¬ (Γ.Adj v y.val ∧ Γ.Adj w y.val) := y.property
        have hyL : y.val ∈ deletedStarComponentSet Γ v C₁ := by
          by_cases hadjv : Γ.Adj v y.val
          · have nadjw : ¬ Γ.Adj w y.val := fun h' ↦ hyI ⟨hadjv, h'⟩
            have hy_notw : y.val ∉ closedStar Γ w := by simp [mem_closedStar_iff, hyw, nadjw]
            have hadjw : (deletedStar Γ w).Adj ⟨x.val, hxL'.1⟩ ⟨y.val, hy_notw⟩ := hxy'
            exact hL ▸ ⟨hy_notw, (ConnectedComponent.sound hadjw.reachable).symm.trans hxL'.2⟩
          · have hy_notv : y.val ∉ closedStar Γ v := by simp [mem_closedStar_iff, hyv, hadjv]
            have hadjv' : (deletedStar Γ v).Adj ⟨x.val, hxL.1⟩ ⟨y.val, hy_notv⟩ := hxy'
            exact ⟨hy_notv, (ConnectedComponent.sound hadjv'.reachable).symm.trans hxL.2⟩
        exact ih hyL
    refine ⟨C, fun y hy ↦ ?_, ?_⟩
    · obtain ⟨p⟩ := ConnectedComponent.exact hy.symm
      have hyL : y.val ∈ deletedStarComponentSet Γ v C₁ := walk_mem p ⟨hx₀, hx₀C₁⟩
      have hyL' : y.val ∈ deletedStarComponentSet Γ w C₂ := hL ▸ hyL
      exact ⟨fun heq ↦ notMem_closedStar_of_mem_deletedStarComponentSet hyL
          (by rw [heq]; exact self_mem_closedStar Γ v),
        fun heq ↦ notMem_closedStar_of_mem_deletedStarComponentSet hyL'
          (by rw [heq]; exact self_mem_closedStar Γ w)⟩
    · ext u
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro ⟨hu, huC₁⟩
        refine ⟨closedStarCompl_subset_linkIntersectionCompl Γ v w hu, ?_⟩
        obtain ⟨p⟩ := ConnectedComponent.exact (huC₁.trans hx₀C₁.symm)
        have hreach := (walk_deletedStar_to_linkIntersectionCompl (w := w) p).reachable
        exact ConnectedComponent.sound hreach
      · intro ⟨hu, huC⟩
        obtain ⟨p⟩ := ConnectedComponent.exact huC.symm
        exact walk_mem p ⟨hx₀, hx₀C₁⟩
  · rintro ⟨C, havoid, rfl⟩
    obtain ⟨⟨x₀, hx₀⟩, hx₀C⟩ := C.exists_rep
    obtain ⟨hx₀_v, hEq_v⟩ :=
      linkIntersectionCompl_component_eq_deletedStarComponentSet v w
        (fun z hz ↦ (havoid z hz).1) hx₀C
    have heq : (Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ = (Γ.neighborSet w ∩ Γ.neighborSet v)ᶜ := by
      rw [Set.inter_comm]
    let e : linkIntersectionCompl Γ v w ≃g linkIntersectionCompl Γ w v :=
      { toFun := fun x ↦ ⟨x.val, heq ▸ x.property⟩
        invFun := fun y ↦ ⟨y.val, heq.symm ▸ y.property⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let C' := e.connectedComponentEquiv C
    have he_mk : ∀ z : ((Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ : Set V),
        e.connectedComponentEquiv ((linkIntersectionCompl Γ v w).connectedComponentMk z) =
          (linkIntersectionCompl Γ w v).connectedComponentMk (e z) := fun _ ↦ rfl
    have hx₀C' : (linkIntersectionCompl Γ w v).connectedComponentMk ⟨x₀, heq ▸ hx₀⟩ = C' :=
      (he_mk ⟨x₀, hx₀⟩).symm.trans (congrArg e.connectedComponentEquiv hx₀C)
    obtain ⟨hx₀_w, hEq_w⟩ :=
      linkIntersectionCompl_component_eq_deletedStarComponentSet w v
        (fun z hz ↦ (havoid ⟨z.val, heq.symm ▸ z.property⟩
          (e.connectedComponentEquiv.injective
            ((he_mk ⟨z.val, heq.symm ▸ z.property⟩).trans hz))).2)
        hx₀C'
    have hset_eq :
        {u : V | ∃ hu : u ∈ (Γ.neighborSet v ∩ Γ.neighborSet w)ᶜ,
          (linkIntersectionCompl Γ v w).connectedComponentMk ⟨u, hu⟩ = C} =
        {u : V | ∃ hu : u ∈ (Γ.neighborSet w ∩ Γ.neighborSet v)ᶜ,
          (linkIntersectionCompl Γ w v).connectedComponentMk ⟨u, hu⟩ = C'} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨hu, h⟩ ↦ ⟨heq ▸ hu, ?_⟩, fun ⟨hu, h⟩ ↦ ⟨heq.symm ▸ hu, ?_⟩⟩
      · exact (he_mk ⟨u, hu⟩).symm.trans (congrArg e.connectedComponentEquiv h)
      · exact e.connectedComponentEquiv.injective ((he_mk ⟨u, heq.symm ▸ hu⟩).trans h)
    exact ⟨deletedStarComponent Γ v hx₀_v, deletedStarComponent Γ w hx₀_w, hEq_v,
      hset_eq.trans hEq_w⟩

/-- `(v, w)` is a `SIL`-pair iff `v ≠ w`, `¬Γ.Adj v w`, and `Γ - st(v)` and `Γ - st(w)` share a
connected component. -/
theorem isSILPair_iff_exists_common_deletedStarComponentSet
    {Γ : SimpleGraph V} {v w : V} :
    IsSILPair Γ v w ↔
      v ≠ w ∧ ¬ Γ.Adj v w ∧
        ∃ (C₁ : (deletedStar Γ v).ConnectedComponent)
          (C₂ : (deletedStar Γ w).ConnectedComponent),
          deletedStarComponentSet Γ v C₁ = deletedStarComponentSet Γ w C₂ := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨C₁, C₂, hEq⟩ ↦ ?_⟩)
  · obtain ⟨C₁, C₂, h1, h2⟩ :=
      (common_deletedStarComponentSet_iff_component_linkIntersectionCompl v w _).mpr ⟨C, hC, rfl⟩
    exact ⟨C₁, C₂, h1.symm.trans h2⟩
  · obtain ⟨C, hC, _⟩ :=
      (common_deletedStarComponentSet_iff_component_linkIntersectionCompl v w _).mp
        ⟨C₁, C₂, rfl, hEq⟩
    exact ⟨C, hC⟩

end SILCharacterization

section GraphIsoFunctoriality

variable {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}

/-- Graph-isomorphism invariance of membership in `closedStar`. -/
@[grind =]
theorem mem_closedStar_map_iff (e : Γ ≃g Δ) {v w : V} :
    e w ∈ closedStar Δ (e v) ↔ w ∈ closedStar Γ v := by
  simp [mem_closedStar_iff, e.injective.eq_iff, e.map_adj_iff]

/-- Graph isomorphism `deletedStar Γ v ≃g deletedStar Δ (e v)` induced by `e : Γ ≃g Δ`. -/
def deletedStarCongr (e : Γ ≃g Δ) (v : V) :
    deletedStar Γ v ≃g deletedStar Δ (e v) where
  toFun x := ⟨e x.val, mt (mem_closedStar_map_iff e).mp x.property⟩
  invFun y := ⟨e.symm y.val, fun hy ↦ y.property (by simpa using (mem_closedStar_map_iff e).mpr hy)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_adj_iff

private lemma deletedStarComponentSet_map_congr (e : Γ ≃g Δ) (v : V)
    (C : (deletedStar Γ v).ConnectedComponent) :
    deletedStarComponentSet Δ (e v) ((deletedStarCongr e v).connectedComponentEquiv C) =
      e '' deletedStarComponentSet Γ v C := by
  ext w
  simp only [mem_deletedStarComponentSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hw, hCw⟩
    refine ⟨e.symm w, ⟨fun hcs ↦ hw (by simpa using (mem_closedStar_map_iff e).mpr hcs), ?_⟩,
      e.apply_symm_apply w⟩
    exact (deletedStarCongr e v).connectedComponentEquiv.injective
      (by rw [← hCw]; simp [deletedStarCongr])
  · rintro ⟨u, ⟨hu, rfl⟩, rfl⟩
    exact ⟨mt (mem_closedStar_map_iff e).mp hu, rfl⟩

/-- Graph isomorphism `supportGraph Γ v ≃g supportGraph Δ (e v)` induced by `e : Γ ≃g Δ`. -/
def supportGraphCongr (e : Γ ≃g Δ) (v : V) :
    supportGraph Γ v ≃g supportGraph Δ (e v) where
  toEquiv := (deletedStarCongr e v).connectedComponentEquiv
  map_rel_iff' := by
    intro A B
    have step : ∀ (X Y : (deletedStar Γ v).ConnectedComponent),
        (∃ y ∈ deletedStarComponentSet Δ (e v) ((deletedStarCongr e v).connectedComponentEquiv Y),
          ∃ D, deletedStarComponentSet Δ y D =
            deletedStarComponentSet Δ (e v) ((deletedStarCongr e v).connectedComponentEquiv X)) ↔
        ∃ y ∈ deletedStarComponentSet Γ v Y, ∃ C,
          deletedStarComponentSet Γ y C = deletedStarComponentSet Γ v X := fun X Y ↦ by
      rw [deletedStarComponentSet_map_congr e v X, deletedStarComponentSet_map_congr e v Y]
      refine ⟨?_, fun ⟨y, hy, C, hC⟩ ↦ ⟨e y, ⟨y, hy, rfl⟩,
        (deletedStarCongr e y).connectedComponentEquiv C, by
          rw [deletedStarComponentSet_map_congr e y C, hC]⟩⟩
      rintro ⟨_, ⟨y, hy, rfl⟩, D, hD⟩
      let C := (deletedStarCongr e y).connectedComponentEquiv.symm D
      refine ⟨y, hy, C, ?_⟩
      have hD' := congrArg (Set.image e.symm)
        ((deletedStarComponentSet_map_congr e y C).symm.trans (by simpa [C] using hD))
      simpa [Set.image_image] using hD'
    exact and_congr (not_congr (deletedStarCongr e v).connectedComponentEquiv.injective.eq_iff)
      (or_congr (step A B) (step B A))

private lemma supportGraphCongr_refl (v : V) :
    supportGraphCongr (Iso.refl : Γ ≃g Γ) v = Iso.refl :=
  RelIso.ext fun C ↦ by obtain ⟨_, rfl⟩ := C.exists_rep; exact congrArg _ (Subtype.ext rfl)

private lemma supportGraphCongr_trans {X : Type*} {Ε : SimpleGraph X}
    (e₁ : Γ ≃g Δ) (e₂ : Δ ≃g Ε) (v : V) :
    supportGraphCongr (e₁.trans e₂) v =
      (supportGraphCongr e₁ v).trans (supportGraphCongr e₂ (e₁ v)) :=
  RelIso.ext fun C ↦ by obtain ⟨_, rfl⟩ := C.exists_rep; exact congrArg _ (Subtype.ext rfl)

/-- Graph isomorphism `e : Γ ≃g Δ` preserves `supportGraphComponentCount`. -/
theorem supportGraphComponentCount_congr (e : Γ ≃g Δ) (v : V) :
    supportGraphComponentCount Δ (e v) = supportGraphComponentCount Γ v :=
  Nat.card_congr (supportGraphCongr e v).connectedComponentEquiv.symm

private lemma isSILPair_map (e : Γ ≃g Δ) {v w : V} (h : IsSILPair Γ v w) :
    IsSILPair Δ (e v) (e w) := by
  obtain ⟨hvw, hnadj, C₁, C₂, hEq⟩ := isSILPair_iff_exists_common_deletedStarComponentSet.mp h
  refine isSILPair_iff_exists_common_deletedStarComponentSet.mpr ⟨e.injective.ne hvw,
    mt e.map_adj_iff.mp hnadj, (deletedStarCongr e v).connectedComponentEquiv C₁,
    (deletedStarCongr e w).connectedComponentEquiv C₂, ?_⟩
  rw [deletedStarComponentSet_map_congr, deletedStarComponentSet_map_congr, hEq]

@[simp, grind =]
theorem isSILPair_map_iff (e : Γ ≃g Δ) {v w : V} :
    IsSILPair Δ (e v) (e w) ↔ IsSILPair Γ v w :=
  ⟨fun h ↦ by simpa using isSILPair_map e.symm h, isSILPair_map e⟩

private lemma mapEdgeSet_supportGraphCongr_refl (v : V) (x : (supportGraph Γ v).edgeSet) :
    (supportGraphCongr (Iso.refl : Γ ≃g Γ) v).mapEdgeSet x = x :=
  Subtype.ext <| by
    change Sym2.map (supportGraphCongr (Iso.refl : Γ ≃g Γ) v) x.val = x.val
    rw [supportGraphCongr_refl]; exact congr($Sym2.map_id x.val)

private lemma mapEdgeSet_supportGraphCongr_trans {X : Type*} {Ε : SimpleGraph X}
    (e₁ : Γ ≃g Δ) (e₂ : Δ ≃g Ε) (v : V) (x : (supportGraph Γ v).edgeSet) :
    (supportGraphCongr e₂ (e₁ v)).mapEdgeSet ((supportGraphCongr e₁ v).mapEdgeSet x) =
      (supportGraphCongr (e₁.trans e₂) v).mapEdgeSet x :=
  Subtype.ext <| by
    change Sym2.map (supportGraphCongr e₂ (e₁ v)) (Sym2.map (supportGraphCongr e₁ v) x.val) = _
    rw [supportGraphCongr_trans, Sym2.map_map]; rfl

private lemma isDayWadeSILObstruction_map (e : Γ ≃g Δ) {v w : V}
    {ed : (supportGraph Γ v).edgeSet} {fd : (supportGraph Γ w).edgeSet}
    (h : IsDayWadeSILObstruction Γ v ed w fd) :
    IsDayWadeSILObstruction Δ (e v) ((supportGraphCongr e v).mapEdgeSet ed)
      (e w) ((supportGraphCongr e w).mapEdgeSet fd) := by
  rcases h with ⟨hvw, hnadj, hsil, L_v, L_w, hL, hed, hfd⟩
  refine ⟨e.injective.ne hvw, mt e.map_adj_iff.mp hnadj, isSILPair_map e hsil,
    supportGraphCongr e v L_v, supportGraphCongr e w L_w, ?_, ?_, ?_⟩
  · change deletedStarComponentSet _ (e v) ((deletedStarCongr e v).connectedComponentEquiv L_v) =
      deletedStarComponentSet _ (e w) ((deletedStarCongr e w).connectedComponentEquiv L_w)
    rw [deletedStarComponentSet_map_congr, deletedStarComponentSet_map_congr, hL]
  · change Sym2.map (supportGraphCongr e v) ed.val = _
    rw [hed]; exact congrArg (s(·, _)) (congrArg _ (Subtype.ext rfl))
  · change Sym2.map (supportGraphCongr e w) fd.val = _
    rw [hfd]; exact congrArg (s(·, _)) (congrArg _ (Subtype.ext rfl))

/-- Graph-isomorphism invariance of `IsDayWadeSILObstruction`. -/
@[grind =]
theorem isDayWadeSILObstruction_map_iff (e : Γ ≃g Δ) {v w : V}
    {ed : (supportGraph Γ v).edgeSet} {fd : (supportGraph Γ w).edgeSet} :
    IsDayWadeSILObstruction Δ (e v) ((supportGraphCongr e v).mapEdgeSet ed)
      (e w) ((supportGraphCongr e w).mapEdgeSet fd) ↔
      IsDayWadeSILObstruction Γ v ed w fd := by
  refine ⟨fun h ↦ ?_, isDayWadeSILObstruction_map e⟩
  have hsymm := isDayWadeSILObstruction_map e.symm h
  rw [mapEdgeSet_supportGraphCongr_trans, mapEdgeSet_supportGraphCongr_trans] at hsymm
  let P : (Γ ≃g Γ) → Prop := fun g ↦ IsDayWadeSILObstruction Γ (g v)
    ((supportGraphCongr g v).mapEdgeSet ed) (g w) ((supportGraphCongr g w).mapEdgeSet fd)
  change P (e.trans e.symm) at hsymm
  rw [show e.trans e.symm = Iso.refl from RelIso.ext e.symm_apply_apply] at hsymm
  dsimp [P] at hsymm; rwa [mapEdgeSet_supportGraphCongr_refl, mapEdgeSet_supportGraphCongr_refl]
    at hsymm

private lemma typeI_mapEdgeSet_symm_apply (e : Γ ≃g Δ) (v : V) (x : (supportGraph Γ v).edgeSet) :
    DayWadeVertex.typeI (e.symm (e v))
      ((supportGraphCongr e.symm (e v)).mapEdgeSet ((supportGraphCongr e v).mapEdgeSet x)) =
      .typeI v x := by
  rw [mapEdgeSet_supportGraphCongr_trans]
  let F : (Γ ≃g Γ) → DayWadeVertex Γ := fun h ↦ .typeI (h v) ((supportGraphCongr h v).mapEdgeSet x)
  change F (e.trans e.symm) = .typeI v x
  rw [show e.trans e.symm = Iso.refl from RelIso.ext e.symm_apply_apply]
  exact congrArg (DayWadeVertex.typeI v) (mapEdgeSet_supportGraphCongr_refl v x)

private lemma typeII_finCongr_symm_apply (e : Γ ≃g Δ) (v : V)
    (i : Fin (supportGraphComponentCount Γ v - 1)) :
    DayWadeVertex.typeII (e.symm (e v))
      (finCongr (congrArg (· - 1) (supportGraphComponentCount_congr e.symm (e v)).symm)
        (finCongr (congrArg (· - 1) (supportGraphComponentCount_congr e v).symm) i)) =
      .typeII v i := by
  let G : (Γ ≃g Γ) → DayWadeVertex Γ := fun h ↦
    .typeII (h v) (finCongr (congrArg (· - 1) (supportGraphComponentCount_congr h v).symm) i)
  change G (e.trans e.symm) = .typeII v i
  rw [show e.trans e.symm = Iso.refl from RelIso.ext e.symm_apply_apply]; rfl

/-- Graph isomorphism `dayWadeGraph Γ ≃g dayWadeGraph Δ` induced by `e : Γ ≃g Δ`, transporting
Type I vertices along `supportGraphCongr e v` and Type II vertices along
`supportGraphComponentCount_congr e v`. -/
def dayWadeGraphCongr (e : Γ ≃g Δ) : dayWadeGraph Γ ≃g dayWadeGraph Δ :=
  let eqv : DayWadeVertex Γ ≃ DayWadeVertex Δ :=
    { toFun
        | .typeI v ed => .typeI (e v) ((supportGraphCongr e v).mapEdgeSet ed)
        | .typeII v i =>
          .typeII (e v) (finCongr (congrArg (· - 1) (supportGraphComponentCount_congr e v).symm) i)
      invFun
        | .typeI w fd => .typeI (e.symm w) ((supportGraphCongr e.symm w).mapEdgeSet fd)
        | .typeII w j => .typeII (e.symm w)
          (finCongr (congrArg (· - 1) (supportGraphComponentCount_congr e.symm w).symm) j)
      left_inv := by rintro (⟨v, ed⟩ | ⟨v, i⟩); exacts [typeI_mapEdgeSet_symm_apply e v ed,
        typeII_finCongr_symm_apply e v i]
      right_inv := by rintro (⟨w, fd⟩ | ⟨w, j⟩); exacts [typeI_mapEdgeSet_symm_apply e.symm w fd,
        typeII_finCongr_symm_apply e.symm w j] }
  { toEquiv := eqv
    map_rel_iff' := by
      rintro (⟨v, ed⟩ | ⟨v, i⟩) (⟨w, fd⟩ | ⟨w, j⟩)
      · exact and_congr (not_congr eqv.injective.eq_iff)
          (not_congr (isDayWadeSILObstruction_map_iff e))
      all_goals exact and_congr (not_congr eqv.injective.eq_iff) Iff.rfl }

@[simp, grind =]
theorem dayWadeGraphCongr_typeI (e : Γ ≃g Δ) (v : V) (ed : (supportGraph Γ v).edgeSet) :
    dayWadeGraphCongr e (.typeI v ed) = .typeI (e v) ((supportGraphCongr e v).mapEdgeSet ed) := rfl

@[simp, grind =]
theorem dayWadeGraphCongr_typeII (e : Γ ≃g Δ) (v : V)
    (i : Fin (supportGraphComponentCount Γ v - 1)) :
    dayWadeGraphCongr e (.typeII v i) =
      .typeII (e v) (finCongr (congrArg (· - 1) (supportGraphComponentCount_congr e v).symm) i) :=
  rfl

@[simp, grind =]
theorem dayWadeGraphCongr_refl :
    dayWadeGraphCongr (Iso.refl : Γ ≃g Γ) = Iso.refl :=
  RelIso.ext fun
    | .typeI v ed => congrArg (DayWadeVertex.typeI v) (mapEdgeSet_supportGraphCongr_refl v ed)
    | .typeII _ _ => rfl

@[simp, grind =]
theorem dayWadeGraphCongr_symm (e : Γ ≃g Δ) :
    (dayWadeGraphCongr e).symm = dayWadeGraphCongr e.symm :=
  RelIso.ext fun | .typeI _ _ => rfl | .typeII _ _ => rfl

/-- Compatibility of `dayWadeGraphCongr` with relational composition `e₁.trans e₂`. -/
theorem dayWadeGraphCongr_trans {X : Type*} {Ε : SimpleGraph X}
    (e₁ : Γ ≃g Δ) (e₂ : Δ ≃g Ε) :
    dayWadeGraphCongr (e₁.trans e₂) = (dayWadeGraphCongr e₁).trans (dayWadeGraphCongr e₂) :=
  RelIso.ext fun
    | .typeI v ed => congrArg (DayWadeVertex.typeI (e₂ (e₁ v)))
        (mapEdgeSet_supportGraphCongr_trans e₁ e₂ v ed).symm
    | .typeII _ _ => rfl

end GraphIsoFunctoriality

section Benchmarks

variable {V : Type*}

/-- On the complete graph `⊤`, every deleted star `deletedStar ⊤ v` is empty. -/
theorem isEmpty_deletedStar_top (V : Type*) (v : V) :
    IsEmpty ((closedStar (⊤ : SimpleGraph V) v)ᶜ : Set V) :=
  ⟨fun ⟨u, hu⟩ ↦ by
    by_cases huv : u = v
    · exact hu (mem_closedStar_iff.mpr (Or.inl huv))
    · exact hu (mem_closedStar_iff.mpr (Or.inr (fun h ↦ huv h.symm)))⟩

/-- On the complete graph `⊤`, `deletedStar ⊤ v` has no connected components. -/
theorem isEmpty_deletedStarComponent_top (V : Type*) (v : V) :
    IsEmpty (deletedStar (⊤ : SimpleGraph V) v).ConnectedComponent :=
  ⟨fun C ↦ by obtain ⟨x, _⟩ := C.exists_rep; exact (isEmpty_deletedStar_top V v).false x⟩

/-- On the complete graph `⊤`, every support graph `supportGraph ⊤ v` has no edges. -/
theorem isEmpty_supportGraph_edgeSet_top (V : Type*) (v : V) :
    IsEmpty (supportGraph (⊤ : SimpleGraph V) v).edgeSet :=
  ⟨fun ⟨e, _⟩ ↦ by
    induction e using Sym2.ind with
    | _ A _ => exact (isEmpty_deletedStarComponent_top V v).false A⟩

/-- On the complete graph `⊤`, every support graph has `0` connected components. -/
theorem supportGraphComponentCount_top (V : Type*) (v : V) :
    supportGraphComponentCount (⊤ : SimpleGraph V) v = 0 :=
  supportGraphComponentCount_eq_zero_of_isEmpty _ v (isEmpty_deletedStarComponent_top V v)

/-- On the complete graph `⊤`, the Day--Wade graph `dayWadeGraph ⊤` has an empty vertex set. -/
theorem isEmpty_dayWadeVertex_top (V : Type*) :
    IsEmpty (DayWadeVertex (⊤ : SimpleGraph V)) :=
  ⟨fun x ↦ by
    rcases x with ⟨v, e⟩ | ⟨v, i⟩
    · exact (isEmpty_supportGraph_edgeSet_top V v).false e
    · rw [supportGraphComponentCount_top] at i
      exact Fin.elim0 i⟩

/-- On the complete graph `⊤`, `dayWadeGraph ⊤ = ⊥`. -/
theorem dayWadeGraph_top_eq_bot (V : Type*) :
    dayWadeGraph (⊤ : SimpleGraph V) = ⊥ := by
  ext x
  exact (isEmpty_dayWadeVertex_top V).elim x

private lemma closedStar_bot (v : V) : closedStar (⊥ : SimpleGraph V) v = {v} := by
  ext w; simp [mem_closedStar_iff]

private lemma deletedStar_bot_eq_bot (v : V) :
    deletedStar (⊥ : SimpleGraph V) v = ⊥ := by
  ext x y; simp [deletedStar_adj]

private lemma deletedStarComponent_bot_inj (v : V)
    {x y : ((closedStar (⊥ : SimpleGraph V) v)ᶜ : Set V)} :
    (deletedStar (⊥ : SimpleGraph V) v).connectedComponentMk x =
      (deletedStar (⊥ : SimpleGraph V) v).connectedComponentMk y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨p⟩ := ConnectedComponent.exact h
  cases p with
  | nil => rfl
  | @cons _ z _ hxz _ =>
    exfalso
    have hbot : (deletedStar (⊥ : SimpleGraph V) v).Adj x z := hxz
    rw [deletedStar_bot_eq_bot] at hbot
    exact hbot

private lemma deletedStarComponentSet_bot_eq_singleton (v : V) {w : V}
    (hw : w ∉ closedStar (⊥ : SimpleGraph V) v) :
    deletedStarComponentSet (⊥ : SimpleGraph V) v
      (deletedStarComponent (⊥ : SimpleGraph V) v hw) = {w} := by
  ext u
  simp only [mem_deletedStarComponentSet_iff, deletedStarComponent_def,
    deletedStarComponent_bot_inj, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ congrArg Subtype.val h, fun h ↦ by subst h; exact ⟨hw, rfl⟩⟩

private lemma supportGraph_bot_adj (v : V)
    {A B : (deletedStar (⊥ : SimpleGraph V) v).ConnectedComponent} :
    (supportGraph (⊥ : SimpleGraph V) v).Adj A B ↔ A ≠ B := by
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, Or.inl ?_⟩⟩
  obtain ⟨⟨a, ha⟩, rfl⟩ := A.exists_rep
  obtain ⟨⟨b, hb⟩, rfl⟩ := B.exists_rep
  have hab : a ≠ b := fun h ↦ hne (congrArg _ (Subtype.ext h))
  have ha_not_b : a ∉ closedStar (⊥ : SimpleGraph V) b := by
    rw [closedStar_bot]; exact hab
  refine ⟨b, mem_deletedStarComponentSet_self _ _ hb,
    deletedStarComponent (⊥ : SimpleGraph V) b ha_not_b, ?_⟩
  rw [deletedStarComponentSet_bot_eq_singleton b ha_not_b]
  exact (deletedStarComponentSet_bot_eq_singleton v ha).symm

/-- For any vertex `v` in an edgeless graph `⊥ : SimpleGraph V`, the support graph
`supportGraph ⊥ v` is canonically isomorphic to the complete graph on `{u : V // u ≠ v}`. -/
def supportGraphBotEquivTopNe (v : V) :
    supportGraph (⊥ : SimpleGraph V) v ≃g (⊤ : SimpleGraph {u : V // u ≠ v}) where
  toFun C := ⟨(Classical.choose C.exists_rep).val,
    fun h ↦ (Classical.choose C.exists_rep).property (mem_closedStar_iff.mpr (Or.inl h))⟩
  invFun u := (deletedStar (⊥ : SimpleGraph V) v).connectedComponentMk
    ⟨u.val, fun h ↦ (mem_closedStar_iff.mp h).elim u.property id⟩
  left_inv C := Classical.choose_spec C.exists_rep
  right_inv u := by
    dsimp; apply Subtype.ext
    have hspec := Classical.choose_spec
      (((deletedStar (⊥ : SimpleGraph V) v).connectedComponentMk
        ⟨u.val, fun h ↦ (mem_closedStar_iff.mp h).elim u.property id⟩).exists_rep)
    rw [(deletedStarComponent_bot_inj v).mp hspec]
  map_rel_iff' := by
    intro A B
    rw [top_adj, supportGraph_bot_adj, ne_eq, ne_eq, not_iff_not]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have h' := congrArg Subtype.val h
    rw [← Classical.choose_spec A.exists_rep, ← Classical.choose_spec B.exists_rep]
    exact congrArg _ (Subtype.ext h')

/-- For the 3-vertex edgeless graph `⊥ : SimpleGraph (Fin 3)`, every support graph is isomorphic
to `K₂ = (⊤ : SimpleGraph (Fin 2))`. -/
theorem supportGraph_bot_fin3_equiv_top_fin2 (v : Fin 3) :
    Nonempty (supportGraph (⊥ : SimpleGraph (Fin 3)) v ≃g (⊤ : SimpleGraph (Fin 2))) := by
  have hcard : Fintype.card {u : Fin 3 // u ≠ v} = 2 := by fin_cases v <;> decide
  let e : {u : Fin 3 // u ≠ v} ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  exact ⟨(supportGraphBotEquivTopNe v).trans
    { toEquiv := e, map_rel_iff' := by simp [top_adj] }⟩

/-- Every support graph of `⊥ : SimpleGraph (Fin 3)` is acyclic (a forest). -/
theorem isAcyclic_supportGraph_bot_fin3 (v : Fin 3) :
    (supportGraph (⊥ : SimpleGraph (Fin 3)) v).IsAcyclic := by
  obtain ⟨e⟩ := supportGraph_bot_fin3_equiv_top_fin2 v
  exact e.isAcyclic_iff.mpr (IsAcyclic.of_card_le_two (by simp))

/-- On `⊥ : SimpleGraph (Fin 3)`, the Day--Wade graph is isomorphic to `⊥ : SimpleGraph (Fin 3)`. -/
theorem dayWadeGraph_bot_fin3_equiv_bot_fin3 :
    Nonempty (dayWadeGraph (⊥ : SimpleGraph (Fin 3)) ≃g (⊥ : SimpleGraph (Fin 3))) := by
  have hconn : ∀ v : Fin 3, (supportGraph (⊥ : SimpleGraph (Fin 3)) v).Connected := fun v ↦ by
    obtain ⟨e⟩ := supportGraph_bot_fin3_equiv_top_fin2 v
    refine e.symm.connected_iff.mp ⟨fun a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · exact SimpleGraph.Adj.reachable hab
  have hcnt : ∀ v : Fin 3, supportGraphComponentCount (⊥ : SimpleGraph (Fin 3)) v = 1 :=
    fun v ↦ (supportGraphComponentCount_eq_one_iff _ v).mpr (hconn v)
  have hedge_unique : ∀ v : Fin 3,
      ∃! ed : (supportGraph (⊥ : SimpleGraph (Fin 3)) v).edgeSet, True := fun v ↦ by
    obtain ⟨e⟩ := supportGraph_bot_fin3_equiv_top_fin2 v
    let ed0 : (supportGraph (⊥ : SimpleGraph (Fin 3)) v).edgeSet :=
      ⟨s(e.symm 0, e.symm 1),
        (supportGraph (⊥ : SimpleGraph (Fin 3)) v).mem_edgeSet.mpr
          (e.symm.map_adj_iff.mpr (by decide))⟩
    refine ⟨ed0, trivial, fun ed _ ↦ Subtype.ext ?_⟩
    rcases ed with ⟨ed, hed⟩
    induction ed using Sym2.ind with
    | _ A B =>
      have hadj : (⊤ : SimpleGraph (Fin 2)).Adj (e A) (e B) := e.map_adj_iff.mpr hed
      have h01 : s(e A, e B) = s((0 : Fin 2), (1 : Fin 2)) := by
        have ha : e A = 0 ∨ e A = 1 := by omega
        have hb : e B = 0 ∨ e B = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hadj
        · simp [ha, hb]
        · simp [ha, hb, Sym2.eq_swap]
        · exact absurd (ha.trans hb.symm) hadj
      have h' := congrArg (Sym2.map e.symm) h01
      simpa [ed0] using h'
  choose ed0 _ hed0_uniq using hedge_unique
  have hno_adj : ∀ x y : DayWadeVertex (⊥ : SimpleGraph (Fin 3)),
      ¬ (dayWadeGraph (⊥ : SimpleGraph (Fin 3))).Adj x y := by
    rintro (⟨v, ev⟩ | ⟨v, iv⟩) (⟨w, fw⟩ | ⟨w, jw⟩) hadj
    · rcases hadj with ⟨hne, hno⟩
      have hvw : v ≠ w := by
        rintro rfl
        have := (hed0_uniq v ev trivial).trans (hed0_uniq v fw trivial).symm
        exact hne (congrArg _ this)
      obtain ⟨z, hzv, hzw⟩ : ∃ z : Fin 3, z ≠ v ∧ z ≠ w := by
        fin_cases v <;> fin_cases w <;>
          first | exact absurd rfl hvw | exact ⟨0, by decide⟩ |
            exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      have hz_v : z ∉ closedStar (⊥ : SimpleGraph (Fin 3)) v := by rwa [closedStar_bot]
      have hz_w : z ∉ closedStar (⊥ : SimpleGraph (Fin 3)) w := by rwa [closedStar_bot]
      have hw_v : w ∉ closedStar (⊥ : SimpleGraph (Fin 3)) v := by
        rw [closedStar_bot]; exact hvw.symm
      have hv_w : v ∉ closedStar (⊥ : SimpleGraph (Fin 3)) w := by rwa [closedStar_bot]
      let Lv := deletedStarComponent (⊥ : SimpleGraph (Fin 3)) v hz_v
      let Lw := deletedStarComponent (⊥ : SimpleGraph (Fin 3)) w hz_w
      have hL_eq : deletedStarComponentSet (⊥ : SimpleGraph (Fin 3)) v Lv =
          deletedStarComponentSet (⊥ : SimpleGraph (Fin 3)) w Lw := by
        rw [deletedStarComponentSet_bot_eq_singleton v hz_v,
          deletedStarComponentSet_bot_eq_singleton w hz_w]
      have hsil : IsSILPair (⊥ : SimpleGraph (Fin 3)) v w :=
        isSILPair_iff_exists_common_deletedStarComponentSet.mpr
          ⟨hvw, id, Lv, Lw, hL_eq⟩
      have hwz : deletedStarComponent (⊥ : SimpleGraph (Fin 3)) v hw_v ≠ Lv := fun h ↦ by
        have := congrArg (deletedStarComponentSet (⊥ : SimpleGraph (Fin 3)) v) h
        rw [deletedStarComponentSet_bot_eq_singleton v hw_v,
          deletedStarComponentSet_bot_eq_singleton v hz_v, Set.singleton_eq_singleton_iff] at this
        exact hzw this.symm
      have hvz : deletedStarComponent (⊥ : SimpleGraph (Fin 3)) w hv_w ≠ Lw := fun h ↦ by
        have := congrArg (deletedStarComponentSet (⊥ : SimpleGraph (Fin 3)) w) h
        rw [deletedStarComponentSet_bot_eq_singleton w hv_w,
          deletedStarComponentSet_bot_eq_singleton w hz_w, Set.singleton_eq_singleton_iff] at this
        exact hzv this.symm
      let ev' : (supportGraph (⊥ : SimpleGraph (Fin 3)) v).edgeSet :=
        ⟨s(deletedStarComponent _ v hw_v, Lv),
          (supportGraph _ v).mem_edgeSet.mpr ((supportGraph_bot_adj v).mpr hwz)⟩
      let fw' : (supportGraph (⊥ : SimpleGraph (Fin 3)) w).edgeSet :=
        ⟨s(deletedStarComponent _ w hv_w, Lw),
          (supportGraph _ w).mem_edgeSet.mpr ((supportGraph_bot_adj w).mpr hvz)⟩
      have hev : ev = ev' := (hed0_uniq v ev trivial).trans (hed0_uniq v ev' trivial).symm
      have hfw : fw = fw' := (hed0_uniq w fw trivial).trans (hed0_uniq w fw' trivial).symm
      exact hno ⟨hvw, id, hsil, Lv, Lw, hL_eq, congrArg Subtype.val hev,
        congrArg Subtype.val hfw⟩
    · rw [hcnt] at jw; exact Fin.elim0 jw
    · rw [hcnt] at iv; exact Fin.elim0 iv
    · rw [hcnt] at iv; exact Fin.elim0 iv
  refine ⟨⟨{ toFun := fun | .typeI v _ => v | .typeII v i => Fin.elim0 (by rw [hcnt] at i; exact i)
             invFun := fun v ↦ .typeI v (ed0 v)
             left_inv := fun
               | .typeI v e => by
                 dsimp; congr 1
                 exact (hed0_uniq v (ed0 v) trivial).trans (hed0_uniq v e trivial).symm
               | .typeII v i => Fin.elim0 (by rw [hcnt] at i; exact i)
             right_inv := fun _ ↦ rfl }, fun {x y} ↦ ?_⟩⟩
  simp [hno_adj x y]

/-- For the 4-vertex edgeless graph `⊥ : SimpleGraph (Fin 4)`, every support graph is isomorphic
to `K₃ = (⊤ : SimpleGraph (Fin 3))`. -/
theorem supportGraph_bot_fin4_equiv_top_fin3 (v : Fin 4) :
    Nonempty (supportGraph (⊥ : SimpleGraph (Fin 4)) v ≃g (⊤ : SimpleGraph (Fin 3))) := by
  have hcard : Fintype.card {u : Fin 4 // u ≠ v} = 3 := by fin_cases v <;> decide
  let e : {u : Fin 4 // u ≠ v} ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  exact ⟨(supportGraphBotEquivTopNe v).trans
    { toEquiv := e, map_rel_iff' := by simp [top_adj] }⟩

/-- Every support graph of `⊥ : SimpleGraph (Fin 4)` contains a 3-cycle and is not acyclic. -/
theorem not_isAcyclic_supportGraph_bot_fin4 (v : Fin 4) :
    ¬ (supportGraph (⊥ : SimpleGraph (Fin 4)) v).IsAcyclic := by
  obtain ⟨e⟩ := supportGraph_bot_fin4_equiv_top_fin3 v
  rw [e.isAcyclic_iff]
  intro hacyc
  let p : (⊤ : SimpleGraph (Fin 3)).Walk 1 0 :=
    Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) Walk.nil)
  let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1) p
  have hp : p.IsPath := by rw [Walk.isPath_def]; decide
  have hed : s((0 : Fin 3), (1 : Fin 3)) ∉ p.edges := by decide
  exact hacyc c ((p.cons_isCycle_iff _).mpr ⟨hp, hed⟩)

end Benchmarks

end RightAngledArtinGroup

end SimpleGraph

end
