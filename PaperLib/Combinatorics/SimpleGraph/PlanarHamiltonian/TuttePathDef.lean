module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarReduce
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarSplice
public import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Tutte Paths, Component Attachments, and Deduction of Tutte's Theorem

This module introduces the component-attachment and Tutte-path API needed to prove Thomassen's
circuit-graph Tutte-path theorem and deduce Tutte's 1956 planar Hamiltonian theorem:

* `PaperLib.PlanarHamiltonian.compOf` and `PaperLib.PlanarHamiltonian.attachOf`: connected
  components of `G - S` via walks avoiding `S` and their attachment sets in `S`, together with
  induced-subgraph and `addEdge` invariance lemmas.
* `PaperLib.PlanarHamiltonian.IsTuttePath`: a simple path `p` relative to an outer cycle `C` whose
  complement components each have at most `3` attachments in `p`, and at most `2` whenever they
  intersect `C`.
* Base cases and symmetries (`IsTuttePath.reverse`, `IsTuttePath.of_edge`,
  `exists_tuttePath_of_card_three`).
* Top-level deduction `isHamiltonian_of_isVertexConnected_four_of_circuitTuttePath`: any finite
  `4`-vertex-connected topologically planar graph is Hamiltonian once every circuit graph admits
  Tutte paths through any prescribed outer edge between any two distinct outer vertices.
-/

@[expose] public section

namespace PaperLib.PlanarHamiltonian

open ChenYuPlanar SimpleGraph Set

/-! ### 1. Components Outside a Vertex Set and Attachment Sets -/

section CompAndAttach

variable {V : Type*}

/-- Support membership transfer from an induced walk back to the ambient walk. -/
lemma val_mem_support_of_induce {G : SimpleGraph V} {D : Set V} {a b : V}
    {w : G.Walk a b} {hw : ∀ z ∈ w.support, z ∈ D} {u : D}
    (hu : u ∈ (w.induce D hw).support) : u.1 ∈ w.support := by
  induction w with
  | nil =>
    simp only [Walk.induce_nil, Walk.support_nil, List.mem_singleton] at hu ⊢
    exact congrArg Subtype.val hu
  | cons _ _ ih =>
    simp only [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (ih hu')

/-- Support membership transfer from a mapped induced walk. -/
lemma mem_support_map_induce {G : SimpleGraph V} {D : Set V} {a b : D}
    (w : (G.induce D).Walk a b) {z : V}
    (hz : z ∈ (w.map (Embedding.induce D).toHom).support) :
    ∃ x ∈ w.support, x.1 = z := by
  rw [Walk.support_map, List.mem_map] at hz
  exact hz

/-- Upper bound `({a, b} : Set V).ncard ≤ 2`. -/
lemma ncard_pair_le_two (a b : V) : ({a, b} : Set V).ncard ≤ 2 :=
  (Set.ncard_insert_le a ({b} : Set V)).trans (by rw [Set.ncard_singleton])

/-- The set of vertices reachable from `w` in `G` by a walk avoiding every vertex of `S`.
When `w ∉ S`, this is the vertex set of the connected component of `G - S` containing `w`;
when `w ∈ S`, it is empty. -/
def compOf (G : SimpleGraph V) (S : Set V) (w : V) : Set V :=
  {y : V | ∃ q : G.Walk w y, ∀ z ∈ q.support, z ∉ S}

/-- The set of vertices in `S` adjacent in `G` to at least one vertex in `compOf G S w`. -/
def attachOf (G : SimpleGraph V) (S : Set V) (w : V) : Set V :=
  {z ∈ S | ∃ y ∈ compOf G S w, G.Adj z y}

lemma mem_compOf_iff {G : SimpleGraph V} {S : Set V} {w y : V} :
    y ∈ compOf G S w ↔ ∃ q : G.Walk w y, ∀ z ∈ q.support, z ∉ S := Iff.rfl

lemma mem_attachOf_iff {G : SimpleGraph V} {S : Set V} {w z : V} :
    z ∈ attachOf G S w ↔ z ∈ S ∧ ∃ y ∈ compOf G S w, G.Adj z y := Iff.rfl

lemma notMem_of_mem_compOf {G : SimpleGraph V} {S : Set V} {w y : V}
    (hy : y ∈ compOf G S w) : w ∉ S ∧ y ∉ S := by
  obtain ⟨q, hq⟩ := hy
  exact ⟨hq w q.start_mem_support, hq y q.end_mem_support⟩

lemma self_mem_compOf {G : SimpleGraph V} {S : Set V} {w : V} (hw : w ∉ S) :
    w ∈ compOf G S w :=
  ⟨Walk.nil, fun z hz ↦ by
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hw⟩

lemma mem_compOf_symm {G : SimpleGraph V} {S : Set V} {w y : V}
    (hy : y ∈ compOf G S w) : w ∈ compOf G S y := by
  obtain ⟨q, hq⟩ := hy
  exact ⟨q.reverse, fun z hz ↦ hq z (by simpa [Walk.support_reverse] using hz)⟩

lemma mem_compOf_trans {G : SimpleGraph V} {S : Set V} {w y u : V}
    (hy : y ∈ compOf G S w) (hu : u ∈ compOf G S y) : u ∈ compOf G S w := by
  obtain ⟨q1, hq1⟩ := hy
  obtain ⟨q2, hq2⟩ := hu
  refine ⟨q1.append q2, fun z hz ↦ ?_⟩
  rcases (Walk.mem_support_append_iff q1 q2).mp hz with h1 | h2
  · exact hq1 z h1
  · exact hq2 z h2

lemma compOf_eq_of_mem {G : SimpleGraph V} {S : Set V} {w y : V}
    (hy : y ∈ compOf G S w) : compOf G S y = compOf G S w :=
  Set.ext fun _ ↦
    ⟨fun hu ↦ mem_compOf_trans hy hu, fun hu ↦ mem_compOf_trans (mem_compOf_symm hy) hu⟩

lemma attachOf_eq_of_mem_compOf {G : SimpleGraph V} {S : Set V} {w y : V}
    (hy : y ∈ compOf G S w) : attachOf G S y = attachOf G S w := by
  simp only [attachOf, compOf_eq_of_mem hy]

lemma mem_compOf_of_adj {G : SimpleGraph V} {S : Set V} {w y u : V}
    (hy : y ∈ compOf G S w) (hAdj : G.Adj y u) (hu : u ∉ S) : u ∈ compOf G S w := by
  obtain ⟨q, hq⟩ := hy
  refine ⟨q.concat hAdj, fun z hz ↦ ?_⟩
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with h1 | rfl
  · exact hq z h1
  · exact hu

lemma attachOf_subset {G : SimpleGraph V} {S : Set V} {w : V} :
    attachOf G S w ⊆ S := fun _ hz ↦ hz.1

lemma compOf_eq_empty_of_mem {G : SimpleGraph V} {S : Set V} {w : V} (hw : w ∈ S) :
    compOf G S w = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hy ↦ (notMem_of_mem_compOf hy).1 hw

lemma attachOf_eq_empty_of_mem {G : SimpleGraph V} {S : Set V} {w : V} (hw : w ∈ S) :
    attachOf G S w = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, hy, _⟩ ↦ (notMem_of_mem_compOf hy).1 hw

/-- Any walk starting outside `S` and ending inside `S` must pass through `attachOf G S w`. -/
lemma exists_mem_attachOf_of_walk {G : SimpleGraph V} {S : Set V} {w z : V}
    (hw : w ∉ S) (hz : z ∈ S) (q : G.Walk w z) :
    ∃ a ∈ attachOf G S w, a ∈ q.support := by
  classical
  induction q with
  | nil => exact (hw hz).elim
  | @cons u v t huv q' ih =>
    by_cases hv : v ∈ S
    · exact ⟨v, ⟨hv, u, self_mem_compOf hw, huv.symm⟩, by simp⟩
    · obtain ⟨a, ⟨haS, y, hy, hay⟩, haq'⟩ := ih hv hz
      refine ⟨a, ⟨haS, y, ?_, hay⟩, List.mem_cons_of_mem u haq'⟩
      exact mem_compOf_trans (mem_compOf_of_adj (self_mem_compOf hw) huv hv) hy

lemma compOf_addEdge_eq {G : SimpleGraph V} {S : Set V} {x y w : V}
    (hx : x ∈ S) (hy : y ∈ S) :
    compOf (addEdge G x y) S w = compOf G S w := by
  ext u
  constructor
  · rintro ⟨q, hq⟩
    have hG : ∀ {a b : V} (r : (addEdge G x y).Walk a b),
        (∀ z ∈ r.support, z ∉ S) → ∃ r' : G.Walk a b, ∀ z ∈ r'.support, z ∉ S := by
      intro a b r hr
      induction r with
      | nil => exact ⟨Walk.nil, hr⟩
      | @cons a1 a2 b0 h12 r' ih =>
        have ha1 : a1 ∉ S := hr a1 (by simp)
        have hG12 : G.Adj a1 a2 := by
          rcases addEdge_adj.mp h12 with h | ⟨heq, -⟩
          · exact h
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (ha1 hx).elim
            · exact (ha1 hy).elim
        obtain ⟨r0, hr0⟩ := ih (fun z hz ↦ hr z (List.mem_cons_of_mem a1 hz))
        exact ⟨Walk.cons hG12 r0, fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha1
          · exact hr0 z hz'⟩
    exact hG q hq
  · rintro ⟨q, hq⟩
    refine ⟨q.map (SimpleGraph.Hom.ofLE (le_addEdge G x y)), fun z hz ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact hq t ht

lemma attachOf_addEdge_eq {G : SimpleGraph V} {S : Set V} {x y w : V}
    (hx : x ∈ S) (hy : y ∈ S) :
    attachOf (addEdge G x y) S w = attachOf G S w := by
  ext z
  simp only [mem_attachOf_iff, compOf_addEdge_eq hx hy]
  constructor
  · rintro ⟨hzS, u, hu, hzu⟩
    refine ⟨hzS, u, hu, ?_⟩
    rcases addEdge_adj.mp hzu with h | ⟨heq, -⟩
    · exact h
    · have hu_not : u ∉ S := (notMem_of_mem_compOf hu).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hu_not hy).elim
      · exact (hu_not hx).elim
  · rintro ⟨hzS, u, hu, hzu⟩
    exact ⟨hzS, u, hu, le_addEdge G x y hzu⟩

lemma compOf_induce_image_subset {G : SimpleGraph V} {D S : Set V} {w : D} :
    Subtype.val '' compOf (G.induce D) (Subtype.val ⁻¹' S) w ⊆ compOf G S w.1 := by
  rintro _ ⟨u, ⟨q, hq⟩, rfl⟩
  refine ⟨q.map (Embedding.induce D).toHom, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_support_map_induce q hz
  exact hq t ht

lemma compOf_subset_of_closed {G : SimpleGraph V} {D S : Set V} {w : V} (hwD : w ∈ D)
    (hclosed : ∀ u ∈ D, u ∉ S → ∀ v : V, v ∉ S → G.Adj u v → v ∈ D) :
    compOf G S w ⊆ D := by
  rintro y ⟨q, hq⟩
  induction q with
  | nil => exact hwD
  | @cons a b c hab q' ih =>
    have ha : a ∉ S := hq a (by simp)
    have hb : b ∉ S := hq b (by simp)
    have hbD : b ∈ D := hclosed a hwD ha b hb hab
    exact ih hbD (fun z hz ↦ hq z (List.mem_cons_of_mem a hz))

lemma compOf_induce_image_eq {G : SimpleGraph V} {D S : Set V} {w : D}
    (hclosed : ∀ u ∈ D, u ∉ S → ∀ v : V, v ∉ S → G.Adj u v → v ∈ D) :
    Subtype.val '' compOf (G.induce D) (Subtype.val ⁻¹' S) w = compOf G S w.1 := by
  refine Set.Subset.antisymm compOf_induce_image_subset fun y hy ↦ ?_
  have hyD : y ∈ D := compOf_subset_of_closed w.2 hclosed hy
  obtain ⟨q, hq⟩ := hy
  have hqD : ∀ z ∈ q.support, z ∈ D := by
    intro z hz
    have hreach : z ∈ compOf G S w.1 := by
      classical
      refine ⟨q.takeUntil z hz, fun t ht ↦ hq t (q.support_takeUntil_subset_support hz ht)⟩
    exact compOf_subset_of_closed w.2 hclosed hreach
  refine ⟨⟨y, hyD⟩, ⟨q.induce D hqD, fun t ht ↦ ?_⟩, rfl⟩
  exact hq t.1 (val_mem_support_of_induce ht)

lemma attachOf_induce_image_eq {G : SimpleGraph V} {D S : Set V} {w : D}
    (hclosed : ∀ u ∈ D, u ∉ S → ∀ v : V, G.Adj u v → v ∈ D) :
    Subtype.val '' attachOf (G.induce D) (Subtype.val ⁻¹' S) w = attachOf G S w.1 := by
  have hclosed' : ∀ u ∈ D, u ∉ S → ∀ v : V, v ∉ S → G.Adj u v → v ∈ D :=
    fun u hu huS v _ huv ↦ hclosed u hu huS v huv
  ext z
  constructor
  · rintro ⟨a, ⟨haS, u, hu, hau⟩, rfl⟩
    exact ⟨haS, u.1, compOf_induce_image_subset ⟨u, hu, rfl⟩, hau⟩
  · rintro ⟨hzS, y, hy, hzy⟩
    have hy_not : y ∉ S := (notMem_of_mem_compOf hy).2
    have hyD : y ∈ D := compOf_subset_of_closed w.2 hclosed' hy
    have hzD : z ∈ D := hclosed y hyD hy_not z hzy.symm
    have hy' : (⟨y, hyD⟩ : D) ∈ compOf (G.induce D) (Subtype.val ⁻¹' S) w := by
      have hmem : y ∈ Subtype.val '' compOf (G.induce D) (Subtype.val ⁻¹' S) w := by
        rw [compOf_induce_image_eq hclosed']; exact hy
      obtain ⟨u, hu, huy⟩ := hmem
      have hu_eq : u = ⟨y, hyD⟩ := Subtype.ext huy
      exact hu_eq ▸ hu
    exact ⟨⟨z, hzD⟩, ⟨hzS, ⟨y, hyD⟩, hy', hzy⟩, rfl⟩

lemma ncard_attachOf_eq_induce {G : SimpleGraph V} {D S : Set V} {w : D}
    (hclosed : ∀ u ∈ D, u ∉ S → ∀ v : V, G.Adj u v → v ∈ D) :
    (attachOf G S w.1).ncard =
      (attachOf (G.induce D) (Subtype.val ⁻¹' S) w).ncard := by
  rw [← attachOf_induce_image_eq hclosed,
    Set.ncard_image_of_injective _ Subtype.val_injective]

end CompAndAttach

/-! ### 2. Tutte Paths, Symmetries, and Base Cases -/

section TuttePath

variable {V : Type*}

/-- A `C`-Tutte path in `G` is a simple path `p` such that every connected component of
`G - V(p)` has at most `3` attachments in `V(p)`, and at most `2` attachments if it contains a
vertex of the outer cycle `C`. -/
structure IsTuttePath (G : SimpleGraph V) (C : List V) {u v : V} (p : G.Walk u v) : Prop where
  isPath : p.IsPath
  attach_le_three : ∀ w : V, w ∉ p.support → (attachOf G {z | z ∈ p.support} w).ncard ≤ 3
  attach_le_two_of_mem_cycle : ∀ x ∈ C, x ∉ p.support →
    (attachOf G {z | z ∈ p.support} x).ncard ≤ 2

lemma IsTuttePath.attach_le_two_of_hit_cycle {G : SimpleGraph V} {C : List V} {u v : V}
    {p : G.Walk u v} (hp : IsTuttePath G C p) {w x : V}
    (hx : x ∈ compOf G {z | z ∈ p.support} w) (hxC : x ∈ C) :
    (attachOf G {z | z ∈ p.support} w).ncard ≤ 2 := by
  rw [← attachOf_eq_of_mem_compOf hx]
  exact hp.attach_le_two_of_mem_cycle x hxC (notMem_of_mem_compOf hx).2

lemma IsTuttePath.copy {G : SimpleGraph V} {C : List V} {u v u' v' : V}
    {p : G.Walk u v} (hp : IsTuttePath G C p) (hu : u = u') (hv : v = v') :
    IsTuttePath G C (p.copy hu hv) where
  isPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hp.isPath.support_nodup
  attach_le_three w hw := by
    simp only [Walk.support_copy] at hw ⊢
    exact hp.attach_le_three w hw
  attach_le_two_of_mem_cycle x hxC hx := by
    simp only [Walk.support_copy] at hx ⊢
    exact hp.attach_le_two_of_mem_cycle x hxC hx

lemma IsTuttePath.reverse {G : SimpleGraph V} {C : List V} {u v : V}
    {p : G.Walk u v} (hp : IsTuttePath G C p) : IsTuttePath G C p.reverse := by
  have hset : {z : V | z ∈ p.reverse.support} = {z : V | z ∈ p.support} := by
    ext z; simp [Walk.support_reverse]
  refine ⟨hp.isPath.reverse, fun w hw ↦ ?_, fun x hxC hx ↦ ?_⟩
  · rw [hset]; exact hp.attach_le_three w (by simpa [Walk.support_reverse] using hw)
  · rw [hset]; exact hp.attach_le_two_of_mem_cycle x hxC (by simpa [Walk.support_reverse] using hx)

lemma IsTuttePath.of_cycle_mem_iff {G : SimpleGraph V} {C C' : List V} {u v : V}
    {p : G.Walk u v} (hp : IsTuttePath G C p) (hiff : ∀ x, x ∈ C' → x ∈ C) :
    IsTuttePath G C' p where
  isPath := hp.isPath
  attach_le_three := hp.attach_le_three
  attach_le_two_of_mem_cycle x hxC' hx := hp.attach_le_two_of_mem_cycle x (hiff x hxC') hx

lemma IsTuttePath.of_edge {G : SimpleGraph V} (C : List V) {u v : V} (huv : G.Adj u v) :
    IsTuttePath G C (Walk.cons huv Walk.nil) := by
  have hsub : {z : V | z ∈ (Walk.cons huv Walk.nil).support} = ({u, v} : Set V) := by
    ext z; simp
  have hle2 : ∀ w : V, (attachOf G {z | z ∈ (Walk.cons huv Walk.nil).support} w).ncard ≤ 2 := by
    intro w
    calc (attachOf G {z | z ∈ (Walk.cons huv Walk.nil).support} w).ncard
        ≤ ({u, v} : Set V).ncard := by
          rw [← hsub]; exact Set.ncard_le_ncard attachOf_subset (hsub ▸ Set.toFinite _)
      _ ≤ 2 := ncard_pair_le_two u v
  refine ⟨by rw [Walk.isPath_def]; simp [huv.ne], fun w _ ↦ (hle2 w).trans (by omega),
    fun x _ _ ↦ hle2 x⟩

/-- Base case `Nat.card V = 3`: in a `3`-vertex graph with outer `3`-cycle `C`, between any two
distinct vertices `v, u ∈ C` and any outer edge `e ∈ cycleEdgeSet C`, there is a `C`-Tutte path
containing `e`. -/
theorem exists_tuttePath_of_card_three [Finite V] {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) (hcard : Nat.card V = 3)
    {v u : V} (hv : v ∈ C) (hu : u ∈ C) (hvu : v ≠ u)
    {e : Sym2 V} (he : e ∈ cycleEdgeSet C) :
    ∃ p : G.Walk v u, IsTuttePath G C p ∧ e ∈ p.edges := by
  by_cases he_vu : e = s(v, u)
  · have hadj : G.Adj v u := hC.adj_of_mem_cycleEdgeSet (he_vu ▸ he)
    exact ⟨Walk.cons hadj Walk.nil, IsTuttePath.of_edge C hadj, by simp [he_vu]⟩
  · have hClen : C.length = 3 := by
      have hle : C.length ≤ Nat.card V := by
        classical
        have h1 : C.toFinset.card ≤ (Set.univ : Set V).ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        rw [List.toFinset_card_of_nodup hC.1, Set.ncard_univ] at h1
        exact h1
      have h3 : 3 ≤ C.length := hC.2.1
      omega
    have hall : ∀ x : V, x ∈ C := by
      intro x
      classical
      have hsub : (C.toFinset : Set V) = Set.univ := by
        refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
        rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hC.1, Set.ncard_univ, hClen, hcard]
      have hx : x ∈ (C.toFinset : Set V) := hsub ▸ Set.mem_univ x
      exact List.mem_toFinset.mp hx
    obtain ⟨w, hwC, hwv, hwu⟩ : ∃ w ∈ C, w ≠ v ∧ w ≠ u := by
      by_contra hnone
      push Not at hnone
      have hle2 : C.length ≤ 2 := by
        classical
        have hsub : C.toFinset ⊆ ({v, u} : Finset V) := fun x hx ↦ by
          by_cases hxv : x = v
          · simp [hxv]
          · simp [hnone x (List.mem_toFinset.mp hx) hxv]
        have h1 := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hC.1] at h1
        exact h1.trans (Finset.card_le_two)
      omega
    have hC_eq_set : ∀ x : V, x = v ∨ x = w ∨ x = u := by
      intro x
      by_contra hnot
      push Not at hnot
      have h4 : 4 ≤ Nat.card V := by
        classical
        have h1 : ({x, v, w, u} : Finset V).card ≤ (Set.univ : Set V).ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        rw [Set.ncard_univ] at h1
        have hcard4 : ({x, v, w, u} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2.1, hnot.2.2]),
            Finset.card_insert_of_notMem (by simp [hwv.symm, hvu]),
            Finset.card_insert_of_notMem (by simp [hwu]), Finset.card_singleton]
        omega
      omega
    have hadj_all : ∀ a b : V, a ≠ b → G.Adj a b := by
      intro a b hab
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall a)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall b)
      have hij : i ≠ j := fun hEq ↦ hab (by subst hEq; rfl)
      have hmod_adj : ∀ k (hk : k < 3), G.Adj (C[k]'(by omega)) (C[(k + 1) % 3]'(by omega)) :=
        fun k hk ↦ by simpa only [hClen] using hC.2.2 k (by omega)
      have h01 := hmod_adj 0 (by omega)
      have h12 := hmod_adj 1 (by omega)
      have h20 := hmod_adj 2 (by omega)
      simp only [Nat.mod_eq_of_lt (by omega : 1 < 3), Nat.mod_eq_of_lt (by omega : 2 < 3),
        Nat.mod_self] at h01 h12 h20
      have hi3 : i < 3 := by omega
      have hj3 : j < 3 := by omega
      interval_cases i <;> interval_cases j
      · exact (hij rfl).elim
      · exact h01
      · exact h20.symm
      · exact h01.symm
      · exact (hij rfl).elim
      · exact h12
      · exact h20
      · exact h12.symm
      · exact (hij rfl).elim
    let p : G.Walk v u := Walk.cons (hadj_all v w hwv.symm) (Walk.cons (hadj_all w u hwu) Walk.nil)
    have hp_supp : ∀ x : V, x ∈ p.support := fun x ↦ by
      rcases hC_eq_set x with rfl | rfl | rfl <;> simp [p]
    have hp_tutte : IsTuttePath G C p :=
      ⟨by rw [Walk.isPath_def]; simp [p, hwv.symm, hvu, hwu],
       fun x hx ↦ (hx (hp_supp x)).elim,
       fun x _ hx ↦ (hx (hp_supp x)).elim⟩
    have he_mem : e ∈ p.edges := by
      obtain ⟨i, hi, rfl⟩ := he
      set a := C[i]'hi
      set b := C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))
      have hab : a ≠ b := (hC.2.2 i hi).ne
      rcases hC_eq_set a with ha | ha | ha <;> rcases hC_eq_set b with hb | hb | hb
      · exact (hab (ha.trans hb.symm)).elim
      · simp [p, ha, hb]
      · exact (he_vu (by rw [ha, hb])).elim
      · simp [p, ha, hb, Sym2.eq_swap]
      · exact (hab (ha.trans hb.symm)).elim
      · simp [p, ha, hb]
      · exact (he_vu (by rw [ha, hb, Sym2.eq_swap])).elim
      · simp [p, ha, hb, Sym2.eq_swap]
      · exact (hab (ha.trans hb.symm)).elim
    exact ⟨p, hp_tutte, he_mem⟩

end TuttePath

/-! ### 3. From Circuit-Graph Tutte Paths to Tutte's Planar Hamiltonian Theorem -/

section TutteToHamiltonian

universe u

/-- Every vertex in a `k`-vertex-connected finite graph has at least `k` neighbors. -/
lemma le_ncard_neighborSet_of_isVertexConnected {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (x : V) : k ≤ (G.neighborSet x).ncard := by
  by_contra hlt
  push Not at hlt
  have hcard : k + 1 ≤ Nat.card V := hk.add_one_le_natCard
  have hnot_univ : insert x (G.neighborSet x) ≠ (Set.univ : Set V) := by
    intro hEq
    have hle : (Set.univ : Set V).ncard ≤ (G.neighborSet x).ncard + 1 := by
      rw [← hEq]; exact Set.ncard_insert_le x (G.neighborSet x)
    rw [Set.ncard_univ] at hle
    omega
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ insert x (G.neighborSet x) := by
    by_contra hall
    push Not at hall
    exact hnot_univ (Set.eq_univ_iff_forall.mpr hall)
  have hzx : z ≠ x := fun h ↦ hz (Or.inl h)
  have hzn : z ∉ G.neighborSet x := fun h ↦ hz (Or.inr h)
  have hS_lt : (G.neighborSet x).encard < k := by
    rw [← (Set.toFinite _).cast_ncard_eq]
    exact_mod_cast hlt
  have hreach := (isVertexConnected_iff.mp hk).2 hS_lt
    ⟨x, fun h ↦ h.ne rfl⟩ ⟨z, hzn⟩
  obtain ⟨q⟩ := hreach
  cases q with
  | nil => exact hzx rfl
  | @cons _ y _ hxy _ =>
    exact y.2 hxy

/-- In a `4`-vertex-connected topologically planar graph, every vertex has two distinct
non-adjacent neighbors (since `K_5` is not topologically planar). -/
lemma exists_nonadj_neighbors_of_isVertexConnected_four {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) (hpl : G.IsTopologicallyPlanar) (x : V) :
    ∃ v u : V, G.Adj x v ∧ G.Adj x u ∧ v ≠ u ∧ ¬ G.Adj v u := by
  classical
  have hdeg : 4 ≤ (G.neighborSet x).ncard := le_ncard_neighborSet_of_isVertexConnected h4 x
  by_contra hnone
  push Not at hnone
  let S : Finset V := (Set.toFinite (G.neighborSet x)).toFinset
  have hScard : 4 ≤ S.card := by
    simpa only [S, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset] using hdeg
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let fFun : Fin 5 → V := fun i ↦
    if h : i.val < 4 then (e ⟨i.val, h⟩).1 else x
  have hf_mem : ∀ (i : Fin 5) (hi : i.val < 4), G.Adj x (fFun i) := fun i hi ↦ by
    simp only [fFun, hi, ↓reduceDIte]
    have hmem : (e ⟨i.val, hi⟩).1 ∈ S := hTS (e ⟨i.val, hi⟩).2
    have hmem' : (e ⟨i.val, hi⟩).1 ∈ G.neighborSet x := by
      simpa only [S, Set.Finite.mem_toFinset] using hmem
    exact hmem'
  have hf_inj : Function.Injective fFun := by
    intro i j hEq
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp only [fFun, hi, hj, ↓reduceDIte] at hEq
      have h1 : (⟨i.val, hi⟩ : Fin 4) = ⟨j.val, hj⟩ := e.injective (Subtype.ext hEq)
      exact Fin.ext (congrArg (fun k : Fin 4 ↦ k.val) h1)
    · simp only [fFun, hi, hj, ↓reduceDIte] at hEq
      have hadj := hf_mem i hi
      simp only [fFun, hi, ↓reduceDIte] at hadj
      exact (hadj.ne hEq.symm).elim
    · simp only [fFun, hi, hj, ↓reduceDIte] at hEq
      have hadj := hf_mem j hj
      simp only [fFun, hj, ↓reduceDIte] at hadj
      exact (hadj.ne hEq).elim
    · exact Fin.ext (by omega)
  let f : Copy (completeGraph (Fin 5)) G :=
    { toHom :=
        { toFun := fFun
          map_rel' := fun {i j} hij ↦ by
            by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
            · exact hnone (fFun i) (fFun j) (hf_mem i hi) (hf_mem j hj) (hf_inj.ne hij)
            · have hj4 : fFun j = x := by simp only [fFun, hj, ↓reduceDIte]
              rw [hj4]; exact (hf_mem i hi).symm
            · have hi4 : fFun i = x := by simp only [fFun, hi, ↓reduceDIte]
              rw [hi4]; exact hf_mem j hj
            · exact (hij (Fin.ext (by omega))).elim }
      injective' := hf_inj }
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hpl
  exact not_isTopologicallyPlanar_completeGraph_fin5 (hD.comap_copy f).isTopologicallyPlanar

/-- **Tutte's Hamiltonian Theorem from Circuit-Graph Tutte Paths**: assuming every finite circuit
graph admits a Tutte path through any prescribed outer edge between any two distinct outer
vertices, every finite `4`-vertex-connected topologically planar graph is Hamiltonian. -/
theorem isHamiltonian_of_isVertexConnected_four_of_circuitTuttePath
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (h4 : G.IsVertexConnected 4)
    (htutte : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν : W → ℂ}
      {γ : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν a) (ν b)} {C : List W},
      IsCircuitGraph H ν γ C → ∀ {v u : W}, v ∈ C → u ∈ C → v ≠ u →
      ∀ {e : Sym2 W}, e ∈ cycleEdgeSet C →
        ∃ p : H.Walk v u, IsTuttePath H C p ∧ e ∈ p.edges) :
    G.IsHamiltonian := by
  have h3 : G.IsVertexConnected 3 := h4.anti (by norm_num)
  obtain ⟨ν, γ, C, hCG⟩ := IsCircuitGraph.of_isVertexConnected_three h3 hpl
  have hC_pos : 0 < C.length := hCG.outer.cycle.length_pos
  let x : V := C[0]'hC_pos
  have hxC : x ∈ C := List.getElem_mem hC_pos
  obtain ⟨v, u, hxv, hxu, hvu, hnadj⟩ :=
    exists_nonadj_neighbors_of_isVertexConnected_four h4 hpl x
  let D : Set V := ({x}ᶜ : Set V)
  have hD3 : (G.induce D).IsVertexConnected 3 := h4.induce_compl_singleton x
  have hD2 : (G.induce D).IsVertexConnected 2 := hD3.anti (by norm_num)
  have hxD : x ∉ D := fun h ↦ h rfl
  have hreach : ∀ y : V, y ∉ D → ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∉ D := fun y hyD ↦ by
    have hyx : y = x := by simpa [D] using hyD
    subst hyx
    exact ⟨Walk.nil, fun z hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hxD⟩
  obtain ⟨C_D, hCD, -, -, -, hCD_adj⟩ :=
    hCG.of_outerDeleted_block hxC hxD hD2 hreach
  let v' : D := ⟨v, fun h ↦ hxv.ne (Set.mem_singleton_iff.mp h).symm⟩
  let u' : D := ⟨u, fun h ↦ hxu.ne (Set.mem_singleton_iff.mp h).symm⟩
  have hv'_C : v' ∈ C_D := hCD_adj v' x hxv.symm hxD
  have hu'_C : u' ∈ C_D := hCD_adj u' x hxu.symm hxD
  have hvu' : v' ≠ u' := fun hEq ↦ hvu (congrArg Subtype.val hEq)
  have hCD_len : 3 ≤ C_D.length := hCD.outer.cycle.2.1
  have he_mem : s(C_D[0]'(by omega), C_D[(0 + 1) % C_D.length]'(Nat.mod_lt _ (by omega))) ∈
      cycleEdgeSet C_D := ⟨0, by omega, rfl⟩
  obtain ⟨q, hq_tutte, -⟩ := htutte hCD hv'_C hu'_C hvu' he_mem
  let qG : G.Walk v u := q.map (Embedding.induce D).toHom
  have hqG_supp : qG.support = q.support.map Subtype.val := Walk.support_map _ q
  have hqG_path : qG.IsPath := by
    rw [Walk.isPath_def, hqG_supp]
    exact hq_tutte.isPath.support_nodup.map Subtype.val_injective
  have hx_not_qG : x ∉ qG.support := fun hm ↦ by
    obtain ⟨w, -, hwx⟩ := mem_support_map_induce q hm
    exact w.2 (Set.mem_singleton_iff.mpr hwx)
  have hqG_len : 2 ≤ qG.length := by
    cases hq0 : qG with
    | nil => exact (hvu rfl).elim
    | cons h1 q' =>
      cases q' with
      | nil => exact (hnadj h1).elim
      | cons _ _ => simp
  let c : G.Walk x x := Walk.cons hxv (qG.concat hxu.symm)
  have hc_tail_supp : c.support.tail = qG.support ++ [x] := by
    simp [c, Walk.support_cons, Walk.support_concat]
  have hc_supp : ∀ z : V, z ∈ c.support ↔ z = x ∨ z ∈ qG.support := fun z ↦ by
    simp only [c, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
    tauto
  have hc_cycle : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]
      simp only [c, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.nodup_cons,
        List.mem_append, List.mem_singleton, List.nodup_append]
      refine ⟨?_, hqG_path.edges_nodup, ⟨by simp, List.nodup_nil⟩, fun e he1 e' he2 hEq ↦ ?_⟩
      · rintro (heq | hEq)
        · exact hx_not_qG (qG.fst_mem_support_of_mem_edges heq)
        · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hxu.ne h1
          · exact hvu h2
      · subst hEq; subst he2
        exact hx_not_qG (qG.snd_mem_support_of_mem_edges he1)
    · simp [c]
    · rw [hc_tail_supp, List.nodup_append]
      refine ⟨hqG_path.support_nodup, List.nodup_singleton x, fun a ha b hb hEq ↦ ?_⟩
      rw [List.mem_singleton] at hb
      exact hx_not_qG (hb ▸ hEq ▸ ha)
  have hcover : ∀ w : V, w ∈ c.support := by
    intro w
    by_contra hw
    have hwx : w ≠ x := fun h ↦ hw ((hc_supp w).mpr (Or.inl h))
    let w' : D := ⟨w, fun h ↦ hwx (Set.mem_singleton_iff.mp h)⟩
    have hw'_not : w' ∉ q.support := fun hm ↦
      hw ((hc_supp w).mpr (Or.inr (by rw [hqG_supp, List.mem_map]; exact ⟨w', hm, rfl⟩)))
    have hpreD : Subtype.val ⁻¹' ({z : V | z ∈ c.support} : Set V) =
        {z : D | z ∈ q.support} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hc_supp, hqG_supp, List.mem_map]
      constructor
      · rintro (hEq | ⟨a, ha, hEq⟩)
        · exact (t.2 (Set.mem_singleton_iff.mpr hEq)).elim
        · exact (show t = a from Subtype.ext hEq.symm) ▸ ha
      · intro ht; exact Or.inr ⟨t, ht, rfl⟩
    have hcomp_eq : Subtype.val '' compOf (G.induce D) {z | z ∈ q.support} w' =
        compOf G {z | z ∈ c.support} w := by
      rw [← hpreD]
      exact compOf_induce_image_eq (D := D) (w := w') fun _ _ _ b hb _ ↦
        fun hbx ↦ hb ((hc_supp b).mpr (Or.inl (Set.mem_singleton_iff.mp hbx)))
    let A : Set V := attachOf G {z | z ∈ c.support} w
    have hA_sub_insert :
        A ⊆ insert x (Subtype.val '' attachOf (G.induce D) {z | z ∈ q.support} w') := by
      rintro z ⟨hzc, y, hy, hzy⟩
      by_cases hzx : z = x
      · exact Or.inl hzx
      · right
        have hzD : z ∈ D := fun h ↦ hzx (Set.mem_singleton_iff.mp h)
        have hz_q : (⟨z, hzD⟩ : D) ∈ q.support := by
          have h1 : (⟨z, hzD⟩ : D) ∈ Subtype.val ⁻¹' ({t : V | t ∈ c.support} : Set V) := hzc
          rwa [hpreD] at h1
        have hy_mem : y ∈ Subtype.val '' compOf (G.induce D) {z | z ∈ q.support} w' := by
          rw [hcomp_eq]; exact hy
        obtain ⟨y', hy', rfl⟩ := hy_mem
        exact ⟨⟨z, hzD⟩, ⟨hz_q, y', hy', hzy⟩, rfl⟩
    have hA_le3 : A.ncard ≤ 3 := by
      by_cases hxA : x ∈ A
      · obtain ⟨-, y, hy, hxy⟩ := hxA
        have hy_mem : y ∈ Subtype.val '' compOf (G.induce D) {z | z ∈ q.support} w' := by
          rw [hcomp_eq]; exact hy
        obtain ⟨y', hy', rfl⟩ := hy_mem
        have hy'_C : y' ∈ C_D := hCD_adj y' x hxy.symm hxD
        have hle2 : (attachOf (G.induce D) {z | z ∈ q.support} w').ncard ≤ 2 :=
          hq_tutte.attach_le_two_of_hit_cycle hy' hy'_C
        calc A.ncard
            ≤ (insert x (Subtype.val '' attachOf (G.induce D) {z | z ∈ q.support} w')).ncard :=
              Set.ncard_le_ncard hA_sub_insert (Set.toFinite _)
          _ ≤ (Subtype.val '' attachOf (G.induce D) {z | z ∈ q.support} w').ncard + 1 :=
              Set.ncard_insert_le _ _
          _ = (attachOf (G.induce D) {z | z ∈ q.support} w').ncard + 1 := by
              rw [Set.ncard_image_of_injective _ Subtype.val_injective]
          _ ≤ 3 := by omega
      · have hA_sub' : A ⊆ Subtype.val '' attachOf (G.induce D) {z | z ∈ q.support} w' :=
          fun z hz ↦ (hA_sub_insert hz).resolve_left (fun hEq ↦ hxA (hEq ▸ hz))
        calc A.ncard
            ≤ (Subtype.val '' attachOf (G.induce D) {z | z ∈ q.support} w').ncard :=
              Set.ncard_le_ncard hA_sub' (Set.toFinite _)
          _ = (attachOf (G.induce D) {z | z ∈ q.support} w').ncard :=
              Set.ncard_image_of_injective _ Subtype.val_injective
          _ ≤ 3 := hq_tutte.attach_le_three w' hw'_not
    have hc_ge4 : 4 ≤ ({z : V | z ∈ c.support} : Set V).ncard := by
      have hlen : 4 ≤ c.support.tail.length := by
        rw [hc_tail_supp, List.length_append, List.length_singleton, Walk.length_support]
        omega
      have hsub : (c.support.tail.toFinset : Set V) ⊆ {z : V | z ∈ c.support} := by
        intro z hz
        rw [Finset.mem_coe, List.mem_toFinset] at hz
        exact List.mem_of_mem_tail hz
      have hcard_tail : c.support.tail.toFinset.card = c.support.tail.length :=
        List.toFinset_card_of_nodup hc_cycle.support_nodup
      calc 4 ≤ c.support.tail.toFinset.card := by omega
        _ = (c.support.tail.toFinset : Set V).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ({z : V | z ∈ c.support} : Set V).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
    have hex_z0 : ∃ z₀ : V, z₀ ∈ c.support ∧ z₀ ∉ A := by
      by_contra hnone
      push Not at hnone
      have hle : ({z : V | z ∈ c.support} : Set V).ncard ≤ A.ncard :=
        Set.ncard_le_ncard hnone (Set.toFinite _)
      omega
    obtain ⟨z₀, hz₀c, hz₀A⟩ := hex_z0
    have hwA : w ∉ A := fun hm ↦ hw (attachOf_subset hm)
    have hA_lt4 : A.encard < 4 := by
      rw [← (Set.toFinite A).cast_ncard_eq]
      exact_mod_cast (show A.ncard < 4 by omega)
    obtain ⟨r⟩ := (isVertexConnected_iff.mp h4).2 hA_lt4 ⟨w, hwA⟩ ⟨z₀, hz₀A⟩
    let rG : G.Walk w z₀ := r.map (Embedding.induce Aᶜ).toHom
    obtain ⟨a, haA, har⟩ :=
      exists_mem_attachOf_of_walk (S := {z : V | z ∈ c.support}) hw hz₀c rG
    obtain ⟨t, -, rfl⟩ := mem_support_map_induce r har
    exact t.2 haA
  intro _
  refine ⟨x, c, hc_cycle, fun w ↦ ?_⟩
  have hctail : c.tail.support = c.support.tail := by simp [c, Walk.support_cons]
  rw [hctail]
  refine List.count_eq_one_of_mem hc_cycle.support_nodup ?_
  rw [hc_tail_supp, List.mem_append, List.mem_singleton]
  rcases (hc_supp w).mp (hcover w) with rfl | hqmem
  · exact Or.inr rfl
  · exact Or.inl hqmem

end TutteToHamiltonian

end PaperLib.PlanarHamiltonian
