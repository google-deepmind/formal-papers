module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Unilateral

/-!
# Weakly Symmetric Digraphs, Component Collapse, and Cut Partitions

This module develops the theory of weakly symmetric directed graphs (`Digraph.IsWeaklySymmetric`) on
arbitrary (possibly empty or infinite) vertex types, permitting self-loops:

1. **Definition and walk/simple-path characterizations**:
   `Digraph.IsWeaklySymmetric` (`∀ ⦃u v : V⦄, D.Adj v u → Relation.ReflTransGen D.Adj u v`),
   unfolding and `@[simp, grind =]` APIs (`Digraph.isWeaklySymmetric_def`,
   `Digraph.isWeaklySymmetric_iff`), and equivalences with positive-length transitive reachability
   (`Digraph.isWeaklySymmetric_iff_transGen`), `TauCeti.ArrowWalk` nonemptiness
   (`Digraph.isWeaklySymmetric_iff_nonempty_arrowWalk`), simple directed paths
   (`Digraph.isWeaklySymmetric_iff_exists_isDirectedPathFromTo`), and nonempty vertex-list chains
   (`Digraph.isWeaklySymmetric_iff_exists_vertexList`).
2. **Structural properties, converse, and isomorphism invariance**:
   implications from `Digraph.IsSymmetric` and `Digraph.IsStronglyConnected`, verification on
   `⊥`, `⊤`, `Digraph.diagDigraph`, and `[Subsingleton V]` types, converse invariance
   (`Digraph.isWeaklySymmetric_reverse_iff`), and transport along digraph isomorphisms and vertex
   bijections (`Digraph.Iso.isWeaklySymmetric_iff`, `Digraph.isWeaklySymmetric_mapEquiv_iff`).
3. **Component collapse, WCC transport, and cut partitions**:
   collapse of weakly connected components onto strongly connected components
   (`Digraph.isWeaklySymmetric_iff_forall_toWCC_eq_toSCC`), strong connectivity from weak
   symmetry and preconnectivity (`Digraph.IsWeaklySymmetric.isStronglyConnected_of_preconnected`),
   sink-component and essential-vertex characterizations (`Digraph.IsWeaklySymmetric.isSink_toSCC`,
   `Digraph.IsWeaklySymmetric.isEssential`, `Digraph.isWeaklySymmetric_iff_forall_isEssential`),
   strong connectivity of induced subdigraphs on weak components
   (`Digraph.isWeaklySymmetric_induce_wcc`), isomorphism transport of weak components
   (`Digraph.Iso.wccEquiv`, `Digraph.Iso.carrier_wccEquiv`), and the two-part cut-crossing
   characterization of preconnectivity (`Digraph.preconnected_iff_forall_partition`).
4. **Small-order collapse and nontrivial witnesses on `Fin 3`**:
   equivalence of weak symmetry and symmetry on at most `2` vertices
   (`Digraph.isWeaklySymmetric_iff_isSymmetric_of_card_le_two`), weak symmetry and non-symmetry of
   `Digraph.cycleFinThree`, failure of weak symmetry on `Digraph.outStarFinThree`, and the
   3-vertex separation witness `Digraph.exists_fin_three_isWeaklySymmetric_and_not_isSymmetric`.

## Main declarations

- `Digraph.IsWeaklySymmetric`, `Digraph.isWeaklySymmetric_def`, `Digraph.isWeaklySymmetric_iff`,
  `Digraph.IsWeaklySymmetric.reflTransGen`, `Digraph.isWeaklySymmetric_iff_transGen`,
  `Digraph.IsWeaklySymmetric.transGen`, `Digraph.isWeaklySymmetric_iff_nonempty_arrowWalk`,
  `Digraph.isWeaklySymmetric_iff_exists_isDirectedPathFromTo`,
  `Digraph.reflTransGen_iff_exists_vertexList`, `Digraph.isWeaklySymmetric_iff_exists_vertexList`
- `Digraph.IsSymmetric.isWeaklySymmetric`, `Digraph.IsStronglyConnected.isWeaklySymmetric`,
  `Digraph.isWeaklySymmetric_bot`, `Digraph.isWeaklySymmetric_top`,
  `Digraph.isWeaklySymmetric_diagDigraph`, `Digraph.isWeaklySymmetric_of_subsingleton`,
  `Digraph.isWeaklySymmetric_reverse_iff`, `Digraph.IsWeaklySymmetric.reverse`,
  `Digraph.Iso.isWeaklySymmetric_iff`, `Digraph.isWeaklySymmetric_mapEquiv_iff`
- `Digraph.isWeaklySymmetric_iff_forall_toWCC_eq_toSCC`,
  `Digraph.IsWeaklySymmetric.isStronglyConnected_of_preconnected`,
  `Digraph.isStronglyConnected_iff_isWeaklySymmetric_and_preconnected`,
  `Digraph.IsWeaklySymmetric.isSink_toSCC`, `Digraph.IsWeaklySymmetric.isSink_scc`,
  `Digraph.IsWeaklySymmetric.isEssential`, `Digraph.isWeaklySymmetric_iff_forall_isEssential`,
  `Digraph.isWeaklySymmetric_iff_forall_isSink`, `Digraph.isWeaklySymmetric_induce_wcc`,
  `Digraph.IsWeaklySymmetric.isStronglyConnected_induce_wcc`
- `Digraph.Iso.toSimpleGraphInclusive`, `Digraph.Iso.toSimpleGraphInclusive_apply`,
  `Digraph.Iso.toSimpleGraphInclusive_symm_apply`, `Digraph.Iso.toWCC_eq_iff`,
  `Digraph.Iso.wccEquiv`, `Digraph.Iso.wccEquiv_toWCC`, `Digraph.Iso.wccEquiv_symm_toWCC`,
  `Digraph.Iso.carrier_wccEquiv`
- `Digraph.preconnected_iff_forall_partition`,
  `Digraph.IsWeaklySymmetric.isStronglyConnected_iff_forall_partition`
- `Digraph.isWeaklySymmetric_iff_isSymmetric_of_card_le_two`,
  `Digraph.isWeaklySymmetric_cycleFinThree`, `Digraph.not_isSymmetric_cycleFinThree`,
  `Digraph.not_isWeaklySymmetric_outStarFinThree`,
  `Digraph.exists_fin_three_isWeaklySymmetric_and_not_isSymmetric`

## References

* Hani Abdelwahab, Elisabete Barreiro, Antonio J. Calderón, José M. Sánchez, *Decompositions of
  linear operators on pre-euclidean spaces by means of graphs*, arXiv:2401.12916 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Function Relation

namespace Digraph

/-! ### 1. Definition and Walk/Path Equivalences -/

section WalkEquivalences
variable {V : Type*}

/-- A digraph `D` on `V` is weakly symmetric if every directed arc `(v, u)` has a return directed
walk from `u` to `v` (`Relation.ReflTransGen D.Adj u v`). -/
def IsWeaklySymmetric (D : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj v u → ReflTransGen D.Adj u v

/-- Definitional unfolding of `Digraph.IsWeaklySymmetric`. -/
lemma isWeaklySymmetric_def (D : Digraph V) :
    D.IsWeaklySymmetric = ∀ ⦃u v : V⦄, D.Adj v u → ReflTransGen D.Adj u v := rfl

/-- Characterization of `Digraph.IsWeaklySymmetric` via reflexive-transitive reachability. -/
@[simp, grind =] theorem isWeaklySymmetric_iff {D : Digraph V} :
    D.IsWeaklySymmetric ↔ ∀ ⦃u v : V⦄, D.Adj v u → ReflTransGen D.Adj u v := .rfl

/-- In a weakly symmetric digraph, every arc `(v, u)` admits a return directed walk from `u` to
`v`. -/
theorem IsWeaklySymmetric.reflTransGen {D : Digraph V} (h : D.IsWeaklySymmetric) {u v : V}
    (hvu : D.Adj v u) : ReflTransGen D.Adj u v :=
  h hvu

/-- Characterization of `Digraph.IsWeaklySymmetric` via positive-length transitive reachability
`Relation.TransGen D.Adj`. -/
theorem isWeaklySymmetric_iff_transGen {D : Digraph V} :
    D.IsWeaklySymmetric ↔ ∀ ⦃u v : V⦄, D.Adj v u → TransGen D.Adj u v := by
  refine ⟨fun h u v hvu ↦ ?_, fun h u v hvu ↦ (h hvu).to_reflTransGen⟩
  rcases reflTransGen_iff_eq_or_transGen.mp (h hvu) with rfl | huv
  exacts [.single hvu, huv]

/-- In a weakly symmetric digraph, every arc `(v, u)` is closed by a positive-length return walk
from `u` to `v`. -/
theorem IsWeaklySymmetric.transGen {D : Digraph V} (h : D.IsWeaklySymmetric) {u v : V}
    (hvu : D.Adj v u) : TransGen D.Adj u v :=
  isWeaklySymmetric_iff_transGen.mp h hvu

/-- Characterization of `Digraph.IsWeaklySymmetric` via nonempty `TauCeti.ArrowWalk`s. -/
theorem isWeaklySymmetric_iff_nonempty_arrowWalk {D : Digraph V} :
    D.IsWeaklySymmetric ↔
      ∀ ⦃u v : V⦄, D.Adj v u → Nonempty (TauCeti.ArrowWalk D.AdjHom u v) := by
  simp only [isWeaklySymmetric_iff, nonempty_arrowWalk_iff_reflTransGen]

/-- Characterization of `Digraph.IsWeaklySymmetric` via simple directed paths
`Digraph.IsDirectedPathFromTo`. -/
theorem isWeaklySymmetric_iff_exists_isDirectedPathFromTo {D : Digraph V} :
    D.IsWeaklySymmetric ↔
      ∀ ⦃u v : V⦄, D.Adj v u → ∃ P : List V, D.IsDirectedPathFromTo P u v := by
  simp only [isWeaklySymmetric_iff, reflTransGen_iff_exists_isDirectedPathFromTo]

/-- Directed reachability `Relation.ReflTransGen D.Adj u v` holds if and only if there exists a
nonempty vertex list `P` starting at `u`, ending at `v`, and chained by `D.Adj`. -/
theorem reflTransGen_iff_exists_vertexList {D : Digraph V} {u v : V} :
    ReflTransGen D.Adj u v ↔
      ∃ P : List V, P ≠ [] ∧ P.head? = some u ∧ P.getLast? = some v ∧ P.IsChain D.Adj := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨P, hP⟩ := reflTransGen_iff_exists_isDirectedPathFromTo.mp h
    exact ⟨P, hP.isDirectedPath.ne_nil, hP.head?_eq, hP.getLast?_eq, hP.isDirectedPath.isChain⟩
  · rintro ⟨P, -, hhead, hlast, hchain⟩
    exact D.nonempty_arrowWalk_iff_reflTransGen.mp
      ⟨(D.arrowWalkEquiv u v).symm ⟨P, hchain, hhead, hlast⟩⟩

/-- Characterization of `Digraph.IsWeaklySymmetric` via nonempty vertex-list chains. -/
theorem isWeaklySymmetric_iff_exists_vertexList {D : Digraph V} :
    D.IsWeaklySymmetric ↔
      ∀ ⦃u v : V⦄, D.Adj v u →
        ∃ P : List V, P ≠ [] ∧ P.head? = some u ∧ P.getLast? = some v ∧ P.IsChain D.Adj := by
  simp only [isWeaklySymmetric_iff, reflTransGen_iff_exists_vertexList]

end WalkEquivalences

/-! ### 2. Structural Properties, Converse, and Isomorphism Invariance -/

section StructuralProperties
variable {V W : Type*}

/-- Every symmetric digraph is weakly symmetric. -/
theorem IsSymmetric.isWeaklySymmetric {D : Digraph V} (h : D.IsSymmetric) :
    D.IsWeaklySymmetric :=
  fun _ _ hvu ↦ .single (h hvu)

/-- Every strongly connected digraph is weakly symmetric. -/
theorem IsStronglyConnected.isWeaklySymmetric {D : Digraph V} (h : D.IsStronglyConnected) :
    D.IsWeaklySymmetric :=
  fun u v _ ↦ h u v

/-- The empty digraph `⊥` is weakly symmetric. -/
theorem isWeaklySymmetric_bot : (⊥ : Digraph V).IsWeaklySymmetric :=
  isSymmetric_bot.isWeaklySymmetric

/-- The complete digraph `⊤` is weakly symmetric. -/
theorem isWeaklySymmetric_top : (⊤ : Digraph V).IsWeaklySymmetric :=
  isSymmetric_top.isWeaklySymmetric

/-- The diagonal digraph `diagDigraph V` is weakly symmetric. -/
theorem isWeaklySymmetric_diagDigraph : (diagDigraph V).IsWeaklySymmetric :=
  isSymmetric_diagDigraph.isWeaklySymmetric

/-- Every digraph on a subsingleton vertex type is weakly symmetric. -/
theorem isWeaklySymmetric_of_subsingleton [Subsingleton V] (D : Digraph V) :
    D.IsWeaklySymmetric :=
  fun u v _ ↦ Subsingleton.elim u v ▸ .refl

/-- Arc reversal preserves and reflects weak symmetry. -/
theorem isWeaklySymmetric_reverse_iff {D : Digraph V} :
    D.reverse.IsWeaklySymmetric ↔ D.IsWeaklySymmetric := by
  simp only [isWeaklySymmetric_iff, reverse_adj, reflTransGen_reverse_iff]
  exact forall_comm

/-- The converse `D.reverse` of a weakly symmetric digraph `D` is weakly symmetric. -/
theorem IsWeaklySymmetric.reverse {D : Digraph V} (h : D.IsWeaklySymmetric) :
    D.reverse.IsWeaklySymmetric :=
  isWeaklySymmetric_reverse_iff.mpr h

private lemma iso_reflTransGen_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u v : V} :
    ReflTransGen E.Adj (φ u) (φ v) ↔ ReflTransGen D.Adj u v := by
  constructor
  · intro h
    have hback : ∀ {x y : W}, ReflTransGen E.Adj x y →
        ReflTransGen D.Adj (φ.symm x) (φ.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail (φ.symm.map_rel_iff.mpr hab)
    simpa only [RelIso.symm_apply_apply] using hback h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact ih.tail (φ.map_rel_iff.mpr hab)

/-- Digraph isomorphisms preserve and reflect weak symmetry. -/
theorem Iso.isWeaklySymmetric_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsWeaklySymmetric ↔ E.IsWeaklySymmetric := by
  refine ⟨fun h x y hyx ↦ ?_, fun h u v hvu ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    exact (iso_reflTransGen_iff φ).mpr (h (φ.map_rel_iff.mp hyx))
  · exact (iso_reflTransGen_iff φ).mp (h (φ.map_rel_iff.mpr hvu))

/-- Transporting a digraph along a vertex bijection preserves and reflects weak symmetry. -/
theorem isWeaklySymmetric_mapEquiv_iff {D : Digraph V} {e : V ≃ W} :
    (D.mapEquiv e).IsWeaklySymmetric ↔ D.IsWeaklySymmetric :=
  (D.isoMapEquiv e).isWeaklySymmetric_iff.symm

end StructuralProperties

/-! ### 3. Connectivity, Component Collapse, WCC Transport, and Cut Partitions -/

section ConnectivityAndComponents
variable {V U : Type*}

/-- **Component-collapse characterization of weak symmetry**: a digraph `D` is weakly symmetric if
and only if every weakly connected component collapses to a single strongly connected component. -/
theorem isWeaklySymmetric_iff_forall_toWCC_eq_toSCC {D : Digraph V} :
    D.IsWeaklySymmetric ↔ ∀ u v : V, D.toWCC u = D.toWCC v → D.toSCC u = D.toSCC v := by
  refine ⟨fun h u v hwcc ↦ ?_, fun h u v hvu ↦ ?_⟩
  · obtain ⟨p⟩ := toWCC_eq_iff_reachable.mp hwcc
    clear hwcc
    induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have hab : D.toSCC a = D.toSCC b := by
        rcases hadj.2 with hab | hba
        · exact toSCC_eq_iff.mpr ⟨.single hab, h hab⟩
        · exact toSCC_eq_iff.mpr ⟨h hba, .single hba⟩
      exact hab.trans ih
  · exact (toSCC_eq_iff.mp (h u v (toWCC_eq_of_adj hvu).symm)).1

/-- A weakly symmetric digraph whose inclusive underlying simple graph is preconnected is strongly
connected. -/
theorem IsWeaklySymmetric.isStronglyConnected_of_preconnected {D : Digraph V}
    (h : D.IsWeaklySymmetric) (hpre : D.toSimpleGraphInclusive.Preconnected) :
    D.IsStronglyConnected := fun u v ↦
  (toSCC_eq_iff.mp
    (isWeaklySymmetric_iff_forall_toWCC_eq_toSCC.mp h u v
      (toWCC_eq_iff_reachable.mpr (hpre u v)))).1

/-- A digraph is strongly connected if and only if it is both weakly symmetric and weakly
preconnected. -/
theorem isStronglyConnected_iff_isWeaklySymmetric_and_preconnected {D : Digraph V} :
    D.IsStronglyConnected ↔ D.IsWeaklySymmetric ∧ D.toSimpleGraphInclusive.Preconnected :=
  ⟨fun h ↦ ⟨h.isWeaklySymmetric, h.preconnected⟩,
    fun ⟨hw, hp⟩ ↦ hw.isStronglyConnected_of_preconnected hp⟩

/-- In a weakly symmetric digraph, the strongly connected component `D.toSCC v` of every vertex `v`
is a sink component. -/
theorem IsWeaklySymmetric.isSink_toSCC {D : Digraph V} (h : D.IsWeaklySymmetric) (v : V) :
    (D.toSCC v).IsSink := by
  rw [SCC.isSink_iff_forall_adj]
  intro x hx y hxy
  exact (toSCC_eq_iff.mpr ⟨h hxy, .single hxy⟩).trans hx

/-- In a weakly symmetric digraph, every strongly connected component `C : D.SCC` is a sink
component. -/
theorem IsWeaklySymmetric.isSink_scc {D : Digraph V} (h : D.IsWeaklySymmetric) (C : D.SCC) :
    C.IsSink := by
  obtain ⟨v, rfl⟩ := D.toSCC_surjective C
  exact h.isSink_toSCC v

/-- In a weakly symmetric digraph, every vertex is essential. -/
theorem IsWeaklySymmetric.isEssential {D : Digraph V} (h : D.IsWeaklySymmetric) (v : V) :
    D.IsEssential v :=
  (isEssential_iff_isSink_toSCC D v).mpr (h.isSink_toSCC v)

/-- A digraph is weakly symmetric if and only if every vertex is essential. -/
theorem isWeaklySymmetric_iff_forall_isEssential {D : Digraph V} :
    D.IsWeaklySymmetric ↔ ∀ v : V, D.IsEssential v :=
  ⟨fun h ↦ h.isEssential, fun h _ _ hvu ↦ h _ _ (.single hvu)⟩

/-- A digraph is weakly symmetric if and only if every strongly connected component is a sink. -/
theorem isWeaklySymmetric_iff_forall_isSink {D : Digraph V} :
    D.IsWeaklySymmetric ↔ ∀ C : D.SCC, C.IsSink :=
  ⟨fun h ↦ h.isSink_scc,
    fun h ↦ isWeaklySymmetric_iff_forall_isEssential.mpr fun v ↦
      (isEssential_iff_isSink_toSCC D v).mpr (h (D.toSCC v))⟩

/-- In a weakly symmetric digraph, the subdigraph induced on the carrier of any weakly connected
component `W : D.WCC` is strongly connected. -/
theorem isWeaklySymmetric_induce_wcc (D : Digraph V) (W : D.WCC) (h : D.IsWeaklySymmetric) :
    (D.induce W.carrier).IsStronglyConnected := by
  intro u v
  have hscc : D.toSCC u.val = D.toSCC v.val :=
    isWeaklySymmetric_iff_forall_toWCC_eq_toSCC.mp h u.val v.val (u.property.trans v.property.symm)
  let C : D.SCC := D.toSCC u.val
  have hCW : C.carrier ⊆ W.carrier := by
    intro x hx
    have hxW : x ∈ C.toWCC.carrier := C.carrier_subset_toWCC_carrier hx
    have hW : C.toWCC = W := (SCC.toWCC_toSCC D u.val).trans u.property
    exact hW ▸ hxW
  have hmap : ∀ {a b : C.carrier}, ReflTransGen (D.induce C.carrier).Adj a b →
      ReflTransGen (D.induce W.carrier).Adj ⟨a.val, hCW a.property⟩ ⟨b.val, hCW b.property⟩ := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (by simpa only [induce_adj] using hbc)
  exact hmap (isStronglyConnected_induce_scc C ⟨u.val, rfl⟩ ⟨v.val, hscc.symm⟩)

/-- Dot-notation alias for `Digraph.isWeaklySymmetric_induce_wcc`. -/
theorem IsWeaklySymmetric.isStronglyConnected_induce_wcc {D : Digraph V} (h : D.IsWeaklySymmetric)
    (W : D.WCC) : (D.induce W.carrier).IsStronglyConnected :=
  isWeaklySymmetric_induce_wcc D W h

/-- Transport a digraph isomorphism `φ : D.Iso E` to an isomorphism between inclusive underlying
simple graphs. -/
def Iso.toSimpleGraphInclusive {D : Digraph V} {E : Digraph U} (φ : D.Iso E) :
    D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    refine ⟨fun h ↦ ⟨φ.injective.ne_iff.mp h.1, ?_⟩,
      fun h ↦ ⟨φ.injective.ne h.1, h.2.imp φ.map_rel_iff.mpr φ.map_rel_iff.mpr⟩⟩
    exact h.2.imp φ.map_rel_iff.mp φ.map_rel_iff.mp

/-- Evaluation of `φ.toSimpleGraphInclusive` agrees with `φ`. -/
@[simp] theorem Iso.toSimpleGraphInclusive_apply {D : Digraph V} {E : Digraph U} (φ : D.Iso E)
    (v : V) : φ.toSimpleGraphInclusive v = φ v := rfl

/-- Evaluation of `φ.toSimpleGraphInclusive.symm` agrees with `φ.symm`. -/
@[simp] theorem Iso.toSimpleGraphInclusive_symm_apply {D : Digraph V} {E : Digraph U}
    (φ : D.Iso E) (w : U) : φ.toSimpleGraphInclusive.symm w = φ.symm w := rfl

/-- Digraph isomorphisms preserve and reflect weak-component equivalence of vertices. -/
theorem Iso.toWCC_eq_iff {D : Digraph V} {E : Digraph U} (φ : D.Iso E) {u v : V} :
    E.toWCC (φ u) = E.toWCC (φ v) ↔ D.toWCC u = D.toWCC v := by
  rw [toWCC_eq_iff_reachable, toWCC_eq_iff_reachable]
  refine ⟨fun ⟨q⟩ ↦ ?_, fun ⟨p⟩ ↦ ⟨p.map φ.toSimpleGraphInclusive.toHom⟩⟩
  have hq := (q.map φ.toSimpleGraphInclusive.symm.toHom).reachable
  have hu : φ.toSimpleGraphInclusive.symm.toHom (φ u) = u := φ.symm_apply_apply u
  have hv : φ.toSimpleGraphInclusive.symm.toHom (φ v) = v := φ.symm_apply_apply v
  rwa [hu, hv] at hq

/-- Canonical bijection `D.WCC ≃ E.WCC` induced by a digraph isomorphism `φ : D.Iso E`. -/
def Iso.wccEquiv {D : Digraph V} {E : Digraph U} (φ : D.Iso E) : D.WCC ≃ E.WCC where
  toFun C := C.lift (fun v ↦ E.toWCC (φ v)) fun _ _ p _ ↦
    SimpleGraph.ConnectedComponent.sound (p.map φ.toSimpleGraphInclusive.toHom).reachable
  invFun C := C.lift (fun w ↦ D.toWCC (φ.symm w)) fun _ _ q _ ↦
    SimpleGraph.ConnectedComponent.sound (q.map φ.toSimpleGraphInclusive.symm.toHom).reachable
  left_inv C := C.ind fun v ↦ congrArg D.toWCC (φ.symm_apply_apply v)
  right_inv C := C.ind fun w ↦ congrArg E.toWCC (φ.apply_symm_apply w)

/-- Forward evaluation of `φ.wccEquiv` on `D.toWCC v`. -/
@[simp] theorem Iso.wccEquiv_toWCC {D : Digraph V} {E : Digraph U} (φ : D.Iso E) (v : V) :
    φ.wccEquiv (D.toWCC v) = E.toWCC (φ v) := rfl

/-- Inverse evaluation of `φ.wccEquiv` on `E.toWCC w`. -/
@[simp] theorem Iso.wccEquiv_symm_toWCC {D : Digraph V} {E : Digraph U} (φ : D.Iso E) (w : U) :
    φ.wccEquiv.symm (E.toWCC w) = D.toWCC (φ.symm w) := rfl

/-- The carrier of `φ.wccEquiv W` is the image `φ '' W.carrier`. -/
theorem Iso.carrier_wccEquiv {D : Digraph V} {E : Digraph U} (φ : D.Iso E) (W : D.WCC) :
    (φ.wccEquiv W).carrier = φ '' W.carrier := by
  obtain ⟨v, rfl⟩ := D.toWCC_surjective W
  ext u
  simp only [wccEquiv_toWCC, WCC.mem_carrier, Set.mem_image]
  refine ⟨fun hu ↦ ⟨φ.symm u, ?_, φ.apply_symm_apply u⟩, ?_⟩
  · exact φ.toWCC_eq_iff.mp (by simpa only [φ.apply_symm_apply] using hu)
  · rintro ⟨x, hx, rfl⟩
    exact φ.toWCC_eq_iff.mpr hx

/-- **Two-part cut-partition characterization of weak preconnectivity**: `D.toSimpleGraphInclusive`
is preconnected if and only if every nonempty disjoint partition `A ∪ B = Set.univ` has a crossing
arc in at least one direction. -/
theorem preconnected_iff_forall_partition {D : Digraph V} :
    D.toSimpleGraphInclusive.Preconnected ↔
      ∀ A B : Set V, A.Nonempty → B.Nonempty → A ∪ B = Set.univ → Disjoint A B →
        ∃ a ∈ A, ∃ b ∈ B, D.Adj a b ∨ D.Adj b a := by
  refine ⟨fun h A B hA hB huniv hdisj ↦ ?_, fun hpart u v ↦ ?_⟩
  · obtain ⟨b₀, hb₀⟩ := hB
    have hAnu : A ≠ Set.univ := fun hAu ↦
      Set.disjoint_right.mp hdisj hb₀ (hAu ▸ Set.mem_univ b₀)
    obtain ⟨a, ha, b, hbA, hadj⟩ := exists_adj_mem_notMem_of_preconnected h hA hAnu
    have hbB : b ∈ B := (Set.mem_union _ _ _).mp (huniv ▸ Set.mem_univ b) |>.resolve_left hbA
    exact ⟨a, ha, b, hbB, hadj⟩
  · by_contra hnot
    let A : Set V := (D.toWCC u).carrier
    let B : Set V := Aᶜ
    have hvB : v ∈ B := fun hvA ↦ hnot (toWCC_eq_iff_reachable.mp hvA.symm)
    obtain ⟨a, ha, b, hb, hadj | hadj⟩ :=
      hpart A B ⟨u, rfl⟩ ⟨v, hvB⟩ (Set.union_compl_self A) disjoint_compl_right
    · exact hb (WCC.mem_carrier_of_adj_left ha hadj)
    · exact hb (WCC.mem_carrier_of_adj_right ha hadj)

/-- In a weakly symmetric digraph, strong connectivity is equivalent to directed cut crossing across
every nonempty disjoint partition `A ∪ B = Set.univ`. -/
theorem IsWeaklySymmetric.isStronglyConnected_iff_forall_partition {D : Digraph V}
    (h : D.IsWeaklySymmetric) :
    D.IsStronglyConnected ↔
      ∀ A B : Set V, A.Nonempty → B.Nonempty → A ∪ B = Set.univ → Disjoint A B →
        ∃ a ∈ A, ∃ b ∈ B, D.Adj a b := by
  refine ⟨fun hsc A B hA hB huniv hdisj ↦ ?_, fun hpart ↦ ?_⟩
  · obtain ⟨b₀, hb₀⟩ := hB
    have hAnu : A ≠ Set.univ := fun hAu ↦
      Set.disjoint_right.mp hdisj hb₀ (hAu ▸ Set.mem_univ b₀)
    obtain ⟨a, ha, b, hbA, hadj⟩ := hsc.exists_adj_mem_notMem hA hAnu
    have hbB : b ∈ B := (Set.mem_union _ _ _).mp (huniv ▸ Set.mem_univ b) |>.resolve_left hbA
    exact ⟨a, ha, b, hbB, hadj⟩
  · refine h.isStronglyConnected_of_preconnected (preconnected_iff_forall_partition.mpr ?_)
    intro A B hA hB huniv hdisj
    obtain ⟨a, ha, b, hb, hadj⟩ := hpart A B hA hB huniv hdisj
    exact ⟨a, ha, b, hb, .inl hadj⟩

end ConnectivityAndComponents

/-! ### 4. Small-Order Collapse and Nontrivial Witnesses on `Fin 3` -/

section Witnesses
variable {V : Type*}

/-- On any finite vertex type of cardinality at most `2`, weak symmetry and symmetry coincide. -/
theorem isWeaklySymmetric_iff_isSymmetric_of_card_le_two [Fintype V]
    (hcard : Fintype.card V ≤ 2) {D : Digraph V} :
    D.IsWeaklySymmetric ↔ D.IsSymmetric := by
  refine ⟨fun h u v huv ↦ ?_, IsSymmetric.isWeaklySymmetric⟩
  by_cases heq : v = u
  · exact heq ▸ huv
  · obtain ⟨P, hP⟩ := isWeaklySymmetric_iff_exists_isDirectedPathFromTo.mp h huv
    have hge : 2 ≤ P.length := hP.two_le_length_of_ne heq
    have hle : P.length ≤ Fintype.card V := hP.isDirectedPath.length_le_card
    rcases P with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · simp at hge
    · simp at hge
    · have hx : x = v := Option.some.inj hP.head?_eq
      have hy : y = u := Option.some.inj hP.getLast?_eq
      exact hx ▸ hy ▸ (List.isChain_cons_cons.mp hP.isDirectedPath.isChain).1
    · simp only [List.length_cons] at hge hle
      omega

/-- The directed 3-cycle `cycleFinThree` (`0 → 1 → 2 → 0`) is weakly symmetric. -/
theorem isWeaklySymmetric_cycleFinThree : cycleFinThree.IsWeaklySymmetric :=
  isStronglyConnected_cycleFinThree.isWeaklySymmetric

/-- The directed 3-cycle `cycleFinThree` is not symmetric (`0 → 1` has no reverse arc `1 → 0`). -/
theorem not_isSymmetric_cycleFinThree : ¬ cycleFinThree.IsSymmetric := by
  intro h
  have h10 : cycleFinThree.Adj 1 0 := h (by simp : cycleFinThree.Adj 0 1)
  simp at h10

/-- The directed out-star `outStarFinThree` (`0 → 1`, `0 → 2`) is weakly connected yet not weakly
symmetric. -/
theorem not_isWeaklySymmetric_outStarFinThree : ¬ outStarFinThree.IsWeaklySymmetric := by
  intro h
  cases h (by simp : outStarFinThree.Adj 0 1) with
  | tail _ hadj => simp at hadj

/-- Nontrivial witness on `Fin 3` of a weakly symmetric digraph that is not symmetric. -/
theorem exists_fin_three_isWeaklySymmetric_and_not_isSymmetric :
    ∃ D : Digraph (Fin 3), D.IsWeaklySymmetric ∧ ¬ D.IsSymmetric :=
  ⟨cycleFinThree, isWeaklySymmetric_cycleFinThree, not_isSymmetric_cycleFinThree⟩

end Witnesses

end Digraph
