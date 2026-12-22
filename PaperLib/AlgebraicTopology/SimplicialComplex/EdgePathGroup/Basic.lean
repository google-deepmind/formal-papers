module

public import Mathlib.Algebra.Group.Equiv.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Combinatorial Edge Paths and the Edge-Path Group of an Abstract Simplicial Complex

For an abstract simplicial complex `K` on an arbitrary vertex type `ι`, this module defines
combinatorial edge paths in `K`, elementary combinatorial homotopy moves across degenerate loops
and `2`-simplices of `K`, homotopy classes `K.EdgePathClass u v`, the combinatorial edge-path group
`K.EdgePathGroup v₀`, and basepoint-change conjugation isomorphisms.

## Main declarations

* `AbstractSimplicialComplex.IsEdge`: two vertices lie in a common face of `K`.
* `AbstractSimplicialComplex.IsTriangle`: three vertices lie in a common face of `K`.
* `AbstractSimplicialComplex.EdgePath`: combinatorial edge paths in `K`.
* `AbstractSimplicialComplex.EdgePathStep`: elementary degenerate-loop and `2`-simplex moves.
* `AbstractSimplicialComplex.EdgePathHomotopic`: combinatorial homotopy of edge paths.
* `AbstractSimplicialComplex.EdgePathClass`: homotopy classes of edge paths between two vertices.
* `AbstractSimplicialComplex.EdgePathGroup`: the combinatorial edge-path group at a base vertex.
* `AbstractSimplicialComplex.edgePathGroupBasepointMulEquiv`: conjugation isomorphism along an edge
  path between base vertices.

## References

* Mike Krebs, Maya Sankar, *Abelian groups without 3-chromatic Cayley graphs*, arXiv:2410.11028
  (2024) (source licensed under CC BY 4.0).
-/

public section

open TauCeti.SetLike

universe u

namespace AbstractSimplicialComplex

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

/-- Two vertices `u` and `v` span an edge (possibly degenerate when `u = v`) in `K` if some face of
`K` contains both `u` and `v`. -/
def IsEdge (u v : ι) : Prop :=
  ∃ σ ∈ K, u ∈ σ ∧ v ∈ σ

theorem isEdge_def (u v : ι) : K.IsEdge u v = (∃ σ ∈ K, u ∈ σ ∧ v ∈ σ) := by
  rfl

@[simp, grind =]
theorem isEdge_iff {u v : ι} : K.IsEdge u v ↔ ∃ σ ∈ K, u ∈ σ ∧ v ∈ σ :=
  Iff.rfl

/-- Three vertices `u`, `v`, `w` span a `2`-simplex (possibly degenerate) in `K` if some face of
`K` contains all three vertices. -/
def IsTriangle (u v w : ι) : Prop :=
  ∃ σ ∈ K, u ∈ σ ∧ v ∈ σ ∧ w ∈ σ

theorem isTriangle_def (u v w : ι) :
    K.IsTriangle u v w = (∃ σ ∈ K, u ∈ σ ∧ v ∈ σ ∧ w ∈ σ) := by
  rfl

@[simp, grind =]
theorem isTriangle_iff {u v w : ι} : K.IsTriangle u v w ↔ ∃ σ ∈ K, u ∈ σ ∧ v ∈ σ ∧ w ∈ σ :=
  Iff.rfl

variable {K}

/-- Every vertex spans a degenerate self-edge in `K`. -/
theorem isEdge_self (u : ι) : K.IsEdge u u :=
  ⟨{u}, K.singleton_mem u, Finset.mem_singleton_self u, Finset.mem_singleton_self u⟩

/-- The edge relation of `K` is symmetric. -/
theorem IsEdge.symm {u v : ι} (h : K.IsEdge u v) : K.IsEdge v u :=
  let ⟨σ, hσ, hu, hv⟩ := h
  ⟨σ, hσ, hv, hu⟩

/-- The first and second vertices of a triangle in `K` span an edge. -/
theorem IsTriangle.isEdge₁₂ {u v w : ι} (h : K.IsTriangle u v w) : K.IsEdge u v :=
  let ⟨σ, hσ, hu, hv, _⟩ := h
  ⟨σ, hσ, hu, hv⟩

/-- The second and third vertices of a triangle in `K` span an edge. -/
theorem IsTriangle.isEdge₂₃ {u v w : ι} (h : K.IsTriangle u v w) : K.IsEdge v w :=
  let ⟨σ, hσ, _, hv, hw⟩ := h
  ⟨σ, hσ, hv, hw⟩

/-- The first and third vertices of a triangle in `K` span an edge. -/
theorem IsTriangle.isEdge₁₃ {u v w : ι} (h : K.IsTriangle u v w) : K.IsEdge u w :=
  let ⟨σ, hσ, hu, _, hw⟩ := h
  ⟨σ, hσ, hu, hw⟩

/-- Swapping the first two vertices of a triangle preserves `IsTriangle`. -/
theorem IsTriangle.perm₂₁₃ {u v w : ι} (h : K.IsTriangle u v w) : K.IsTriangle v u w :=
  let ⟨σ, hσ, hu, hv, hw⟩ := h
  ⟨σ, hσ, hv, hu, hw⟩

/-- Cycling the vertices of a triangle preserves `IsTriangle`. -/
theorem IsTriangle.perm₂₃₁ {u v w : ι} (h : K.IsTriangle u v w) : K.IsTriangle v w u :=
  let ⟨σ, hσ, hu, hv, hw⟩ := h
  ⟨σ, hσ, hv, hw, hu⟩

/-- Repeating the first endpoint of an edge yields a degenerate triangle in `K`. -/
theorem IsEdge.isTriangle_left {u v : ι} (h : K.IsEdge u v) : K.IsTriangle u u v :=
  let ⟨σ, hσ, hu, hv⟩ := h
  ⟨σ, hσ, hu, hu, hv⟩

/-- Repeating the second endpoint of an edge yields a degenerate triangle in `K`. -/
theorem IsEdge.isTriangle_right {u v : ι} (h : K.IsEdge u v) : K.IsTriangle u v v :=
  let ⟨σ, hσ, hu, hv⟩ := h
  ⟨σ, hσ, hu, hv, hv⟩

/-- Repeating the first endpoint at the end of an edge yields a degenerate triangle in `K`. -/
theorem IsEdge.isTriangle_back {u v : ι} (h : K.IsEdge u v) : K.IsTriangle u v u :=
  let ⟨σ, hσ, hu, hv⟩ := h
  ⟨σ, hσ, hu, hv, hu⟩

variable (K) in
/-- A combinatorial edge path in `K` from `u` to `v` is a finite sequence of consecutive edges
(allowing degenerate self-edges) in `K`. -/
inductive EdgePath : ι → ι → Type u
  /-- The trivial length-zero edge path at `u`. -/
  | nil {u : ι} : EdgePath u u
  /-- Prepend an edge from `u` to `v` to an edge path from `v` to `w`. -/
  | cons {u v w : ι} (h : K.IsEdge u v) (p : EdgePath v w) : EdgePath u w

namespace EdgePath

/-- Concatenate two composable edge paths in `K`. -/
def append {u v w : ι} : K.EdgePath u v → K.EdgePath v w → K.EdgePath u w
  | .nil, q => q
  | .cons h p, q => .cons h (p.append q)

@[simp]
theorem nil_append {u v : ι} (q : K.EdgePath u v) :
    (EdgePath.nil : K.EdgePath u u).append q = q := by
  rfl

@[simp]
theorem cons_append {u v w z : ι} (h : K.IsEdge u v) (p : K.EdgePath v w) (q : K.EdgePath w z) :
    (EdgePath.cons h p).append q = .cons h (p.append q) := by
  rfl

@[simp]
theorem append_nil {u v : ι} (p : K.EdgePath u v) : p.append .nil = p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

theorem append_assoc {u v w z : ι} (p : K.EdgePath u v) (q : K.EdgePath v w)
    (r : K.EdgePath w z) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

/-- Reverse an edge path in `K`. -/
def reverse {u v : ι} : K.EdgePath u v → K.EdgePath v u
  | .nil => .nil
  | .cons h p => p.reverse.append (.cons h.symm .nil)

@[simp]
theorem reverse_nil {u : ι} : (EdgePath.nil : K.EdgePath u u).reverse = .nil := by
  rfl

@[simp]
theorem reverse_cons {u v w : ι} (h : K.IsEdge u v) (p : K.EdgePath v w) :
    (EdgePath.cons h p).reverse = p.reverse.append (.cons h.symm .nil) := by
  rfl

theorem reverse_append {u v w : ι} (p : K.EdgePath u v) (q : K.EdgePath v w) :
    (p.append q).reverse = q.reverse.append p.reverse := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, append_assoc]

@[simp]
theorem reverse_reverse {u v : ι} (p : K.EdgePath u v) : p.reverse.reverse = p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [reverse_append, ih]

/-- Single-step edge path associated to an edge `K.IsEdge u v`. -/
def single {u v : ι} (h : K.IsEdge u v) : K.EdgePath u v :=
  .cons h .nil

theorem single_def {u v : ι} (h : K.IsEdge u v) : EdgePath.single h = .cons h .nil := by
  rfl

end EdgePath

variable (K) in
/-- Elementary combinatorial homotopy move on edge paths in `K`: inserting or deleting a
degenerate self-edge `(a, a)`, or replacing two consecutive edges `(a, b)`, `(b, c)` of a common
triangle `K.IsTriangle a b c` by `(a, c)` (or vice versa). -/
inductive EdgePathStep : ∀ {u v : ι}, K.EdgePath u v → K.EdgePath u v → Prop
  /-- Delete a degenerate self-edge `(a, a)`. -/
  | loop_del {u a v : ι} (p : K.EdgePath u a) (ha : K.IsEdge a a) (q : K.EdgePath a v) :
      EdgePathStep (p.append (.cons ha q)) (p.append q)
  /-- Insert a degenerate self-edge `(a, a)`. -/
  | loop_ins {u a v : ι} (p : K.EdgePath u a) (ha : K.IsEdge a a) (q : K.EdgePath a v) :
      EdgePathStep (p.append q) (p.append (.cons ha q))
  /-- Replace two sides `(a, b), (b, c)` of a `2`-simplex in `K` by `(a, c)`. -/
  | triangle_contract {u a b c v : ι} (p : K.EdgePath u a) (hab : K.IsEdge a b)
      (hbc : K.IsEdge b c) (hac : K.IsEdge a c) (ht : K.IsTriangle a b c) (q : K.EdgePath c v) :
      EdgePathStep (p.append (.cons hab (.cons hbc q))) (p.append (.cons hac q))
  /-- Subdivide an edge `(a, c)` across a `2`-simplex in `K` into `(a, b), (b, c)`. -/
  | triangle_expand {u a b c v : ι} (p : K.EdgePath u a) (hab : K.IsEdge a b)
      (hbc : K.IsEdge b c) (hac : K.IsEdge a c) (ht : K.IsTriangle a b c) (q : K.EdgePath c v) :
      EdgePathStep (p.append (.cons hac q)) (p.append (.cons hab (.cons hbc q)))

/-- Symmetry of single elementary combinatorial edge-path moves. -/
theorem EdgePathStep.symm {u v : ι} {p q : K.EdgePath u v} (h : K.EdgePathStep p q) :
    K.EdgePathStep q p := by
  cases h with
  | loop_del p ha q => exact .loop_ins p ha q
  | loop_ins p ha q => exact .loop_del p ha q
  | triangle_contract p hab hbc hac ht q => exact .triangle_expand p hab hbc hac ht q
  | triangle_expand p hab hbc hac ht q => exact .triangle_contract p hab hbc hac ht q

variable (K) in
/-- Two edge paths in `K` with common endpoints are combinatorially homotopic if one can be
transformed into the other by a finite sequence of elementary `EdgePathStep` moves. -/
def EdgePathHomotopic {u v : ι} (p q : K.EdgePath u v) : Prop :=
  Relation.ReflTransGen K.EdgePathStep p q

theorem edgePathHomotopic_def {u v : ι} (p q : K.EdgePath u v) :
    K.EdgePathHomotopic p q = Relation.ReflTransGen K.EdgePathStep p q := by
  rfl

@[simp, grind =]
theorem edgePathHomotopic_iff {u v : ι} {p q : K.EdgePath u v} :
    K.EdgePathHomotopic p q ↔ Relation.ReflTransGen K.EdgePathStep p q :=
  Iff.rfl

namespace EdgePathHomotopic

/-- Combinatorial edge-path homotopy is reflexive. -/
@[refl]
theorem refl {u v : ι} (p : K.EdgePath u v) : K.EdgePathHomotopic p p :=
  Relation.ReflTransGen.refl

/-- A single elementary step gives a combinatorial homotopy. -/
theorem single {u v : ι} {p q : K.EdgePath u v} (h : K.EdgePathStep p q) :
    K.EdgePathHomotopic p q :=
  Relation.ReflTransGen.single h

/-- Combinatorial edge-path homotopy is transitive. -/
theorem trans {u v : ι} {p q r : K.EdgePath u v} (hpq : K.EdgePathHomotopic p q)
    (hqr : K.EdgePathHomotopic q r) : K.EdgePathHomotopic p r :=
  Relation.ReflTransGen.trans hpq hqr

/-- Combinatorial edge-path homotopy is symmetric. -/
@[symm]
theorem symm {u v : ι} {p q : K.EdgePath u v} (h : K.EdgePathHomotopic p q) :
    K.EdgePathHomotopic q p := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact (single hstep.symm).trans ih

private theorem step_append_left {u v w : ι} (r : K.EdgePath u v) {p q : K.EdgePath v w}
    (h : K.EdgePathStep p q) : K.EdgePathStep (r.append p) (r.append q) := by
  cases h with
  | loop_del p' ha q' =>
    simpa only [EdgePath.append_assoc] using EdgePathStep.loop_del (r.append p') ha q'
  | loop_ins p' ha q' =>
    simpa only [EdgePath.append_assoc] using EdgePathStep.loop_ins (r.append p') ha q'
  | triangle_contract p' hab hbc hac ht q' =>
    simpa only [EdgePath.append_assoc] using
      EdgePathStep.triangle_contract (r.append p') hab hbc hac ht q'
  | triangle_expand p' hab hbc hac ht q' =>
    simpa only [EdgePath.append_assoc] using
      EdgePathStep.triangle_expand (r.append p') hab hbc hac ht q'

private theorem step_append_right {u v w : ι} {p q : K.EdgePath u v} (h : K.EdgePathStep p q)
    (r : K.EdgePath v w) : K.EdgePathStep (p.append r) (q.append r) := by
  cases h with
  | loop_del p' ha q' =>
    simpa only [EdgePath.append_assoc, EdgePath.cons_append] using
      EdgePathStep.loop_del p' ha (q'.append r)
  | loop_ins p' ha q' =>
    simpa only [EdgePath.append_assoc, EdgePath.cons_append] using
      EdgePathStep.loop_ins p' ha (q'.append r)
  | triangle_contract p' hab hbc hac ht q' =>
    simpa only [EdgePath.append_assoc, EdgePath.cons_append] using
      EdgePathStep.triangle_contract p' hab hbc hac ht (q'.append r)
  | triangle_expand p' hab hbc hac ht q' =>
    simpa only [EdgePath.append_assoc, EdgePath.cons_append] using
      EdgePathStep.triangle_expand p' hab hbc hac ht (q'.append r)

/-- Left-concatenation preserves combinatorial edge-path homotopy. -/
theorem append_left {u v w : ι} (r : K.EdgePath u v) {p q : K.EdgePath v w}
    (h : K.EdgePathHomotopic p q) : K.EdgePathHomotopic (r.append p) (r.append q) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (single (step_append_left r hstep))

/-- Right-concatenation preserves combinatorial edge-path homotopy. -/
theorem append_right {u v w : ι} {p q : K.EdgePath u v} (h : K.EdgePathHomotopic p q)
    (r : K.EdgePath v w) : K.EdgePathHomotopic (p.append r) (q.append r) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (single (step_append_right hstep r))

/-- Concatenation of combinatorially homotopic edge paths is combinatorially homotopic. -/
theorem append {u v w : ι} {p₁ p₂ : K.EdgePath u v} {q₁ q₂ : K.EdgePath v w}
    (hp : K.EdgePathHomotopic p₁ p₂) (hq : K.EdgePathHomotopic q₁ q₂) :
    K.EdgePathHomotopic (p₁.append q₁) (p₂.append q₂) :=
  (append_right hp q₁).trans (append_left p₂ hq)

/-- A degenerate single-vertex loop edge is combinatorially null-homotopic. -/
theorem single_loop {a : ι} (ha : K.IsEdge a a) :
    K.EdgePathHomotopic (EdgePath.single ha) .nil :=
  single (EdgePathStep.loop_del .nil ha .nil)

/-- Two consecutive edges spanning a `2`-simplex in `K` contract to the third edge. -/
theorem single_append_single {a b c : ι} (hab : K.IsEdge a b) (hbc : K.IsEdge b c)
    (hac : K.IsEdge a c) (ht : K.IsTriangle a b c) :
    K.EdgePathHomotopic ((EdgePath.single hab).append (EdgePath.single hbc))
      (EdgePath.single hac) :=
  single (EdgePathStep.triangle_contract .nil hab hbc hac ht .nil)

/-- An edge path followed by its reverse is combinatorially null-homotopic. -/
theorem append_reverse {u v : ι} (p : K.EdgePath u v) :
    K.EdgePathHomotopic (p.append p.reverse) .nil := by
  induction p with
  | nil => exact .refl _
  | @cons a b w h p ih =>
    have h₁ : K.EdgePathHomotopic
        ((EdgePath.cons h p).append (EdgePath.cons h p).reverse)
        ((EdgePath.single h).append ((p.append p.reverse).append (EdgePath.single h.symm))) := by
      simp only [EdgePath.reverse_cons, EdgePath.single_def, EdgePath.cons_append,
        EdgePath.nil_append, EdgePath.append_assoc]
      exact .refl _
    have h₂ : K.EdgePathHomotopic
        ((EdgePath.single h).append ((p.append p.reverse).append (EdgePath.single h.symm)))
        ((EdgePath.single h).append (EdgePath.single h.symm)) :=
      append_left (EdgePath.single h)
        (by simpa only [EdgePath.nil_append] using append_right ih (EdgePath.single h.symm))
    have h₃ : K.EdgePathHomotopic ((EdgePath.single h).append (EdgePath.single h.symm))
        (EdgePath.single (K.isEdge_self a)) :=
      single_append_single h h.symm (K.isEdge_self a) h.isTriangle_back
    exact h₁.trans (h₂.trans (h₃.trans (single_loop (K.isEdge_self a))))

/-- The reverse of an edge path followed by the path itself is combinatorially null-homotopic. -/
theorem reverse_append {u v : ι} (p : K.EdgePath u v) :
    K.EdgePathHomotopic (p.reverse.append p) .nil := by
  have h := append_reverse p.reverse
  simpa only [EdgePath.reverse_reverse] using h

end EdgePathHomotopic

variable (K) in
/-- Setoid of edge paths from `u` to `v` modulo combinatorial homotopy. -/
def edgePathSetoid (u v : ι) : Setoid (K.EdgePath u v) where
  r := K.EdgePathHomotopic
  iseqv := ⟨EdgePathHomotopic.refl, EdgePathHomotopic.symm, EdgePathHomotopic.trans⟩

variable (K) in
/-- Homotopy classes of combinatorial edge paths in `K` from `u` to `v`. -/
@[expose]
def EdgePathClass (u v : ι) : Type u :=
  Quotient (K.edgePathSetoid u v)

namespace EdgePathClass

/-- Quotient class of an edge path in `K`. -/
def mk {u v : ι} (p : K.EdgePath u v) : K.EdgePathClass u v :=
  Quotient.mk (K.edgePathSetoid u v) p

/-- Identity edge-path class at a vertex `u`. -/
def id (u : ι) : K.EdgePathClass u u :=
  mk .nil

theorem id_def (u : ι) : id (K := K) u = mk .nil := by
  rfl

/-- Class of a single edge `h : K.IsEdge u v`. -/
def ofEdge {u v : ι} (h : K.IsEdge u v) : K.EdgePathClass u v :=
  mk (EdgePath.single h)

theorem ofEdge_def {u v : ι} (h : K.IsEdge u v) : ofEdge h = mk (EdgePath.single h) := by
  rfl

/-- Compose two homotopy classes of edge paths. -/
def comp {u v w : ι} : K.EdgePathClass u v → K.EdgePathClass v w → K.EdgePathClass u w :=
  Quotient.lift₂ (fun p q ↦ mk (p.append q)) fun _ _ _ _ hp hq ↦
    Quotient.sound (EdgePathHomotopic.append hp hq)

@[simp]
theorem mk_cons {u v w : ι} (h : K.IsEdge u v) (p : K.EdgePath v w) :
    mk (.cons h p) = comp (ofEdge h) (mk p) := by
  rfl

/-- Quotient induction principle for `EdgePathClass`. -/
@[elab_as_elim]
theorem ind {u v : ι} {motive : K.EdgePathClass u v → Prop}
    (hmk : ∀ p : K.EdgePath u v, motive (mk p)) (x : K.EdgePathClass u v) : motive x :=
  Quotient.inductionOn x hmk

/-- Simultaneous quotient induction principle for two `EdgePathClass` values. -/
@[elab_as_elim]
theorem ind₂ {u₁ v₁ u₂ v₂ : ι}
    {motive : K.EdgePathClass u₁ v₁ → K.EdgePathClass u₂ v₂ → Prop}
    (hmk : ∀ (p : K.EdgePath u₁ v₁) (q : K.EdgePath u₂ v₂), motive (mk p) (mk q))
    (x : K.EdgePathClass u₁ v₁) (y : K.EdgePathClass u₂ v₂) : motive x y :=
  Quotient.inductionOn₂ x y hmk

/-- Reverse a homotopy class of edge paths. -/
def inv {u v : ι} : K.EdgePathClass u v → K.EdgePathClass v u :=
  Quotient.lift (fun p ↦ mk p.reverse) fun p q h ↦ by
    have h₁ := EdgePathHomotopic.append_left q.reverse
      (EdgePathHomotopic.append_right h p.reverse)
    have h₂ : K.EdgePathHomotopic (q.reverse.append (p.append p.reverse)) q.reverse := by
      simpa only [EdgePath.append_nil] using
        EdgePathHomotopic.append_left q.reverse (EdgePathHomotopic.append_reverse p)
    have h₃ : K.EdgePathHomotopic (q.reverse.append (q.append p.reverse)) p.reverse := by
      rw [← EdgePath.append_assoc]
      simpa only [EdgePath.nil_append] using
        EdgePathHomotopic.append_right (EdgePathHomotopic.reverse_append q) p.reverse
    exact Quotient.sound (h₃.symm.trans (h₁.symm.trans h₂))

@[simp]
theorem comp_mk {u v w : ι} (p : K.EdgePath u v) (q : K.EdgePath v w) :
    comp (mk p) (mk q) = mk (p.append q) := by
  rfl

@[simp]
theorem inv_mk {u v : ι} (p : K.EdgePath u v) : inv (mk p) = mk p.reverse := by
  rfl

@[simp]
theorem id_comp {u v : ι} (x : K.EdgePathClass u v) : comp (id u) x = x :=
  Quotient.inductionOn x fun _ ↦ rfl

@[simp]
theorem comp_id {u v : ι} (x : K.EdgePathClass u v) : comp x (id v) = x :=
  Quotient.inductionOn x fun p ↦ congrArg mk p.append_nil

theorem comp_assoc {u v w z : ι} (x : K.EdgePathClass u v) (y : K.EdgePathClass v w)
    (w' : K.EdgePathClass w z) : comp (comp x y) w' = comp x (comp y w') :=
  Quotient.inductionOn₃ x y w' fun p q r ↦ congrArg mk (p.append_assoc q r)

@[simp]
theorem comp_inv {u v : ι} (x : K.EdgePathClass u v) : comp x (inv x) = id u :=
  Quotient.inductionOn x fun p ↦ Quotient.sound (EdgePathHomotopic.append_reverse p)

@[simp]
theorem inv_comp {u v : ι} (x : K.EdgePathClass u v) : comp (inv x) x = id v :=
  Quotient.inductionOn x fun p ↦ Quotient.sound (EdgePathHomotopic.reverse_append p)

@[simp]
theorem inv_inv {u v : ι} (x : K.EdgePathClass u v) : inv (inv x) = x :=
  Quotient.inductionOn x fun p ↦ congrArg mk p.reverse_reverse

@[simp]
theorem inv_id (u : ι) : inv (id (K := K) u) = id u := by
  rfl

theorem inv_comp_distrib {u v w : ι} (x : K.EdgePathClass u v) (y : K.EdgePathClass v w) :
    inv (comp x y) = comp (inv y) (inv x) :=
  Quotient.inductionOn₂ x y fun p q ↦ congrArg mk (p.reverse_append q)

@[simp]
theorem ofEdge_self (u : ι) : ofEdge (K.isEdge_self u) = id u :=
  Quotient.sound (EdgePathHomotopic.single_loop (K.isEdge_self u))

theorem ofEdge_comp_ofEdge {a b c : ι} (hab : K.IsEdge a b) (hbc : K.IsEdge b c)
    (hac : K.IsEdge a c) (ht : K.IsTriangle a b c) :
    comp (ofEdge hab) (ofEdge hbc) = ofEdge hac :=
  Quotient.sound (EdgePathHomotopic.single_append_single hab hbc hac ht)

@[simp]
theorem ofEdge_comp_symm {a b : ι} (hab : K.IsEdge a b) :
    comp (ofEdge hab) (ofEdge hab.symm) = id a :=
  (ofEdge_comp_ofEdge hab hab.symm (K.isEdge_self a) hab.isTriangle_back).trans (ofEdge_self a)

@[simp]
theorem inv_ofEdge {a b : ι} (hab : K.IsEdge a b) :
    inv (ofEdge hab) = ofEdge hab.symm := by
  rfl

/-- Soundness of the quotient projection `EdgePathClass.mk`. -/
theorem sound {u v : ι} {p q : K.EdgePath u v} (h : K.EdgePathHomotopic p q) :
    mk p = mk q :=
  Quotient.sound h

/-- Exactness of the quotient projection `EdgePathClass.mk`. -/
theorem exact {u v : ι} {p q : K.EdgePath u v} (h : mk p = mk q) :
    K.EdgePathHomotopic p q :=
  Quotient.exact h

/-- Lift a homotopy-invariant function out of `EdgePathClass`. -/
def lift {α : Sort*} {u v : ι} (f : K.EdgePath u v → α)
    (hf : ∀ p q, K.EdgePathHomotopic p q → f p = f q) : K.EdgePathClass u v → α :=
  Quotient.lift f hf

@[simp]
theorem lift_mk {α : Sort*} {u v : ι} (f : K.EdgePath u v → α)
    (hf : ∀ p q, K.EdgePathHomotopic p q → f p = f q) (p : K.EdgePath u v) :
    lift f hf (mk p) = f p := by
  rfl

/-- Transport an edge-path class along endpoint equalities. -/
def cast {u u' v v' : ι} (hu : u = u') (hv : v = v') (x : K.EdgePathClass u v) :
    K.EdgePathClass u' v' :=
  hu ▸ hv ▸ x

@[simp]
theorem cast_rfl {u v : ι} (x : K.EdgePathClass u v) : x.cast rfl rfl = x := by
  rfl

/-- Transporting an edge-path class along endpoint equalities preserves heterogeneous equality. -/
theorem cast_heq {u u' v v' : ι} (hu : u = u') (hv : v = v') (x : K.EdgePathClass u v) :
    HEq (x.cast hu hv) x := by
  subst hu hv
  rfl

/-- Characterization of `EdgePathClass.cast` equality via heterogeneous equality. -/
theorem cast_eq_iff_heq {u u' v v' : ι} (hu : u = u') (hv : v = v')
    (x : K.EdgePathClass u v) (y : K.EdgePathClass u' v') :
    x.cast hu hv = y ↔ HEq x y := by
  subst hu hv
  simp [cast_rfl]

/-- Heterogeneous congruence for `EdgePathClass.id`. -/
theorem id_heq {u₁ u₂ : ι} (hu : u₁ = u₂) :
    HEq (id (K := K) u₁) (id (K := K) u₂) := by
  subst hu
  rfl

/-- Heterogeneous congruence for `EdgePathClass.comp`. -/
theorem comp_heq {u₁ u₂ v₁ v₂ w₁ w₂ : ι} (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
    {x₁ : K.EdgePathClass u₁ v₁} {x₂ : K.EdgePathClass u₂ v₂}
    {y₁ : K.EdgePathClass v₁ w₁} {y₂ : K.EdgePathClass v₂ w₂}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) :
    HEq (x₁.comp y₁) (x₂.comp y₂) := by
  subst hu hv hw
  cases hx
  cases hy
  rfl

end EdgePathClass

variable (K) in
/-- The combinatorial edge-path group of `K` based at `v₀ : ι`, consisting of combinatorial
homotopy classes of closed edge paths at `v₀` under concatenation. -/
abbrev EdgePathGroup (v₀ : ι) : Type u :=
  K.EdgePathClass v₀ v₀

namespace EdgePathGroup

/-- Construct an element of `K.EdgePathGroup v₀` from a closed edge path at `v₀`. -/
def mk {v₀ : ι} (p : K.EdgePath v₀ v₀) : K.EdgePathGroup v₀ :=
  EdgePathClass.mk p

theorem mk_def {v₀ : ι} (p : K.EdgePath v₀ v₀) : mk p = EdgePathClass.mk p := by
  rfl

/-- Group structure on `K.EdgePathGroup v₀` induced by edge-path concatenation. -/
instance instGroup (v₀ : ι) : Group (K.EdgePathGroup v₀) where
  mul := EdgePathClass.comp
  one := EdgePathClass.id v₀
  inv := EdgePathClass.inv
  mul_assoc := EdgePathClass.comp_assoc
  one_mul := EdgePathClass.id_comp
  mul_one := EdgePathClass.comp_id
  inv_mul_cancel := EdgePathClass.inv_comp

theorem mul_def {v₀ : ι} (x y : K.EdgePathGroup v₀) : x * y = EdgePathClass.comp x y := by
  rfl

theorem one_def {v₀ : ι} : (1 : K.EdgePathGroup v₀) = EdgePathClass.id v₀ := by
  rfl

theorem inv_def {v₀ : ι} (x : K.EdgePathGroup v₀) : x⁻¹ = EdgePathClass.inv x := by
  rfl

@[simp]
theorem mk_mul_mk {v₀ : ι} (p q : K.EdgePath v₀ v₀) : mk (p.append q) = mk p * mk q := by
  rfl

@[simp]
theorem mk_nil {v₀ : ι} : mk (.nil : K.EdgePath v₀ v₀) = 1 := by
  rfl

@[simp]
theorem mk_reverse {v₀ : ι} (p : K.EdgePath v₀ v₀) : mk p.reverse = (mk p)⁻¹ := by
  rfl

end EdgePathGroup

/-- Change-of-basepoint isomorphism `K.EdgePathGroup v₀ ≃* K.EdgePathGroup v₁` induced by
conjugating closed edge paths along an edge-path class `γ : K.EdgePathClass v₀ v₁`. -/
def edgePathGroupBasepointMulEquiv {v₀ v₁ : ι} (γ : K.EdgePathClass v₀ v₁) :
    K.EdgePathGroup v₀ ≃* K.EdgePathGroup v₁ where
  toFun x := γ.inv.comp (x.comp γ)
  invFun y := γ.comp (y.comp γ.inv)
  left_inv x := by
    dsimp only
    rw [EdgePathClass.comp_assoc (γ.inv) (x.comp γ) γ.inv, EdgePathClass.comp_assoc x γ γ.inv,
      EdgePathClass.comp_inv, EdgePathClass.comp_id, ← EdgePathClass.comp_assoc,
      EdgePathClass.comp_inv, EdgePathClass.id_comp]
  right_inv y := by
    dsimp only
    rw [EdgePathClass.comp_assoc γ (y.comp γ.inv) γ, EdgePathClass.comp_assoc y γ.inv γ,
      EdgePathClass.inv_comp, EdgePathClass.comp_id, ← EdgePathClass.comp_assoc,
      EdgePathClass.inv_comp, EdgePathClass.id_comp]
  map_mul' x y := by
    rw [EdgePathGroup.mul_def, EdgePathGroup.mul_def]
    simp only [EdgePathClass.comp_assoc]
    rw [← EdgePathClass.comp_assoc γ γ.inv (y.comp γ), EdgePathClass.comp_inv,
      EdgePathClass.id_comp]

end AbstractSimplicialComplex
