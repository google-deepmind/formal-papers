module

public import Mathlib.Combinatorics.Quiver.Covering
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
public import TauCeti.RepresentationTheory.Quiver.Reflection.Basic

/-!
# Regular and Singular Vertices, Infinite Rays, and Simple Purely Infinite Quivers

This module develops regular and singular vertices, infinite directed rays, periodic rays, cycle
exits, return paths, Condition (L), cofinality, and simple purely infinite (SPI) quivers on
universe-polymorphic quivers (`Quiver.{v} V`), building on Mathlib's `Quiver.Star`, `Quiver.Costar`,
and `Quiver.Path.vertices` together with `TauCeti`'s `TauCeti.Quiver.IsSink`,
`TauCeti.Quiver.IsSource`, `TauCeti.Quiver.IsAcyclic`, and `Prefunctor` path transport:

1. **Regular and singular vertices and sink-free quivers (`namespace Quiver`)**: star/costar
   emptiness bridges, `Quiver.IsInfiniteEmitter`, `Quiver.IsRegularVertex`,
   `Quiver.IsSingularVertex`, `Quiver.HasNoSinks`, the sink / regular / infinite-emitter trichotomy,
   finite-star reductions, `Quiver.regularVertices` / `Quiver.singularVertices` complement laws, and
   explicit star/costar equivalences along mutually inverse `Prefunctor`s.
2. **Infinite directed rays (`Quiver.InfinitePath`)**: `head`, `cons`, `drop`, `prefixPath`,
   `segmentPath`, `prependPath`, `Prefunctor.mapInfinitePath`, the sink-free ray criterion
   `Quiver.hasNoSinks_iff_forall_exists_infinitePath`, and periodic infinite rays
   `Quiver.Path.periodicInfinitePath`.
3. **Cycles, exits, return paths, Condition (L), cofinality, and SPI quivers**:
   `Quiver.Path.IsCycle`, `Quiver.Path.IsReturnPath`, `Quiver.Path.HasExit`,
   `Quiver.SupportsTwoReturnPaths`, prefix return-path and minimal-walk cycle extraction,
   `Quiver.EveryCycleHasExit`, `Quiver.ReachesInfinitePath`, `Quiver.IsCofinalQuiver`,
   `Quiver.HasCycle`, `Quiver.IsSimplePurelyInfinite`, SPI structure theorems, and invariance under
   mutually inverse `Prefunctor`s.
4. **Nontrivial 2-vertex witnesses on `Bool`**: `Quiver.CompleteTwoQuiver`,
   `Quiver.DisjointTwoLoopsQuiver`, and `Quiver.InfiniteEmitterTwoQuiver`.

## Main declarations

* `Quiver.IsInfiniteEmitter`, `Quiver.IsRegularVertex`, `Quiver.IsSingularVertex`,
  `Quiver.HasNoSinks`, `Quiver.regularVertices`, `Quiver.singularVertices`,
  `Prefunctor.starEquiv`, `Prefunctor.costarEquiv`.
* `Quiver.InfinitePath`, `Quiver.InfinitePath.head`, `Quiver.InfinitePath.cons`,
  `Quiver.InfinitePath.drop`, `Quiver.InfinitePath.prefixPath`, `Quiver.InfinitePath.segmentPath`,
  `Quiver.InfinitePath.prependPath`, `Prefunctor.mapInfinitePath`,
  `Quiver.hasNoSinks_iff_forall_exists_infinitePath`, `Quiver.Path.periodicInfinitePath`.
* `Quiver.Path.IsCycle`, `Quiver.Path.IsReturnPath`, `Quiver.Path.HasExit`,
  `Quiver.SupportsTwoReturnPaths`, `Quiver.Path.exists_isReturnPath_of_length_pos`,
  `Quiver.EveryCycleHasExit`, `Quiver.ReachesInfinitePath`, `Quiver.IsCofinalQuiver`,
  `Quiver.HasCycle`, `Quiver.hasCycle_iff_exists_length_pos`, `Quiver.IsSimplePurelyInfinite`,
  `Quiver.IsSimplePurelyInfinite.exists_reachable_isCycle_hasExit`,
  `Quiver.IsSimplePurelyInfinite.exists_reachable_supportsTwoReturnPaths`,
  `Quiver.IsSimplePurelyInfinite.hasNoSinks`, `Quiver.IsSimplePurelyInfinite.isRegularVertex`.
* `Quiver.CompleteTwoQuiver`, `Quiver.DisjointTwoLoopsQuiver`, `Quiver.InfiniteEmitterTwoQuiver`.

## References

* Shigeru Kuroda, Tran Giang Nam, *Anick type automorphisms and new irreducible representations
  of Leavitt path algebras*, arXiv:2103.00698 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ### 1. Regular and singular vertices and sink-free quivers -/

namespace Quiver

section RegularAndSingularVertices

variable {V : Type u} [Quiver.{v} V]

/-- Outgoing stars are finite whenever `V` and all outgoing hom-types from `v` are finite. -/
instance instFiniteStar (v : V) [Finite V] [∀ b : V, Finite (v ⟶ b)] : Finite (Star v) := by
  have := Fintype.ofFinite V; have (b : V) := Fintype.ofFinite (v ⟶ b)
  exact Finite.of_fintype (Σ b : V, v ⟶ b)

/-- A vertex `v` is a sink (`TauCeti.Quiver.IsSink v`) iff `Quiver.Star v` is empty. -/
theorem isSink_iff_isEmpty_star {v : V} : TauCeti.Quiver.IsSink v ↔ IsEmpty (Star v) :=
  (TauCeti.Quiver.isSink_iff v).trans isEmpty_sigma.symm

/-- A vertex `v` is not a sink iff its outgoing star `Quiver.Star v` is nonempty. -/
theorem not_isSink_iff_nonempty_star {v : V} : ¬ TauCeti.Quiver.IsSink v ↔ Nonempty (Star v) := by
  rw [isSink_iff_isEmpty_star, not_isEmpty_iff]

/-- A vertex `v` is a source (`TauCeti.Quiver.IsSource v`) iff `Quiver.Costar v` is empty. -/
theorem isSource_iff_isEmpty_costar {v : V} : TauCeti.Quiver.IsSource v ↔ IsEmpty (Costar v) :=
  (TauCeti.Quiver.isSource_iff v).trans isEmpty_sigma.symm

/-- A vertex `v` is an *infinite emitter* if its outgoing star `Quiver.Star v` is infinite. -/
def IsInfiniteEmitter (v : V) : Prop := Infinite (Star v)

/-- Defining equation for `Quiver.IsInfiniteEmitter`. -/
lemma isInfiniteEmitter_def (v : V) : IsInfiniteEmitter v = Infinite (Star v) := rfl

/-- A vertex `v` is an infinite emitter iff `Quiver.Star v` is infinite. -/
@[simp, grind =] theorem isInfiniteEmitter_iff {v : V} :
    IsInfiniteEmitter v ↔ Infinite (Star v) := Iff.rfl

/-- No infinite emitter is a sink. -/
theorem IsInfiniteEmitter.not_isSink {v : V} (hv : IsInfiniteEmitter v) :
    ¬ TauCeti.Quiver.IsSink v :=
  not_isSink_iff_nonempty_star.mpr (@Infinite.nonempty (Star v) hv)

/-- A vertex `v` is *regular* if its outgoing star `Quiver.Star v` is nonempty and finite. -/
def IsRegularVertex (v : V) : Prop := Nonempty (Star v) ∧ Finite (Star v)

/-- Defining equation for `Quiver.IsRegularVertex`. -/
lemma isRegularVertex_def (v : V) : IsRegularVertex v = (Nonempty (Star v) ∧ Finite (Star v)) := rfl

/-- A vertex `v` is regular iff `Quiver.Star v` is nonempty and finite. -/
@[grind =] theorem isRegularVertex_iff_nonempty_star {v : V} :
    IsRegularVertex v ↔ Nonempty (Star v) ∧ Finite (Star v) := Iff.rfl

/-- A vertex `v` is regular iff it emits at least one arrow and `Quiver.Star v` is finite. -/
@[simp, grind =] theorem isRegularVertex_iff {v : V} :
    IsRegularVertex v ↔ (∃ w : V, Nonempty (v ⟶ w)) ∧ Finite (Star v) :=
  and_congr nonempty_sigma Iff.rfl

/-- No regular vertex is a sink. -/
theorem IsRegularVertex.not_isSink {v : V} (hv : IsRegularVertex v) : ¬ TauCeti.Quiver.IsSink v :=
  not_isSink_iff_nonempty_star.mpr hv.1

/-- No regular vertex is an infinite emitter. -/
theorem IsRegularVertex.not_isInfiniteEmitter {v : V} (hv : IsRegularVertex v) :
    ¬ IsInfiniteEmitter v := fun hinf ↦ @not_finite (Star v) hinf hv.2

/-- A vertex `v` is *singular* if it is not regular. -/
def IsSingularVertex (v : V) : Prop := ¬ IsRegularVertex v

/-- Defining equation for `Quiver.IsSingularVertex`. -/
lemma isSingularVertex_def (v : V) : IsSingularVertex v = ¬ IsRegularVertex v := rfl

/-- A vertex `v` is singular iff it is not regular. -/
@[grind =] theorem isSingularVertex_iff_not_isRegularVertex {v : V} :
    IsSingularVertex v ↔ ¬ IsRegularVertex v := Iff.rfl

/-- A vertex `v` is non-singular iff it is regular. -/
@[simp] theorem not_isSingularVertex_iff {v : V} : ¬ IsSingularVertex v ↔ IsRegularVertex v :=
  not_not

/-- **Singular-vertex dichotomy**: `v` is singular iff `v` is a sink or an infinite emitter. -/
theorem isSingularVertex_iff {v : V} :
    IsSingularVertex v ↔ TauCeti.Quiver.IsSink v ∨ IsInfiniteEmitter v := by
  rw [isSingularVertex_iff_not_isRegularVertex, isRegularVertex_iff_nonempty_star, not_and_or,
    ← not_isSink_iff_nonempty_star, not_not, not_finite_iff_infinite, ← isInfiniteEmitter_iff]

/-- Every sink is a singular vertex. -/
theorem isSingularVertex_of_isSink {v : V} (hv : TauCeti.Quiver.IsSink v) : IsSingularVertex v :=
  isSingularVertex_iff.mpr (Or.inl hv)

/-- Every infinite emitter is a singular vertex. -/
theorem IsInfiniteEmitter.isSingularVertex {v : V} (hv : IsInfiniteEmitter v) :
    IsSingularVertex v := isSingularVertex_iff.mpr (Or.inr hv)

/-- **Vertex regularity trichotomy**: every vertex is a sink, regular, or an infinite emitter. -/
theorem sink_or_regular_or_infiniteEmitter (v : V) :
    TauCeti.Quiver.IsSink v ∨ IsRegularVertex v ∨ IsInfiniteEmitter v := by
  by_cases hreg : IsRegularVertex v
  · exact Or.inr (Or.inl hreg)
  · exact (isSingularVertex_iff.mp hreg).imp id Or.inr

/-- When `Quiver.Star v` is finite, `v` is regular iff `v` is not a sink. -/
theorem isRegularVertex_iff_not_isSink {v : V} [Finite (Star v)] :
    IsRegularVertex v ↔ ¬ TauCeti.Quiver.IsSink v := by
  rw [isRegularVertex_iff_nonempty_star, not_isSink_iff_nonempty_star]
  exact ⟨And.left, fun h ↦ ⟨h, ‹Finite (Star v)›⟩⟩

/-- When `Quiver.Star v` is finite, `v` is singular iff `v` is a sink. -/
theorem isSingularVertex_iff_isSink {v : V} [Finite (Star v)] :
    IsSingularVertex v ↔ TauCeti.Quiver.IsSink v := by
  rw [isSingularVertex_iff_not_isRegularVertex, isRegularVertex_iff_not_isSink, not_not]

/-- On a quiver with finite vertices and hom-types, `v` is regular iff `v` is not a sink. -/
theorem isRegularVertex_iff_not_isSink_of_finite [Finite V] [∀ a b : V, Finite (a ⟶ b)] {v : V} :
    IsRegularVertex v ↔ ¬ TauCeti.Quiver.IsSink v := isRegularVertex_iff_not_isSink

/-- A quiver *has no sinks* if no vertex is a sink. -/
def HasNoSinks (V : Type u) [Quiver.{v} V] : Prop := ∀ v : V, ¬ TauCeti.Quiver.IsSink v

/-- Defining equation for `Quiver.HasNoSinks`. -/
lemma hasNoSinks_def (V : Type u) [Quiver.{v} V] :
    HasNoSinks V = ∀ v : V, ¬ TauCeti.Quiver.IsSink v := rfl

/-- `V` has no sinks iff no vertex of `V` is a sink. -/
@[simp, grind =] theorem hasNoSinks_iff : HasNoSinks V ↔ ∀ v : V, ¬ TauCeti.Quiver.IsSink v :=
  Iff.rfl

/-- The set of regular vertices of `V`. -/
def regularVertices (V : Type u) [Quiver.{v} V] : Set V := {v : V | IsRegularVertex v}

/-- Defining equation for `Quiver.regularVertices`. -/
lemma regularVertices_def (V : Type u) [Quiver.{v} V] :
    regularVertices V = {v : V | IsRegularVertex v} := rfl

/-- A vertex `v` belongs to `regularVertices V` iff `IsRegularVertex v`. -/
@[simp, grind =] theorem mem_regularVertices_iff {v : V} :
    v ∈ regularVertices V ↔ IsRegularVertex v := Iff.rfl

/-- The set of singular vertices of `V`. -/
def singularVertices (V : Type u) [Quiver.{v} V] : Set V := {v : V | IsSingularVertex v}

/-- Defining equation for `Quiver.singularVertices`. -/
lemma singularVertices_def (V : Type u) [Quiver.{v} V] :
    singularVertices V = {v : V | IsSingularVertex v} := rfl

/-- A vertex `v` belongs to `singularVertices V` iff `IsSingularVertex v`. -/
@[simp, grind =] theorem mem_singularVertices_iff {v : V} :
    v ∈ singularVertices V ↔ IsSingularVertex v := Iff.rfl

/-- The complement of `regularVertices V` is `singularVertices V`. -/
@[simp] theorem compl_regularVertices : (regularVertices V)ᶜ = singularVertices V := rfl

/-- The complement of `singularVertices V` is `regularVertices V`. -/
@[simp] theorem compl_singularVertices : (singularVertices V)ᶜ = regularVertices V :=
  Set.ext fun _ ↦ not_isSingularVertex_iff

/-- The sets of regular and singular vertices of `V` are disjoint. -/
theorem disjoint_regularVertices_singularVertices :
    Disjoint (regularVertices V) (singularVertices V) :=
  Set.disjoint_iff.mpr fun _ ⟨hreg, hsing⟩ ↦ hsing hreg

/-- Regular and singular vertices partition all vertices of `V`. -/
@[simp] theorem regularVertices_union_singularVertices :
    regularVertices V ∪ singularVertices V = Set.univ := by
  rw [← compl_regularVertices, Set.union_compl_self]

end RegularAndSingularVertices

/-! ### 2. Infinite directed rays, sink-free ray criterion, and periodic infinite rays -/

/-- An *infinite directed ray* in a quiver `V`, given by a vertex sequence `vertex : ℕ → V` and
arrows `arrow n : vertex n ⟶ vertex (n + 1)` for all `n : ℕ`. -/
@[ext]
structure InfinitePath (V : Type u) [Quiver.{v} V] : Type (max u v) where
  /-- The vertex visited at step `n`. -/
  vertex : ℕ → V
  /-- The directed arrow from `vertex n` to `vertex (n + 1)`. -/
  arrow : ∀ n : ℕ, vertex n ⟶ vertex (n + 1)

namespace InfinitePath

variable {V : Type u} [Quiver.{v} V]

/-- Extensionality for `InfinitePath` from pointwise vertex equality and heterogeneous arrow
equality. -/
theorem ext_of_heq {γ₁ γ₂ : InfinitePath V} (hv : ∀ n : ℕ, γ₁.vertex n = γ₂.vertex n)
    (ha : ∀ n : ℕ, γ₁.arrow n ≍ γ₂.arrow n) : γ₁ = γ₂ :=
  InfinitePath.ext (funext hv) (Function.hfunext rfl fun n _ hn ↦ by cases hn; exact ha n)

/-- The initial vertex `γ.vertex 0` of an infinite ray `γ`. -/
def head (γ : InfinitePath V) : V := γ.vertex 0

/-- Defining equation for `Quiver.InfinitePath.head`. -/
lemma head_def (γ : InfinitePath V) : γ.head = γ.vertex 0 := rfl

/-- The initial vertex of `InfinitePath.mk vertex arrow` is `vertex 0`. -/
@[simp, grind =] theorem head_mk (vertex : ℕ → V) (arrow : ∀ n : ℕ, vertex n ⟶ vertex (n + 1)) :
    (InfinitePath.mk vertex arrow).head = vertex 0 := rfl

/-- Prepend a single arrow `e : u ⟶ γ.vertex 0` onto the front of an infinite ray `γ`. -/
def cons (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0) : InfinitePath V where
  vertex | 0 => u | n + 1 => γ.vertex n
  arrow | 0 => e | n + 1 => γ.arrow n

/-- The `0`-th vertex of `γ.cons e` is `u`. -/
@[simp, grind =] theorem cons_vertex_zero (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0) :
    (γ.cons e).vertex 0 = u := rfl

/-- The `(n + 1)`-th vertex of `γ.cons e` is `γ.vertex n`. -/
@[simp, grind =] theorem cons_vertex_succ (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0)
    (n : ℕ) : (γ.cons e).vertex (n + 1) = γ.vertex n := rfl

/-- The `0`-th arrow of `γ.cons e` is `e`. -/
@[simp, grind =] theorem cons_arrow_zero (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0) :
    (γ.cons e).arrow 0 = e := rfl

/-- The `(n + 1)`-th arrow of `γ.cons e` is `γ.arrow n`. -/
@[simp, grind =] theorem cons_arrow_succ (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0)
    (n : ℕ) : (γ.cons e).arrow (n + 1) = γ.arrow n := rfl

/-- The head vertex of `γ.cons e` is `u`. -/
@[simp, grind =] theorem head_cons (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0) :
    (γ.cons e).head = u := rfl

/-- Shift an infinite ray forward by one step, dropping its initial arrow. -/
@[simps] def tail (γ : InfinitePath V) : InfinitePath V where
  vertex n := γ.vertex (n + 1)
  arrow n := γ.arrow (n + 1)

/-- Taking the tail of `γ.cons e` recovers `γ`. -/
@[simp, grind =] theorem tail_cons (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0) :
    (γ.cons e).tail = γ := ext_of_heq (fun _ ↦ rfl) (fun _ ↦ .rfl)

/-- The `k`-shifted infinite ray obtained by dropping the first `k` arrows of `γ`. -/
def drop (γ : InfinitePath V) : ℕ → InfinitePath V
  | 0 => γ
  | k + 1 => γ.tail.drop k

/-- Dropping `0` steps leaves `γ` unchanged. -/
@[simp, grind =] theorem drop_zero (γ : InfinitePath V) : γ.drop 0 = γ := rfl

/-- Dropping `k + 1` steps from `γ` equals dropping `k` steps from `γ.tail`. -/
theorem drop_succ (γ : InfinitePath V) (k : ℕ) : γ.drop (k + 1) = γ.tail.drop k := rfl

/-- Dropping `1` step from `γ.cons e` recovers `γ`. -/
@[simp, grind =] theorem drop_one_cons (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0) :
    (γ.cons e).drop 1 = γ := tail_cons γ e

/-- Shifting by `j + k` steps equals shifting by `j` steps and then by `k` steps. -/
@[simp, grind =] theorem drop_add (γ : InfinitePath V) (j k : ℕ) :
    γ.drop (j + k) = (γ.drop j).drop k := by
  induction j generalizing γ with
  | zero => simp
  | succ j ih => rw [Nat.succ_add, drop_succ, ih, drop_succ]

/-- Dropping `k + 1` steps from `γ.cons e` equals dropping `k` steps from `γ`. -/
theorem drop_succ_cons (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0) (k : ℕ) :
    (γ.cons e).drop (k + 1) = γ.drop k := by rw [drop_succ, tail_cons]

/-- The `n`-th vertex of `γ.drop k` is `γ.vertex (n + k)`. -/
@[simp, grind =] theorem drop_vertex (γ : InfinitePath V) (k n : ℕ) :
    (γ.drop k).vertex n = γ.vertex (n + k) := by
  induction k generalizing γ with
  | zero => simp
  | succ k ih => rw [drop_succ, ih, tail_vertex, Nat.add_assoc]

/-- The head vertex of `γ.drop k` is `γ.vertex k`. -/
@[simp, grind =] theorem head_drop (γ : InfinitePath V) (k : ℕ) :
    (γ.drop k).head = γ.vertex k := by rw [head_def, drop_vertex, Nat.zero_add]

private lemma arrow_index_heq (γ : InfinitePath V) {i j : ℕ} (h : i = j) :
    γ.arrow i ≍ γ.arrow j := by subst h; rfl

/-- The `n`-th arrow of `γ.drop k` is heterogeneously equal to `γ.arrow (n + k)`. -/
theorem drop_arrow_heq (γ : InfinitePath V) (k n : ℕ) :
    (γ.drop k).arrow n ≍ γ.arrow (n + k) := by
  induction k generalizing γ with
  | zero => simp
  | succ k ih => exact (ih γ.tail).trans (arrow_index_heq γ (Nat.add_assoc n k 1))

/-- The finite prefix path of length `n` along `γ` from `γ.vertex 0` to `γ.vertex n`. -/
def prefixPath (γ : InfinitePath V) : ∀ n : ℕ, Path (γ.vertex 0) (γ.vertex n)
  | 0 => Path.nil
  | n + 1 => (γ.prefixPath n).cons (γ.arrow n)

/-- The length-`0` prefix path of `γ` is `Path.nil`. -/
@[simp, grind =] theorem prefixPath_zero (γ : InfinitePath V) : γ.prefixPath 0 = Path.nil := rfl

/-- The `(n + 1)`-step prefix path appends `γ.arrow n` to `γ.prefixPath n`. -/
@[simp, grind =] theorem prefixPath_succ (γ : InfinitePath V) (n : ℕ) :
    γ.prefixPath (n + 1) = (γ.prefixPath n).cons (γ.arrow n) := rfl

/-- The `n`-step prefix path `γ.prefixPath n` has length `n`. -/
@[simp, grind =] theorem length_prefixPath (γ : InfinitePath V) (n : ℕ) :
    (γ.prefixPath n).length = n := by induction n with | zero => rfl | succ n ih => simp [ih]

/-- `γ.vertex 0` reaches every vertex `γ.vertex n` along `γ`. -/
theorem reachable_vertex (γ : InfinitePath V) (n : ℕ) : Reachable (γ.vertex 0) (γ.vertex n) :=
  (γ.prefixPath n).reachable

/-- The finite segment path along `γ` from `γ.vertex m` to `γ.vertex n` whenever `m ≤ n`. -/
def segmentPath (γ : InfinitePath V) {m : ℕ} : ∀ {n : ℕ}, m ≤ n → Path (γ.vertex m) (γ.vertex n)
  | 0, h => Path.nil.cast (congrArg γ.vertex (Nat.eq_zero_of_le_zero h)).symm rfl
  | n + 1, h =>
    if hmn : m = n + 1 then Path.nil.cast (congrArg γ.vertex hmn).symm rfl
    else (γ.segmentPath (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmn))).cons (γ.arrow n)

/-- The trivial segment path from `γ.vertex m` to `γ.vertex m` is `Path.nil`. -/
@[simp, grind =] theorem segmentPath_refl (γ : InfinitePath V) (m : ℕ) :
    γ.segmentPath (le_refl m) = Path.nil := by cases m <;> simp [segmentPath]

/-- Extending a segment path by one step appends `γ.arrow n`. -/
@[simp, grind =] theorem segmentPath_succ_of_le (γ : InfinitePath V) {m n : ℕ} (h : m ≤ n) :
    γ.segmentPath (Nat.le_succ_of_le h) = (γ.segmentPath h).cons (γ.arrow n) := by
  have hne : m ≠ n + 1 := by omega
  simp [segmentPath, hne]

/-- Composing `γ.prefixPath m` with `γ.segmentPath h` yields `γ.prefixPath n`. -/
@[simp, grind =] theorem prefixPath_comp_segmentPath (γ : InfinitePath V) {m n : ℕ} (h : m ≤ n) :
    (γ.prefixPath m).comp (γ.segmentPath h) = γ.prefixPath n := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h; simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
      have hpr : γ.segmentPath h = γ.segmentPath (Nat.le_succ_of_le hmn) := rfl
      rw [hpr, segmentPath_succ_of_le γ hmn, Path.comp_cons, ih hmn, prefixPath_succ]

/-- The segment path from step `m` to step `n` has length `n - m`. -/
@[simp, grind =] theorem length_segmentPath (γ : InfinitePath V) {m n : ℕ} (h : m ≤ n) :
    (γ.segmentPath h).length = n - m := by
  have hlen := congrArg Path.length (γ.prefixPath_comp_segmentPath h)
  rw [Path.length_comp, length_prefixPath, length_prefixPath] at hlen; omega

/-- Right-to-left recursion prepending `p : Path u v` onto `γ` along `v = γ.vertex 0`. -/
protected def prependPathAux {u : V} :
    ∀ {v : V}, Path u v → ∀ (γ : InfinitePath V), v = γ.vertex 0 → InfinitePath V
  | _, .nil, γ, _ => γ
  | _, .cons p e, γ, h => InfinitePath.prependPathAux p (γ.cons (e.cast rfl h)) rfl

/-- Prepend a finite path `p : Path u (γ.vertex 0)` onto the front of an infinite ray `γ`. -/
def prependPath (γ : InfinitePath V) {u : V} (p : Path u (γ.vertex 0)) : InfinitePath V :=
  InfinitePath.prependPathAux p γ rfl

/-- Defining equation for `Quiver.InfinitePath.prependPath`. -/
lemma prependPath_def (γ : InfinitePath V) {u : V} (p : Path u (γ.vertex 0)) :
    γ.prependPath p = InfinitePath.prependPathAux p γ rfl := rfl

/-- Prepending `Path.nil` onto `γ` leaves `γ` unchanged. -/
@[simp, grind =] theorem prependPath_nil (γ : InfinitePath V) : γ.prependPath Path.nil = γ := rfl

/-- Prepending `p.cons e` onto `γ` equals prepending `p` onto `γ.cons e`. -/
@[simp, grind =] theorem prependPath_cons (γ : InfinitePath V) {u b : V} (p : Path u b)
    (e : b ⟶ γ.vertex 0) : γ.prependPath (p.cons e) = (γ.cons e).prependPath p := rfl

private lemma head_prependPathAux {u v : V} (p : Path u v) (γ : InfinitePath V)
    (h : v = γ.vertex 0) : (InfinitePath.prependPathAux p γ h).head = u := by
  induction p generalizing γ with
  | nil => exact h.symm
  | cons p e ih => exact ih (γ.cons (e.cast rfl h)) rfl

/-- The head vertex of `γ.prependPath p` is the source vertex `u` of `p`. -/
@[simp, grind =] theorem head_prependPath (γ : InfinitePath V) {u : V} (p : Path u (γ.vertex 0)) :
    (γ.prependPath p).head = u := head_prependPathAux p γ rfl

private lemma drop_length_prependPathAux {u v : V} (p : Path u v) (γ : InfinitePath V)
    (h : v = γ.vertex 0) : (InfinitePath.prependPathAux p γ h).drop p.length = γ := by
  induction p generalizing γ with
  | nil => rfl
  | cons p e ih =>
    exact (drop_add _ p.length 1).trans
      ((congrArg (·.drop 1) (ih (γ.cons (e.cast rfl h)) rfl)).trans
        (drop_one_cons γ (e.cast rfl h)))

/-- Dropping `p.length` steps from `γ.prependPath p` recovers `γ`. -/
@[simp, grind =] theorem drop_length_prependPath (γ : InfinitePath V) {u : V}
    (p : Path u (γ.vertex 0)) : (γ.prependPath p).drop p.length = γ :=
  drop_length_prependPathAux p γ rfl

end InfinitePath

/-- **Sink-free ray characterization**: `V` has no sinks iff every vertex is the head of an
infinite directed ray in `V`. -/
theorem hasNoSinks_iff_forall_exists_infinitePath {V : Type u} [Quiver.{v} V] :
    HasNoSinks V ↔ ∀ u : V, ∃ γ : InfinitePath V, γ.head = u := by
  constructor
  · intro h u
    let step : ∀ x : V, Star x := fun x ↦ Classical.choice (not_isSink_iff_nonempty_star.mp (h x))
    let vSeq : ℕ → V := fun n ↦ Nat.rec u (fun _ x ↦ (step x).1) n
    exact ⟨⟨vSeq, fun n ↦ (step (vSeq n)).2⟩, rfl⟩
  · intro hrays u
    obtain ⟨γ, hγ⟩ := hrays u
    exact not_isSink_iff_nonempty_star.mpr ⟨⟨γ.vertex 1, (γ.arrow 0).cast hγ rfl⟩⟩

end Quiver

namespace Quiver.Path

section PeriodicAndCycles

variable {V : Type u} [Quiver.{v} V]

/-- The vertex visited at step `k` along `p : Path u w`, clamping to `w` for `k ≥ p.length`. -/
def vertexAt {u : V} : ∀ {w : V}, Path u w → ℕ → V
  | _, .nil, _ => u
  | w, .cons q _, k => if k ≤ q.length then q.vertexAt k else w

/-- Every step along `Path.nil` visits its base vertex `u`. -/
@[simp, grind =] theorem vertexAt_nil (u : V) (k : ℕ) : (Path.nil : Path u u).vertexAt k = u := rfl

/-- For `k ≤ q.length`, step `k` along `q.cons e` coincides with step `k` along `q`. -/
theorem vertexAt_cons_of_le {u x w : V} (q : Path u x) (e : x ⟶ w) {k : ℕ} (hk : k ≤ q.length) :
    (q.cons e).vertexAt k = q.vertexAt k := by simp [vertexAt, hk]

/-- For `q.length < k`, step `k` along `q.cons e` clamps to the target vertex `w`. -/
theorem vertexAt_cons_of_gt {u x w : V} (q : Path u x) (e : x ⟶ w) {k : ℕ} (hk : q.length < k) :
    (q.cons e).vertexAt k = w := by simp [vertexAt, Nat.not_le_of_gt hk]

/-- Step `0` along `p : Path u w` is the source vertex `u`. -/
@[simp, grind =] theorem vertexAt_zero {u w : V} (p : Path u w) : p.vertexAt 0 = u := by
  induction p with | nil => rfl | cons q _ ih => rw [vertexAt_cons_of_le q _ (Nat.zero_le _), ih]

/-- Step `p.length` along `p : Path u w` is the target vertex `w`. -/
@[simp, grind =] theorem vertexAt_length {u w : V} (p : Path u w) : p.vertexAt p.length = w := by
  cases p with | nil => rfl | cons q e => exact vertexAt_cons_of_gt q e (Nat.lt_succ_self _)

/-- Every vertex `p.vertexAt k` belongs to the vertex list `p.vertices`. -/
theorem vertexAt_mem_vertices {u w : V} (p : Path u w) (k : ℕ) : p.vertexAt k ∈ p.vertices := by
  induction p with
  | nil => simp
  | cons q e ih =>
    by_cases hk : k ≤ q.length
    · rw [vertexAt_cons_of_le q e hk]; exact (mem_vertices_cons q e).mpr (Or.inl ih)
    · rw [vertexAt_cons_of_gt q e (Nat.lt_of_not_ge hk)]; exact end_mem_vertices (q.cons e)

/-- The terminal vertex `w` is reachable from every vertex `p.vertexAt k` along `p : Path u w`. -/
theorem reachable_vertexAt_end {u w : V} (p : Path u w) (k : ℕ) : Reachable (p.vertexAt k) w := by
  induction p with
  | nil => exact Reachable.refl u
  | cons q e ih =>
    by_cases hk : k ≤ q.length
    · rw [vertexAt_cons_of_le q e hk]; exact ih.trans e.reachable
    · rw [vertexAt_cons_of_gt q e (Nat.lt_of_not_ge hk)]

/-- The `k`-th directed arrow along `p : Path u w` for `k < p.length`. -/
def arrowAt {u : V} : ∀ {w : V} (p : Path u w) {k : ℕ},
    k < p.length → (p.vertexAt k ⟶ p.vertexAt (k + 1))
  | _, .nil, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, .cons q e, k, hk =>
    if hkq : k < q.length then
      (q.arrowAt hkq).cast
        (vertexAt_cons_of_le q e (Nat.le_of_lt hkq)).symm (vertexAt_cons_of_le q e hkq).symm
    else
      have hkeq : k = q.length := by simp only [length_cons] at hk; omega
      e.cast (by rw [hkeq, vertexAt_cons_of_le q e (le_refl _), vertexAt_length])
        (by rw [hkeq, vertexAt_cons_of_gt q e (Nat.lt_succ_self _)])

private lemma arrowAt_index_heq {u w : V} (p : Path u w) {i j : ℕ} (hij : i = j)
    (hi : i < p.length) (hj : j < p.length) : p.arrowAt hi ≍ p.arrowAt hj := by subst hij; rfl

/-- Modular wrap-around vertex identity `c.vertexAt (n % m + 1) = c.vertexAt ((n + 1) % m)`. -/
theorem vertexAt_succ_mod {v : V} (c : Path v v) (hc : 0 < c.length) (n : ℕ) :
    c.vertexAt (n % c.length + 1) = c.vertexAt ((n + 1) % c.length) := by
  have hlt := Nat.mod_lt n hc
  by_cases hsucc : n % c.length + 1 = c.length
  · have hdvd : c.length ∣ n + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, hsucc, Nat.mod_self]
    rw [hsucc, vertexAt_length, Nat.mod_eq_zero_of_dvd hdvd, vertexAt_zero]
  · have hmod : (n + 1) % c.length = n % c.length + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]

/-- The *periodic infinite ray* `c^\infty` generated by repeating a positive-length closed path
`c : Path v v` modulo `c.length`. -/
@[simps] def periodicInfinitePath {v : V} (c : Path v v) (hc : 0 < c.length) : InfinitePath V where
  vertex n := c.vertexAt (n % c.length)
  arrow n := (c.arrowAt (Nat.mod_lt n hc)).cast rfl (vertexAt_succ_mod c hc n)

/-- Defining equation for `Quiver.Path.periodicInfinitePath`. -/
lemma periodicInfinitePath_def {v : V} (c : Path v v) (hc : 0 < c.length) :
    c.periodicInfinitePath hc = ⟨fun n ↦ c.vertexAt (n % c.length),
      fun n ↦ (c.arrowAt (Nat.mod_lt n hc)).cast rfl (vertexAt_succ_mod c hc n)⟩ := rfl

/-- The head vertex of `c.periodicInfinitePath hc` is the base vertex `v` of `c`. -/
@[simp, grind =] theorem head_periodicInfinitePath {v : V} (c : Path v v) (hc : 0 < c.length) :
    (c.periodicInfinitePath hc).head = v := by simp [InfinitePath.head_def]

/-- Shifting `c.periodicInfinitePath hc` by `c.length` recovers `c.periodicInfinitePath hc`. -/
@[simp, grind =] theorem drop_length_periodicInfinitePath {v : V} (c : Path v v)
    (hc : 0 < c.length) :
    (c.periodicInfinitePath hc).drop c.length = c.periodicInfinitePath hc := by
  refine InfinitePath.ext_of_heq (fun n ↦ by simp [Nat.add_mod_right]) fun n ↦ ?_
  refine ((c.periodicInfinitePath hc).drop_arrow_heq c.length n).trans ?_
  dsimp [periodicInfinitePath]
  exact (Hom.cast_heq _ _ _).trans <|
    (arrowAt_index_heq c (Nat.add_mod_right n c.length) _ _).trans (Hom.cast_heq _ _ _).symm

/-- Every vertex visited by `c.periodicInfinitePath hc` belongs to `c.vertices`. -/
theorem periodicInfinitePath_vertex_mem_vertices {v : V} (c : Path v v) (hc : 0 < c.length)
    (n : ℕ) : (c.periodicInfinitePath hc).vertex n ∈ c.vertices :=
  c.vertexAt_mem_vertices (n % c.length)

/-- Every vertex visited by `c.periodicInfinitePath hc` reaches the base vertex `v`. -/
theorem reachable_periodicInfinitePath_vertex {v : V} (c : Path v v) (hc : 0 < c.length) (n : ℕ) :
    Reachable ((c.periodicInfinitePath hc).vertex n) v :=
  c.reachable_vertexAt_end (n % c.length)

/-! ### 3. Cycles, exits, return paths, Condition (L), cofinality, and SPI quivers -/

/-- A closed path `c : Path v v` is a *(vertex-simple) cycle* if `0 < c.length` and
`c.vertices.dropLast` has no duplicate vertices. -/
def IsCycle {v : V} (c : Path v v) : Prop := 0 < c.length ∧ c.vertices.dropLast.Nodup

/-- Defining equation for `Quiver.Path.IsCycle`. -/
lemma isCycle_def {v : V} (c : Path v v) :
    c.IsCycle = (0 < c.length ∧ c.vertices.dropLast.Nodup) := rfl

/-- `c : Path v v` is a cycle iff `0 < c.length` and `c.vertices.dropLast` has no duplicates. -/
@[grind =] theorem isCycle_iff {v : V} {c : Path v v} :
    c.IsCycle ↔ 0 < c.length ∧ c.vertices.dropLast.Nodup := Iff.rfl

/-- Every cycle has positive length. -/
theorem IsCycle.length_pos {v : V} {c : Path v v} (hc : c.IsCycle) : 0 < c.length := hc.1

/-- The stationary path `Path.nil` is not a cycle. -/
@[simp] theorem not_isCycle_nil (v : V) : ¬ (Path.nil : Path v v).IsCycle :=
  fun h ↦ Nat.lt_irrefl 0 h.1

/-- Every self-loop arrow `e : v ⟶ v` forms a cycle `e.toPath`. -/
@[simp] theorem isCycle_toPath {v : V} (e : v ⟶ v) : e.toPath.IsCycle := by simp [isCycle_iff]

/-- Casting a closed path along a vertex equality preserves `IsCycle`. -/
@[simp] theorem isCycle_cast {v v' : V} (hv : v = v') (c : Path v v) :
    (c.cast hv hv).IsCycle ↔ c.IsCycle := by subst hv; rfl

/-- Cyclic rotation of a composite closed path `p.comp q` preserves `IsCycle`. -/
theorem isCycle_comp_comm {u v : V} (p : Path u v) (q : Path v u) :
    (p.comp q).IsCycle ↔ (q.comp p).IsCycle := by
  simp only [isCycle_iff, length_comp, vertices_comp,
    List.dropLast_append_of_ne_nil q.vertices_ne_nil,
    List.dropLast_append_of_ne_nil p.vertices_ne_nil]
  exact and_congr (by rw [Nat.add_comm]) List.perm_append_comm.nodup_iff

/-- The base vertex of any cycle is not a sink. -/
theorem IsCycle.not_isSink {v : V} {c : Path v v} (hc : c.IsCycle) :
    ¬ TauCeti.Quiver.IsSink v := fun hv ↦ by
  have hp := hc.length_pos; rw [hv.path_self_eq_nil c] at hp; exact Nat.lt_irrefl 0 hp

/-- A closed path `c : Path v v` is a *return path* based at `v` if `0 < c.length` and `v` does not
occur at any interior vertex `c.vertices.tail.dropLast`. -/
def IsReturnPath {v : V} (c : Path v v) : Prop := 0 < c.length ∧ v ∉ c.vertices.tail.dropLast

/-- Defining equation for `Quiver.Path.IsReturnPath`. -/
lemma isReturnPath_def {v : V} (c : Path v v) :
    c.IsReturnPath = (0 < c.length ∧ v ∉ c.vertices.tail.dropLast) := rfl

/-- `c : Path v v` is a return path iff `0 < c.length` and `v ∉ c.vertices.tail.dropLast`. -/
@[grind =] theorem isReturnPath_iff {v : V} {c : Path v v} :
    c.IsReturnPath ↔ 0 < c.length ∧ v ∉ c.vertices.tail.dropLast := Iff.rfl

/-- Every return path has positive length. -/
theorem IsReturnPath.length_pos {v : V} {c : Path v v} (hc : c.IsReturnPath) : 0 < c.length := hc.1

/-- The stationary path `Path.nil` is not a return path. -/
@[simp] theorem not_isReturnPath_nil (v : V) : ¬ (Path.nil : Path v v).IsReturnPath :=
  fun h ↦ Nat.lt_irrefl 0 h.1

/-- Every self-loop arrow `e : v ⟶ v` forms a return path `e.toPath`. -/
@[simp] theorem isReturnPath_toPath {v : V} (e : v ⟶ v) : e.toPath.IsReturnPath := by
  simp [isReturnPath_iff]

/-- Casting a closed path along a vertex equality preserves `IsReturnPath`. -/
@[simp] theorem isReturnPath_cast {v v' : V} (hv : v = v') (c : Path v v) :
    (c.cast hv hv).IsReturnPath ↔ c.IsReturnPath := by subst hv; rfl

private lemma dropLast_vertices_eq_cons_tail_dropLast {u w : V} {p : Path u w}
    (hp : 0 < p.length) : p.vertices.dropLast = u :: p.vertices.tail.dropLast := by
  have hcons : p.vertices = u :: p.vertices.tail :=
    (List.cons_head_tail p.vertices_ne_nil).symm.trans
      (congrArg (· :: p.vertices.tail) (p.vertices_head_eq p.vertices_ne_nil))
  have htail_ne : p.vertices.tail ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_tail, vertices_length]; omega
  exact (congrArg List.dropLast hcons).trans (List.dropLast_cons_of_ne_nil htail_ne)

/-- Every vertex-simple cycle is a return path at its base vertex. -/
theorem IsCycle.isReturnPath {v : V} {c : Path v v} (hc : c.IsCycle) : c.IsReturnPath := by
  have hnodup := hc.2
  rw [dropLast_vertices_eq_cons_tail_dropLast hc.1, List.nodup_cons] at hnodup
  exact ⟨hc.1, hnodup.1⟩

/-- `f.toPath.comp q` is a return path at `x` iff `x` does not occur in `q.vertices.dropLast`. -/
theorem isReturnPath_toPath_comp_iff {x z : V} (f : x ⟶ z) (q : Path z x) :
    (f.toPath.comp q).IsReturnPath ↔ x ∉ q.vertices.dropLast := by simp [isReturnPath_iff]

private lemma exists_eq_comp_lt_length_of_mem_dropLast {a b x : V} {p : Path a b}
    (hx : x ∈ p.vertices.dropLast) :
    ∃ (p₁ : Path a x) (p₂ : Path x b), p = p₁.comp p₂ ∧ p₁.length < p.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi_vert : i < p.vertices.length := by simp at hi ⊢; omega
  obtain ⟨w, p₁, p₂, hp, hlen, hw⟩ := p.exists_eq_comp_and_length_eq_of_lt_length i hi_vert
  have hwx : w = p.vertices.dropLast[i] := by rw [hw, List.getElem_dropLast]
  subst hwx; simp only [List.length_dropLast, vertices_length] at hi; exact ⟨p₁, p₂, hp, by omega⟩

/-- Every reachable target `b` from `a` is reached by a path avoiding `b` prior to its end. -/
theorem exists_path_notMem_dropLast_of_reachable {a b : V} (h : Reachable a b) :
    ∃ q : Path a b, b ∉ q.vertices.dropLast := by
  classical
  obtain ⟨p⟩ := h
  suffices ∀ (n : ℕ) (p : Path a b), p.length = n → ∃ q : Path a b, b ∉ q.vertices.dropLast from
    this p.length p rfl
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro p hp
  by_cases hb : b ∈ p.vertices.dropLast
  · obtain ⟨p₁, _, _, hlt⟩ := exists_eq_comp_lt_length_of_mem_dropLast hb
    exact ih p₁.length (hp ▸ hlt) p₁ rfl
  · exact ⟨p, hb⟩

/-- **Prefix return-path extraction**: every closed path `c : Path v v` of positive length begins
with a return path `r : Path v v`. -/
theorem exists_isReturnPath_of_length_pos {v : V} {c : Path v v} (hc : 0 < c.length) :
    ∃ r p : Path v v, c = r.comp p ∧ r.IsReturnPath := by
  classical
  suffices ∀ (n : ℕ) (c : Path v v), c.length = n → 0 < n →
      ∃ r p : Path v v, c = r.comp p ∧ r.IsReturnPath from this c.length c rfl hc
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro c hlen hpos
  by_cases hv : v ∈ c.vertices.tail.dropLast
  · obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hv
    have hj_len : j + 1 < c.length := by
      simp only [List.length_dropLast, List.length_tail, vertices_length] at hj; omega
    have hj_vert : j + 1 < c.vertices.length := by simp; omega
    have hj_tail : j < c.vertices.tail.length := by simp; omega
    obtain ⟨w, p₁, p₂, hcp, hp₁, hw⟩ :=
      c.exists_eq_comp_and_length_eq_of_lt_length (j + 1) hj_vert
    have hwv : w = v := hw.trans <| (List.getElem_tail hj_tail).symm.trans <|
      (List.getElem_dropLast hj).symm.trans hvj
    subst hwv
    obtain ⟨r, q, rfl, hr⟩ := ih (j + 1) (hlen ▸ hj_len) p₁ hp₁ (Nat.succ_pos j)
    exact ⟨r, q.comp p₂, hcp.trans (comp_assoc r q p₂), hr⟩
  · exact ⟨c, Path.nil, rfl, hlen ▸ hpos, hv⟩

private lemma exists_closed_subpath_of_not_nodup {a b : V} {q : Path a b}
    (h : ¬ q.vertices.Nodup) : ∃ (w : V) (r : Path w w), 0 < r.length ∧ r.length ≤ q.length := by
  induction q with
  | nil => simp at h
  | @cons y z q' f ih =>
    rw [vertices_cons, List.nodup_concat] at h
    by_cases hz : z ∈ q'.vertices
    · obtain ⟨q₁, q₂, rfl⟩ := q'.exists_eq_comp_of_mem_vertices hz
      exact ⟨z, q₂.cons f, by simp, by simp⟩
    · obtain ⟨w, r, hpos, hle⟩ := ih (fun hnd ↦ h ⟨hz, hnd⟩)
      exact ⟨w, r, hpos, Nat.le_succ_of_le hle⟩

/-- Every closed path of positive length in `V` yields a vertex-simple cycle in `V`. -/
theorem exists_isCycle_of_length_pos {v : V} {c : Path v v} (hc : 0 < c.length) :
    ∃ (w : V) (c' : Path w w), c'.IsCycle := by
  classical
  suffices ∀ (n : ℕ) {v : V} (c : Path v v), c.length = n → 0 < n →
      ∃ (w : V) (c' : Path w w), c'.IsCycle from this c.length c rfl hc
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro v c hlen hpos
  by_cases hnodup : c.vertices.dropLast.Nodup
  · exact ⟨v, c, hlen ▸ hpos, hnodup⟩
  · cases c with
    | nil => simp at hlen; omega
    | cons p e =>
      rw [vertices_cons, List.concat_eq_append, List.dropLast_concat] at hnodup
      obtain ⟨w, r, hr_pos, hr_le⟩ := exists_closed_subpath_of_not_nodup hnodup
      exact ih r.length (by simp at hlen; omega) r rfl hr_pos

/-- Equal paths beginning with `e.toPath` and `f.toPath` have equal initial star elements. -/
theorem star_mk_eq_of_toPath_comp_eq {u y z w : V} {e : u ⟶ y} {f : u ⟶ z}
    {p₁ : Path y w} {p₂ : Path z w} (h : e.toPath.comp p₁ = f.toPath.comp p₂) :
    (⟨y, e⟩ : Star u) = ⟨z, f⟩ := by
  induction p₁ with
  | nil =>
    cases p₂ with
    | nil =>
      simp only [comp_nil] at h; obtain rfl := eq_of_heq (Path.hom_heq_of_cons_eq_cons h); rfl
    | cons p₂' g =>
      have hlen := congrArg Path.length h
      simp only [length_comp, length_toPath, length_cons, length_nil] at hlen; omega
  | cons p₁' g₁ ih =>
    cases p₂ with
    | nil =>
      have hlen := congrArg Path.length h
      simp only [length_comp, length_toPath, length_cons, length_nil] at hlen; omega
    | cons p₂' g₂ =>
      simp only [comp_cons] at h
      have hw := Path.obj_eq_of_cons_eq_cons h; subst hw
      exact ih (eq_of_heq (Path.heq_of_cons_eq_cons h))

/-- A finite path `p : Path u v` *has an exit* if some arrow `e : x ⟶ y` traversed along `p`
shares its source `x` with a distinct outgoing arrow `(z, f) ≠ (y, e)` in `Quiver.Star x`. -/
def HasExit {u v : V} (p : Path u v) : Prop :=
  ∃ (x y z : V) (p₁ : Path u x) (e : x ⟶ y) (p₂ : Path y v) (f : x ⟶ z),
    p = (p₁.cons e).comp p₂ ∧ (⟨z, f⟩ : Star x) ≠ ⟨y, e⟩

/-- Defining equation for `Quiver.Path.HasExit`. -/
lemma hasExit_def {u v : V} (p : Path u v) :
    p.HasExit = ∃ (x y z : V) (p₁ : Path u x) (e : x ⟶ y) (p₂ : Path y v) (f : x ⟶ z),
      p = (p₁.cons e).comp p₂ ∧ (⟨z, f⟩ : Star x) ≠ ⟨y, e⟩ := rfl

/-- `p : Path u v` has an exit iff some traversed arrow `e : x ⟶ y` admits a distinct star arrow
`(z, f) ≠ (y, e)` at `x`. -/
@[grind =] theorem hasExit_iff {u v : V} {p : Path u v} :
    p.HasExit ↔ ∃ (x y z : V) (p₁ : Path u x) (e : x ⟶ y) (p₂ : Path y v) (f : x ⟶ z),
      p = (p₁.cons e).comp p₂ ∧ (⟨z, f⟩ : Star x) ≠ ⟨y, e⟩ := Iff.rfl

/-- The stationary path `Path.nil` has no exit. -/
@[simp, grind =] theorem hasExit_nil (u : V) : (Path.nil : Path u u).HasExit ↔ False := by
  rw [iff_false, hasExit_iff]
  rintro ⟨_, _, _, p₁, e, p₂, _, h, _⟩
  have hlen := congrArg Path.length h
  simp only [length_nil, length_comp, length_cons] at hlen; omega

/-- `p.cons e` has an exit iff `p` has an exit or `x` emits an arrow distinct from `e`. -/
@[simp, grind =] theorem hasExit_cons {u x v : V} (p : Path u x) (e : x ⟶ v) :
    (p.cons e).HasExit ↔ p.HasExit ∨ ∃ (z : V) (f : x ⟶ z), (⟨z, f⟩ : Star x) ≠ ⟨v, e⟩ := by
  constructor
  · rintro ⟨x', y', z, p₁, e', p₂, f, h, hne⟩
    cases p₂ with
    | nil =>
      simp only [comp_nil] at h
      have hx := Path.obj_eq_of_cons_eq_cons h; subst hx
      obtain rfl := eq_of_heq (Path.hom_heq_of_cons_eq_cons h); exact Or.inr ⟨z, f, hne⟩
    | cons p₂' e₂ =>
      simp only [comp_cons] at h
      have hx := Path.obj_eq_of_cons_eq_cons h; subst hx
      exact Or.inl ⟨x', y', z, p₁, e', p₂', f, eq_of_heq (Path.heq_of_cons_eq_cons h), hne⟩
  · rintro (⟨x', y', z, p₁, e', p₂, f, rfl, hne⟩ | ⟨z, f, hne⟩)
    · exact ⟨x', y', z, p₁, e', p₂.cons e, f, rfl, hne⟩
    · exact ⟨x, v, z, p, e, Path.nil, f, rfl, hne⟩

/-- A single-arrow path `e.toPath` has an exit iff `u` emits another arrow distinct from `e`. -/
@[simp, grind =] theorem hasExit_toPath {u v : V} (e : u ⟶ v) :
    e.toPath.HasExit ↔ ∃ (z : V) (f : u ⟶ z), (⟨z, f⟩ : Star u) ≠ ⟨v, e⟩ := by simp [Hom.toPath]

/-- A composite path `p.comp q` has an exit iff `p` or `q` has an exit. -/
@[simp, grind =] theorem hasExit_comp {u v w : V} (p : Path u v) (q : Path v w) :
    (p.comp q).HasExit ↔ p.HasExit ∨ q.HasExit := by
  induction q with
  | nil => simp
  | cons q' e ih => rw [comp_cons, hasExit_cons, ih, or_assoc, ← hasExit_cons]

/-- Casting a path along endpoint equalities preserves `HasExit`. -/
@[simp] theorem hasExit_cast {u u' v v' : V} (hu : u = u') (hv : v = v') (p : Path u v) :
    (p.cast hu hv).HasExit ↔ p.HasExit := by subst hu hv; rfl

end PeriodicAndCycles

end Quiver.Path

namespace Quiver

section SimplePurelyInfinite

variable {V : Type u} [Quiver.{v} V]

/-- A vertex `v : V` *supports two return paths* if there exist two distinct return paths at `v`. -/
def SupportsTwoReturnPaths (v : V) : Prop :=
  ∃ r₁ r₂ : Path v v, r₁.IsReturnPath ∧ r₂.IsReturnPath ∧ r₁ ≠ r₂

/-- Defining equation for `Quiver.SupportsTwoReturnPaths`. -/
lemma supportsTwoReturnPaths_def (v : V) :
    SupportsTwoReturnPaths v =
      ∃ r₁ r₂ : Path v v, r₁.IsReturnPath ∧ r₂.IsReturnPath ∧ r₁ ≠ r₂ := rfl

/-- `v` supports two return paths iff there exist two distinct return paths based at `v`. -/
@[simp, grind =] theorem supportsTwoReturnPaths_iff {v : V} :
    SupportsTwoReturnPaths v ↔
      ∃ r₁ r₂ : Path v v, r₁.IsReturnPath ∧ r₂.IsReturnPath ∧ r₁ ≠ r₂ := Iff.rfl

/-- **Condition (L)**: every directed cycle in `V` has an exit. -/
def EveryCycleHasExit (V : Type u) [Quiver.{v} V] : Prop :=
  ∀ (v : V) (c : Path v v), c.IsCycle → c.HasExit

/-- Defining equation for `Quiver.EveryCycleHasExit`. -/
lemma everyCycleHasExit_def (V : Type u) [Quiver.{v} V] :
    EveryCycleHasExit V = ∀ (v : V) (c : Path v v), c.IsCycle → c.HasExit := rfl

/-- `V` satisfies Condition (L) iff every cycle in `V` has an exit. -/
@[simp, grind =] theorem everyCycleHasExit_iff :
    EveryCycleHasExit V ↔ ∀ (v : V) (c : Path v v), c.IsCycle → c.HasExit := Iff.rfl

/-- A vertex `u : V` *reaches* an infinite ray `γ` if `u` reaches `γ.vertex n` for some `n : ℕ`. -/
def ReachesInfinitePath (u : V) (γ : InfinitePath V) : Prop := ∃ n : ℕ, Reachable u (γ.vertex n)

/-- Defining equation for `Quiver.ReachesInfinitePath`. -/
lemma reachesInfinitePath_def (u : V) (γ : InfinitePath V) :
    ReachesInfinitePath u γ = ∃ n : ℕ, Reachable u (γ.vertex n) := rfl

/-- `u` reaches infinite ray `γ` iff `u` reaches `γ.vertex n` for some `n : ℕ`. -/
@[simp, grind =] theorem reachesInfinitePath_iff {u : V} {γ : InfinitePath V} :
    ReachesInfinitePath u γ ↔ ∃ n : ℕ, Reachable u (γ.vertex n) := Iff.rfl

/-- A quiver `V` is *cofinal* if every vertex reaches every singular vertex and reaches every
infinite directed ray in `V`. -/
def IsCofinalQuiver (V : Type u) [Quiver.{v} V] : Prop :=
  (∀ u v : V, IsSingularVertex v → Reachable u v) ∧
    ∀ (u : V) (γ : InfinitePath V), ReachesInfinitePath u γ

/-- Defining equation for `Quiver.IsCofinalQuiver`. -/
lemma isCofinalQuiver_def (V : Type u) [Quiver.{v} V] :
    IsCofinalQuiver V = ((∀ u v : V, IsSingularVertex v → Reachable u v) ∧
      ∀ (u : V) (γ : InfinitePath V), ReachesInfinitePath u γ) := rfl

/-- `V` is cofinal iff every vertex reaches every singular vertex and every infinite ray. -/
@[simp, grind =] theorem isCofinalQuiver_iff :
    IsCofinalQuiver V ↔ (∀ u v : V, IsSingularVertex v → Reachable u v) ∧
      ∀ (u : V) (γ : InfinitePath V), ReachesInfinitePath u γ := Iff.rfl

/-- In a cofinal quiver, every vertex reaches the base of every positive-length closed path. -/
theorem IsCofinalQuiver.reachable_of_length_pos (h : IsCofinalQuiver V) (u : V) {v : V}
    {c : Path v v} (hc : 0 < c.length) : Reachable u v := by
  obtain ⟨n, hn⟩ := h.2 u (c.periodicInfinitePath hc)
  exact hn.trans (c.reachable_periodicInfinitePath_vertex hc n)

/-- A quiver `V` *has a cycle* if it possesses at least one vertex-simple directed cycle. -/
def HasCycle (V : Type u) [Quiver.{v} V] : Prop := ∃ (v : V) (c : Path v v), c.IsCycle

/-- Defining equation for `Quiver.HasCycle`. -/
lemma hasCycle_def (V : Type u) [Quiver.{v} V] : HasCycle V = ∃ (v : V) (c : Path v v), c.IsCycle :=
  rfl

/-- `V` has a cycle iff there exists a vertex-simple cycle `c : Path v v` in `V`. -/
@[simp, grind =] theorem hasCycle_iff : HasCycle V ↔ ∃ (v : V) (c : Path v v), c.IsCycle := Iff.rfl

/-- **Cycle existence criterion**: `V` has a vertex-simple cycle iff `V` contains a closed path of
positive length. -/
theorem hasCycle_iff_exists_length_pos :
    HasCycle V ↔ ∃ (v : V) (c : Path v v), 0 < c.length :=
  ⟨fun ⟨v, c, hc⟩ ↦ ⟨v, c, hc.length_pos⟩,
   fun ⟨_, _, hc⟩ ↦ Path.exists_isCycle_of_length_pos hc⟩

/-- `V` has a directed cycle iff `V` is not acyclic (`¬ TauCeti.Quiver.IsAcyclic V`). -/
theorem hasCycle_iff_not_isAcyclic : HasCycle V ↔ ¬ TauCeti.Quiver.IsAcyclic V := by
  rw [hasCycle_iff_exists_length_pos, TauCeti.Quiver.isAcyclic_iff_forall_not_length_pos]
  push Not; rfl

/-- A quiver `V` is *simple purely infinite (SPI)* if every cycle has an exit (Condition (L)), `V`
is cofinal, and `V` contains at least one cycle. -/
def IsSimplePurelyInfinite (V : Type u) [Quiver.{v} V] : Prop :=
  EveryCycleHasExit V ∧ IsCofinalQuiver V ∧ HasCycle V

/-- Defining equation for `Quiver.IsSimplePurelyInfinite`. -/
lemma isSimplePurelyInfinite_def (V : Type u) [Quiver.{v} V] :
    IsSimplePurelyInfinite V = (EveryCycleHasExit V ∧ IsCofinalQuiver V ∧ HasCycle V) := rfl

/-- `V` is simple purely infinite iff `EveryCycleHasExit V`, `IsCofinalQuiver V`, and
`HasCycle V`. -/
@[simp, grind =] theorem isSimplePurelyInfinite_iff :
    IsSimplePurelyInfinite V ↔ EveryCycleHasExit V ∧ IsCofinalQuiver V ∧ HasCycle V := Iff.rfl

/-- Every simple purely infinite quiver satisfies Condition (L). -/
theorem IsSimplePurelyInfinite.everyCycleHasExit (h : IsSimplePurelyInfinite V) :
    EveryCycleHasExit V := h.1

/-- Every simple purely infinite quiver is cofinal. -/
theorem IsSimplePurelyInfinite.isCofinalQuiver (h : IsSimplePurelyInfinite V) :
    IsCofinalQuiver V := h.2.1

/-- Every simple purely infinite quiver has a cycle. -/
theorem IsSimplePurelyInfinite.hasCycle (h : IsSimplePurelyInfinite V) : HasCycle V := h.2.2

/-- Every vertex in an SPI quiver reaches the base of a cycle that has an exit. -/
theorem IsSimplePurelyInfinite.exists_reachable_isCycle_hasExit (h : IsSimplePurelyInfinite V)
    (u : V) : ∃ (v : V) (c : Path v v), c.IsCycle ∧ c.HasExit ∧ Reachable u v := by
  obtain ⟨v, c, hc⟩ := h.hasCycle
  exact ⟨v, c, hc, h.everyCycleHasExit v c hc, h.isCofinalQuiver.reachable_of_length_pos u hc.1⟩

/-- Every vertex in an SPI quiver reaches a vertex supporting two distinct return paths. -/
theorem IsSimplePurelyInfinite.exists_reachable_supportsTwoReturnPaths
    (h : IsSimplePurelyInfinite V) (u : V) :
    ∃ x : V, Reachable u x ∧ SupportsTwoReturnPaths x := by
  obtain ⟨v, c, hc, hexit, huv⟩ := h.exists_reachable_isCycle_hasExit u
  obtain ⟨x, y, z, c₁, e, c₂, f, hc_eq, hne⟩ := Path.hasExit_iff.mp hexit
  have hux : Reachable u x := huv.trans c₁.reachable
  have hzx : Reachable z x :=
    (h.isCofinalQuiver.reachable_of_length_pos z hc.1).trans c₁.reachable
  obtain ⟨q, hq⟩ := Path.exists_path_notMem_dropLast_of_reachable hzx
  have hc' : (c₁.comp (e.toPath.comp c₂)).IsCycle := by
    rwa [← Path.comp_assoc, Path.comp_toPath_eq_cons, ← hc_eq]
  have hr₁_cyc : ((e.toPath.comp c₂).comp c₁).IsCycle :=
    (Path.isCycle_comp_comm c₁ (e.toPath.comp c₂)).mp hc'
  let r₁ : Path x x := e.toPath.comp (c₂.comp c₁)
  let r₂ : Path x x := f.toPath.comp q
  have hr₁ : r₁.IsReturnPath := by
    rw [show r₁ = (e.toPath.comp c₂).comp c₁ from (Path.comp_assoc _ _ _).symm]
    exact hr₁_cyc.isReturnPath
  exact ⟨x, hux, r₁, r₂, hr₁, (Path.isReturnPath_toPath_comp_iff f q).mpr hq,
    fun heq ↦ hne (Path.star_mk_eq_of_toPath_comp_eq heq).symm⟩

/-- A simple purely infinite quiver has no sinks. -/
theorem IsSimplePurelyInfinite.hasNoSinks (h : IsSimplePurelyInfinite V) : HasNoSinks V := by
  intro u hu
  obtain ⟨v, c, hc, -, ⟨p⟩⟩ := h.exists_reachable_isCycle_hasExit u
  obtain rfl := hu.eq_of_path p; exact hc.not_isSink hu

/-- Every vertex of a simple purely infinite quiver is the head of an infinite directed ray. -/
theorem IsSimplePurelyInfinite.exists_infinitePath_head_eq (h : IsSimplePurelyInfinite V)
    (u : V) : ∃ γ : InfinitePath V, γ.head = u :=
  hasNoSinks_iff_forall_exists_infinitePath.mp h.hasNoSinks u

/-- Every vertex `u` with finite outgoing star in a simple purely infinite quiver is regular. -/
theorem IsSimplePurelyInfinite.isRegularVertex (h : IsSimplePurelyInfinite V) (u : V)
    [Finite (Star u)] : IsRegularVertex u :=
  isRegularVertex_iff_not_isSink.mpr (h.hasNoSinks u)

/-- In a row-finite simple purely infinite quiver, every vertex is regular. -/
theorem IsSimplePurelyInfinite.regularVertices_eq_univ (h : IsSimplePurelyInfinite V)
    [∀ u : V, Finite (Star u)] : regularVertices V = Set.univ :=
  Set.eq_univ_of_forall fun u ↦ h.isRegularVertex u

/-- In a row-finite simple purely infinite quiver, the set of singular vertices is empty. -/
theorem IsSimplePurelyInfinite.singularVertices_eq_empty (h : IsSimplePurelyInfinite V)
    [∀ u : V, Finite (Star u)] : singularVertices V = ∅ := by
  rw [← compl_regularVertices, h.regularVertices_eq_univ, Set.compl_univ]

end SimplePurelyInfinite

end Quiver

/-! ### Prefunctor equivalences and invariance -/

namespace Prefunctor

section Invariance

variable {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W] {U : Type u₃} [Quiver.{v₃} U]

/-- If `φ ⋙q ψ = 𝟭q V`, then `ψ.obj (φ.obj u) = u` for every vertex `u : V`. -/
theorem obj_comp_eq_id (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V) (u : V) :
    ψ.obj (φ.obj u) = u := congrArg (fun H : V ⥤q V ↦ H.obj u) hφψ

private lemma cast_map_congr {F G : V ⥤q W} (h : F = G) {a b : V} (e : a ⟶ b) :
    (F.map e).cast (congrArg (fun H : V ⥤q W ↦ H.obj a) h)
      (congrArg (fun H : V ⥤q W ↦ H.obj b) h) = G.map e := by subst h; rfl

/-- If `φ ⋙q ψ = 𝟭q V`, casting `ψ.map (φ.map e)` along vertex equalities recovers `e`. -/
theorem cast_map_map_of_comp_eq_id (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    {a b : V} (e : a ⟶ b) :
    (ψ.map (φ.map e)).cast (obj_comp_eq_id φ ψ hφψ a) (obj_comp_eq_id φ ψ hφψ b) = e :=
  cast_map_congr hφψ e

/-- If `φ ⋙q ψ = 𝟭q V`, then `ψ.map (φ.map e)` is heterogeneously equal to `e`. -/
lemma map_map_heq_of_comp_eq_id (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    {a b : V} (e : a ⟶ b) : ψ.map (φ.map e) ≍ e :=
  (Quiver.Hom.cast_heq (obj_comp_eq_id φ ψ hφψ a) (obj_comp_eq_id φ ψ hφψ b)
    (ψ.map (φ.map e))).symm.trans (heq_of_eq (cast_map_map_of_comp_eq_id φ ψ hφψ e))

/-- Mapping a cast arrow `e.cast ha hb` along `φ` is heterogeneously equal to `φ.map e`. -/
lemma map_cast_heq (φ : V ⥤q W) {a a' b b' : V} (ha : a = a') (hb : b = b') (e : a ⟶ b) :
    φ.map (e.cast ha hb) ≍ φ.map e := by subst ha hb; rfl

/-- Mutually inverse prefunctors induce an explicit equivalence `Star u ≃ Star (φ.obj u)`. -/
def starEquiv (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V) (hψφ : ψ ⋙q φ = 𝟭q W)
    (u : V) : Quiver.Star u ≃ Quiver.Star (φ.obj u) where
  toFun := φ.star u
  invFun s := ⟨ψ.obj s.1, (ψ.map s.2).cast (obj_comp_eq_id φ ψ hφψ u) rfl⟩
  left_inv := fun ⟨b, e⟩ ↦ Sigma.ext (obj_comp_eq_id φ ψ hφψ b) <|
    (Quiver.Hom.cast_heq (obj_comp_eq_id φ ψ hφψ u) rfl (ψ.map (φ.map e))).trans
      (map_map_heq_of_comp_eq_id φ ψ hφψ e)
  right_inv := fun ⟨w, f⟩ ↦ Sigma.ext (obj_comp_eq_id ψ φ hψφ w) <|
    (map_cast_heq φ (obj_comp_eq_id φ ψ hφψ u) rfl (ψ.map f)).trans
      (map_map_heq_of_comp_eq_id ψ φ hψφ f)

/-- Forward application of `Prefunctor.starEquiv` coincides with `φ.star u`. -/
@[simp] theorem starEquiv_apply (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) (u : V) (s : Quiver.Star u) :
    starEquiv φ ψ hφψ hψφ u s = φ.star u s := rfl

/-- Inverse application of `Prefunctor.starEquiv` maps via `ψ` and casts the source. -/
@[simp] theorem starEquiv_symm_apply (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) (u : V) (s : Quiver.Star (φ.obj u)) :
    (starEquiv φ ψ hφψ hψφ u).symm s =
      ⟨ψ.obj s.1, (ψ.map s.2).cast (obj_comp_eq_id φ ψ hφψ u) rfl⟩ := rfl

/-- Mutually inverse prefunctors induce an explicit equivalence `Costar v ≃ Costar (φ.obj v)`. -/
def costarEquiv (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V) (hψφ : ψ ⋙q φ = 𝟭q W)
    (v : V) : Quiver.Costar v ≃ Quiver.Costar (φ.obj v) where
  toFun := φ.costar v
  invFun s := ⟨ψ.obj s.1, (ψ.map s.2).cast rfl (obj_comp_eq_id φ ψ hφψ v)⟩
  left_inv := fun ⟨a, e⟩ ↦ Sigma.ext (obj_comp_eq_id φ ψ hφψ a) <|
    (Quiver.Hom.cast_heq rfl (obj_comp_eq_id φ ψ hφψ v) (ψ.map (φ.map e))).trans
      (map_map_heq_of_comp_eq_id φ ψ hφψ e)
  right_inv := fun ⟨w, f⟩ ↦ Sigma.ext (obj_comp_eq_id ψ φ hψφ w) <|
    (map_cast_heq φ rfl (obj_comp_eq_id φ ψ hφψ v) (ψ.map f)).trans
      (map_map_heq_of_comp_eq_id ψ φ hψφ f)

/-- Forward application of `Prefunctor.costarEquiv` coincides with `φ.costar v`. -/
@[simp] theorem costarEquiv_apply (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) (v : V) (s : Quiver.Costar v) :
    costarEquiv φ ψ hφψ hψφ v s = φ.costar v s := rfl

/-- Inverse application of `Prefunctor.costarEquiv` maps via `ψ` and casts the target. -/
@[simp] theorem costarEquiv_symm_apply (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) (v : V) (s : Quiver.Costar (φ.obj v)) :
    (costarEquiv φ ψ hφψ hψφ v).symm s =
      ⟨ψ.obj s.1, (ψ.map s.2).cast rfl (obj_comp_eq_id φ ψ hφψ v)⟩ := rfl

/-- Mutually inverse prefunctors preserve and reflect sink vertices. -/
theorem isSink_obj_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V) (hψφ : ψ ⋙q φ = 𝟭q W)
    (u : V) : TauCeti.Quiver.IsSink (φ.obj u) ↔ TauCeti.Quiver.IsSink u := by
  rw [Quiver.isSink_iff_isEmpty_star, Quiver.isSink_iff_isEmpty_star]
  exact (starEquiv φ ψ hφψ hψφ u).isEmpty_congr.symm

/-- Mutually inverse prefunctors preserve and reflect source vertices. -/
theorem isSource_obj_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V) (hψφ : ψ ⋙q φ = 𝟭q W)
    (v : V) : TauCeti.Quiver.IsSource (φ.obj v) ↔ TauCeti.Quiver.IsSource v := by
  rw [Quiver.isSource_iff_isEmpty_costar, Quiver.isSource_iff_isEmpty_costar]
  exact (costarEquiv φ ψ hφψ hψφ v).isEmpty_congr.symm

/-- Mutually inverse prefunctors preserve and reflect infinite emitters. -/
theorem isInfiniteEmitter_obj_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) (u : V) :
    Quiver.IsInfiniteEmitter (φ.obj u) ↔ Quiver.IsInfiniteEmitter u :=
  (starEquiv φ ψ hφψ hψφ u).infinite_iff.symm

/-- Mutually inverse prefunctors preserve and reflect regular vertices. -/
theorem isRegularVertex_obj_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) (u : V) :
    Quiver.IsRegularVertex (φ.obj u) ↔ Quiver.IsRegularVertex u := by
  rw [Quiver.isRegularVertex_iff_nonempty_star, Quiver.isRegularVertex_iff_nonempty_star]
  exact and_congr (starEquiv φ ψ hφψ hψφ u).nonempty_congr.symm
    (starEquiv φ ψ hφψ hψφ u).finite_iff.symm

/-- Mutually inverse prefunctors preserve and reflect singular vertices. -/
theorem isSingularVertex_obj_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) (u : V) :
    Quiver.IsSingularVertex (φ.obj u) ↔ Quiver.IsSingularVertex u :=
  not_congr (isRegularVertex_obj_iff φ ψ hφψ hψφ u)

/-- Mutually inverse prefunctors preserve and reflect the sink-free property. -/
theorem hasNoSinks_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V) (hψφ : ψ ⋙q φ = 𝟭q W) :
    Quiver.HasNoSinks W ↔ Quiver.HasNoSinks V :=
  ⟨fun hW u ↦ mt (isSink_obj_iff φ ψ hφψ hψφ u).mpr (hW (φ.obj u)),
   fun hV w ↦ mt (isSink_obj_iff ψ φ hψφ hφψ w).mpr (hV (ψ.obj w))⟩

/-- Push an infinite ray forward along a prefunctor `φ : V ⥤q W`. -/
@[simps] def mapInfinitePath (φ : V ⥤q W) (γ : Quiver.InfinitePath V) : Quiver.InfinitePath W where
  vertex n := φ.obj (γ.vertex n)
  arrow n := φ.map (γ.arrow n)

/-- Defining equation for `Prefunctor.mapInfinitePath`. -/
lemma mapInfinitePath_def (φ : V ⥤q W) (γ : Quiver.InfinitePath V) :
    φ.mapInfinitePath γ = ⟨fun n ↦ φ.obj (γ.vertex n), fun n ↦ φ.map (γ.arrow n)⟩ := rfl

/-- The head vertex of `φ.mapInfinitePath γ` is `φ.obj γ.head`. -/
@[simp, grind =] theorem head_mapInfinitePath (φ : V ⥤q W) (γ : Quiver.InfinitePath V) :
    (φ.mapInfinitePath γ).head = φ.obj γ.head := rfl

/-- Mapping an infinite ray along the identity prefunctor leaves it unchanged. -/
@[simp, grind =] theorem mapInfinitePath_id (γ : Quiver.InfinitePath V) :
    (𝟭q V).mapInfinitePath γ = γ := rfl

/-- Mapping an infinite ray along `φ ⋙q ψ` equals mapping along `φ` and then `ψ`. -/
@[simp, grind =] theorem mapInfinitePath_comp (φ : V ⥤q W) (ψ : W ⥤q U)
    (γ : Quiver.InfinitePath V) :
    (φ ⋙q ψ).mapInfinitePath γ = ψ.mapInfinitePath (φ.mapInfinitePath γ) := rfl

/-- Pushing an infinite ray along `φ` commutes with shifting by `k` steps. -/
@[simp, grind =] theorem drop_mapInfinitePath (φ : V ⥤q W) (γ : Quiver.InfinitePath V) (k : ℕ) :
    (φ.mapInfinitePath γ).drop k = φ.mapInfinitePath (γ.drop k) := by
  induction k generalizing γ with | zero => rfl | succ k ih => exact ih γ.tail

/-- Mutually inverse prefunctors induce an explicit equivalence between infinite ray spaces. -/
@[simps] def infinitePathEquiv (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) : Quiver.InfinitePath V ≃ Quiver.InfinitePath W where
  toFun := φ.mapInfinitePath
  invFun := ψ.mapInfinitePath
  left_inv γ := by rw [← mapInfinitePath_comp, hφψ, mapInfinitePath_id]
  right_inv δ := by rw [← mapInfinitePath_comp, hψφ, mapInfinitePath_id]

/-- A prefunctor with a left inverse preserves and reflects vertex reachability. -/
theorem reachable_obj_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V) (u v : V) :
    Quiver.Reachable (φ.obj u) (φ.obj v) ↔ Quiver.Reachable u v :=
  ⟨fun ⟨q⟩ ↦ ⟨(ψ.mapPath q).cast (obj_comp_eq_id φ ψ hφψ u) (obj_comp_eq_id φ ψ hφψ v)⟩,
   fun ⟨p⟩ ↦ ⟨φ.mapPath p⟩⟩

/-- Mutually inverse prefunctors preserve and reflect vertex-simple cycles. -/
theorem isCycle_mapPath_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) {v : V} (c : Quiver.Path v v) :
    (φ.mapPath c).IsCycle ↔ c.IsCycle := by
  have hinj := (obj_bijective_of_comp_eq_id φ ψ hφψ hψφ).injective
  simp [Quiver.Path.isCycle_iff, ← List.map_dropLast, List.nodup_map_iff hinj]

/-- Mutually inverse prefunctors preserve and reflect return paths. -/
theorem isReturnPath_mapPath_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) {v : V} (c : Quiver.Path v v) :
    (φ.mapPath c).IsReturnPath ↔ c.IsReturnPath := by
  have hinj := (obj_bijective_of_comp_eq_id φ ψ hφψ hψφ).injective
  simp [Quiver.Path.isReturnPath_iff, ← List.map_tail, ← List.map_dropLast,
    List.mem_map_of_injective hinj]

private lemma hasExit_mapPath_of_inv (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) {u v : V} {p : Quiver.Path u v} (hp : p.HasExit) :
    (φ.mapPath p).HasExit := by
  obtain ⟨x, y, z, p₁, e, p₂, f, rfl, hne⟩ := hp
  refine ⟨φ.obj x, φ.obj y, φ.obj z, φ.mapPath p₁, φ.map e, φ.mapPath p₂, φ.map f, by simp, ?_⟩
  simpa using (starEquiv φ ψ hφψ hψφ x).injective.ne hne

/-- Mutually inverse prefunctors preserve and reflect path exits. -/
theorem hasExit_mapPath_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) {u v : V} (p : Quiver.Path u v) :
    (φ.mapPath p).HasExit ↔ p.HasExit := by
  refine ⟨fun h ↦ ?_, hasExit_mapPath_of_inv φ ψ hφψ hψφ⟩
  have h' := hasExit_mapPath_of_inv ψ φ hψφ hφψ h
  have hcast := cast_mapPath_mapPath φ ψ (obj_comp_eq_id φ ψ hφψ)
    (fun e ↦ cast_map_map_of_comp_eq_id φ ψ hφψ e) p
  rwa [← Quiver.Path.hasExit_cast (obj_comp_eq_id φ ψ hφψ u) (obj_comp_eq_id φ ψ hφψ v),
    hcast] at h'

/-- A prefunctor with a left inverse preserves and reflects reaching an infinite ray. -/
theorem reachesInfinitePath_mapInfinitePath_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (u : V) (γ : Quiver.InfinitePath V) :
    Quiver.ReachesInfinitePath (φ.obj u) (φ.mapInfinitePath γ) ↔
      Quiver.ReachesInfinitePath u γ :=
  exists_congr fun n ↦ reachable_obj_iff φ ψ hφψ u (γ.vertex n)

/-- Mutually inverse prefunctors preserve and reflect Condition (L). -/
theorem everyCycleHasExit_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) : Quiver.EveryCycleHasExit W ↔ Quiver.EveryCycleHasExit V :=
  ⟨fun hW v c hc ↦ (hasExit_mapPath_iff φ ψ hφψ hψφ c).mp
    (hW (φ.obj v) (φ.mapPath c) ((isCycle_mapPath_iff φ ψ hφψ hψφ c).mpr hc)),
   fun hV w c hc ↦ (hasExit_mapPath_iff ψ φ hψφ hφψ c).mp
    (hV (ψ.obj w) (ψ.mapPath c) ((isCycle_mapPath_iff ψ φ hψφ hφψ c).mpr hc))⟩

private lemma isCofinalQuiver_of_inv (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) (hW : Quiver.IsCofinalQuiver W) : Quiver.IsCofinalQuiver V :=
  ⟨fun u v hv ↦ (reachable_obj_iff φ ψ hφψ u v).mp
    (hW.1 (φ.obj u) (φ.obj v) ((isSingularVertex_obj_iff φ ψ hφψ hψφ v).mpr hv)),
   fun u γ ↦ (reachesInfinitePath_mapInfinitePath_iff φ ψ hφψ u γ).mp
    (hW.2 (φ.obj u) (φ.mapInfinitePath γ))⟩

/-- Mutually inverse prefunctors preserve and reflect cofinality. -/
theorem isCofinalQuiver_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) : Quiver.IsCofinalQuiver W ↔ Quiver.IsCofinalQuiver V :=
  ⟨isCofinalQuiver_of_inv φ ψ hφψ hψφ, isCofinalQuiver_of_inv ψ φ hψφ hφψ⟩

/-- Mutually inverse prefunctors preserve and reflect cycle existence. -/
theorem hasCycle_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V) (hψφ : ψ ⋙q φ = 𝟭q W) :
    Quiver.HasCycle W ↔ Quiver.HasCycle V :=
  ⟨fun ⟨w, c, hc⟩ ↦ ⟨ψ.obj w, ψ.mapPath c, (isCycle_mapPath_iff ψ φ hψφ hφψ c).mpr hc⟩,
   fun ⟨v, c, hc⟩ ↦ ⟨φ.obj v, φ.mapPath c, (isCycle_mapPath_iff φ ψ hφψ hψφ c).mpr hc⟩⟩

/-- Mutually inverse prefunctors preserve and reflect simple purely infinite quivers. -/
theorem isSimplePurelyInfinite_iff (φ : V ⥤q W) (ψ : W ⥤q V) (hφψ : φ ⋙q ψ = 𝟭q V)
    (hψφ : ψ ⋙q φ = 𝟭q W) :
    Quiver.IsSimplePurelyInfinite W ↔ Quiver.IsSimplePurelyInfinite V :=
  and_congr (everyCycleHasExit_iff φ ψ hφψ hψφ)
    (and_congr (isCofinalQuiver_iff φ ψ hφψ hψφ) (hasCycle_iff φ ψ hφψ hψφ))

end Invariance

end Prefunctor

/-! ### 4. Nontrivial 2-vertex witnesses on `Bool` -/

namespace Quiver

section TwoVertexWitnesses

/-- The complete 2-vertex quiver on `Bool` (`Hom _ _ := Unit`). -/
def CompleteTwoQuiver : Type := Bool

/-- Canonical complete quiver structure on `CompleteTwoQuiver` with one arrow per vertex pair. -/
instance instQuiverCompleteTwoQuiver : Quiver.{0} CompleteTwoQuiver where Hom _ _ := Unit

/-- `CompleteTwoQuiver` is nontrivial since its underlying vertex type is `Bool`. -/
instance instNontrivialCompleteTwoQuiver : Nontrivial CompleteTwoQuiver :=
  inferInstanceAs (Nontrivial Bool)

/-- `Fintype` instance on `CompleteTwoQuiver` inherited from `Bool`. -/
instance instFintypeCompleteTwoQuiver : Fintype CompleteTwoQuiver := inferInstanceAs (Fintype Bool)

/-- Every hom-type of `CompleteTwoQuiver` is finite. -/
instance instFiniteHomCompleteTwoQuiver (a b : CompleteTwoQuiver) : Finite (a ⟶ b) :=
  inferInstanceAs (Finite Unit)

/-- Every vertex of `CompleteTwoQuiver` is regular. -/
theorem isRegularVertex_completeTwoQuiver (v : CompleteTwoQuiver) : IsRegularVertex v :=
  ⟨⟨⟨v, ()⟩⟩, inferInstance⟩

/-- Every cycle in `CompleteTwoQuiver` has an exit (Condition (L)). -/
theorem everyCycleHasExit_completeTwoQuiver : EveryCycleHasExit CompleteTwoQuiver := by
  intro v c hc
  cases c with
  | nil => exact absurd hc (Path.not_isCycle_nil v)
  | @cons x _ p e =>
    let z : CompleteTwoQuiver := !(v : Bool)
    refine (Path.hasExit_cons p e).mpr (Or.inr ⟨z, (() : x ⟶ z), fun heq ↦ ?_⟩)
    have hv : (z : Bool) = (v : Bool) := congrArg Sigma.fst heq
    change Bool at v; cases v <;> simp [z] at hv

/-- `CompleteTwoQuiver` is a cofinal quiver. -/
theorem isCofinalQuiver_completeTwoQuiver : IsCofinalQuiver CompleteTwoQuiver :=
  ⟨fun _ v hv ↦ False.elim (hv (isRegularVertex_completeTwoQuiver v)),
   fun u γ ↦ ⟨0, @Hom.reachable CompleteTwoQuiver _ u (γ.vertex 0) ()⟩⟩

/-- `CompleteTwoQuiver` contains a directed cycle. -/
theorem hasCycle_completeTwoQuiver : HasCycle CompleteTwoQuiver :=
  let v : CompleteTwoQuiver := false
  ⟨v, @Hom.toPath CompleteTwoQuiver _ v v (), Path.isCycle_toPath _⟩

/-- `CompleteTwoQuiver` is a simple purely infinite quiver. -/
theorem isSimplePurelyInfinite_completeTwoQuiver : IsSimplePurelyInfinite CompleteTwoQuiver :=
  ⟨everyCycleHasExit_completeTwoQuiver, isCofinalQuiver_completeTwoQuiver,
    hasCycle_completeTwoQuiver⟩

/-- Every vertex of `CompleteTwoQuiver` supports two distinct return paths. -/
theorem supportsTwoReturnPaths_completeTwoQuiver (v : CompleteTwoQuiver) :
    SupportsTwoReturnPaths v := by
  let w : CompleteTwoQuiver := !(v : Bool)
  let r₁ : Path v v := @Hom.toPath CompleteTwoQuiver _ v v ()
  let r₂ : Path v v := (@Hom.toPath CompleteTwoQuiver _ v w ()).cons (() : w ⟶ v)
  refine ⟨r₁, r₂, Path.isReturnPath_toPath _, ⟨by simp [r₂], ?_⟩, fun h ↦ ?_⟩
  · have hvw : v ≠ w := by intro hv; dsimp [w] at hv; change Bool at v; cases v <;> cases hv
    simp [r₂, hvw]
  · have hlen := congrArg Path.length h; simp [r₁, r₂] at hlen

/-- The disjoint 2-loops quiver on `Bool` (`Hom a b := PLift (a = b)`). -/
def DisjointTwoLoopsQuiver : Type := Bool

/-- Canonical quiver structure on `DisjointTwoLoopsQuiver` with one self-loop per vertex. -/
instance instQuiverDisjointTwoLoopsQuiver : Quiver.{0} DisjointTwoLoopsQuiver where
  Hom a b := PLift (a = b)

/-- `DisjointTwoLoopsQuiver` is nontrivial since its underlying vertex type is `Bool`. -/
instance instNontrivialDisjointTwoLoopsQuiver : Nontrivial DisjointTwoLoopsQuiver :=
  inferInstanceAs (Nontrivial Bool)

/-- `Fintype` instance on `DisjointTwoLoopsQuiver` inherited from `Bool`. -/
instance instFintypeDisjointTwoLoopsQuiver : Fintype DisjointTwoLoopsQuiver :=
  inferInstanceAs (Fintype Bool)

/-- Every hom-type of `DisjointTwoLoopsQuiver` is finite. -/
instance instFiniteHomDisjointTwoLoopsQuiver (a b : DisjointTwoLoopsQuiver) : Finite (a ⟶ b) :=
  @Finite.of_subsingleton (PLift (a = b)) ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- Every vertex of `DisjointTwoLoopsQuiver` is regular. -/
theorem isRegularVertex_disjointTwoLoopsQuiver (v : DisjointTwoLoopsQuiver) : IsRegularVertex v :=
  ⟨⟨⟨v, ⟨rfl⟩⟩⟩, inferInstance⟩

/-- `DisjointTwoLoopsQuiver` has no sinks. -/
theorem hasNoSinks_disjointTwoLoopsQuiver : HasNoSinks DisjointTwoLoopsQuiver :=
  fun v ↦ (isRegularVertex_disjointTwoLoopsQuiver v).not_isSink

/-- `DisjointTwoLoopsQuiver` contains a directed cycle. -/
theorem hasCycle_disjointTwoLoopsQuiver : HasCycle DisjointTwoLoopsQuiver :=
  let v : DisjointTwoLoopsQuiver := false
  ⟨v, @Hom.toPath DisjointTwoLoopsQuiver _ v v ⟨rfl⟩, Path.isCycle_toPath _⟩

/-- `DisjointTwoLoopsQuiver` fails Condition (L). -/
theorem not_everyCycleHasExit_disjointTwoLoopsQuiver :
    ¬ EveryCycleHasExit DisjointTwoLoopsQuiver := by
  intro h
  let u : DisjointTwoLoopsQuiver := false
  let e : u ⟶ u := ⟨rfl⟩
  obtain ⟨z, ⟨hz⟩, hne⟩ := (Path.hasExit_toPath e).mp (h u e.toPath (Path.isCycle_toPath e))
  subst hz; exact hne rfl

private lemma eq_of_path_disjointTwoLoopsQuiver {a b : DisjointTwoLoopsQuiver} (p : Path a b) :
    a = b := by induction p with | nil => rfl | cons _ e ih => exact ih.trans e.down

/-- `DisjointTwoLoopsQuiver` is not cofinal. -/
theorem not_isCofinalQuiver_disjointTwoLoopsQuiver :
    ¬ IsCofinalQuiver DisjointTwoLoopsQuiver := by
  intro hcof
  let u : DisjointTwoLoopsQuiver := false
  let c : Path u u := @Hom.toPath DisjointTwoLoopsQuiver _ u u ⟨rfl⟩
  obtain ⟨p⟩ := hcof.reachable_of_length_pos (true : DisjointTwoLoopsQuiver) (c := c) (by simp [c])
  exact Bool.noConfusion (eq_of_path_disjointTwoLoopsQuiver p)

/-- `DisjointTwoLoopsQuiver` is not simple purely infinite. -/
theorem not_isSimplePurelyInfinite_disjointTwoLoopsQuiver :
    ¬ IsSimplePurelyInfinite DisjointTwoLoopsQuiver :=
  fun h ↦ not_everyCycleHasExit_disjointTwoLoopsQuiver h.everyCycleHasExit

/-- The 2-vertex quiver on `Bool` with `Hom false true := ℕ` and empty hom-types elsewhere. -/
def InfiniteEmitterTwoQuiver : Type := Bool

/-- Canonical quiver structure on `InfiniteEmitterTwoQuiver` with `ℕ`-many arrows `false ⟶ true`. -/
instance instQuiverInfiniteEmitterTwoQuiver : Quiver.{0} InfiniteEmitterTwoQuiver where
  Hom a b := match (a : Bool), (b : Bool) with
    | false, true => ℕ
    | _, _ => PEmpty

/-- `InfiniteEmitterTwoQuiver` is nontrivial since its underlying vertex type is `Bool`. -/
instance instNontrivialInfiniteEmitterTwoQuiver : Nontrivial InfiniteEmitterTwoQuiver :=
  inferInstanceAs (Nontrivial Bool)

/-- Vertex `false` in `InfiniteEmitterTwoQuiver` is an infinite emitter. -/
theorem isInfiniteEmitter_infiniteEmitterTwoQuiver_false :
    IsInfiniteEmitter (V := InfiniteEmitterTwoQuiver) false :=
  let u : InfiniteEmitterTwoQuiver := false
  let w : InfiniteEmitterTwoQuiver := true
  Infinite.of_injective (fun n : ℕ ↦ (⟨w, (n : u ⟶ w)⟩ : Star u))
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2

/-- Vertex `true` in `InfiniteEmitterTwoQuiver` is a sink. -/
theorem isSink_infiniteEmitterTwoQuiver_true :
    TauCeti.Quiver.IsSink (V := InfiniteEmitterTwoQuiver) true := by
  let w : InfiniteEmitterTwoQuiver := true
  refine (TauCeti.Quiver.isSink_iff w).mpr fun b ↦ ?_
  change Bool at b; cases b <;> exact inferInstanceAs (IsEmpty PEmpty)

/-- Every vertex of `InfiniteEmitterTwoQuiver` is singular. -/
theorem isSingularVertex_infiniteEmitterTwoQuiver (v : InfiniteEmitterTwoQuiver) :
    IsSingularVertex v := by
  change Bool at v; cases v
  · exact isInfiniteEmitter_infiniteEmitterTwoQuiver_false.isSingularVertex
  · exact isSingularVertex_of_isSink isSink_infiniteEmitterTwoQuiver_true

end TwoVertexWitnesses

end Quiver
