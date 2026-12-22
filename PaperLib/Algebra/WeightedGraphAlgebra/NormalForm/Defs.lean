module

public import PaperLib.Algebra.WeightedGraphAlgebra.Basic
public import Mathlib.Data.List.Chain

/-!
# Normal-Form Combinatorics for Weighted Leavitt Path Algebras

Combinatorial infrastructure supporting the Hazrat–Preusser normal-form basis theorem for weighted
Leavitt path algebras `Quiver.WeightedLeavittPathAlgebra k V w`:

1. **Special edges**: `Quiver.defaultSpecialEdge` and `Quiver.defaultSpecialEdge_weight` selecting,
   at each regular vertex `u`, an outgoing arrow of maximal weight `vertexWeight w u`.
2. **Double-graph letters and d-paths**: `Quiver.DLetter` (real and ghost weighted arrows with
   `src`, `tgt`, `invol`, and `eval`) and `Quiver.DPath` (compatible chains of `DLetter`s,
   including length-`0` vertex paths, with `vertex`, `single`, `cons`, `comp`, `invol`, `length`,
   and `eval`).
3. **Forbidden pairs, protection, and nod-paths**: `Quiver.IsForbiddenPair`,
   `Quiver.IsLeftProtected`, `Quiver.IsRightProtected`, `Quiver.IsNodPath`, and `Quiver.NodPath`.
4. **Non-overlapping occurrence counts**: `Quiver.HasNonOverlappingCopies` and
   `Quiver.nonOverlappingCount` with exact greedy optimality, super-additivity, and boundary
   splitting lemmas.
5. **Complete induced subquivers**: `Quiver.FullSubquiver`, `Quiver.FullSubquiver.restrictWeight`,
   `Quiver.IsCompleteSubquiver`, and the outgoing-star bijection `FullSubquiver.starEquiv`.

## Main declarations
* Special edges: `Quiver.defaultSpecialEdge`, `Quiver.defaultSpecialEdge_weight`.
* Letters and d-paths: `Quiver.DLetter` (`src`, `tgt`, `invol`, `eval`), `Quiver.IsLetterChain`,
  `Quiver.DPath` (`vertex`, `single`, `cons`, `comp`, `invol`, `length`, `eval`).
* Forbidden pairs & nod-paths: `Quiver.IsForbiddenPair`, `Quiver.IsLeftProtected`,
  `Quiver.IsRightProtected`, `Quiver.IsNodPath`, `Quiver.NodPath`.
* Occurrence counts: `Quiver.HasNonOverlappingCopies`, `Quiver.nonOverlappingCount`,
  `Quiver.le_nonOverlappingCount_iff`, `Quiver.nonOverlappingCount_add_le_append`.
* Complete subquivers: `Quiver.FullSubquiver`, `Quiver.FullSubquiver.restrictWeight`,
  `Quiver.IsCompleteSubquiver`, `Quiver.FullSubquiver.starEquiv`.
-/

public section

universe u v w

namespace Quiver

/-! ### 1. Default special-edge selection -/

section SpecialEdge

variable {V : Type u} [Quiver.{v} V]

/-- Choice of an outgoing arrow of maximal weight `vertexWeight w u` at each regular vertex `u`. -/
noncomputable def defaultSpecialEdge (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) (u : V)
    (hu : IsRegularVertex u) : Star u :=
  Classical.choose (exists_star_weight_eq_vertexWeight w hu)

/-- Definitional unfolding of `Quiver.defaultSpecialEdge`. -/
theorem defaultSpecialEdge_def (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) (u : V) (hu : IsRegularVertex u) :
    defaultSpecialEdge w u hu = Classical.choose (exists_star_weight_eq_vertexWeight w hu) := by
  rfl

/-- The weight of `defaultSpecialEdge w u hu` equals `vertexWeight w u`. -/
@[simp] theorem defaultSpecialEdge_weight (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) (u : V)
    (hu : IsRegularVertex u) :
    (w (defaultSpecialEdge w u hu).2 : ℕ) = vertexWeight w u :=
  Classical.choose_spec (exists_star_weight_eq_vertexWeight w hu)

end SpecialEdge

/-! ### 2. Double-graph letters `DLetter` -/

/-- Non-vertex generators of the double graph of a weighted quiver `(V, w)`: real arrow copies
`e_i` and ghost arrow copies `e_i^*`. -/
inductive DLetter (V : Type u) [Quiver.{v} V] (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) : Type (max u v)
  | /-- Real arrow copy `e_i` from `a` to `b`. -/
    arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ))
  | /-- Ghost arrow copy `e_i^*` from `b` to `a`. -/
    ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ))

namespace DLetter

section Basic

variable {V : Type u} [Quiver.{v} V] {w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+}

/-- Source vertex of a double-graph letter (`a` for `arrow e i`, `b` for `ghost e i`). -/
@[expose] def src : DLetter V w → V
  | .arrow (a := a) _ _ => a
  | .ghost (b := b) _ _ => b

/-- Target vertex of a double-graph letter (`b` for `arrow e i`, `a` for `ghost e i`). -/
@[expose] def tgt : DLetter V w → V
  | .arrow (b := b) _ _ => b
  | .ghost (a := a) _ _ => a

@[simp, grind =] theorem src_arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    (DLetter.arrow (w := w) e i).src = a := rfl

@[simp, grind =] theorem src_ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    (DLetter.ghost (w := w) e i).src = b := rfl

@[simp, grind =] theorem tgt_arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    (DLetter.arrow (w := w) e i).tgt = b := rfl

@[simp, grind =] theorem tgt_ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    (DLetter.ghost (w := w) e i).tgt = a := rfl

/-- Involution on `DLetter V w` swapping real arrow copies and ghost arrow copies. -/
@[expose] def invol : DLetter V w → DLetter V w
  | .arrow e i => .ghost e i
  | .ghost e i => .arrow e i

@[simp, grind =] theorem invol_arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    (DLetter.arrow (w := w) e i).invol = .ghost e i := rfl

@[simp, grind =] theorem invol_ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    (DLetter.ghost (w := w) e i).invol = .arrow e i := rfl

@[simp, grind =] theorem invol_invol (l : DLetter V w) : l.invol.invol = l := by
  cases l <;> rfl

@[simp, grind =] theorem src_invol (l : DLetter V w) : l.invol.src = l.tgt := by
  cases l <;> rfl

@[simp, grind =] theorem tgt_invol (l : DLetter V w) : l.invol.tgt = l.src := by
  cases l <;> rfl

/-- Evaluation of a double-graph letter in `WeightedLeavittPathAlgebra k V w`. -/
noncomputable def eval (k : Type w) [CommRing k] :
    DLetter V w → WeightedLeavittPathAlgebra k V w
  | .arrow e i => WeightedLeavittPathAlgebra.arrow e i
  | .ghost e i => WeightedLeavittPathAlgebra.ghost e i

variable {k : Type w} [CommRing k]

@[simp, grind =] theorem eval_arrow {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    (DLetter.arrow (w := w) e i).eval k = WeightedLeavittPathAlgebra.arrow e i := by rfl

@[simp, grind =] theorem eval_ghost {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ)) :
    (DLetter.ghost (w := w) e i).eval k = WeightedLeavittPathAlgebra.ghost e i := by rfl

@[simp, grind =] theorem vertex_mul_eval (l : DLetter V w) :
    WeightedLeavittPathAlgebra.vertex l.src * l.eval k = l.eval k := by
  cases l with
  | arrow e i => exact WeightedLeavittPathAlgebra.vertex_mul_arrow e i
  | ghost e i => exact WeightedLeavittPathAlgebra.vertex_mul_ghost e i

@[simp, grind =] theorem eval_mul_vertex (l : DLetter V w) :
    l.eval k * WeightedLeavittPathAlgebra.vertex l.tgt = l.eval k := by
  cases l with
  | arrow e i => exact WeightedLeavittPathAlgebra.arrow_mul_vertex e i
  | ghost e i => exact WeightedLeavittPathAlgebra.ghost_mul_vertex e i

/-- Left multiplication of `l.eval k` by a mismatched vertex generator vanishes. -/
theorem vertex_mul_eval_of_ne {u : V} {l : DLetter V w} (h : u ≠ l.src) :
    WeightedLeavittPathAlgebra.vertex u * l.eval k = 0 := by
  rw [← vertex_mul_eval (k := k) l, ← mul_assoc,
    WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne h, zero_mul]

/-- Right multiplication of `l.eval k` by a mismatched vertex generator vanishes. -/
theorem eval_mul_vertex_of_ne {l : DLetter V w} {u : V} (h : l.tgt ≠ u) :
    l.eval k * WeightedLeavittPathAlgebra.vertex u = 0 := by
  rw [← eval_mul_vertex (k := k) l, mul_assoc,
    WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne h, mul_zero]

/-- Product of two letters with mismatched endpoints vanishes. -/
theorem eval_mul_eval_of_ne {l₁ l₂ : DLetter V w} (h : l₁.tgt ≠ l₂.src) :
    l₁.eval k * l₂.eval k = 0 := by
  rw [← eval_mul_vertex (k := k) l₁, ← vertex_mul_eval (k := k) l₂, mul_assoc,
    ← mul_assoc (WeightedLeavittPathAlgebra.vertex l₁.tgt),
    WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne h, zero_mul, mul_zero]

@[simp, grind =] theorem invol_eval (l : DLetter V w) :
    WeightedLeavittPathAlgebra.invol k V w (l.eval k) = l.invol.eval k := by
  cases l with
  | arrow e i => exact WeightedLeavittPathAlgebra.invol_arrow e i
  | ghost e i => exact WeightedLeavittPathAlgebra.invol_ghost e i

end Basic

end DLetter

/-! ### 3. Compatible letter chains and d-paths `DPath` -/

section LetterChain

variable {V : Type u} [Quiver.{v} V] {w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+}

/-- `IsLetterChain s t ls` asserts that `ls` is a compatible chain of double-graph letters from
source vertex `s` to target vertex `t` (with `[]` compatible iff `s = t`). -/
@[expose] def IsLetterChain : V → V → List (DLetter V w) → Prop
  | s, t, [] => s = t
  | s, t, l :: ls => l.src = s ∧ IsLetterChain l.tgt t ls

@[simp, grind =] theorem isLetterChain_nil {s t : V} :
    IsLetterChain (w := w) s t [] ↔ s = t := Iff.rfl

@[simp, grind =] theorem isLetterChain_cons {s t : V} {l : DLetter V w} {ls : List (DLetter V w)} :
    IsLetterChain s t (l :: ls) ↔ l.src = s ∧ IsLetterChain l.tgt t ls := Iff.rfl

/-- Appending two compatible letter chains corresponds to matching an intermediate vertex. -/
theorem isLetterChain_append {s t : V} {ls₁ ls₂ : List (DLetter V w)} :
    IsLetterChain s t (ls₁ ++ ls₂) ↔
      ∃ m : V, IsLetterChain s m ls₁ ∧ IsLetterChain m t ls₂ := by
  induction ls₁ generalizing s with
  | nil =>
    exact ⟨fun h ↦ ⟨s, rfl, h⟩, fun ⟨_, h₁, h₂⟩ ↦ h₁ ▸ h₂⟩
  | cons l ls₁ ih =>
    simp only [List.cons_append, isLetterChain_cons, ih]
    constructor
    · rintro ⟨rfl, m, h₁, h₂⟩; exact ⟨m, ⟨rfl, h₁⟩, h₂⟩
    · rintro ⟨m, ⟨rfl, h₁⟩, h₂⟩; exact ⟨rfl, m, h₁, h₂⟩

/-- A nonempty letter chain determines its source uniquely from its letters. -/
theorem isLetterChain_unique_src {s₁ s₂ t₁ t₂ : V} {ls : List (DLetter V w)} (hne : ls ≠ [])
    (h₁ : IsLetterChain s₁ t₁ ls) (h₂ : IsLetterChain s₂ t₂ ls) : s₁ = s₂ := by
  cases ls with
  | nil => exact absurd rfl hne
  | cons _ _ => exact h₁.1.symm.trans h₂.1

/-- The target of a letter chain is uniquely determined by its source and letters. -/
theorem isLetterChain_unique_tgt {s t₁ t₂ : V} {ls : List (DLetter V w)}
    (h₁ : IsLetterChain s t₁ ls) (h₂ : IsLetterChain s t₂ ls) : t₁ = t₂ := by
  induction ls generalizing s with
  | nil => exact h₁.symm.trans h₂
  | cons _ _ ih => exact ih h₁.2 h₂.2

/-- Reversing and applying `DLetter.invol` to a letter chain reverses its endpoints. -/
theorem isLetterChain_reverse_map_invol {s t : V} {ls : List (DLetter V w)}
    (h : IsLetterChain s t ls) :
    IsLetterChain t s (ls.reverse.map DLetter.invol) := by
  induction ls generalizing s with
  | nil => simpa using h.symm
  | cons l ls ih =>
    rcases h with ⟨rfl, hls⟩
    rw [List.reverse_cons, List.map_append, List.map_singleton, isLetterChain_append]
    exact ⟨l.tgt, ih hls, by simp⟩

end LetterChain

/-- A **d-path** in the weighted quiver `(V, w)`: either a trivial vertex path of length `0` or a
nonempty compatible chain of real and ghost arrow copies. -/
@[ext] structure DPath (V : Type u) [Quiver.{v} V] (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) :
    Type (max u v) where
  /-- Source vertex of the d-path. -/
  src : V
  /-- Target vertex of the d-path. -/
  tgt : V
  /-- Sequence of non-vertex double-graph letters along the d-path (empty for vertex paths). -/
  letters : List (DLetter V w)
  /-- Compatibility of `letters` with endpoints `src` and `tgt`. -/
  compatible : IsLetterChain src tgt letters

namespace DPath

section Basic

variable {V : Type u} [Quiver.{v} V] {w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+}

/-- Two d-paths with the same source and letter list are equal. -/
theorem ext_of_src_letters {p q : DPath V w} (hs : p.src = q.src) (hl : p.letters = q.letters) :
    p = q := by
  have ht : p.tgt = q.tgt :=
    isLetterChain_unique_tgt p.compatible (hs ▸ hl ▸ q.compatible)
  exact DPath.ext hs ht hl

/-- Two nonempty d-paths with the same letter list are equal. -/
theorem ext_of_letters {p q : DPath V w} (hne : p.letters ≠ []) (hl : p.letters = q.letters) :
    p = q := by
  have hs : p.src = q.src := isLetterChain_unique_src hne p.compatible (hl ▸ q.compatible)
  exact ext_of_src_letters hs hl

/-- Length (number of non-vertex letters) of a d-path. -/
@[expose] def length (p : DPath V w) : ℕ := p.letters.length

/-- Definitional unfolding of `DPath.length`. -/
theorem length_def (p : DPath V w) : p.length = p.letters.length := rfl

/-- Trivial length-`0` d-path at a vertex `u`. -/
@[expose] def vertex (u : V) : DPath V w where
  src := u
  tgt := u
  letters := []
  compatible := rfl

@[simp, grind =] theorem vertex_src (u : V) : (DPath.vertex (w := w) u).src = u := rfl

@[simp, grind =] theorem vertex_tgt (u : V) : (DPath.vertex (w := w) u).tgt = u := rfl

@[simp, grind =] theorem vertex_letters (u : V) : (DPath.vertex (w := w) u).letters = [] := rfl

@[simp, grind =] theorem vertex_length (u : V) : (DPath.vertex (w := w) u).length = 0 := rfl

/-- A d-path with empty letter list is `DPath.vertex p.src`. -/
theorem eq_vertex_of_letters_nil {p : DPath V w} (h : p.letters = []) :
    p = DPath.vertex p.src :=
  ext_of_src_letters rfl h

/-- Length-`1` d-path consisting of a single letter `l`. -/
@[expose] def single (l : DLetter V w) : DPath V w where
  src := l.src
  tgt := l.tgt
  letters := [l]
  compatible := ⟨rfl, rfl⟩

@[simp, grind =] theorem single_src (l : DLetter V w) : (DPath.single l).src = l.src := rfl

@[simp, grind =] theorem single_tgt (l : DLetter V w) : (DPath.single l).tgt = l.tgt := rfl

@[simp, grind =] theorem single_letters (l : DLetter V w) : (DPath.single l).letters = [l] := rfl

@[simp, grind =] theorem single_length (l : DLetter V w) : (DPath.single l).length = 1 := rfl

/-- Prepend a compatible letter `l` to a d-path `p`. -/
@[expose] def cons (l : DLetter V w) (p : DPath V w) (h : l.tgt = p.src) : DPath V w where
  src := l.src
  tgt := p.tgt
  letters := l :: p.letters
  compatible := ⟨rfl, h ▸ p.compatible⟩

@[simp, grind =] theorem cons_src (l : DLetter V w) (p : DPath V w) (h : l.tgt = p.src) :
    (DPath.cons l p h).src = l.src := rfl

@[simp, grind =] theorem cons_tgt (l : DLetter V w) (p : DPath V w) (h : l.tgt = p.src) :
    (DPath.cons l p h).tgt = p.tgt := rfl

@[simp, grind =] theorem cons_letters (l : DLetter V w) (p : DPath V w) (h : l.tgt = p.src) :
    (DPath.cons l p h).letters = l :: p.letters := rfl

@[simp, grind =] theorem cons_length (l : DLetter V w) (p : DPath V w) (h : l.tgt = p.src) :
    (DPath.cons l p h).length = p.length + 1 := rfl

/-- Tail of a nonempty d-path `p` obtained by removing its first letter. -/
@[expose] def tail (p : DPath V w) (hp : p.letters ≠ []) : DPath V w where
  src := (p.letters.head hp).tgt
  tgt := p.tgt
  letters := p.letters.tail
  compatible := by
    rcases p with ⟨s, t, ls, hc⟩
    cases ls with
    | nil => exact absurd rfl hp
    | cons l ls => exact hc.2

@[simp, grind =] theorem tail_letters (p : DPath V w) (hp : p.letters ≠ []) :
    (p.tail hp).letters = p.letters.tail := rfl

@[simp, grind =] theorem tail_src (p : DPath V w) (hp : p.letters ≠ []) :
    (p.tail hp).src = (p.letters.head hp).tgt := rfl

@[simp, grind =] theorem tail_tgt (p : DPath V w) (hp : p.letters ≠ []) :
    (p.tail hp).tgt = p.tgt := rfl

@[simp, grind =] theorem tail_length (p : DPath V w) (hp : p.letters ≠ []) :
    (p.tail hp).length = p.length - 1 := by
  simp [length, tail]

/-- Reconstructing a nonempty d-path from its head letter and its tail. -/
theorem cons_head_tail (p : DPath V w) (hp : p.letters ≠ []) :
    DPath.cons (p.letters.head hp) (p.tail hp) rfl = p := by
  rcases p with ⟨s, t, ls, hc⟩
  cases ls with
  | nil => exact absurd rfl hp
  | cons l ls => exact ext_of_src_letters hc.1 rfl

/-- Concatenation of two endpoint-compatible d-paths `p` and `q`. -/
@[expose] def comp (p q : DPath V w) (h : p.tgt = q.src) : DPath V w where
  src := p.src
  tgt := q.tgt
  letters := p.letters ++ q.letters
  compatible := isLetterChain_append.mpr ⟨q.src, h ▸ p.compatible, q.compatible⟩

@[simp, grind =] theorem comp_src (p q : DPath V w) (h : p.tgt = q.src) :
    (p.comp q h).src = p.src := rfl

@[simp, grind =] theorem comp_tgt (p q : DPath V w) (h : p.tgt = q.src) :
    (p.comp q h).tgt = q.tgt := rfl

@[simp, grind =] theorem comp_letters (p q : DPath V w) (h : p.tgt = q.src) :
    (p.comp q h).letters = p.letters ++ q.letters := rfl

@[simp, grind =] theorem comp_length (p q : DPath V w) (h : p.tgt = q.src) :
    (p.comp q h).length = p.length + q.length := List.length_append

@[simp, grind =] theorem vertex_comp (p : DPath V w) :
    (DPath.vertex p.src).comp p rfl = p :=
  ext_of_src_letters rfl (List.nil_append _)

@[simp, grind =] theorem comp_vertex (p : DPath V w) :
    p.comp (DPath.vertex p.tgt) rfl = p :=
  ext_of_src_letters rfl (List.append_nil _)

/-- Associativity of d-path concatenation. -/
theorem comp_assoc (p q r : DPath V w) (hpq : p.tgt = q.src) (hqr : q.tgt = r.src) :
    (p.comp q hpq).comp r hqr = p.comp (q.comp r hqr) hpq :=
  ext_of_src_letters rfl (List.append_assoc _ _ _)

/-- Splitting a d-path along a list factorization `p.letters = ls₁ ++ ls₂`. -/
theorem exists_comp_of_letters_eq_append {p : DPath V w} {ls₁ ls₂ : List (DLetter V w)}
    (h : p.letters = ls₁ ++ ls₂) :
    ∃ (p₁ p₂ : DPath V w) (he : p₁.tgt = p₂.src),
      p₁.letters = ls₁ ∧ p₂.letters = ls₂ ∧ p = p₁.comp p₂ he := by
  have hc := p.compatible
  rw [h, isLetterChain_append] at hc
  rcases hc with ⟨m, h₁, h₂⟩
  exact ⟨⟨p.src, m, ls₁, h₁⟩, ⟨m, p.tgt, ls₂, h₂⟩, rfl, rfl, rfl, ext_of_src_letters rfl h⟩

/-- Involution on `DPath V w` reversing the letter order and swapping real/ghost letters. -/
@[expose] def invol (p : DPath V w) : DPath V w where
  src := p.tgt
  tgt := p.src
  letters := p.letters.reverse.map DLetter.invol
  compatible := isLetterChain_reverse_map_invol p.compatible

@[simp, grind =] theorem invol_src (p : DPath V w) : p.invol.src = p.tgt := rfl

@[simp, grind =] theorem invol_tgt (p : DPath V w) : p.invol.tgt = p.src := rfl

@[simp, grind =] theorem invol_letters (p : DPath V w) :
    p.invol.letters = p.letters.reverse.map DLetter.invol := rfl

@[simp, grind =] theorem invol_length (p : DPath V w) : p.invol.length = p.length := by
  simp [length, invol]

@[simp, grind =] theorem invol_vertex (u : V) :
    (DPath.vertex (w := w) u).invol = DPath.vertex u :=
  ext_of_src_letters rfl rfl

@[simp, grind =] theorem invol_invol (p : DPath V w) : p.invol.invol = p :=
  ext_of_src_letters rfl (by simp [invol, List.map_reverse, List.map_map, Function.comp_def])

@[simp, grind =] theorem invol_comp (p q : DPath V w) (h : p.tgt = q.src) :
    (p.comp q h).invol = q.invol.comp p.invol h.symm :=
  ext_of_src_letters rfl (by simp [invol, comp])

/-- Recursive helper evaluating a list of letters starting from a base vertex `u`. -/
noncomputable def evalLetters (k : Type w) [CommRing k] :
    V → List (DLetter V w) → WeightedLeavittPathAlgebra k V w
  | u, [] => WeightedLeavittPathAlgebra.vertex u
  | _, l :: ls => l.eval k * evalLetters k l.tgt ls

/-- Evaluation of a d-path in `WeightedLeavittPathAlgebra k V w`. -/
noncomputable def eval (k : Type w) [CommRing k] (p : DPath V w) :
    WeightedLeavittPathAlgebra k V w :=
  evalLetters k p.src p.letters

/-- Definitional unfolding of `DPath.eval`. -/
theorem eval_def (k : Type w) [CommRing k] (p : DPath V w) :
    p.eval k = evalLetters k p.src p.letters := by rfl

section Eval

variable {k : Type w} [CommRing k]

@[simp, grind =] theorem eval_vertex (u : V) :
    (DPath.vertex (w := w) u).eval k = WeightedLeavittPathAlgebra.vertex u := by rfl

@[simp, grind =] theorem eval_single (l : DLetter V w) :
    (DPath.single l).eval k = l.eval k := by
  simp [eval, evalLetters]

@[simp, grind =] theorem eval_cons (l : DLetter V w) (p : DPath V w) (h : l.tgt = p.src) :
    (DPath.cons l p h).eval k = l.eval k * p.eval k := by
  simp [eval, evalLetters, h]

private theorem vertex_mul_evalLetters {s t : V} {ls : List (DLetter V w)}
    (hc : IsLetterChain s t ls) :
    WeightedLeavittPathAlgebra.vertex s * evalLetters k s ls = evalLetters k s ls := by
  cases ls with
  | nil => exact WeightedLeavittPathAlgebra.vertex_mul_self s
  | cons l ls =>
    rcases hc with ⟨rfl, _⟩
    simp [evalLetters, ← mul_assoc]

private theorem evalLetters_mul_vertex {s t : V} {ls : List (DLetter V w)}
    (hc : IsLetterChain s t ls) :
    evalLetters k s ls * WeightedLeavittPathAlgebra.vertex t = evalLetters k s ls := by
  induction ls generalizing s with
  | nil =>
    cases hc
    exact WeightedLeavittPathAlgebra.vertex_mul_self t
  | cons l ls ih =>
    rcases hc with ⟨rfl, hls⟩
    simp only [evalLetters, mul_assoc, ih hls]

@[simp, grind =] theorem vertex_mul_eval (p : DPath V w) :
    WeightedLeavittPathAlgebra.vertex p.src * p.eval k = p.eval k :=
  vertex_mul_evalLetters p.compatible

@[simp, grind =] theorem eval_mul_vertex (p : DPath V w) :
    p.eval k * WeightedLeavittPathAlgebra.vertex p.tgt = p.eval k :=
  evalLetters_mul_vertex p.compatible

/-- Left multiplication of `p.eval k` by a mismatched vertex vanishes. -/
theorem vertex_mul_eval_of_ne {u : V} {p : DPath V w} (h : u ≠ p.src) :
    WeightedLeavittPathAlgebra.vertex u * p.eval k = 0 := by
  rw [← vertex_mul_eval (k := k) p, ← mul_assoc,
    WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne h, zero_mul]

/-- Right multiplication of `p.eval k` by a mismatched vertex vanishes. -/
theorem eval_mul_vertex_of_ne {p : DPath V w} {u : V} (h : p.tgt ≠ u) :
    p.eval k * WeightedLeavittPathAlgebra.vertex u = 0 := by
  rw [← eval_mul_vertex (k := k) p, mul_assoc,
    WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne h, mul_zero]

/-- Product of two d-paths with mismatched endpoints vanishes. -/
theorem eval_mul_eval_of_ne {p q : DPath V w} (h : p.tgt ≠ q.src) :
    p.eval k * q.eval k = 0 := by
  rw [← eval_mul_vertex (k := k) p, ← vertex_mul_eval (k := k) q, mul_assoc,
    ← mul_assoc (WeightedLeavittPathAlgebra.vertex p.tgt),
    WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne h, zero_mul, mul_zero]

@[simp, grind =] theorem eval_comp (p q : DPath V w) (h : p.tgt = q.src) :
    (p.comp q h).eval k = p.eval k * q.eval k := by
  rcases p with ⟨sp, tp, lp, hcp⟩
  dsimp only at h
  induction lp generalizing sp with
  | nil =>
    cases hcp; cases h
    simpa [comp, eval, evalLetters] using (vertex_mul_eval (k := k) q).symm
  | cons l ls ih =>
    rcases hcp with ⟨rfl, hls⟩
    have hstep := ih l.tgt hls
    simpa [comp, eval, evalLetters, mul_assoc] using congrArg (l.eval k * ·) hstep

@[simp, grind =] theorem invol_eval (p : DPath V w) :
    WeightedLeavittPathAlgebra.invol k V w (p.eval k) = p.invol.eval k := by
  rcases p with ⟨sp, tp, lp, hcp⟩
  induction lp generalizing sp with
  | nil =>
    cases hcp
    exact WeightedLeavittPathAlgebra.invol_vertex tp
  | cons l ls ih =>
    rcases hcp with ⟨rfl, hls⟩
    let ptail : DPath V w := ⟨l.tgt, tp, ls, hls⟩
    have hcons : (⟨l.src, tp, l :: ls, ⟨rfl, hls⟩⟩ : DPath V w) = DPath.cons l ptail rfl := rfl
    rw [hcons, eval_cons, WeightedLeavittPathAlgebra.invol_mul, DLetter.invol_eval, ih l.tgt hls]
    have htgt : ptail.invol.tgt = (DPath.single l.invol).src := by simp [ptail]
    have hcomp : (DPath.cons l ptail rfl).invol = ptail.invol.comp (DPath.single l.invol) htgt :=
      ext_of_src_letters rfl (by simp [invol, comp, single, cons])
    rw [hcomp, eval_comp ptail.invol (DPath.single l.invol) htgt, eval_single]

end Eval

end Basic

end DPath

/-! ### 4. Forbidden pairs, boundary protection, and nod-paths -/

section NodPaths

variable {V : Type u} [Quiver.{v} V] {w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+}

/-- A pair `(l₁, l₂)` of double-graph letters is *forbidden* relative to a special-edge choice
`spec` if either:
1. `l₁ = e^u_i` and `l₂ = (e^u_j)^*` for the special edge `e^u = spec u hu` at a regular vertex
   `u` and arbitrary indices `i, j`; or
2. `l₁ = e_0^*` and `l₂ = f_0` with zero index on both factors. -/
def IsForbiddenPair (spec : ∀ u : V, IsRegularVertex u → Star u) :
    DLetter V w → DLetter V w → Prop
  | l₁@(.arrow _ _), l₂@(.ghost _ _) =>
    ∃ (u : V) (hu : IsRegularVertex u) (i j : Fin (w (spec u hu).2 : ℕ)),
      l₁ = .arrow (spec u hu).2 i ∧ l₂ = .ghost (spec u hu).2 j
  | .ghost _ i, .arrow _ j => i.val = 0 ∧ j.val = 0
  | _, _ => False

/-- Characterization of `IsForbiddenPair`. -/
theorem isForbiddenPair_iff (spec : ∀ u : V, IsRegularVertex u → Star u) (l₁ l₂ : DLetter V w) :
    IsForbiddenPair spec l₁ l₂ ↔
      (∃ (u : V) (hu : IsRegularVertex u) (i j : Fin (w (spec u hu).2 : ℕ)),
        l₁ = .arrow (spec u hu).2 i ∧ l₂ = .ghost (spec u hu).2 j) ∨
      (∃ (a₁ b₁ a₂ b₂ : V) (e : a₁ ⟶ b₁) (f : a₂ ⟶ b₂)
        (i : Fin (w e : ℕ)) (j : Fin (w f : ℕ)),
        l₁ = .ghost e i ∧ l₂ = .arrow f j ∧ i.val = 0 ∧ j.val = 0) := by
  cases l₁ <;> cases l₂ <;> simp [IsForbiddenPair]

@[simp] theorem not_isForbiddenPair_arrow_arrow
    (spec : ∀ u : V, IsRegularVertex u → Star u) {a₁ b₁ a₂ b₂ : V}
    (e : a₁ ⟶ b₁) (i : Fin (w e : ℕ)) (f : a₂ ⟶ b₂) (j : Fin (w f : ℕ)) :
    ¬ IsForbiddenPair spec (DLetter.arrow (w := w) e i) (DLetter.arrow (w := w) f j) :=
  id

@[simp] theorem not_isForbiddenPair_ghost_ghost
    (spec : ∀ u : V, IsRegularVertex u → Star u) {a₁ b₁ a₂ b₂ : V}
    (e : a₁ ⟶ b₁) (i : Fin (w e : ℕ)) (f : a₂ ⟶ b₂) (j : Fin (w f : ℕ)) :
    ¬ IsForbiddenPair spec (DLetter.ghost (w := w) e i) (DLetter.ghost (w := w) f j) :=
  id

@[simp, grind =] theorem isForbiddenPair_ghost_arrow_iff
    (spec : ∀ u : V, IsRegularVertex u → Star u) {a₁ b₁ a₂ b₂ : V}
    (e : a₁ ⟶ b₁) (i : Fin (w e : ℕ)) (f : a₂ ⟶ b₂) (j : Fin (w f : ℕ)) :
    IsForbiddenPair spec (DLetter.ghost (w := w) e i) (DLetter.arrow (w := w) f j) ↔
      i.val = 0 ∧ j.val = 0 := by rfl

private theorem arrow_eq_spec_arrow {spec : ∀ u : V, IsRegularVertex u → Star u}
    {a b u : V} {e : a ⟶ b} {i : Fin (w e : ℕ)} {hu : IsRegularVertex u}
    {i' : Fin (w (spec u hu).2 : ℕ)} (h : DLetter.arrow e i = DLetter.arrow (spec u hu).2 i') :
    ∃ hau : a = u, (⟨b, e⟩ : Star a) = hau ▸ spec u hu := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem ghost_eq_spec_ghost {spec : ∀ u : V, IsRegularVertex u → Star u}
    {a b u : V} {e : a ⟶ b} {i : Fin (w e : ℕ)} {hu : IsRegularVertex u}
    {i' : Fin (w (spec u hu).2 : ℕ)} (h : DLetter.ghost e i = DLetter.ghost (spec u hu).2 i') :
    ∃ hau : a = u, (⟨b, e⟩ : Star a) = hau ▸ spec u hu := by
  cases h
  exact ⟨rfl, rfl⟩

/-- Characterization of forbidden `(arrow, ghost)` pairs with a common arrow source `a`. -/
theorem isForbiddenPair_arrow_ghost_iff (spec : ∀ u : V, IsRegularVertex u → Star u)
    {a b₁ b₂ : V} (e : a ⟶ b₁) (i : Fin (w e : ℕ)) (f : a ⟶ b₂) (j : Fin (w f : ℕ)) :
    IsForbiddenPair spec (DLetter.arrow (w := w) e i) (DLetter.ghost (w := w) f j) ↔
      ∃ hu : IsRegularVertex a,
        (⟨b₁, e⟩ : Star a) = spec a hu ∧ (⟨b₂, f⟩ : Star a) = spec a hu := by
  constructor
  · rintro ⟨u, hu, i', j', h₁, h₂⟩
    obtain ⟨rfl, he⟩ := arrow_eq_spec_arrow h₁
    obtain ⟨_, hf⟩ := ghost_eq_spec_ghost h₂
    exact ⟨hu, he, hf⟩
  · rintro ⟨hu, h₁, h₂⟩
    have hsp : ∀ (x : Star a), (⟨b₁, e⟩ : Star a) = x → (⟨b₂, f⟩ : Star a) = x →
        ∃ i' j' : Fin (w x.2 : ℕ),
          DLetter.arrow e i = DLetter.arrow x.2 i' ∧ DLetter.ghost f j = DLetter.ghost x.2 j' := by
      rintro ⟨b₀, e₀⟩ h₁' h₂'
      cases h₁'; cases h₂'
      exact ⟨i, j, rfl, rfl⟩
    obtain ⟨i', j', h₁', h₂'⟩ := hsp (spec a hu) h₁ h₂
    exact ⟨a, hu, i', j', h₁', h₂'⟩

/-- A letter `l` is *left-protected* if no letter `l'` forms a forbidden pair `(l', l)`. -/
def IsLeftProtected (spec : ∀ u : V, IsRegularVertex u → Star u) (l : DLetter V w) : Prop :=
  ∀ l' : DLetter V w, ¬ IsForbiddenPair spec l' l

/-- Definitional unfolding of `Quiver.IsLeftProtected`. -/
theorem isLeftProtected_def (spec : ∀ u : V, IsRegularVertex u → Star u) (l : DLetter V w) :
    IsLeftProtected spec l = ∀ l' : DLetter V w, ¬ IsForbiddenPair spec l' l := by rfl

@[simp, grind =] theorem isLeftProtected_iff (spec : ∀ u : V, IsRegularVertex u → Star u)
    (l : DLetter V w) :
    IsLeftProtected spec l ↔ ∀ l' : DLetter V w, ¬ IsForbiddenPair spec l' l := by rfl

/-- A letter `l` is *right-protected* if no letter `l'` forms a forbidden pair `(l, l')`. -/
def IsRightProtected (spec : ∀ u : V, IsRegularVertex u → Star u) (l : DLetter V w) : Prop :=
  ∀ l' : DLetter V w, ¬ IsForbiddenPair spec l l'

/-- Definitional unfolding of `Quiver.IsRightProtected`. -/
theorem isRightProtected_def (spec : ∀ u : V, IsRegularVertex u → Star u) (l : DLetter V w) :
    IsRightProtected spec l = ∀ l' : DLetter V w, ¬ IsForbiddenPair spec l l' := by rfl

@[simp, grind =] theorem isRightProtected_iff (spec : ∀ u : V, IsRegularVertex u → Star u)
    (l : DLetter V w) :
    IsRightProtected spec l ↔ ∀ l' : DLetter V w, ¬ IsForbiddenPair spec l l' := by rfl

/-- Every real arrow copy `e_i` with `1 ≤ i.1` is left-protected. -/
theorem isLeftProtected_arrow_of_pos (spec : ∀ u : V, IsRegularVertex u → Star u)
    {a b : V} (e : a ⟶ b) {i : Fin (w e : ℕ)} (hi : 1 ≤ i.val) :
    IsLeftProtected spec (DLetter.arrow (w := w) e i) := by
  intro l' hforb
  cases l' with
  | arrow _ _ => exact hforb
  | ghost _ _ => exact absurd hforb.2 (by omega)

/-- Every ghost arrow copy `e_i^*` with `1 ≤ i.1` is right-protected. -/
theorem isRightProtected_ghost_of_pos (spec : ∀ u : V, IsRegularVertex u → Star u)
    {a b : V} (e : a ⟶ b) {i : Fin (w e : ℕ)} (hi : 1 ≤ i.val) :
    IsRightProtected spec (DLetter.ghost (w := w) e i) := by
  intro l' hforb
  cases l' with
  | ghost _ _ => exact hforb
  | arrow _ _ => exact absurd hforb.1 (by omega)

/-- Every non-special real arrow copy `e_i` is right-protected. -/
theorem isRightProtected_arrow_of_ne_spec (spec : ∀ u : V, IsRegularVertex u → Star u)
    {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ))
    (hne : ∀ hu : IsRegularVertex a, (⟨b, e⟩ : Star a) ≠ spec a hu) :
    IsRightProtected spec (DLetter.arrow (w := w) e i) := by
  intro l' hforb
  cases l' with
  | arrow _ _ => exact hforb
  | ghost _ _ =>
    rcases hforb with ⟨_, hu, _, _, h₁, _⟩
    obtain ⟨rfl, he⟩ := arrow_eq_spec_arrow h₁
    exact hne hu he

/-- Every non-special ghost arrow copy `e_i^*` is left-protected. -/
theorem isLeftProtected_ghost_of_ne_spec (spec : ∀ u : V, IsRegularVertex u → Star u)
    {a b : V} (e : a ⟶ b) (i : Fin (w e : ℕ))
    (hne : ∀ hu : IsRegularVertex a, (⟨b, e⟩ : Star a) ≠ spec a hu) :
    IsLeftProtected spec (DLetter.ghost (w := w) e i) := by
  intro l' hforb
  cases l' with
  | ghost _ _ => exact hforb
  | arrow _ _ =>
    rcases hforb with ⟨_, hu, _, _, _, h₂⟩
    obtain ⟨rfl, he⟩ := ghost_eq_spec_ghost h₂
    exact hne hu he

/-- A d-path `p` is a *normal d-path* (*nod-path*) if no two consecutive letters of `p.letters`
form a forbidden pair. -/
def IsNodPath (spec : ∀ u : V, IsRegularVertex u → Star u) (p : DPath V w) : Prop :=
  p.letters.IsChain (fun l₁ l₂ ↦ ¬ IsForbiddenPair spec l₁ l₂)

/-- Definitional unfolding of `Quiver.IsNodPath`. -/
theorem isNodPath_def (spec : ∀ u : V, IsRegularVertex u → Star u) (p : DPath V w) :
    IsNodPath spec p = p.letters.IsChain (fun l₁ l₂ ↦ ¬ IsForbiddenPair spec l₁ l₂) := by rfl

@[simp, grind =] theorem isNodPath_iff (spec : ∀ u : V, IsRegularVertex u → Star u)
    (p : DPath V w) :
    IsNodPath spec p ↔ p.letters.IsChain (fun l₁ l₂ ↦ ¬ IsForbiddenPair spec l₁ l₂) := by rfl

theorem isNodPath_vertex (spec : ∀ u : V, IsRegularVertex u → Star u) (u : V) :
    IsNodPath spec (DPath.vertex (w := w) u) := List.isChain_nil

theorem isNodPath_single (spec : ∀ u : V, IsRegularVertex u → Star u)
    (l : DLetter V w) : IsNodPath spec (DPath.single l) := List.isChain_singleton l

/-- Prepending `l` to a nod-path `p` yields a nod-path iff `l` does not form a forbidden pair with
the first letter of `p` (when `p` is nonempty). -/
theorem isNodPath_cons_iff (spec : ∀ u : V, IsRegularVertex u → Star u)
    (l : DLetter V w) (p : DPath V w) (h : l.tgt = p.src) :
    IsNodPath spec (DPath.cons l p h) ↔
      IsNodPath spec p ∧ ∀ hp : p.letters ≠ [], ¬ IsForbiddenPair spec l (p.letters.head hp) := by
  simp only [isNodPath_iff, DPath.cons_letters]
  cases hp : p.letters with
  | nil => simp
  | cons l' ls =>
    simp [List.isChain_cons_cons, and_comm]

/-- Tail of a nod-path is a nod-path. -/
theorem isNodPath_tail {spec : ∀ u : V, IsRegularVertex u → Star u} {p : DPath V w}
    (hp : IsNodPath spec p) (hne : p.letters ≠ []) :
    IsNodPath spec (p.tail hne) := by
  rw [isNodPath_iff, DPath.tail_letters]
  exact hp.tail

/-- Concatenation of two nod-paths `p` and `q` is a nod-path iff their boundary pair (when both are
nonempty) is not forbidden. -/
theorem isNodPath_comp_iff {spec : ∀ u : V, IsRegularVertex u → Star u}
    (p q : DPath V w) (h : p.tgt = q.src) :
    IsNodPath spec (p.comp q h) ↔
      IsNodPath spec p ∧ IsNodPath spec q ∧
        ∀ (hp : p.letters ≠ []) (hq : q.letters ≠ []),
          ¬ IsForbiddenPair spec (p.letters.getLast hp) (q.letters.head hq) := by
  simp only [isNodPath_iff, DPath.comp_letters, List.isChain_append]
  constructor
  · rintro ⟨hp, hq, hmid⟩
    refine ⟨hp, hq, fun hne₁ hne₂ ↦ ?_⟩
    exact hmid (p.letters.getLast hne₁) (List.getLast?_eq_some_getLast hne₁)
      (q.letters.head hne₂) (List.head?_eq_some_head hne₂)
  · rintro ⟨hp, hq, hmid⟩
    refine ⟨hp, hq, fun x hx y hy ↦ ?_⟩
    have hne₁ : p.letters ≠ [] := by intro h0; simp [h0] at hx
    have hne₂ : q.letters ≠ [] := by intro h0; simp [h0] at hy
    rw [List.getLast?_eq_some_getLast hne₁, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hne₂, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact hmid hne₁ hne₂

/-- Type of normal d-paths (*nod-paths*) relative to a special-edge choice `spec`. -/
abbrev NodPath (V : Type u) [Quiver.{v} V] (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+)
    (spec : ∀ u : V, IsRegularVertex u → Star u) : Type (max u v) :=
  {p : DPath V w // IsNodPath spec p}

namespace NodPath

variable {spec : ∀ u : V, IsRegularVertex u → Star u}

/-- Trivial length-`0` nod-path at a vertex `u`. -/
@[expose] def vertex (u : V) : NodPath V w spec :=
  ⟨DPath.vertex u, isNodPath_vertex spec u⟩

@[simp, grind =] theorem vertex_val (u : V) :
    (NodPath.vertex (w := w) (spec := spec) u).val = DPath.vertex u := rfl

/-- Length-`1` nod-path consisting of a single letter `l`. -/
@[expose] def single (l : DLetter V w) : NodPath V w spec :=
  ⟨DPath.single l, isNodPath_single spec l⟩

@[simp, grind =] theorem single_val (l : DLetter V w) :
    (NodPath.single (spec := spec) l).val = DPath.single l := rfl

/-- Prepend a letter `l` to a nod-path `p` when `l` does not form a forbidden pair with `p`'s
head. -/
@[expose] def cons (l : DLetter V w) (p : NodPath V w spec) (h : l.tgt = p.val.src)
    (hforb : ∀ hp : p.val.letters ≠ [], ¬ IsForbiddenPair spec l (p.val.letters.head hp)) :
    NodPath V w spec :=
  ⟨DPath.cons l p.val h, (isNodPath_cons_iff spec l p.val h).mpr ⟨p.property, hforb⟩⟩

@[simp, grind =] theorem cons_val (l : DLetter V w) (p : NodPath V w spec) (h : l.tgt = p.val.src)
    (hforb : ∀ hp : p.val.letters ≠ [], ¬ IsForbiddenPair spec l (p.val.letters.head hp)) :
    (NodPath.cons l p h hforb).val = DPath.cons l p.val h := rfl

/-- Prepend a right-protected letter `l` to any endpoint-compatible nod-path `p`. -/
@[expose] def consOfRightProtected (l : DLetter V w) (hl : IsRightProtected spec l)
    (p : NodPath V w spec) (h : l.tgt = p.val.src) : NodPath V w spec :=
  NodPath.cons l p h fun _ ↦ (isRightProtected_iff spec l).mp hl _

@[simp, grind =] theorem consOfRightProtected_val (l : DLetter V w) (hl : IsRightProtected spec l)
    (p : NodPath V w spec) (h : l.tgt = p.val.src) :
    (NodPath.consOfRightProtected l hl p h).val = DPath.cons l p.val h := rfl

/-- Tail of a nonempty nod-path. -/
@[expose] def tail (p : NodPath V w spec) (hp : p.val.letters ≠ []) : NodPath V w spec :=
  ⟨p.val.tail hp, isNodPath_tail p.property hp⟩

@[simp, grind =] theorem tail_val (p : NodPath V w spec) (hp : p.val.letters ≠ []) :
    (p.tail hp).val = p.val.tail hp := rfl

/-- Concatenation of two nod-paths when the second starts with a left-protected letter. -/
@[expose] def compOfLeftProtected (a p : NodPath V w spec) (h : a.val.tgt = p.val.src)
    (hp : p.val.letters ≠ []) (hL : IsLeftProtected spec (p.val.letters.head hp)) :
    NodPath V w spec :=
  ⟨a.val.comp p.val h, (isNodPath_comp_iff a.val p.val h).mpr
    ⟨a.property, p.property, fun _ _ ↦ (isLeftProtected_iff spec _).mp hL _⟩⟩

@[simp, grind =] theorem compOfLeftProtected_val (a p : NodPath V w spec)
    (h : a.val.tgt = p.val.src) (hp : p.val.letters ≠ [])
    (hL : IsLeftProtected spec (p.val.letters.head hp)) :
    (compOfLeftProtected a p h hp hL).val = a.val.comp p.val h := rfl

/-- Concatenation of two nod-paths when the first ends with a right-protected letter. -/
@[expose] def compOfRightProtected (p b : NodPath V w spec) (h : p.val.tgt = b.val.src)
    (hp : p.val.letters ≠ []) (hR : IsRightProtected spec (p.val.letters.getLast hp)) :
    NodPath V w spec :=
  ⟨p.val.comp b.val h, (isNodPath_comp_iff p.val b.val h).mpr
    ⟨p.property, b.property, fun _ _ ↦ (isRightProtected_iff spec _).mp hR _⟩⟩

@[simp, grind =] theorem compOfRightProtected_val (p b : NodPath V w spec)
    (h : p.val.tgt = b.val.src) (hp : p.val.letters ≠ [])
    (hR : IsRightProtected spec (p.val.letters.getLast hp)) :
    (compOfRightProtected p b h hp hR).val = p.val.comp b.val h := rfl

/-- Splitting a nod-path along a list factorization `p.val.letters = ls₁ ++ ls₂` produces two
nod-paths whose concatenation is `p`. -/
theorem exists_comp_of_letters_eq_append {p : NodPath V w spec} {ls₁ ls₂ : List (DLetter V w)}
    (h : p.val.letters = ls₁ ++ ls₂) :
    ∃ (p₁ p₂ : NodPath V w spec) (he : p₁.val.tgt = p₂.val.src),
      p₁.val.letters = ls₁ ∧ p₂.val.letters = ls₂ ∧ p.val = p₁.val.comp p₂.val he := by
  obtain ⟨d₁, d₂, he, h₁, h₂, hcomp⟩ := DPath.exists_comp_of_letters_eq_append h
  have hnod : IsNodPath spec (d₁.comp d₂ he) := hcomp ▸ p.property
  rcases (isNodPath_comp_iff d₁ d₂ he).mp hnod with ⟨hn₁, hn₂, _⟩
  exact ⟨⟨d₁, hn₁⟩, ⟨d₂, hn₂⟩, he, h₁, h₂, hcomp⟩

end NodPath

end NodPaths

/-! ### 5. Non-overlapping occurrence counts in lists -/

section NonOverlappingCount

variable {α : Type*}

/-- `HasNonOverlappingCopies sub word m` holds iff `word` contains `m` pairwise non-overlapping
contiguous occurrences of `sub`. -/
def HasNonOverlappingCopies (sub : List α) : List α → ℕ → Prop
  | _, 0 => True
  | word, m + 1 =>
    ∃ pre suf : List α, word = pre ++ sub ++ suf ∧ HasNonOverlappingCopies sub suf m

@[simp] theorem hasNonOverlappingCopies_zero (sub word : List α) :
    HasNonOverlappingCopies sub word 0 := trivial

@[simp, grind =] theorem hasNonOverlappingCopies_succ_iff (sub word : List α) (m : ℕ) :
    HasNonOverlappingCopies sub word (m + 1) ↔
      ∃ pre suf : List α, word = pre ++ sub ++ suf ∧ HasNonOverlappingCopies sub suf m := by rfl

/-- Monotonicity of `HasNonOverlappingCopies` under prepending a prefix. -/
theorem HasNonOverlappingCopies.prepend {sub word : List α} {m : ℕ} (pre₀ : List α)
    (h : HasNonOverlappingCopies sub word m) :
    HasNonOverlappingCopies sub (pre₀ ++ word) m := by
  cases m with
  | zero => trivial
  | succ m =>
    rcases h with ⟨pre, suf, rfl, hsuf⟩
    exact ⟨pre₀ ++ pre, suf, by simp [List.append_assoc], hsuf⟩

/-- Monotonicity of `HasNonOverlappingCopies` under appending a suffix. -/
theorem HasNonOverlappingCopies.append_right {sub word : List α} {m : ℕ} (suf₀ : List α)
    (h : HasNonOverlappingCopies sub word m) :
    HasNonOverlappingCopies sub (word ++ suf₀) m := by
  induction m generalizing word with
  | zero => trivial
  | succ m ih =>
    rcases h with ⟨pre, suf, rfl, hsuf⟩
    exact ⟨pre, suf ++ suf₀, by simp [List.append_assoc], ih hsuf⟩

/-- Super-additivity of `HasNonOverlappingCopies` under list concatenation. -/
theorem HasNonOverlappingCopies.append {sub u v : List α} {m₁ m₂ : ℕ}
    (h₁ : HasNonOverlappingCopies sub u m₁) (h₂ : HasNonOverlappingCopies sub v m₂) :
    HasNonOverlappingCopies sub (u ++ v) (m₁ + m₂) := by
  induction m₁ generalizing u with
  | zero =>
    rw [Nat.zero_add]
    exact h₂.prepend u
  | succ m₁ ih =>
    rcases h₁ with ⟨pre, suf, rfl, hsuf⟩
    rw [Nat.succ_add]
    exact ⟨pre, suf ++ v, by simp [List.append_assoc], ih hsuf⟩

/-- One non-overlapping copy is equivalent to `sub <:+: word`. -/
@[grind =] theorem hasNonOverlappingCopies_one_iff (sub word : List α) :
    HasNonOverlappingCopies sub word 1 ↔ sub <:+: word := by
  constructor
  · rintro ⟨pre, suf, rfl, _⟩; exact ⟨pre, suf, rfl⟩
  · rintro ⟨pre, suf, rfl⟩; exact ⟨pre, suf, rfl, trivial⟩

/-- Splitting a word at the last of `m ≥ 1` non-overlapping copies of `sub`. -/
theorem HasNonOverlappingCopies.exists_split_suffix {sub word : List α} {m : ℕ} (hm : 1 ≤ m)
    (h : HasNonOverlappingCopies sub word m) :
    ∃ L R : List α, word = L ++ R ∧ sub <:+ L ∧ HasNonOverlappingCopies sub L m := by
  induction m generalizing word with
  | zero => omega
  | succ m ih =>
    rcases h with ⟨pre, suf, rfl, hsuf⟩
    cases m with
    | zero =>
      refine ⟨pre ++ sub, suf, rfl, ⟨pre, rfl⟩, ⟨pre, [], by simp, trivial⟩⟩
    | succ m' =>
      obtain ⟨L', R', hsuf_eq, hsub_L', hcnt_L'⟩ := ih (Nat.succ_le_succ (Nat.zero_le _)) hsuf
      refine ⟨pre ++ sub ++ L', R', by simp [hsuf_eq, List.append_assoc], ?_, ?_⟩
      · rcases hsub_L' with ⟨t, rfl⟩
        exact ⟨pre ++ sub ++ t, by simp [List.append_assoc]⟩
      · exact ⟨pre, L', rfl, hcnt_L'⟩

/-- Splitting a word at the first of `m ≥ 1` non-overlapping copies of `sub`. -/
theorem HasNonOverlappingCopies.exists_split_prefix {sub word : List α} {m : ℕ} (hm : 1 ≤ m)
    (h : HasNonOverlappingCopies sub word m) :
    ∃ L R : List α, word = L ++ R ∧ sub <+: R ∧ HasNonOverlappingCopies sub R m := by
  cases m with
  | zero => omega
  | succ m' =>
    rcases h with ⟨pre, suf, rfl, hsuf⟩
    exact ⟨pre, sub ++ suf, by simp [List.append_assoc], ⟨suf, rfl⟩, ⟨[], suf, rfl, hsuf⟩⟩

/-- Maximum number of pairwise non-overlapping contiguous occurrences of `sub` in `word`
(defined to be `0` when `sub = []`). Computed greedily left-to-right. -/
noncomputable def nonOverlappingCount (sub : List α) : List α → ℕ
  | [] => 0
  | x :: xs =>
    @ite _ (sub = []) (Classical.propDecidable _) 0
      (@ite _ (sub <+: (x :: xs)) (Classical.propDecidable _)
        (1 + nonOverlappingCount sub ((x :: xs).drop sub.length))
        (nonOverlappingCount sub xs))
termination_by word => word.length
decreasing_by
  · have hpos : 0 < sub.length := List.length_pos_iff.mpr ‹¬ sub = []›
    simp only [List.length_drop, List.length_cons]
    omega
  · simp

@[simp, grind =] theorem nonOverlappingCount_nil_right (sub : List α) :
    nonOverlappingCount sub [] = 0 := by
  rw [nonOverlappingCount]

@[simp, grind =] theorem nonOverlappingCount_nil_left (word : List α) :
    nonOverlappingCount ([] : List α) word = 0 := by
  cases word with
  | nil => rw [nonOverlappingCount]
  | cons x xs => rw [nonOverlappingCount]; simp

private theorem hasNonOverlappingCopies_of_le_nonOverlappingCount {sub : List α} (hsub : sub ≠ []) :
    ∀ (word : List α) {m : ℕ}, m ≤ nonOverlappingCount sub word →
      HasNonOverlappingCopies sub word m := by
  intro word
  induction hn : word.length using Nat.strong_induction_on generalizing word with
  | ind n ih =>
    intro m hm
    cases word with
    | nil =>
      rw [nonOverlappingCount_nil_right] at hm
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
      trivial
    | cons x xs =>
      rw [nonOverlappingCount] at hm
      simp only [hsub, ↓reduceIte] at hm
      by_cases hpre : sub <+: (x :: xs)
      · simp only [hpre, ↓reduceIte] at hm
        cases m with
        | zero => trivial
        | succ m' =>
          have hpos : 0 < sub.length := List.length_pos_iff.mpr hsub
          have hlt : ((x :: xs).drop sub.length).length < n := by
            rw [← hn, List.length_drop, List.length_cons]; omega
          have hsuf := ih _ hlt ((x :: xs).drop sub.length) rfl (by omega : m' ≤ _)
          rcases hpre with ⟨t, ht⟩
          have ht_eq : (x :: xs).drop sub.length = t := by
            rw [← ht, List.drop_left]
          rw [ht_eq] at hsuf
          exact ⟨[], t, by simpa using ht.symm, hsuf⟩
      · simp only [hpre, ↓reduceIte] at hm
        have hlt : xs.length < n := by rw [← hn]; simp
        have hxs := ih _ hlt xs rfl hm
        exact hxs.prepend [x]

private theorem le_nonOverlappingCount_of_hasNonOverlappingCopies {sub : List α} (hsub : sub ≠ []) :
    ∀ (word : List α) {m : ℕ}, HasNonOverlappingCopies sub word m →
      m ≤ nonOverlappingCount sub word := by
  intro word
  induction hn : word.length using Nat.strong_induction_on generalizing word with
  | ind n ih =>
    intro m hm
    cases m with
    | zero => exact Nat.zero_le _
    | succ m' =>
      rcases hm with ⟨pre, suf, hword, hsuf⟩
      cases word with
      | nil =>
        have : sub = [] := by
          have := congrArg List.length hword
          simp at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        exact absurd this hsub
      | cons x xs =>
        rw [nonOverlappingCount]
        simp only [hsub, ↓reduceIte]
        by_cases hpre : sub <+: (x :: xs)
        · simp only [hpre, ↓reduceIte]
          have hpos : 0 < sub.length := List.length_pos_iff.mpr hsub
          have hlt : ((x :: xs).drop sub.length).length < n := by
            rw [← hn, List.length_drop, List.length_cons]; omega
          have hdrop : ∃ p₀, (x :: xs).drop sub.length = p₀ ++ suf := by
            refine ⟨(pre ++ sub).drop sub.length, ?_⟩
            have hle : sub.length ≤ (pre ++ sub).length := by simp
            rw [hword, List.drop_append_of_le_length hle]
          rcases hdrop with ⟨p₀, hp₀⟩
          have hsuf' : HasNonOverlappingCopies sub ((x :: xs).drop sub.length) m' := by
            rw [hp₀]; exact hsuf.prepend p₀
          have hih := ih _ hlt ((x :: xs).drop sub.length) rfl hsuf'
          omega
        · simp only [hpre, ↓reduceIte]
          cases pre with
          | nil =>
            exact absurd ⟨suf, by simpa using hword.symm⟩ hpre
          | cons y pre' =>
            simp only [List.cons_append, List.cons.injEq] at hword
            have hlt : xs.length < n := by rw [← hn]; simp
            have hxs : HasNonOverlappingCopies sub xs (m' + 1) :=
              ⟨pre', suf, hword.2, hsuf⟩
            exact ih _ hlt xs rfl hxs

/-- Exact optimality characterization: for nonempty `sub`, `m ≤ nonOverlappingCount sub word` iff
`word` contains `m` pairwise non-overlapping copies of `sub`. -/
theorem le_nonOverlappingCount_iff {sub : List α} (hsub : sub ≠ []) (word : List α) (m : ℕ) :
    m ≤ nonOverlappingCount sub word ↔ HasNonOverlappingCopies sub word m :=
  ⟨hasNonOverlappingCopies_of_le_nonOverlappingCount hsub word,
   le_nonOverlappingCount_of_hasNonOverlappingCopies hsub word⟩

/-- For nonempty `sub`, `1 ≤ nonOverlappingCount sub word` iff `sub` is an infix of `word`. -/
theorem one_le_nonOverlappingCount_iff {sub : List α} (hsub : sub ≠ []) (word : List α) :
    1 ≤ nonOverlappingCount sub word ↔ sub <:+: word := by
  rw [le_nonOverlappingCount_iff hsub, hasNonOverlappingCopies_one_iff]

/-- Super-additivity of `nonOverlappingCount` under list concatenation. -/
theorem nonOverlappingCount_add_le_append (sub u v : List α) :
    nonOverlappingCount sub u + nonOverlappingCount sub v ≤ nonOverlappingCount sub (u ++ v) := by
  by_cases hsub : sub = []
  · subst hsub; simp
  · rw [le_nonOverlappingCount_iff hsub]
    exact ((le_nonOverlappingCount_iff hsub u _).mp le_rfl).append
      ((le_nonOverlappingCount_iff hsub v _).mp le_rfl)

/-- Monotonicity of `nonOverlappingCount` under infixes (subwords). -/
theorem nonOverlappingCount_le_of_isInfix {sub u v : List α} (h : u <:+: v) :
    nonOverlappingCount sub u ≤ nonOverlappingCount sub v := by
  rcases h with ⟨pre, suf, rfl⟩
  have h1 := nonOverlappingCount_add_le_append sub pre u
  have h2 := nonOverlappingCount_add_le_append sub (pre ++ u) suf
  omega

end NonOverlappingCount

/-! ### 6. Full induced subquivers and complete weighted subgraphs -/

section FullSubquiverCarrier

variable {V : Type u}

/-- The full induced subquiver carrier on a vertex subset `S : Set V`. -/
@[ext] structure FullSubquiver (S : Set V) : Type u where
  /-- The underlying vertex in `V`. -/
  val : V
  /-- Membership of the underlying vertex in `S`. -/
  property : val ∈ S

end FullSubquiverCarrier

section FullSubquiver

variable {V : Type u} [Quiver.{v} V]

/-- A vertex subset `S : Set V` is a *complete subquiver* (in Hazrat's sense) if every vertex
`u ∈ S` that emits at least one arrow inside `S` has all its ambient outgoing arrows landing in
`S`. -/
def IsCompleteSubquiver (S : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ S → (∃ v ∈ S, Nonempty (u ⟶ v)) → ∀ ⦃v : V⦄, Nonempty (u ⟶ v) → v ∈ S

/-- Definitional unfolding of `Quiver.IsCompleteSubquiver`. -/
theorem isCompleteSubquiver_def (S : Set V) :
    IsCompleteSubquiver S =
      ∀ ⦃u : V⦄, u ∈ S → (∃ v ∈ S, Nonempty (u ⟶ v)) → ∀ ⦃v : V⦄, Nonempty (u ⟶ v) → v ∈ S := by
  rfl

@[simp, grind =] theorem isCompleteSubquiver_iff (S : Set V) :
    IsCompleteSubquiver S ↔
      ∀ ⦃u : V⦄, u ∈ S → (∃ v ∈ S, Nonempty (u ⟶ v)) → ∀ ⦃v : V⦄, Nonempty (u ⟶ v) → v ∈ S := by
  rfl

/-- Every hereditary vertex subset is a complete subquiver. -/
theorem IsHereditarySet.isCompleteSubquiver {S : Set V} (hS : IsHereditarySet S) :
    IsCompleteSubquiver S :=
  fun _ hu _ _ he ↦ hS hu he

/-- `Set.univ` is always a complete subquiver. -/
theorem isCompleteSubquiver_univ : IsCompleteSubquiver (Set.univ : Set V) :=
  fun _ _ _ _ _ ↦ trivial

/-- The empty vertex subset `∅` is always a complete subquiver. -/
theorem isCompleteSubquiver_empty : IsCompleteSubquiver (∅ : Set V) :=
  fun _ hu _ _ _ ↦ False.elim hu

namespace FullSubquiver

/-- Full induced quiver structure on `FullSubquiver S`, with `(u ⟶ v) := (u.val ⟶ v.val)`. -/
instance instQuiver (S : Set V) : Quiver.{v} (FullSubquiver S) where
  Hom u v := u.val ⟶ v.val

/-- Restriction of a weight function `w` to `FullSubquiver S`. -/
@[expose] def restrictWeight (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) (S : Set V) :
    ∀ ⦃a b : FullSubquiver S⦄, (a ⟶ b) → ℕ+ :=
  fun _ _ e ↦ w e

@[simp, grind =] theorem restrictWeight_apply (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) (S : Set V)
    {a b : FullSubquiver S} (e : a ⟶ b) : restrictWeight w S e = w e := rfl

/-- Canonical embedding of `Star u` (in `FullSubquiver S`) into `Star u.val` (in `V`). -/
@[expose] def starEmbedding {S : Set V} (u : FullSubquiver S) : Star u ↪ Star u.val where
  toFun x := ⟨x.1.val, x.2⟩
  inj' := by
    rintro ⟨⟨x₁, _⟩, e₁⟩ ⟨⟨x₂, _⟩, e₂⟩ h
    obtain ⟨rfl, he⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq he
    rfl

@[simp, grind =] theorem starEmbedding_apply {S : Set V} (u : FullSubquiver S) (x : Star u) :
    starEmbedding u x = ⟨x.1.val, x.2⟩ := rfl

/-- In a complete subquiver `S`, if `u : FullSubquiver S` has a nonempty outgoing star in `S`, then
`starEmbedding u` is a bijection `Star u ≃ Star u.val`. -/
noncomputable def starEquiv {S : Set V} (hS : IsCompleteSubquiver S) (u : FullSubquiver S)
    (hne : Nonempty (Star u)) : Star u ≃ Star u.val where
  toFun := starEmbedding u
  invFun y := ⟨⟨y.1, hS u.property ⟨hne.some.1.val, hne.some.1.property, ⟨hne.some.2⟩⟩ ⟨y.2⟩⟩, y.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

@[simp, grind =] theorem starEquiv_apply {S : Set V} (hS : IsCompleteSubquiver S)
    (u : FullSubquiver S) (hne : Nonempty (Star u)) (x : Star u) :
    starEquiv hS u hne x = ⟨x.1.val, x.2⟩ := by rfl

/-- In a complete subquiver `S`, a vertex `u : FullSubquiver S` is regular in `S` iff `u.val` is
regular in `V` and `u` emits at least one arrow inside `S`. -/
theorem isRegularVertex_iff {S : Set V} (hS : IsCompleteSubquiver S) (u : FullSubquiver S) :
    IsRegularVertex u ↔ IsRegularVertex u.val ∧ Nonempty (Star u) := by
  rw [isRegularVertex_iff_nonempty_star, isRegularVertex_iff_nonempty_star]
  constructor
  · rintro ⟨hne, hfin⟩
    have e := starEquiv hS u hne
    exact ⟨⟨⟨e hne.some⟩, Finite.of_equiv _ e⟩, hne⟩
  · rintro ⟨⟨_, hfin⟩, hne⟩
    have e := starEquiv hS u hne
    exact ⟨hne, Finite.of_equiv _ e.symm⟩

/-- In a complete subquiver `S`, any `S`-regular vertex `u` has the same vertex weight in `S` as in
`V`. -/
theorem vertexWeight_restrictWeight {S : Set V} (hS : IsCompleteSubquiver S)
    (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+) {u : FullSubquiver S} (hu : IsRegularVertex u) :
    vertexWeight (restrictWeight w S) u = vertexWeight w u.val := by
  have hne : Nonempty (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).1
  have hfinS : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  have huV : IsRegularVertex u.val := ((isRegularVertex_iff hS u).mp hu).1
  have hfinV : Finite (Star u.val) := (isRegularVertex_iff_nonempty_star.mp huV).2
  let e := starEquiv hS u hne
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_star_weight_eq_vertexWeight (restrictWeight w S) hu
    rw [← hx]
    exact @le_vertexWeight_of_finite_star V _ w u.val x.1.val hfinV x.2
  · obtain ⟨y, hy⟩ := exists_star_weight_eq_vertexWeight w huV
    rw [← hy]
    exact @le_vertexWeight_of_finite_star (FullSubquiver S) _ (restrictWeight w S) u
      (e.symm y).1 hfinS (e.symm y).2

end FullSubquiver

end FullSubquiver

end Quiver
