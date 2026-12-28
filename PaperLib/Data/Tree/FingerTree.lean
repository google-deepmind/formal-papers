module

public import Mathlib.Data.Nat.Log

/-!
# 2-3 Finger Trees and Amortized Deque and Concatenation Complexity

This module formalizes purely functional 2-3 finger trees (Hinze and Paterson 2006, in
Claessen's simplified formulation 2020) via polymorphic recursion in Lean 4, proves their list
model specifications for `cons`, `snoc`, `glue`, and `append`, and establishes constant
amortized time for `cons` and `snoc` together with logarithmic amortized time for `glue` and
`append` using the digit-danger potential function. The one-to-three digit representation follows
Claessen (2020, Sections 8–9); the explicit recursive step costs and the combined-length `+ 14`
bound follow van Brügge (2024, Sections 6.1–6.2 and Appendix B). The stronger bound in terms
of the smaller input length is established here by the Lean proof, not attributed to that
LiquidHaskell bound. These are sequential step-cost estimates, not wall-clock or persistent
sharing guarantees. All theorems are proved under standard Lean axioms.

## Main definitions

* `PaperLib.FingerDigit`: prefix/suffix buffer holding one, two, or three elements, with
  `toList` and `danger` (`0` for safe two-element digits, `1` for one- or three-element digits).
* `PaperLib.FingerNode`: internal 2-3 branch node (`pair` or `triple`), with `toList`,
  `listToList`, and `ofList` grouping lists of length `≠ 1` into 2-3 nodes (with alias
  `ofListAux`).
* `PaperLib.FingerTree`: polymorphically recursive 2-3 finger tree (`nil`, `unit`, `more`), with
  list model `toList`, size `size`, potential `potential`, end insertions `cons` and `snoc`,
  concatenation `glue` and `append`, and recursive step-cost functions `consCost`, `snocCost`,
  `foldrCost`, `foldlCost`, `glueCost`, and `appendCost`.
* `PaperLib.FingerTree.DequeOp`: insertion-only double-ended queue operation (`cons` or `snoc`;
  deletion operations are not included), with execution `applyDequeOps` and total step cost
  `dequeOpsCost`.

## Main results

* `PaperLib.FingerNode.length_ofListAux_eq`, `PaperLib.FingerNode.length_ofListAux_cases`,
  `PaperLib.FingerNode.listToList_ofListAux`: grouping `n ≠ 1` elements yields exactly
  `⌊(n + 2) / 3⌋` nodes (in particular `1` to `3` nodes for `2 ≤ n ≤ 9`) and flattens back to
  the original list.
* `PaperLib.FingerTree.toList_cons`, `PaperLib.FingerTree.toList_snoc`,
  `PaperLib.FingerTree.toList_glue`, `PaperLib.FingerTree.toList_append`: functional correctness
  of `cons`, `snoc`, `glue`, and `append` with respect to list semantics.
* `PaperLib.FingerTree.cons_amortized_le`, `PaperLib.FingerTree.snoc_amortized_le`,
  `PaperLib.FingerTree.foldrCost_cons_amortized_le`,
  `PaperLib.FingerTree.foldlCost_snoc_amortized_le`,
  `PaperLib.FingerTree.dequeOpsCost_nil_le`: `cons` and `snoc` each have amortized cost at most
  `3`, so any sequence of `m` end insertions starting from `nil` runs in at most `3 * m` steps.
* `PaperLib.FingerTree.glue_amortized_le_min`, `PaperLib.FingerTree.glue_amortized_le`,
  `PaperLib.FingerTree.append_amortized_le_min`, `PaperLib.FingerTree.append_amortized_le`:
  concatenating finger trees `q₁` and `q₂` (with up to `3` middle elements) has amortized cost
  at most `Nat.log 2 (max (min |q₁| |q₂|) 1) + 14`, and in particular at most
  `Nat.log 2 (max (|q₁| + |q₂|) 2) + 14`.

## References

* Ralf Hinze and Ross Paterson (2006), *Finger trees: a simple general-purpose data structure*,
  Journal of Functional Programming 16(2), 197–217, `doi:10.1017/S0956796805005769`.
* Koen Claessen (2020), *Finger trees explained anew, and slightly simplified (functional
  pearl)*, Proceedings of the 13th ACM SIGPLAN International Symposium on Haskell (Haskell '20),
  31–38, `doi:10.1145/3406088.3409026`.
* Robert Endre Tarjan (1985), *Amortized computational complexity*, SIAM Journal on Algebraic
  and Discrete Methods 6(2), 306–318, `doi:10.1137/0606031`.
* Chris Okasaki (1998), *Purely Functional Data Structures*, Cambridge University Press,
  `ISBN 978-0-521-66350-2`.
* Jan van Brügge, *Liquid Amortization: Proving Amortized Complexity with LiquidHaskell
  (Functional Pearl)*, Proceedings of the 17th ACM SIGPLAN International Haskell Symposium
  (Haskell ’24),
  97–108 (2024), `doi:10.1145/3677999.3678282` (CC BY 4.0).

## Tags

finger tree, persistent sequence, deque, polymorphic recursion, amortized complexity, potential
method
-/

public section

namespace PaperLib

universe u v

/-- A finger buffer on either end of a 2-3 finger tree level, storing one, two, or three
elements. -/
inductive FingerDigit (α : Type u) : Type u where
  /-- A one-element digit. -/
  | one : α → FingerDigit α
  /-- A two-element digit (safe against both insertion and deletion cascades). -/
  | two : α → α → FingerDigit α
  /-- A three-element digit. -/
  | three : α → α → α → FingerDigit α
  deriving DecidableEq, Repr

namespace FingerDigit

variable {α : Type u}

instance instInhabited [Inhabited α] : Inhabited (FingerDigit α) :=
  ⟨.one default⟩

/-- The underlying list of elements in a digit (of length between `1` and `3`). -/
@[expose] def toList : FingerDigit α → List α
  | .one x => [x]
  | .two x y => [x, y]
  | .three x y z => [x, y, z]

@[simp]
theorem toList_one (x : α) : (one x).toList = [x] := rfl

@[simp]
theorem toList_two (x y : α) : (two x y).toList = [x, y] := rfl

@[simp]
theorem toList_three (x y z : α) : (three x y z).toList = [x, y, z] := rfl

/-- Every digit contains at least one element. -/
theorem one_le_length_toList (d : FingerDigit α) : 1 ≤ d.toList.length := by
  cases d <;> simp

/-- Every digit contains at most three elements. -/
theorem length_toList_le_three (d : FingerDigit α) : d.toList.length ≤ 3 := by
  cases d <;> simp

/-- Danger contribution of a digit to the finger-tree potential: `0` for a safe two-element
digit and `1` for a one-element or three-element digit. -/
@[expose] def danger : FingerDigit α → ℕ
  | .one _ => 1
  | .two _ _ => 0
  | .three _ _ _ => 1

@[simp]
theorem danger_one (x : α) : (one x).danger = 1 := rfl

@[simp]
theorem danger_two (x y : α) : (two x y).danger = 0 := rfl

@[simp]
theorem danger_three (x y z : α) : (three x y z).danger = 1 := rfl

/-- Every digit has danger at most `1`. -/
theorem danger_le_one (d : FingerDigit α) : d.danger ≤ 1 := by
  cases d <;> simp

end FingerDigit

/-- An internal 2-3 node grouping two or three elements at the next spine level of a finger
tree. -/
inductive FingerNode (α : Type u) : Type u where
  /-- A binary node holding two elements. -/
  | pair : α → α → FingerNode α
  /-- A ternary node holding three elements. -/
  | triple : α → α → α → FingerNode α
  deriving DecidableEq, Repr

namespace FingerNode

variable {α : Type u}

instance instInhabited [Inhabited α] : Inhabited (FingerNode α) :=
  ⟨.pair default default⟩

/-- The two- or three-element list stored in a single `FingerNode`. -/
@[expose] def toList : FingerNode α → List α
  | .pair a b => [a, b]
  | .triple a b c => [a, b, c]

@[simp]
theorem toList_pair (a b : α) : (pair a b).toList = [a, b] := rfl

@[simp]
theorem toList_triple (a b c : α) : (triple a b c).toList = [a, b, c] := rfl

/-- Flatten a list of 2-3 nodes into the underlying list of elements. -/
@[expose] def listToList : List (FingerNode α) → List α
  | [] => []
  | .pair a b :: xs => a :: b :: listToList xs
  | .triple a b c :: xs => a :: b :: c :: listToList xs

@[simp]
theorem listToList_nil : listToList ([] : List (FingerNode α)) = [] := rfl

@[simp]
theorem listToList_cons_pair (a b : α) (xs : List (FingerNode α)) :
    listToList (.pair a b :: xs) = a :: b :: listToList xs := rfl

@[simp]
theorem listToList_cons_triple (a b c : α) (xs : List (FingerNode α)) :
    listToList (.triple a b c :: xs) = a :: b :: c :: listToList xs := rfl

@[simp]
theorem listToList_append (xs ys : List (FingerNode α)) :
    listToList (xs ++ ys) = listToList xs ++ listToList ys := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    cases t <;> simp [ih]

/-- Flattening `k` 2-3 nodes yields at least `2 * k` elements. -/
theorem two_mul_length_le_length_listToList (xs : List (FingerNode α)) :
    2 * xs.length ≤ (listToList xs).length := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    cases t <;> simp only [listToList_cons_pair, listToList_cons_triple, List.length_cons] <;> omega

/-- Flattening `k` 2-3 nodes yields at most `3 * k` elements. -/
theorem length_listToList_le_three_mul_length (xs : List (FingerNode α)) :
    (listToList xs).length ≤ 3 * xs.length := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    cases t <;> simp only [listToList_cons_pair, listToList_cons_triple, List.length_cons] <;> omega

/-- Partition a list of length `≠ 1` greedily into 2-3 nodes (`triple`s with a trailing `[]`,
`[pair]`, or `[pair, pair]`). Totalized to `[]` on singleton lists. -/
@[expose] def ofListAux : List α → List (FingerNode α)
  | [] => []
  | [_] => []
  | [x, y] => [.pair x y]
  | [x, y, z, w] => [.pair x y, .pair z w]
  | x :: y :: z :: xs => .triple x y z :: ofListAux xs

@[simp]
theorem ofListAux_nil : ofListAux ([] : List α) = [] := rfl

@[simp]
theorem ofListAux_two (x y : α) : ofListAux [x, y] = [.pair x y] := rfl

@[simp]
theorem ofListAux_three (x y z : α) : ofListAux [x, y, z] = [.triple x y z] := rfl

@[simp]
theorem ofListAux_four (x y z w : α) :
    ofListAux [x, y, z, w] = [.pair x y, .pair z w] := rfl

@[simp]
theorem ofListAux_cons₃_of_ne_one (x y z : α) {xs : List α} (h : xs.length ≠ 1) :
    ofListAux (x :: y :: z :: xs) = .triple x y z :: ofListAux xs := by
  match xs with
  | [] => rfl
  | [_] => exact absurd rfl h
  | _ :: _ :: _ => rfl

/-- Partition a list of at least `2` (and in `glue`, at most `9`) elements into 2-3 nodes. -/
@[expose] def ofList (xs : List α) : List (FingerNode α) :=
  ofListAux xs

/-- Exact node count when partitioning any list of length `≠ 1` into 2-3 nodes:
`(ofListAux xs).length = (xs.length + 2) / 3`. -/
theorem length_ofListAux_eq : ∀ {xs : List α}, xs.length ≠ 1 →
    (ofListAux xs).length = (xs.length + 2) / 3
  | [], _ => by simp
  | [_], h => absurd rfl h
  | [_, _], _ => by simp
  | [_, _, _], _ => by simp
  | [_, _, _, _], _ => by simp
  | _ :: _ :: _ :: w :: u :: xs, _ => by
    have hne : (w :: u :: xs).length ≠ 1 := by simp
    have ih := length_ofListAux_eq hne
    rw [ofListAux_cons₃_of_ne_one _ _ _ hne, List.length_cons, ih]
    simp only [List.length_cons]
    omega

/-- Explicit case-split formula for `(ofListAux xs).length` when `xs.length ≠ 1` and
`xs.length ≤ 9`. -/
theorem length_ofListAux_cases {xs : List α} (hne : xs.length ≠ 1) (hle : xs.length ≤ 9) :
    (ofListAux xs).length =
      if xs.length = 0 then 0
      else if xs.length ≤ 3 then 1
      else if xs.length ≤ 6 then 2
      else 3 := by
  rw [length_ofListAux_eq hne]
  split_ifs <;> omega

/-- Partitioning `xs` with `2 ≤ xs.length` produces at least `1` node. -/
theorem one_le_length_ofList {xs : List α} (h2 : 2 ≤ xs.length) :
    1 ≤ (ofList xs).length := by
  rw [ofList, length_ofListAux_eq (by omega)]
  omega

/-- Partitioning `xs` with `xs.length ≤ 9` produces at most `3` nodes. -/
theorem length_ofList_le_three {xs : List α} (h9 : xs.length ≤ 9) :
    (ofList xs).length ≤ 3 := by
  by_cases h1 : xs.length = 1
  · rcases xs with _ | ⟨x, _ | _⟩
    · simp at h1
    · simp [ofList, ofListAux]
    · simp at h1
  · rw [ofList, length_ofListAux_eq h1]
    omega

/-- Partitioning into 2-3 nodes and flattening recovers the original list whenever
`xs.length ≠ 1`. -/
theorem listToList_ofListAux : ∀ {xs : List α}, xs.length ≠ 1 →
    listToList (ofListAux xs) = xs
  | [], _ => rfl
  | [_], h => absurd rfl h
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | x :: y :: z :: w :: u :: xs, _ => by
    have hne : (w :: u :: xs).length ≠ 1 := by simp
    rw [ofListAux_cons₃_of_ne_one x y z hne, listToList_cons_triple, listToList_ofListAux hne]

/-- Partitioning any list of length at least `2` into 2-3 nodes and flattening is the identity. -/
theorem listToList_ofList {xs : List α} (h2 : 2 ≤ xs.length) :
    listToList (ofList xs) = xs :=
  listToList_ofListAux (by omega)

end FingerNode

/-- A polymorphically recursive 2-3 finger tree storing a finite sequence of elements of type
`α`, where each deeper spine level stores `FingerNode`-grouped elements of uniform depth. -/
inductive FingerTree : Type u → Type (u + 1) where
  /-- The empty finger tree. -/
  | nil {α : Type u} : FingerTree α
  /-- A single-element finger tree. -/
  | unit {α : Type u} : α → FingerTree α
  /-- A compound finger tree with a left digit, a recursive spine of 2-3 nodes, and a right
  digit. -/
  | more {α : Type u} :
      FingerDigit α → FingerTree (FingerNode α) → FingerDigit α → FingerTree α

namespace FingerTree

instance instInhabited (α : Type u) : Inhabited (FingerTree α) := ⟨.nil⟩

/-- Left-to-right list of elements represented by a 2-3 finger tree. -/
@[expose] def toList : {α : Type u} → FingerTree α → List α
  | _, .nil => []
  | _, .unit x => [x]
  | _, .more u q v => u.toList ++ FingerNode.listToList q.toList ++ v.toList

@[simp]
theorem toList_nil (α : Type u) : (.nil : FingerTree α).toList = [] := rfl

@[simp]
theorem toList_unit {α : Type u} (x : α) : (unit x).toList = [x] := rfl

@[simp]
theorem toList_more {α : Type u} (u : FingerDigit α) (q : FingerTree (FingerNode α))
    (v : FingerDigit α) :
    (more u q v).toList = u.toList ++ FingerNode.listToList q.toList ++ v.toList := rfl

/-- Number of elements stored in a 2-3 finger tree. -/
@[expose] def size {α : Type u} (q : FingerTree α) : ℕ :=
  q.toList.length

/-- Lower bound on the element count of a `more` node in terms of its recursive spine:
`2 + 2 * q.toList.length ≤ (more u q v).toList.length`. -/
theorem two_add_two_mul_le_length_more {α : Type u} (u : FingerDigit α)
    (q : FingerTree (FingerNode α)) (v : FingerDigit α) :
    2 + 2 * q.toList.length ≤ (more u q v).toList.length := by
  have hu := u.one_le_length_toList
  have hv := v.one_le_length_toList
  have hq := FingerNode.two_mul_length_le_length_listToList q.toList
  simp only [toList_more, List.length_append]
  omega

/-- Digit-danger potential of a finger tree: the sum of `FingerDigit.danger` over all prefix
and suffix digits at every level of the spine. -/
@[expose] def potential : {α : Type u} → FingerTree α → ℕ
  | _, .nil => 0
  | _, .unit _ => 0
  | _, .more pr m sf => pr.danger + m.potential + sf.danger

@[simp]
theorem potential_nil (α : Type u) : (.nil : FingerTree α).potential = 0 := rfl

@[simp]
theorem potential_unit {α : Type u} (x : α) : (unit x).potential = 0 := rfl

@[simp]
theorem potential_more {α : Type u} (pr : FingerDigit α) (m : FingerTree (FingerNode α))
    (sf : FingerDigit α) :
    (more pr m sf).potential = pr.danger + m.potential + sf.danger := rfl

/-- Prepend an element to the left end of a 2-3 finger tree. -/
@[expose] def cons : {α : Type u} → α → FingerTree α → FingerTree α
  | _, x, .nil => .unit x
  | _, x, .unit y => .more (.one x) .nil (.one y)
  | _, x, .more (.one y) q u => .more (.two x y) q u
  | _, x, .more (.two y z) q u => .more (.three x y z) q u
  | _, x, .more (.three y z w) q u => .more (.two x y) (cons (.pair z w) q) u

/-- Recursive step cost of `cons`. -/
@[expose] def consCost : {α : Type u} → α → FingerTree α → ℕ
  | _, _, .nil => 1
  | _, _, .unit _ => 1
  | _, _, .more (.one _) _ _ => 1
  | _, _, .more (.two _ _) _ _ => 1
  | _, _, .more (.three _ z w) q _ => 1 + consCost (.pair z w) q

/-- Every call to `cons` takes at least `1` time unit. -/
theorem one_le_consCost {α : Type u} (x : α) (t : FingerTree α) : 1 ≤ consCost x t := by
  cases t with
  | nil => exact le_rfl
  | unit _ => exact le_rfl
  | more pr q sf =>
    cases pr <;> simp [consCost]

@[simp]
theorem toList_cons {α : Type u} (x : α) (t : FingerTree α) :
    (cons x t).toList = x :: t.toList := by
  induction t with
  | nil => rfl
  | unit y => rfl
  | more pr q sf ih =>
    cases pr with
    | one y => rfl
    | two y z => rfl
    | three y z w =>
      simp [cons, ih (.pair z w)]

/-- Natural-number potential bound for `cons`: actual cost plus new potential is at most
`3` plus the old potential. -/
theorem consCost_add_potential_le {α : Type u} (x : α) (t : FingerTree α) :
    consCost x t + (cons x t).potential ≤ 3 + t.potential := by
  induction t with
  | nil => simp [consCost, cons]
  | unit y => simp [consCost, cons]
  | more pr q sf ih =>
    cases pr with
    | one y =>
      simp only [consCost, cons, potential_more, FingerDigit.danger_two, FingerDigit.danger_one]
      omega
    | two y z =>
      simp only [consCost, cons, potential_more, FingerDigit.danger_three, FingerDigit.danger_two]
      omega
    | three y z w =>
      have hq := ih (.pair z w)
      simp only [consCost, cons, potential_more, FingerDigit.danger_two, FingerDigit.danger_three]
      omega

/-- Constant `O(1)` amortized complexity of `cons`: amortized cost is at most `3`. -/
theorem cons_amortized_le {α : Type u} (x : α) (t : FingerTree α) :
    (consCost x t : ℤ) + (cons x t).potential - t.potential ≤ 3 := by
  have h := consCost_add_potential_le x t
  omega

/-- Append an element to the right end of a 2-3 finger tree. -/
@[expose] def snoc : {α : Type u} → FingerTree α → α → FingerTree α
  | _, .nil, x => .unit x
  | _, .unit x, y => .more (.one x) .nil (.one y)
  | _, .more u q (.one x), y => .more u q (.two x y)
  | _, .more u q (.two x y), z => .more u q (.three x y z)
  | _, .more u q (.three x y z), w => .more u (snoc q (.pair x y)) (.two z w)

/-- Recursive step cost of `snoc`. -/
@[expose] def snocCost : {α : Type u} → FingerTree α → α → ℕ
  | _, .nil, _ => 1
  | _, .unit _, _ => 1
  | _, .more _ _ (.one _), _ => 1
  | _, .more _ _ (.two _ _), _ => 1
  | _, .more _ q (.three x y _), _ => 1 + snocCost q (.pair x y)

/-- Every call to `snoc` takes at least `1` time unit. -/
theorem one_le_snocCost {α : Type u} (q : FingerTree α) (x : α) : 1 ≤ snocCost q x := by
  cases q with
  | nil => exact le_rfl
  | unit _ => exact le_rfl
  | more pr q sf =>
    cases sf <;> simp [snocCost]

@[simp]
theorem toList_snoc {α : Type u} (q : FingerTree α) (x : α) :
    (snoc q x).toList = q.toList ++ [x] := by
  induction q with
  | nil => rfl
  | unit y => rfl
  | more pr m sf ih =>
    cases sf with
    | one a => simp [snoc]
    | two a b => simp [snoc]
    | three a b c =>
      simp [snoc, ih (.pair a b), List.append_assoc]

/-- Natural-number potential bound for `snoc`: actual cost plus new potential is at most
`3` plus the old potential. -/
theorem snocCost_add_potential_le {α : Type u} (q : FingerTree α) (x : α) :
    snocCost q x + (snoc q x).potential ≤ 3 + q.potential := by
  induction q with
  | nil => simp [snocCost, snoc]
  | unit y => simp [snocCost, snoc]
  | more pr m sf ih =>
    cases sf with
    | one a =>
      simp only [snocCost, snoc, potential_more, FingerDigit.danger_two, FingerDigit.danger_one]
      omega
    | two a b =>
      simp only [snocCost, snoc, potential_more, FingerDigit.danger_three, FingerDigit.danger_two]
      omega
    | three a b c =>
      have hm := ih (.pair a b)
      simp only [snocCost, snoc, potential_more, FingerDigit.danger_two, FingerDigit.danger_three]
      omega

/-- Constant `O(1)` amortized complexity of `snoc`: amortized cost is at most `3`. -/
theorem snoc_amortized_le {α : Type u} (q : FingerTree α) (x : α) :
    (snocCost q x : ℤ) + (snoc q x).potential - q.potential ≤ 3 := by
  have h := snocCost_add_potential_le q x
  omega

/-- Higher-order step cost of `List.foldr f b xs` given a step-cost function `fT` for `f`. -/
@[expose] def foldrCost {α : Type u} {β : Type v}
    (f : α → β → β) (fT : α → β → ℕ) (b : β) : List α → ℕ
  | [] => 1
  | x :: xs => fT x (xs.foldr f b) + foldrCost f fT b xs

@[simp]
theorem foldrCost_nil {α : Type u} {β : Type v} (f : α → β → β) (fT : α → β → ℕ) (b : β) :
    foldrCost f fT b [] = 1 := rfl

@[simp]
theorem foldrCost_cons {α : Type u} {β : Type v} (f : α → β → β) (fT : α → β → ℕ) (b : β)
    (x : α) (xs : List α) :
    foldrCost f fT b (x :: xs) = fT x (xs.foldr f b) + foldrCost f fT b xs := rfl

/-- `foldrCost` is always at least `1`. -/
theorem one_le_foldrCost {α : Type u} {β : Type v}
    (f : α → β → β) (fT : α → β → ℕ) (b : β) (xs : List α) :
    1 ≤ foldrCost f fT b xs := by
  induction xs with
  | nil => exact le_rfl
  | cons _ _ ih =>
    simp only [foldrCost_cons]
    omega

/-- Higher-order step cost of `List.foldl f a xs` given a step-cost function `fT` for `f`. -/
@[expose] def foldlCost {α : Type u} {β : Type v}
    (f : β → α → β) (fT : β → α → ℕ) (a : β) : List α → ℕ
  | [] => 1
  | x :: xs => fT a x + foldlCost f fT (f a x) xs

@[simp]
theorem foldlCost_nil {α : Type u} {β : Type v} (f : β → α → β) (fT : β → α → ℕ) (a : β) :
    foldlCost f fT a [] = 1 := rfl

@[simp]
theorem foldlCost_cons {α : Type u} {β : Type v} (f : β → α → β) (fT : β → α → ℕ) (a : β)
    (x : α) (xs : List α) :
    foldlCost f fT a (x :: xs) = fT a x + foldlCost f fT (f a x) xs := rfl

/-- `foldlCost` is always at least `1`. -/
theorem one_le_foldlCost {α : Type u} {β : Type v}
    (f : β → α → β) (fT : β → α → ℕ) (a : β) (xs : List α) :
    1 ≤ foldlCost f fT a xs := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h := ih (f a x)
    simp only [foldlCost_cons]
    omega

@[simp]
theorem toList_foldr_cons {α : Type u} (q : FingerTree α) (xs : List α) :
    (xs.foldr cons q).toList = xs ++ q.toList := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp]
theorem toList_foldl_snoc {α : Type u} (q : FingerTree α) (xs : List α) :
    (xs.foldl snoc q).toList = q.toList ++ xs := by
  induction xs generalizing q with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

/-- Natural-number amortized bound for folding `cons` over a list `xs`. -/
theorem foldrCost_cons_add_potential_le {α : Type u} (q : FingerTree α) (xs : List α) :
    foldrCost cons consCost q xs + (xs.foldr cons q).potential ≤
      3 * xs.length + 1 + q.potential := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hstep := consCost_add_potential_le x (xs.foldr cons q)
    simp only [foldrCost_cons, List.foldr_cons, List.length_cons]
    omega

/-- Amortized bound for folding `cons` over a list `xs`: amortized cost is at most
`3 * xs.length + 1`. -/
theorem foldrCost_cons_amortized_le {α : Type u} (q : FingerTree α) (xs : List α) :
    (foldrCost cons consCost q xs : ℤ) + (xs.foldr cons q).potential - q.potential ≤
      3 * xs.length + 1 := by
  have h := foldrCost_cons_add_potential_le q xs
  omega

/-- Natural-number amortized bound for folding `snoc` over a list `xs`. -/
theorem foldlCost_snoc_add_potential_le {α : Type u} (q : FingerTree α) (xs : List α) :
    foldlCost snoc snocCost q xs + (xs.foldl snoc q).potential ≤
      3 * xs.length + 1 + q.potential := by
  induction xs generalizing q with
  | nil => simp
  | cons x xs ih =>
    have hstep := snocCost_add_potential_le q x
    have htail := ih (snoc q x)
    simp only [foldlCost_cons, List.foldl_cons, List.length_cons]
    omega

/-- Amortized bound for folding `snoc` over a list `xs`: amortized cost is at most
`3 * xs.length + 1`. -/
theorem foldlCost_snoc_amortized_le {α : Type u} (q : FingerTree α) (xs : List α) :
    (foldlCost snoc snocCost q xs : ℤ) + (xs.foldl snoc q).potential - q.potential ≤
      3 * xs.length + 1 := by
  have h := foldlCost_snoc_add_potential_le q xs
  omega

/-- Concatenate two 2-3 finger trees separated by a middle list `xs` (of length at most `3`
for the amortized bound proved below). -/
@[expose] def glue : {α : Type u} → FingerTree α → List α → FingerTree α → FingerTree α
  | _, .nil, xs, q₂ => xs.foldr cons q₂
  | _, q₁, xs, .nil => xs.foldl snoc q₁
  | _, .unit x, xs, q₂ => (x :: xs).foldr cons q₂
  | _, q₁, xs, .unit x => snoc (xs.foldl snoc q₁) x
  | _, .more u₁ q₁ v₁, xs, .more u₂ q₂ v₂ =>
    .more u₁ (glue q₁ (FingerNode.ofList (v₁.toList ++ xs ++ u₂.toList)) q₂) v₂

/-- Concatenate two 2-3 finger trees. -/
@[expose] def append {α : Type u} (q₁ q₂ : FingerTree α) : FingerTree α :=
  glue q₁ [] q₂

/-- Recursive step cost of `glue`, charging `1` unit per level plus the cost of the base fold
or recursive call. -/
@[expose] def glueCost : {α : Type u} → FingerTree α → List α → FingerTree α → ℕ
  | _, .nil, xs, q₂ => 1 + foldrCost cons consCost q₂ xs
  | _, q₁, xs, .nil => 1 + foldlCost snoc snocCost q₁ xs
  | _, .unit x, xs, q₂ => 1 + foldrCost cons consCost q₂ (x :: xs)
  | _, q₁, xs, .unit x => 1 + snocCost (xs.foldl snoc q₁) x + foldlCost snoc snocCost q₁ xs
  | _, .more _ q₁ v₁, xs, .more u₂ q₂ _ =>
    1 + glueCost q₁ (FingerNode.ofList (v₁.toList ++ xs ++ u₂.toList)) q₂

/-- Recursive step cost of `append`. -/
@[expose] def appendCost {α : Type u} (q₁ q₂ : FingerTree α) : ℕ :=
  glueCost q₁ [] q₂

/-- Every call to `glue` takes at least `1` time unit. -/
theorem one_le_glueCost {α : Type u} (q₁ : FingerTree α) (xs : List α) (q₂ : FingerTree α) :
    1 ≤ glueCost q₁ xs q₂ := by
  cases q₁ with
  | nil => simp [glueCost]
  | unit x =>
    cases q₂ <;> simp [glueCost]
  | more u₁ m₁ v₁ =>
    cases q₂ <;> simp only [glueCost] <;> omega

/-- Every call to `append` takes at least `1` time unit. -/
theorem one_le_appendCost {α : Type u} (q₁ q₂ : FingerTree α) : 1 ≤ appendCost q₁ q₂ :=
  one_le_glueCost q₁ [] q₂

@[simp]
theorem toList_glue {α : Type u} (q₁ : FingerTree α) (xs : List α) (q₂ : FingerTree α) :
    (glue q₁ xs q₂).toList = q₁.toList ++ xs ++ q₂.toList := by
  induction q₁ with
  | nil => simp [glue]
  | unit x =>
    cases q₂ <;> simp [glue]
  | more u₁ m₁ v₁ ih =>
    cases q₂ with
    | nil => simp [glue, List.append_assoc]
    | unit y => simp [glue, List.append_assoc]
    | more u₂ m₂ v₂ =>
      have hv := v₁.one_le_length_toList
      have hu := u₂.one_le_length_toList
      let mid := v₁.toList ++ xs ++ u₂.toList
      have hlen : 2 ≤ mid.length := by
        simp only [mid, List.length_append]
        omega
      change (more u₁ (glue m₁ (FingerNode.ofList mid) m₂) v₂).toList = _
      rw [toList_more, ih, FingerNode.listToList_append, FingerNode.listToList_append,
        FingerNode.listToList_ofList hlen]
      simp [mid, List.append_assoc]

@[simp]
theorem toList_append {α : Type u} (q₁ q₂ : FingerTree α) :
    (append q₁ q₂).toList = q₁.toList ++ q₂.toList := by
  simp [append]

private theorem log_two_double {k : ℕ} (hk : 1 ≤ k) :
    1 + Nat.log 2 k = Nat.log 2 (2 * k) := by
  have h2 : 2 ≤ 2 * k := by omega
  have hdiv : 2 * k / 2 = k := by omega
  rw [Nat.log_of_one_lt_of_le (by decide) h2, hdiv, Nat.add_comm]

/-- Smaller-input-length natural-number amortized bound for `glue`: for `xs.length ≤ 3`,
the actual cost plus
resulting potential is bounded by `⌊log₂(max(min(|q₁|, |q₂|), 1))⌋ + 14` plus the sum of input
potentials. -/
theorem glueCost_add_potential_le_min {α : Type u} (q₁ : FingerTree α) {xs : List α}
    (hxs : xs.length ≤ 3) (q₂ : FingerTree α) :
    glueCost q₁ xs q₂ + (glue q₁ xs q₂).potential ≤
      Nat.log 2 (max (min q₁.toList.length q₂.toList.length) 1) + 14 +
        q₁.potential + q₂.potential := by
  induction q₁ with
  | nil =>
    have hf := foldrCost_cons_add_potential_le q₂ xs
    change (1 + foldrCost cons consCost q₂ xs) + (xs.foldr cons q₂).potential ≤
      Nat.log 2 (max (min 0 q₂.toList.length) 1) + 14 + 0 + q₂.potential
    omega
  | unit x =>
    cases q₂ with
    | nil =>
      have hf := foldlCost_snoc_add_potential_le (.unit x) xs
      have hp : (unit x).potential = 0 := rfl
      change (1 + foldlCost snoc snocCost (.unit x) xs) + (xs.foldl snoc (.unit x)).potential ≤
        Nat.log 2 (max (min 1 0) 1) + 14 + (unit x).potential + 0
      omega
    | unit y =>
      have hf := foldrCost_cons_add_potential_le (.unit y) (x :: xs)
      simp only [List.length_cons, potential_unit] at hf
      change (1 + foldrCost cons consCost (.unit y) (x :: xs)) +
          ((x :: xs).foldr cons (.unit y)).potential ≤
        Nat.log 2 (max (min 1 1) 1) + 14 + 0 + 0
      omega
    | more u₂ m₂ v₂ =>
      let r := FingerTree.more u₂ m₂ v₂
      have hf := foldrCost_cons_add_potential_le r (x :: xs)
      simp only [List.length_cons] at hf
      change (1 + foldrCost cons consCost r (x :: xs)) + ((x :: xs).foldr cons r).potential ≤
        Nat.log 2 (max (min 1 r.toList.length) 1) + 14 + 0 + r.potential
      omega
  | more u₁ m₁ v₁ ih =>
    let l := FingerTree.more u₁ m₁ v₁
    cases q₂ with
    | nil =>
      have hf := foldlCost_snoc_add_potential_le l xs
      change (1 + foldlCost snoc snocCost l xs) + (xs.foldl snoc l).potential ≤
        Nat.log 2 (max (min l.toList.length 0) 1) + 14 + l.potential + 0
      omega
    | unit y =>
      have hf := foldlCost_snoc_add_potential_le l xs
      have hs := snocCost_add_potential_le (xs.foldl snoc l) y
      change (1 + snocCost (xs.foldl snoc l) y + foldlCost snoc snocCost l xs) +
          (snoc (xs.foldl snoc l) y).potential ≤
        Nat.log 2 (max (min l.toList.length 1) 1) + 14 + l.potential + 0
      omega
    | more u₂ m₂ v₂ =>
      let r := FingerTree.more u₂ m₂ v₂
      let mid := FingerNode.ofList (v₁.toList ++ xs ++ u₂.toList)
      have hv := v₁.length_toList_le_three
      have hu := u₂.length_toList_le_three
      have hmid : mid.length ≤ 3 :=
        FingerNode.length_ofList_le_three (by simp only [List.length_append]; omega)
      have hrec := ih hmid m₂
      have hlen₁ : 2 + 2 * m₁.toList.length ≤ l.toList.length :=
        two_add_two_mul_le_length_more u₁ m₁ v₁
      have hlen₂ : 2 + 2 * m₂.toList.length ≤ r.toList.length :=
        two_add_two_mul_le_length_more u₂ m₂ v₂
      let k := max (min m₁.toList.length m₂.toList.length) 1
      have hk : 1 ≤ k := Nat.le_max_right _ _
      have hle_target : 2 * k ≤ max (min l.toList.length r.toList.length) 1 := by
        simp only [k]
        omega
      have hlog : 1 + Nat.log 2 k ≤
          Nat.log 2 (max (min l.toList.length r.toList.length) 1) := by
        rw [log_two_double hk]
        exact Nat.log_mono_right hle_target
      have hrec' : glueCost m₁ mid m₂ + (glue m₁ mid m₂).potential ≤
          Nat.log 2 k + 14 + m₁.potential + m₂.potential := hrec
      change (1 + glueCost m₁ mid m₂) + (u₁.danger + (glue m₁ mid m₂).potential + v₂.danger) ≤
        Nat.log 2 (max (min l.toList.length r.toList.length) 1) + 14 +
          (u₁.danger + m₁.potential + v₁.danger) + (u₂.danger + m₂.potential + v₂.danger)
      omega

/-- Smaller-input logarithmic amortized bound for `glue` in physicist's-method form,
with the logarithm clamped at input length `1`. -/
theorem glue_amortized_le_min {α : Type u} (q₁ : FingerTree α) {xs : List α}
    (hxs : xs.length ≤ 3) (q₂ : FingerTree α) :
    (glueCost q₁ xs q₂ : ℤ) + (glue q₁ xs q₂).potential - q₁.potential - q₂.potential ≤
      Nat.log 2 (max (min q₁.toList.length q₂.toList.length) 1) + 14 := by
  have h := glueCost_add_potential_le_min q₁ hxs q₂
  omega

/-- Logarithmic amortized complexity of `glue` in terms of combined size `|q₁| + |q₂|`:
for `xs.length ≤ 3`, the amortized cost is at most
`Nat.log 2 (max (|q₁| + |q₂|) 2) + 14`. -/
theorem glue_amortized_le {α : Type u} (q₁ : FingerTree α) {xs : List α}
    (hxs : xs.length ≤ 3) (q₂ : FingerTree α) :
    (glueCost q₁ xs q₂ : ℤ) + (glue q₁ xs q₂).potential - q₁.potential - q₂.potential ≤
      Nat.log 2 (max (q₁.toList.length + q₂.toList.length) 2) + 14 := by
  have hmin := glue_amortized_le_min q₁ hxs q₂
  have hmono : Nat.log 2 (max (min q₁.toList.length q₂.toList.length) 1) ≤
      Nat.log 2 (max (q₁.toList.length + q₂.toList.length) 2) :=
    Nat.log_mono_right (by omega)
  omega

/-- Natural-number form of `glue_amortized_le`. -/
theorem glueCost_add_potential_le {α : Type u} (q₁ : FingerTree α) {xs : List α}
    (hxs : xs.length ≤ 3) (q₂ : FingerTree α) :
    glueCost q₁ xs q₂ + (glue q₁ xs q₂).potential ≤
      Nat.log 2 (max (q₁.toList.length + q₂.toList.length) 2) + 14 +
        q₁.potential + q₂.potential := by
  have h := glue_amortized_le q₁ hxs q₂
  omega

/-- Smaller-input logarithmic amortized bound for finger-tree concatenation `append`,
with the logarithm clamped at input length `1`. -/
theorem append_amortized_le_min {α : Type u} (q₁ q₂ : FingerTree α) :
    (appendCost q₁ q₂ : ℤ) + (append q₁ q₂).potential - q₁.potential - q₂.potential ≤
      Nat.log 2 (max (min q₁.toList.length q₂.toList.length) 1) + 14 :=
  glue_amortized_le_min q₁ (by simp) q₂

/-- Logarithmic amortized complexity of finger-tree concatenation `append` in terms of combined
length `|q₁| + |q₂|`. -/
theorem append_amortized_le {α : Type u} (q₁ q₂ : FingerTree α) :
    (appendCost q₁ q₂ : ℤ) + (append q₁ q₂).potential - q₁.potential - q₂.potential ≤
      Nat.log 2 (max (q₁.toList.length + q₂.toList.length) 2) + 14 :=
  glue_amortized_le q₁ (by simp) q₂

/-- A single-end insertion operation on a 2-3 finger tree (`cons` on the left or `snoc` on the
right). -/
inductive DequeOp (α : Type u) : Type u where
  /-- Prepend an element on the left. -/
  | cons : α → DequeOp α
  /-- Append an element on the right. -/
  | snoc : α → DequeOp α
  deriving DecidableEq, Repr

/-- Apply a single `DequeOp` to a finger tree. -/
@[expose] def DequeOp.apply {α : Type u} (q : FingerTree α) : DequeOp α → FingerTree α
  | .cons x => FingerTree.cons x q
  | .snoc x => FingerTree.snoc q x

/-- Step cost of a single `DequeOp` on a finger tree. -/
@[expose] def DequeOp.cost {α : Type u} (q : FingerTree α) : DequeOp α → ℕ
  | .cons x => consCost x q
  | .snoc x => snocCost q x

/-- Sequentially execute a list of `cons` and `snoc` operations on a finger tree. -/
@[expose] def applyDequeOps {α : Type u} (q : FingerTree α) (ops : List (DequeOp α)) :
    FingerTree α :=
  ops.foldl DequeOp.apply q

/-- Total actual step cost of executing a list of `cons` and `snoc` operations. -/
@[expose] def dequeOpsCost {α : Type u} (q : FingerTree α) : List (DequeOp α) → ℕ
  | [] => 0
  | op :: ops => op.cost q + dequeOpsCost (op.apply q) ops

/-- Telescoping amortized bound for mixed sequences of `cons` and `snoc` operations. -/
theorem dequeOpsCost_add_potential_le {α : Type u} (q : FingerTree α)
    (ops : List (DequeOp α)) :
    dequeOpsCost q ops + (applyDequeOps q ops).potential ≤
      3 * ops.length + q.potential := by
  induction ops generalizing q with
  | nil => simp [dequeOpsCost, applyDequeOps]
  | cons op ops ih =>
    have hstep : op.cost q + (op.apply q).potential ≤ 3 + q.potential := by
      cases op with
      | cons x => exact consCost_add_potential_le x q
      | snoc x => exact snocCost_add_potential_le q x
    have htail := ih (op.apply q)
    simp only [dequeOpsCost, applyDequeOps, List.foldl_cons, List.length_cons] at htail ⊢
    omega

/-- Any sequence of `m` mixed `cons` and `snoc` operations starting from the empty finger tree
takes at most `3 * m` actual steps in total. -/
theorem dequeOpsCost_nil_le {α : Type u} (ops : List (DequeOp α)) :
    dequeOpsCost (.nil : FingerTree α) ops ≤ 3 * ops.length := by
  have h := dequeOpsCost_add_potential_le (.nil : FingerTree α) ops
  rw [potential_nil, Nat.add_zero] at h
  omega

end FingerTree

-- Sanity check: appending two multi-level finger trees preserves exact sequence contents.
example :
    let q₁ := ([1, 2, 3, 4, 5, 6] : List ℕ).foldr FingerTree.cons .nil
    let q₂ := ([7, 8, 9, 10, 11, 12] : List ℕ).foldl FingerTree.snoc .nil
    (FingerTree.append q₁ q₂).toList = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by
  simp

end PaperLib
