module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Nat.Bits
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' Maximum Weight Matching Algorithm: Definitions, Invariants, and Duality

This module defines the flat executable state, atomic primal-dual transitions (expand, grow,
shrink, augment with top-down blossom rebasing, and dual update), and loop iteration for Edmonds'
maximum-weight perfect matching algorithm on complete graphs `K_N` (`N` even) with symmetric
nonnegative integer edge weights. It also establishes the weak linear-programming duality and
complementary-slackness optimality certificate for Edmonds' odd-set matching duals under standard
Lean axioms.

## Main definitions

* `PaperLib.Complexity.Edmonds.Blossom`, `TreeNode`, `EdmondsState`: flat, polynomial-time
  encodable representations of active laminar blossoms, alternating forest nodes, and primal-dual
  states.
* `PaperLib.Complexity.Edmonds.encBlossom`, `encTreeNode`, `encEdmondsState`: polynomial-time
  binary/structural encodings of the algorithm state.
* `PaperLib.Complexity.Edmonds.edmondsInit`, `edmondsStep`, `edmondsRun`: executable primal-dual
  blossom algorithm on complete weighted graphs `K_N`.
* `PaperLib.Complexity.Edmonds.EdmondsInv`: combined primal, dual, blossom-hierarchy,
  alternating-forest, parity-scaling, and magnitude invariants.

## Main results

* `PaperLib.Complexity.Edmonds.weak_duality_perfectMatching`: weak duality for odd-set duals on
  complete graphs `K_N`.
* `PaperLib.Complexity.Edmonds.optimal_of_complementary_slackness`: complementary slackness
  certifies maximum-weight perfect matchings.

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, Chapter 11.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*,
  Springer (2003), Chapter 26.
-/

public section

namespace PaperLib.Complexity.Edmonds

/-! ### Binary encodings for flat algorithm state -/

private def frameBits : List Bool → List Bool
  | [] => [false, false]
  | b :: bs => true :: b :: frameBits bs

private lemma frameBits_append_inj :
    ∀ {a b r₁ r₂ : List Bool}, frameBits a ++ r₁ = frameBits b ++ r₂ → a = b ∧ r₁ = r₂
  | [], [], _, _, h => by
    simp only [frameBits, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], _ :: _, _, _, h => by simp [frameBits] at h
  | _ :: _, [], _, _, h => by simp [frameBits] at h
  | a :: as, b :: bs, r₁, r₂, h => by
    simp only [frameBits, List.cons_append, List.cons.injEq, true_and] at h
    rcases h with ⟨rfl, hrest⟩
    rcases frameBits_append_inj hrest with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * ofBits bs + if b then 1 else 0

private lemma ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [ofBits]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp [ofBits]
    · rw [Nat.bits_append_bit n b (fun hn ↦ by cases b <;> simp_all)]
      simp only [ofBits, ih, Nat.bit_val]
      cases b <;> simp

private lemma frameBits_eq_flatMap :
    ∀ w : List Bool, frameBits w = w.flatMap (fun b => [true, b]) ++ [false, false]
  | [] => rfl
  | b :: bs => by simp [frameBits, frameBits_eq_flatMap bs]

/-- Single-bit encoding of `Bool` as `List Bool`. -/
@[expose] def encBool : Bool ↪ List Bool where
  toFun b := [b]
  inj' _ _ h := (List.cons.inj h).1

/-- Binary encoding of `ℕ` as `List Bool`. -/
@[expose] def encNat : ℕ ↪ List Bool where
  toFun := Nat.bits
  inj' a b h := by simpa [ofBits_bits] using congrArg ofBits h

/-- Signed binary encoding of `ℤ` as `List Bool`. -/
@[expose] def encIntBin : ℤ ↪ List Bool where
  toFun
    | .ofNat n => false :: n.bits
    | .negSucc n => true :: n.bits
  inj' a b h := by
    cases a <;> cases b <;> simp only [List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and] at h
    · exact congrArg Int.ofNat (by simpa [ofBits_bits] using congrArg ofBits h)
    · exact congrArg Int.negSucc (by simpa [ofBits_bits] using congrArg ofBits h)

/-- Tagged binary encoding of `Option α` as `List Bool`. -/
@[expose] def encOption {α : Type*} (e : α ↪ List Bool) : Option α ↪ List Bool where
  toFun
    | none => [false]
    | some a => true :: e a
  inj' a b h := by
    cases a <;> cases b <;> simp only [List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and] at h
    · rfl
    · exact congrArg some (e.injective h)

/-- Framed binary pair encoding on `List Bool`. -/
@[expose] def encPair {α β : Type*} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    α × β ↪ List Bool where
  toFun p := ((e₁ p.1).flatMap (fun b => [true, b]) ++ [false, false]) ++ e₂ p.2
  inj' p q h := by
    dsimp only at h
    rw [← frameBits_eq_flatMap, ← frameBits_eq_flatMap] at h
    rcases frameBits_append_inj h with ⟨h1, h2⟩
    exact Prod.ext (e₁.injective h1) (e₂.injective h2)

private def encListAux {α : Type*} (e : α ↪ List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: frameBits (e a) ++ encListAux e as

private lemma encListAux_eq_flatMap {α : Type*} (e : α ↪ List Bool) :
    ∀ l : List α,
      encListAux e l =
        l.flatMap (fun a => true :: ((e a).flatMap (fun b => [true, b]) ++ [false, false])) ++
          [false]
  | [] => rfl
  | a :: as => by simp [encListAux, frameBits_eq_flatMap, encListAux_eq_flatMap e as]

private lemma encListAux_inj {α : Type*} (e : α ↪ List Bool) :
    Function.Injective (encListAux e) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encListAux] at h
  | cons a as ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encListAux] at h
    | cons b bs =>
      simp only [encListAux, List.cons_append, List.cons.injEq, true_and] at h
      rcases frameBits_append_inj h with ⟨hab, hrest⟩
      exact congrArg₂ List.cons (e.injective hab) (ih hrest)

/-- Framed binary list encoding on `List Bool`. -/
@[expose] def encList {α : Type*} (e : α ↪ List Bool) : List α ↪ List Bool where
  toFun l :=
    l.flatMap (fun a => true :: ((e a).flatMap (fun b => [true, b]) ++ [false, false])) ++ [false]
  inj' l₁ l₂ h := by
    dsimp only at h
    rw [← encListAux_eq_flatMap, ← encListAux_eq_flatMap] at h
    exact encListAux_inj e h

/-! ### Core flat data structures and encodings -/

/-- An active odd-set blossom in Edmonds' primal-dual algorithm, storing its unique identifier
`bid ≥ N`, its original vertex set `members`, its odd cycle `cycle` of child pseudonode IDs
(with base at index `0`), its tight cycle edges `cycleEdges`, and its nonnegative dual `z`. -/
@[ext]
structure Blossom where
  /-- Unique blossom identifier (`≥ N`). -/
  bid : ℕ
  /-- Duplicate-free list of original vertices (`< N`) in this blossom (odd length `≥ 3`). -/
  members : List ℕ
  /-- Odd-length list `[c₀, …, c_{2k}]` of child pseudonode IDs with base `c₀`. -/
  cycle : List ℕ
  /-- Tight edges `(a_j, b_j)` with `a_j ∈ c_j` and `b_j ∈ c_{(j + 1) % L}`. -/
  cycleEdges : List (ℕ × ℕ)
  /-- Nonnegative integer odd-set dual variable `z(B) ≥ 0`. -/
  z : ℤ
  deriving DecidableEq, Repr

/-- List of natural numbers encoded in binary for `enc_structure`. -/
abbrev encNatList : List ℕ ↪ List Bool := encList encNat

/-- List of natural number pairs encoded in binary for `enc_structure`. -/
abbrev encNatPairList : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)

/-- Binary encoding of a `Blossom`. -/
@[expose] def encBlossom : Blossom ↪ List Bool :=
  let e := encPair encNat
    (encPair encNatList (encPair encNatList (encPair encNatPairList encIntBin)))
  ⟨fun B => e (B.bid, B.members, B.cycle, B.cycleEdges, B.z), fun B₁ B₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact Blossom.ext h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2⟩

/-- A node in the current alternating forest on surface pseudonodes. -/
@[ext]
structure TreeNode where
  /-- Surface pseudonode identifier (`< N` if singleton, `≥ N` if surface blossom). -/
  pid : ℕ
  /-- `false` for EVEN (`+`) nodes, `true` for ODD (`-`) nodes. -/
  isOdd : Bool
  /-- Parent surface pseudonode ID (`none` iff exposed root). -/
  parent : Option ℕ
  /-- Tight edge `(u, v)` with `u ∈ pid` and `v ∈ parent` (dummy `(0, 0)` at roots). -/
  parentEdge : ℕ × ℕ
  /-- Root surface pseudonode ID of this alternating tree. -/
  root : ℕ
  deriving DecidableEq, Repr

/-- Optional binary natural encoding for `enc_structure`. -/
abbrev encOptNat : Option ℕ ↪ List Bool := encOption encNat

/-- Binary pair of naturals encoding for `enc_structure`. -/
abbrev encNatPair : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- Binary encoding of a `TreeNode`. -/
@[expose] def encTreeNode : TreeNode ↪ List Bool :=
  let e := encPair encNat (encPair encBool (encPair encOptNat (encPair encNatPair encNat)))
  ⟨fun t => e (t.pid, t.isOdd, t.parent, t.parentEdge, t.root), fun t₁ t₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact TreeNode.ext h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2⟩

/-- Complete flat state of Edmonds' primal-dual maximum-weight perfect matching algorithm. -/
@[ext]
structure EdmondsState where
  /-- Current matching: canonical pairs `(a, b)` with `a < b < N`. -/
  matching : List (ℕ × ℕ)
  /-- Vertex dual variables `y[0], …, y[N - 1]`. -/
  y : List ℤ
  /-- Active laminar blossoms in topological order (children strictly before parents). -/
  blossoms : List Blossom
  /-- Alternating forest on current surface pseudonodes. -/
  tree : List TreeNode
  /-- Next fresh blossom identifier (`≥ N`). -/
  nextBid : ℕ
  deriving DecidableEq, Repr

/-- List of binary integers encoding for `enc_structure`. -/
abbrev encIntList : List ℤ ↪ List Bool := encList encIntBin

/-- List of blossoms encoding for `enc_structure`. -/
abbrev encBlossomList : List Blossom ↪ List Bool := encList encBlossom

/-- List of tree nodes encoding for `enc_structure`. -/
abbrev encTreeNodeList : List TreeNode ↪ List Bool := encList encTreeNode

/-- Binary encoding of `EdmondsState`. -/
@[expose] def encEdmondsState : EdmondsState ↪ List Bool :=
  let e := encPair encNatPairList
    (encPair encIntList (encPair encBlossomList (encPair encTreeNodeList encNat)))
  ⟨fun s => e (s.matching, s.y, s.blossoms, s.tree, s.nextBid), fun s₁ s₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact EdmondsState.ext h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2⟩

/-! ### Basic lookup, slack, and graph helpers -/

/-- Canonical orientation `(min a b, max a b)` of an undirected edge. -/
@[expose] def canonEdge (a b : ℕ) : ℕ × ℕ :=
  if a ≤ b then (a, b) else (b, a)

/-- Look up weight `W[u, v]` in a flat `N × N` weight table. -/
@[expose] def wGet (N : ℕ) (W : List ℤ) (u v : ℕ) : ℤ :=
  W.getD (u * N + v) 0

/-- Total weight of a list of edges under flat weight matrix `W`. -/
@[expose] def matchingTotalWeight (N : ℕ) (W : List ℤ) (M : List (ℕ × ℕ)) : ℤ :=
  (M.map fun e => wGet N W e.1 e.2).sum

/-- Sum of `B.z` over all active blossoms `B` containing both `u` and `v`. -/
@[expose] def blossomDualSum (blossoms : List Blossom) (u v : ℕ) : ℤ :=
  ((blossoms.filter fun B => decide (u ∈ B.members) && decide (v ∈ B.members)).map Blossom.z).sum

/-- Reduced slack `y[u] + y[v] + ∑_{B ∋ u, v} z(B) - W(u, v)` of pair `(u, v)`. -/
@[expose] def slack (N : ℕ) (W : List ℤ) (st : EdmondsState) (u v : ℕ) : ℤ :=
  st.y.getD u 0 + st.y.getD v 0 + blossomDualSum st.blossoms u v - wGet N W u v

/-- Outermost (last in topological order) active blossom containing `v`, if any. -/
@[expose] def surfaceBlossom? (blossoms : List Blossom) (v : ℕ) : Option Blossom :=
  blossoms.reverse.find? fun B => decide (v ∈ B.members)

/-- Surface pseudonode ID of original vertex `v`: outermost blossom ID, or `v` itself. -/
@[expose] def surface (blossoms : List Blossom) (v : ℕ) : ℕ :=
  (surfaceBlossom? blossoms v).elim v Blossom.bid

/-- Original vertex list of a pseudonode ID `pid` (`[pid]` if `< N`, else blossom's `members`). -/
@[expose] def membersOf (N : ℕ) (blossoms : List Blossom) (pid : ℕ) : List ℕ :=
  if pid < N then [pid]
  else (blossoms.find? fun B => B.bid == pid).elim [] Blossom.members

/-- Look up `pid` in the alternating forest `tree`. -/
@[expose] def treeNode? (tree : List TreeNode) (pid : ℕ) : Option TreeNode :=
  tree.find? fun tn => tn.pid == pid

/-- Whether surface pseudonode `pid` is labeled EVEN (`+`) in `tree`. -/
@[expose] def isEven (tree : List TreeNode) (pid : ℕ) : Bool :=
  (treeNode? tree pid).elim false fun tn => !tn.isOdd

/-- Whether surface pseudonode `pid` is labeled ODD (`-`) in `tree`. -/
@[expose] def isOdd (tree : List TreeNode) (pid : ℕ) : Bool :=
  (treeNode? tree pid).elim false fun tn => tn.isOdd

/-- Whether surface pseudonode `pid` is UNLABELED (`0`) in `tree`. -/
@[expose] def isUnlabeled (tree : List TreeNode) (pid : ℕ) : Bool :=
  !(treeNode? tree pid).isSome

/-- Whether original vertex `v` is incident to some edge of `M`. -/
@[expose] def isMatchedVertex (M : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  M.any fun e => e.1 == v || e.2 == v

/-- Find the external matching edge `(a, b)` of surface pseudonode `p` (`a ∈ p`, `b ∈ q ≠ p`),
returning `(q, (a, b))` if `p` is matched externally. -/
@[expose] def surfaceMate? (blossoms : List Blossom) (M : List (ℕ × ℕ)) (p : ℕ) :
    Option (ℕ × (ℕ × ℕ)) :=
  (M.find? fun e =>
    let s1 := surface blossoms e.1
    let s2 := surface blossoms e.2
    (s1 == p && s2 != p) || (s2 == p && s1 != p)).map fun e =>
    if surface blossoms e.1 == p then (surface blossoms e.2, (e.1, e.2))
    else (surface blossoms e.1, (e.2, e.1))

/-- All distinct surface pseudonode IDs for vertices `0, …, N - 1`, in first-appearance order. -/
@[expose] def surfaceIds (N : ℕ) (blossoms : List Blossom) : List ℕ :=
  ((List.range N).map (surface blossoms)).foldl
    (fun acc p => if decide (p ∈ acc) then acc else acc ++ [p]) []

/-- Initial alternating forest for a phase: every exposed surface pseudonode is an EVEN root. -/
@[expose] def initTree (N : ℕ) (M : List (ℕ × ℕ)) (blossoms : List Blossom) : List TreeNode :=
  ((surfaceIds N blossoms).filter fun p => !(surfaceMate? blossoms M p).isSome).map fun p =>
    ⟨p, false, none, (0, 0), p⟩

/-- One upward step extending a root-down path prefix by its head's parent. -/
@[expose] def pathStep (tree : List TreeNode) (acc : List ℕ) : List ℕ :=
  match acc.head? with
  | none => []
  | some cur =>
    match (treeNode? tree cur).bind TreeNode.parent with
    | none => acc
    | some par => par :: acc

/-- Root-to-`p` list of surface pseudonode IDs `[root, …, parent p, p]`. -/
@[expose] def pathFromRoot (N : ℕ) (tree : List TreeNode) (p : ℕ) : List ℕ :=
  (pathStep tree)^[N] [p]

/-- Length of the longest common prefix of two lists of natural numbers. -/
@[expose] def commonPrefixLen (l₁ l₂ : List ℕ) : ℕ :=
  ((List.range l₁.length).filter fun i =>
    decide (i < l₂.length) &&
      (List.range (i + 1)).all fun j => l₁.getD j 0 == l₂.getD j 0).length

/-- Cyclic left rotation of `l` by `k` positions. -/
@[expose] def rotateLeft {α : Type*} (l : List α) (k : ℕ) : List α :=
  l.drop k ++ l.take k

/-- Swap the two components of a pair. -/
@[expose] def swapPair (e : ℕ × ℕ) : ℕ × ℕ := (e.2, e.1)

/-- Halve a nonnegative integer via bit-shift (`z.toNat >>> 1`). -/
@[expose] def div2Nonneg (z : ℤ) : ℤ :=
  ((z.toNat >>> 1 : ℕ) : ℤ)

/-! ### Atomic primal-dual transitions -/

/-- **Case 1 (Expand)**: expand an ODD surface blossom `B` whose dual `B.z = 0`, replacing `B` in
`st.tree` by the even-length alternating path from its entry child `C_j` to its base child `C_0`
and redirecting `B`'s tree child to `C_0`. -/
@[expose] def expandStep (N : ℕ) (st : EdmondsState) (B : Blossom) (tnB : TreeNode) :
    EdmondsState :=
  let vIn := tnB.parentEdge.1
  let L := B.cycle.length
  let j := ((List.range L).find? fun idx =>
    decide (vIn ∈ membersOf N st.blossoms (B.cycle.getD idx 0))).getD 0
  let c0 := B.cycle.getD 0 0
  let cj := B.cycle.getD j 0
  let entryNode : TreeNode := ⟨cj, true, tnB.parent, tnB.parentEdge, tnB.root⟩
  let chainNodes : List TreeNode :=
    if j % 2 == 0 then
      (List.range (j / 2)).flatMap fun t =>
        let cEven := B.cycle.getD (2 * t + 1) 0
        let cOdd := B.cycle.getD (2 * t) 0
        let cPar := B.cycle.getD (2 * t + 2) 0
        let eM := B.cycleEdges.getD (2 * t + 1) (0, 0)
        let eU := B.cycleEdges.getD (2 * t) (0, 0)
        [⟨cEven, false, some cPar, eM, tnB.root⟩,
         ⟨cOdd, true, some cEven, eU, tnB.root⟩]
    else
      (List.range (L / 2 - j / 2)).flatMap fun s =>
        let idx := j + 2 * s
        let cPrev := B.cycle.getD idx 0
        let cEven := B.cycle.getD (idx + 1) 0
        let cOdd := B.cycle.getD ((idx + 2) % L) 0
        let eM := swapPair (B.cycleEdges.getD idx (0, 0))
        let eU := swapPair (B.cycleEdges.getD (idx + 1) (0, 0))
        [⟨cEven, false, some cPrev, eM, tnB.root⟩,
         ⟨cOdd, true, some cEven, eU, tnB.root⟩]
  let newBlossoms := st.blossoms.filter fun B' => B'.bid != B.bid
  let baseTree := (st.tree.filter fun tn => tn.pid != B.bid).map fun tn =>
    if tn.parent == some B.bid then { tn with parent := some c0 } else tn
  { st with
    blossoms := newBlossoms
    tree := baseTree ++ (entryNode :: chainNodes) }

/-- **Case 2 (Grow)**: add tight edge `(u, v)` from EVEN `p` to UNLABELED `q` (matched via `(a, b)`
to UNLABELED `r`) to the alternating forest. -/
@[expose] def growStep (st : EdmondsState) (u v p q r a b rootP : ℕ) : EdmondsState :=
  { st with
    tree := st.tree ++ [⟨q, true, some p, (v, u), rootP⟩, ⟨r, false, some q, (b, a), rootP⟩] }

/-- **Case 3b (Shrink)**: contract the odd cycle formed by tight edge `(u, v)` between two EVEN
surface pseudonodes `p ≠ q` in the same tree into a fresh EVEN blossom `B_new` with `z = 0`. -/
@[expose] def shrinkStep (N : ℕ) (st : EdmondsState) (u v p q : ℕ) : EdmondsState :=
  let pathP := pathFromRoot N st.tree p
  let pathQ := pathFromRoot N st.tree q
  let cp := commonPrefixLen pathP pathQ
  let armP := pathP.drop (cp - 1)
  let armQ := pathQ.drop (cp - 1)
  let lca := armP.getD 0 p
  let revQ := (armQ.drop 1).reverse
  let cyc := armP ++ revQ
  let edgesP := (armP.drop 1).map fun x =>
    swapPair ((treeNode? st.tree x).elim (0, 0) TreeNode.parentEdge)
  let edgesQ := revQ.map fun x =>
    (treeNode? st.tree x).elim (0, 0) TreeNode.parentEdge
  let cycEdges := edgesP ++ [(u, v)] ++ edgesQ
  let mems := cyc.flatMap fun c => membersOf N st.blossoms c
  let newBid := st.nextBid
  let newB : Blossom := ⟨newBid, mems, cyc, cycEdges, 0⟩
  let tnLca := (treeNode? st.tree lca).getD ⟨lca, false, none, (0, 0), lca⟩
  let newRoot := if tnLca.parent.isNone then newBid else tnLca.root
  let newLcaNode : TreeNode := ⟨newBid, false, tnLca.parent, tnLca.parentEdge, newRoot⟩
  let keptTree := (st.tree.filter fun tn => !decide (tn.pid ∈ cyc)).map fun tn =>
    let par' := match tn.parent with
      | some par => if decide (par ∈ cyc) then some newBid else some par
      | none => none
    let root' := if tn.root == lca && tnLca.parent.isNone then newBid else tn.root
    { tn with parent := par', root := root' }
  { st with
    blossoms := st.blossoms ++ [newB]
    tree := keptTree ++ [newLcaNode]
    nextBid := newBid + 1 }

/-- Edges removed from and added to `M`, plus initial rebase requests, along a root-to-EVEN path
`path = [x₀, x₁, …, x_{2a}]` ending at external matched endpoint `endV ∈ x_{2a}`. -/
@[expose] def armAugmentData (tree : List TreeNode) (path : List ℕ) (endV : ℕ) :
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  let a := path.length / 2
  let rem := (List.range a).map fun t =>
    let xEven := path.getD (2 * t + 2) 0
    let pe := (treeNode? tree xEven).elim (0, 0) TreeNode.parentEdge
    canonEdge pe.1 pe.2
  let add := (List.range a).map fun t =>
    let xOdd := path.getD (2 * t + 1) 0
    let pe := (treeNode? tree xOdd).elim (0, 0) TreeNode.parentEdge
    canonEdge pe.1 pe.2
  let reqs := ((List.range a).flatMap fun t =>
    let xEven := path.getD (2 * t) 0
    let xOdd := path.getD (2 * t + 1) 0
    let pe := (treeNode? tree xOdd).elim (0, 0) TreeNode.parentEdge
    [(xEven, pe.2), (xOdd, pe.1)]) ++ [(path.getD (2 * a) 0, endV)]
  (rem, add, reqs)

/-- Single blossom step in the top-down `rebaseFold` over `blossoms.reverse`: if `B.bid` has a
pending rebase target `v` in `req`, flips the even alternating cycle segment inside `B` from `C_j`
to `C_0`, emits child rebase requests, and rotates `B.cycle` and `B.cycleEdges` by `j`. -/
@[expose] def rebaseOneBlossom (N : ℕ) (origBlossoms : List Blossom)
    (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List Blossom) (B : Blossom) :
    List (ℕ × ℕ) × List (ℕ × ℕ) × List Blossom :=
  let (M, req, outB) := acc
  match req.find? fun r => r.1 == B.bid with
  | none => (M, req, B :: outB)
  | some (_, v) =>
    let L := B.cycle.length
    let j := ((List.range L).find? fun idx =>
      decide (v ∈ membersOf N origBlossoms (B.cycle.getD idx 0))).getD 0
    let cj := B.cycle.getD j 0
    let (rem, add, newReqs) :=
      if j % 2 == 0 then
        let r := j / 2
        let rem := (List.range r).map fun t =>
          let e := B.cycleEdges.getD (2 * t + 1) (0, 0)
          canonEdge e.1 e.2
        let add := (List.range r).map fun t =>
          let e := B.cycleEdges.getD (2 * t) (0, 0)
          canonEdge e.1 e.2
        let reqs := ((List.range r).flatMap fun t =>
          let e := B.cycleEdges.getD (2 * t) (0, 0)
          [(B.cycle.getD (2 * t) 0, e.1), (B.cycle.getD (2 * t + 1) 0, e.2)]) ++ [(cj, v)]
        (rem, add, reqs)
      else
        let r := j / 2
        let k := L / 2
        let cnt := k - r
        let rem := (List.range cnt).map fun s =>
          let e := B.cycleEdges.getD (2 * (r + s) + 1) (0, 0)
          canonEdge e.1 e.2
        let add := (List.range cnt).map fun s =>
          let e := B.cycleEdges.getD (2 * (r + s) + 2) (0, 0)
          canonEdge e.1 e.2
        let reqs := (cj, v) :: (List.range cnt).flatMap fun s =>
          let idx := 2 * (r + s) + 2
          let e := B.cycleEdges.getD idx (0, 0)
          [(B.cycle.getD idx 0, e.1), (B.cycle.getD ((idx + 1) % L) 0, e.2)]
        (rem, add, reqs)
    let M' := (M.filter fun e => !decide (e ∈ rem)) ++ add
    let B' := { B with cycle := rotateLeft B.cycle j, cycleEdges := rotateLeft B.cycleEdges j }
    (M', req ++ newReqs, B' :: outB)

/-- **Case 3a (Augment)**: augment the matching along the surface path connecting two distinct
trees via tight edge `(u, v)` (`u ∈ p`, `v ∈ q`), rebase all visited blossoms top-down in one fold
over `st.blossoms.reverse`, and reinitialize the alternating forest for the next phase. -/
@[expose] def augmentStep (N : ℕ) (st : EdmondsState) (u v p q : ℕ) : EdmondsState :=
  let pathP := pathFromRoot N st.tree p
  let pathQ := pathFromRoot N st.tree q
  let (remP, addP, reqP) := armAugmentData st.tree pathP u
  let (remQ, addQ, reqQ) := armAugmentData st.tree pathQ v
  let rem0 := remP ++ remQ
  let add0 := canonEdge u v :: (addP ++ addQ)
  let M0 := (st.matching.filter fun e => !decide (e ∈ rem0)) ++ add0
  let req0 := reqP ++ reqQ
  let (M1, _, blossoms1) :=
    st.blossoms.reverse.foldl (rebaseOneBlossom N st.blossoms) (M0, req0, [])
  { st with
    matching := M1
    blossoms := blossoms1
    tree := initTree N M1 blossoms1 }

/-- Minimum of a list of integers with fallback `d` on empty list. -/
@[expose] def listMinInt (l : List ℤ) (d : ℤ) : ℤ :=
  match l with
  | [] => d
  | x :: xs => xs.foldl min x

/-- **Case 4 (Dual update)**: compute the maximal feasible step `δ = min(δ₁, δ₂, δ₃)` and adjust
vertex duals `y` by `∓ δ` and surface blossom duals `z` by `± 2δ`. -/
@[expose] def dualStep (N : ℕ) (W : List ℤ) (st : EdmondsState) : EdmondsState :=
  let pairs := (List.range N).flatMap fun u => (List.range N).map fun v => (u, v)
  let d2List := (pairs.filter fun e =>
    let p := surface st.blossoms e.1
    let q := surface st.blossoms e.2
    p != q && isEven st.tree p && isEven st.tree q).map fun e =>
      div2Nonneg (slack N W st e.1 e.2)
  let d1List := (pairs.filter fun e =>
    let p := surface st.blossoms e.1
    let q := surface st.blossoms e.2
    isEven st.tree p && isUnlabeled st.tree q).map fun e =>
      slack N W st e.1 e.2
  let d3List := (st.blossoms.filter fun B => isOdd st.tree B.bid).map fun B =>
    div2Nonneg B.z
  let delta := listMinInt (d2List ++ d1List ++ d3List) 0
  let y' := (List.range N).map fun v =>
    let p := surface st.blossoms v
    let yv := st.y.getD v 0
    if isEven st.tree p then yv - delta
    else if isOdd st.tree p then yv + delta
    else yv
  let blossoms' := st.blossoms.map fun B =>
    if isEven st.tree B.bid then { B with z := B.z + 2 * delta }
    else if isOdd st.tree B.bid then { B with z := B.z - 2 * delta }
    else B
  { st with y := y', blossoms := blossoms' }

/-- One step of Edmonds' primal-dual maximum-weight perfect matching algorithm on `K_N`. -/
@[expose] def edmondsStep (N : ℕ) (W : List ℤ) (st : EdmondsState) : EdmondsState :=
  if 2 * st.matching.length == N then
    st
  else
    -- Case 1: ODD surface blossom with `z = 0`
    match st.tree.find? fun tn =>
      tn.isOdd && decide (N ≤ tn.pid) &&
        ((st.blossoms.find? fun B => B.bid == tn.pid).elim false fun B => B.z == 0) with
    | some tnB =>
      match st.blossoms.find? fun B => B.bid == tnB.pid with
      | some B => expandStep N st B tnB
      | none => st
    | none =>
      let pairs := (List.range N).flatMap fun u => (List.range N).map fun v => (u, v)
      -- Case 2: tight edge from EVEN to UNLABELED
      match pairs.find? fun e =>
        let p := surface st.blossoms e.1
        let q := surface st.blossoms e.2
        isEven st.tree p && isUnlabeled st.tree q && (slack N W st e.1 e.2 == 0) with
      | some (u, v) =>
        let p := surface st.blossoms u
        let q := surface st.blossoms v
        let rootP := (treeNode? st.tree p).elim p TreeNode.root
        match surfaceMate? st.blossoms st.matching q with
        | some (r, (a, b)) => growStep st u v p q r a b rootP
        | none => st
      | none =>
        -- Case 3: tight edge between two distinct EVEN surface pseudonodes
        match pairs.find? fun e =>
          let p := surface st.blossoms e.1
          let q := surface st.blossoms e.2
          p != q && isEven st.tree p && isEven st.tree q && (slack N W st e.1 e.2 == 0) with
        | some (u, v) =>
          let p := surface st.blossoms u
          let q := surface st.blossoms v
          let rootP := (treeNode? st.tree p).elim p TreeNode.root
          let rootQ := (treeNode? st.tree q).elim q TreeNode.root
          if rootP != rootQ then
            augmentStep N st u v p q
          else
            shrinkStep N st u v p q
        | none =>
          -- Case 4: dual update
          dualStep N W st

/-- Initial feasible state: empty matching, `y[v] = max_{u, w} W(u, w)`, no blossoms, all
singletons as EVEN roots. -/
@[expose] def edmondsInit (N : ℕ) (W : List ℤ) : EdmondsState :=
  let maxW := W.foldl max 0
  let y0 := List.replicate N maxW
  let tree0 := (List.range N).map fun v => (⟨v, false, none, (0, 0), v⟩ : TreeNode)
  ⟨[], y0, [], tree0, N⟩

/-- Execute Edmonds' algorithm for `3 * N * N` primal-dual iterations on `K_N`. -/
@[expose] def edmondsRun (N : ℕ) (W : List ℤ) : EdmondsState :=
  (edmondsStep N W)^[3 * N * N] (edmondsInit N W)

/-! ### Weak duality and complementary slackness -/

/-- A list of canonical pairs `M` is a valid matching on `{0, …, N - 1}`. -/
@[expose] def IsMatchingList (N : ℕ) (M : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ M, e.1 < e.2 ∧ e.2 < N) ∧
    ∀ v < N, (M.filter fun e => e.1 == v || e.2 == v).length ≤ 1

/-- A valid matching on `{0, …, N - 1}` covering every vertex (`2 * M.length = N`). -/
@[expose] def IsPerfectMatchingList (N : ℕ) (M : List (ℕ × ℕ)) : Prop :=
  IsMatchingList N M ∧ 2 * M.length = N

theorem isMatchingList_nodup {N : ℕ} {M : List (ℕ × ℕ)} (hM : IsMatchingList N M) :
    M.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro e
  by_cases he : e ∈ M
  · have hlt := hM.1 e he
    have hcnt := hM.2 e.1 (by omega)
    have hle : M.count e ≤ (M.filter fun e' => e'.1 == e.1 || e'.2 == e.1).length := by
      rw [List.count_eq_length_filter]
      have himp : ∀ (L : List (ℕ × ℕ)) (p q : ℕ × ℕ → Bool),
          (∀ x, p x = true → q x = true) → (L.filter p).length ≤ (L.filter q).length := by
        intro L p q hpq; induction L with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons]
          cases hp : p a
          · cases q a <;> simp <;> omega
          · simp [hpq a hp]; omega
      exact himp M _ _ fun e' h => by simp only [beq_iff_eq] at h; subst h; simp
    omega
  · rw [List.count_eq_zero.mpr he]; exact Nat.zero_le _

/-- In any valid matching, every vertex `v < N` appears at most once across all endpoints, and
in a perfect matching every vertex `v < N` appears exactly once. -/
theorem isPerfectMatchingList_incident_eq_one {N : ℕ} {M : List (ℕ × ℕ)}
    (hM : IsPerfectMatchingList N M) {v : ℕ} (hv : v < N) :
    (M.filter fun e => e.1 == v || e.2 == v).length = 1 := by
  have hsum : ((List.range N).map fun u =>
      (M.filter fun e => e.1 == u || e.2 == u).length).sum = 2 * M.length := by
    have h1 : ∀ (L : List (ℕ × ℕ)), (∀ e ∈ L, e.1 < e.2 ∧ e.2 < N) →
        ((List.range N).map fun u => (L.filter fun e => e.1 == u || e.2 == u).length).sum =
          2 * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons e es ih =>
        have he := hL e List.mem_cons_self
        have hes : ∀ e' ∈ es, e'.1 < e'.2 ∧ e'.2 < N := fun e' h =>
          hL e' (List.mem_cons_of_mem _ h)
        have hstep : ((List.range N).map fun u =>
              ((e :: es).filter fun e' => e'.1 == u || e'.2 == u).length).sum =
            ((List.range N).map fun u => if e.1 = u ∨ e.2 = u then 1 else 0).sum +
              ((List.range N).map fun u =>
                (es.filter fun e' => e'.1 == u || e'.2 == u).length).sum := by
          have hadd : ∀ (l : List ℕ) (f g : ℕ → ℕ),
              (l.map fun u => f u + g u).sum = (l.map f).sum + (l.map g).sum := by
            intro l f g; induction l with
            | nil => simp
            | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; omega
          rw [← hadd]
          congr 1
          refine List.map_congr_left fun u _ => ?_
          simp only [List.filter_cons]
          by_cases hu : e.1 = u ∨ e.2 = u
          · have hb : (e.1 == u || e.2 == u) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq]; exact hu
            simp [hb, hu]; omega
          · have hb : (e.1 == u || e.2 == u) = false := by
              rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h
              exact hu h
            simp [hb, hu]
        rw [hstep, ih hes, List.length_cons]
        have htwo : ((List.range N).map fun u => if e.1 = u ∨ e.2 = u then 1 else 0).sum = 2 := by
          have hfi : ((List.range N).map fun u => if e.1 = u ∨ e.2 = u then 1 else 0).sum =
              ((List.range N).filter fun u => decide (e.1 = u ∨ e.2 = u)).length := by
            clear hstep hes ih hL he
            induction (List.range N) with
            | nil => simp
            | cons a t iht => by_cases h : e.1 = a ∨ e.2 = a <;> simp [h, iht]; omega
          rw [hfi, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          have hset : ((List.range N).filter fun u => decide (e.1 = u ∨ e.2 = u)).toFinset =
              {e.1, e.2} := by
            ext u
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
              Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ => h.imp Eq.symm Eq.symm,
              fun h => by rcases h with rfl | rfl <;> omega⟩
          rw [hset, Finset.card_pair (Nat.ne_of_lt he.1)]
        omega
    exact h1 M hM.1.1
  have hle : ∀ u ∈ List.range N, (M.filter fun e => e.1 == u || e.2 == u).length ≤ 1 := fun u hu =>
    hM.1.2 u (List.mem_range.mp hu)
  have hsum_ones : ((List.range N).map fun _ => (1 : ℕ)).sum = N := by simp
  have hsum_eq : ((List.range N).map fun u =>
      (M.filter fun e => e.1 == u || e.2 == u).length).sum =
      ((List.range N).map fun _ => (1 : ℕ)).sum := by
    rw [hsum, hsum_ones, hM.2]
  by_contra hne
  have h0 : (M.filter fun e => e.1 == v || e.2 == v).length = 0 := by
    have := hM.1.2 v hv; omega
  have hlt : ((List.range N).map fun u =>
      (M.filter fun e => e.1 == u || e.2 == u).length).sum <
      ((List.range N).map fun _ => (1 : ℕ)).sum := by
    have haux : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ u ∈ l, f u ≤ 1) → (∃ u ∈ l, f u = 0) →
        (l.map f).sum < (l.map fun _ => 1).sum := by
      intro l f hall hex
      induction l with
      | nil => obtain ⟨_, h, _⟩ := hex; cases h
      | cons a t ih =>
        have ha := hall a List.mem_cons_self
        have ht : ∀ u ∈ t, f u ≤ 1 := fun u hu => hall u (List.mem_cons_of_mem _ hu)
        simp only [List.map_cons, List.sum_cons]
        obtain ⟨u, hu, hfu⟩ := hex
        rcases List.mem_cons.mp hu with rfl | hut
        · have hle_t : (t.map f).sum ≤ (t.map fun _ => 1).sum := by
            clear ih hfu ha hall hu
            revert ht
            induction t with
            | nil => intro _; simp
            | cons x xs ixs =>
              intro ht
              simp only [List.map_cons, List.sum_cons]
              have hx := ht x List.mem_cons_self
              have hxs := ixs (fun y hy => ht y (List.mem_cons_of_mem _ hy))
              omega
          omega
        · have := ih ht ⟨u, hut, hfu⟩; omega
    exact haux (List.range N) _ hle ⟨v, List.mem_range.mpr hv, h0⟩
  omega

/-- Every matching has at most `(|S| - 1) / 2` edges with both endpoints inside an odd set `S`. -/
theorem card_matching_inside_odd_le {N : ℕ} {M : List (ℕ × ℕ)} (hM : IsMatchingList N M)
    {S : List ℕ} (hS_nd : S.Nodup) (hS_lt : ∀ v ∈ S, v < N) (hS_odd : S.length % 2 = 1) :
    (M.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)).length ≤ S.length / 2 := by
  set M_in := M.filter fun e => decide (e.1 ∈ S) && decide (e.2 ∈ S)
  have hsum : (S.map fun u => (M_in.filter fun e => e.1 == u || e.2 == u).length).sum =
      2 * M_in.length := by
    have h1 : ∀ (L : List (ℕ × ℕ)), (∀ e ∈ L, e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S) →
        (S.map fun u => (L.filter fun e => e.1 == u || e.2 == u).length).sum = 2 * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons e es ih =>
        have he := hL e List.mem_cons_self
        have hes : ∀ e' ∈ es, e'.1 < e'.2 ∧ e'.1 ∈ S ∧ e'.2 ∈ S := fun e' h =>
          hL e' (List.mem_cons_of_mem _ h)
        have hstep : (S.map fun u =>
              ((e :: es).filter fun e' => e'.1 == u || e'.2 == u).length).sum =
            (S.map fun u => if e.1 = u ∨ e.2 = u then 1 else 0).sum +
              (S.map fun u => (es.filter fun e' => e'.1 == u || e'.2 == u).length).sum := by
          have hadd : ∀ (l : List ℕ) (f g : ℕ → ℕ),
              (l.map fun u => f u + g u).sum = (l.map f).sum + (l.map g).sum := by
            intro l f g; induction l with
            | nil => simp
            | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; omega
          rw [← hadd]
          congr 1; refine List.map_congr_left fun u _ => ?_
          simp only [List.filter_cons]
          by_cases hu : e.1 = u ∨ e.2 = u
          · have hb : (e.1 == u || e.2 == u) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq]; exact hu
            simp [hb, hu]; omega
          · have hb : (e.1 == u || e.2 == u) = false := by
              rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h
              exact hu h
            simp [hb, hu]
        rw [hstep, ih hes, List.length_cons]
        have htwo : (S.map fun u => if e.1 = u ∨ e.2 = u then 1 else 0).sum = 2 := by
          have hfi : (S.map fun u => if e.1 = u ∨ e.2 = u then 1 else 0).sum =
              (S.filter fun u => decide (e.1 = u ∨ e.2 = u)).length := by
            clear hstep hes ih hL he hS_nd hS_lt hS_odd
            induction S with
            | nil => simp
            | cons a t iht => by_cases h : e.1 = a ∨ e.2 = a <;> simp [h, iht]; omega
          rw [hfi, ← List.toFinset_card_of_nodup (hS_nd.filter _)]
          have hset : (S.filter fun u => decide (e.1 = u ∨ e.2 = u)).toFinset = {e.1, e.2} := by
            ext u
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
              Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ => h.imp Eq.symm Eq.symm, fun h => by
              rcases h with rfl | rfl
              · exact ⟨he.2.1, Or.inl rfl⟩
              · exact ⟨he.2.2, Or.inr rfl⟩⟩
          rw [hset, Finset.card_pair (Nat.ne_of_lt he.1)]
        omega
    refine h1 M_in fun e he => ?_
    obtain ⟨heM, heS⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at heS
    exact ⟨(hM.1 e heM).1, heS.1, heS.2⟩
  have hle_S : (S.map fun u => (M_in.filter fun e => e.1 == u || e.2 == u).length).sum ≤
      S.length := by
    have haux : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ u ∈ l, f u ≤ 1) → (l.map f).sum ≤ l.length := by
      intro l f hf; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hf a List.mem_cons_self
        have := ih fun u hu => hf u (List.mem_cons_of_mem _ hu)
        omega
    refine haux S _ fun u hu => ?_
    have hsub : (M_in.filter fun e => e.1 == u || e.2 == u).length ≤
        (M.filter fun e => e.1 == u || e.2 == u).length :=
      List.Sublist.length_le (List.Sublist.filter _ (List.filter_sublist))
    exact hsub.trans (hM.2 u (hS_lt u hu))
  omega

/-- Dual objective value `∑_{v < N} y[v] + ∑_{B ∈ blossoms} z(B) * (|B| / 2)`. -/
@[expose] def dualObjective (N : ℕ) (st : EdmondsState) : ℤ :=
  ((List.range N).map fun v => st.y.getD v 0).sum +
    (st.blossoms.map fun B => B.z * ((B.members.length / 2 : ℕ) : ℤ)).sum

/-- Helper: sum of `y[e.1] + y[e.2]` over a perfect matching equals `∑_{v < N} y[v]`. -/
theorem sum_y_perfectMatching {N : ℕ} {M : List (ℕ × ℕ)} (hM : IsPerfectMatchingList N M)
    (y : List ℤ) :
    (M.map fun e => y.getD e.1 0 + y.getD e.2 0).sum =
      ((List.range N).map fun v => y.getD v 0).sum := by
  have hbij : ∀ (L : List (ℕ × ℕ)), (∀ e ∈ L, e.1 < e.2 ∧ e.2 < N) →
      (L.map fun e => y.getD e.1 0 + y.getD e.2 0).sum =
        ((List.range N).map fun v =>
          ((L.filter fun e => e.1 == v || e.2 == v).length : ℤ) * y.getD v 0).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons e es ih =>
      have he := hL e List.mem_cons_self
      have hes : ∀ e' ∈ es, e'.1 < e'.2 ∧ e'.2 < N := fun e' h => hL e' (List.mem_cons_of_mem _ h)
      simp only [List.map_cons, List.sum_cons, ih hes]
      have hsplit : ∀ (l : List ℕ) (f g : ℕ → ℤ),
          (l.map fun v => f v + g v).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with
        | nil => simp
        | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; ring
      have hterm : ((List.range N).map fun v =>
            (((e :: es).filter fun e' => e'.1 == v || e'.2 == v).length : ℤ) * y.getD v 0).sum =
          ((List.range N).map fun v => if e.1 = v ∨ e.2 = v then y.getD v 0 else 0).sum +
            ((List.range N).map fun v =>
              ((es.filter fun e' => e'.1 == v || e'.2 == v).length : ℤ) * y.getD v 0).sum := by
        rw [← hsplit]
        congr 1; refine List.map_congr_left fun v _ => ?_
        simp only [List.filter_cons]
        by_cases hv : e.1 = v ∨ e.2 = v
        · have hb : (e.1 == v || e.2 == v) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq]; exact hv
          simp only [hb, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, hv]
          ring
        · have hb : (e.1 == v || e.2 == v) = false := by
            rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h
            exact hv h
          simp [hb, hv]
      rw [hterm]
      congr 1
      have hpair : ((List.range N).map fun v => if e.1 = v ∨ e.2 = v then y.getD v 0 else 0).sum =
          y.getD e.1 0 + y.getD e.2 0 := by
        rw [← List.sum_toFinset _ List.nodup_range]
        have hsub : ∀ v ∈ (List.range N).toFinset,
            (if e.1 = v ∨ e.2 = v then y.getD v 0 else 0) ≠ 0 → v ∈ ({e.1, e.2} : Finset ℕ) := by
          intro v _ hne
          split_ifs at hne with h
          · simp only [Finset.mem_insert, Finset.mem_singleton]; exact h.imp Eq.symm Eq.symm
          · exact absurd rfl hne
        rw [← Finset.sum_subset (s₁ := ({e.1, e.2} : Finset ℕ)) (fun v hv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            simp only [List.mem_toFinset, List.mem_range]
            rcases hv with rfl | rfl <;> omega) (fun v hv hnot => by
            by_contra hne; exact hnot (hsub v hv hne))]
        rw [Finset.sum_pair (Nat.ne_of_lt he.1)]
        simp only [true_or, or_true, ↓reduceIte]
      exact hpair.symm
  rw [hbij M hM.1.1]
  congr 1; refine List.map_congr_left fun v hv => ?_
  rw [isPerfectMatchingList_incident_eq_one hM (List.mem_range.mp hv)]
  simp

/-- Helper: double-sum interchange for blossom duals across a matching `M`. -/
theorem sum_blossomDualSum_eq (M : List (ℕ × ℕ)) (blossoms : List Blossom) :
    (M.map fun e => blossomDualSum blossoms e.1 e.2).sum =
      (blossoms.map fun B =>
        B.z * ((M.filter fun e => decide (e.1 ∈ B.members) && decide (e.2 ∈ B.members)).length : ℤ)
      ).sum := by
  induction blossoms with
  | nil => simp [blossomDualSum]
  | cons B Bs ih =>
    have hstep : ∀ e : ℕ × ℕ, blossomDualSum (B :: Bs) e.1 e.2 =
        (if decide (e.1 ∈ B.members) && decide (e.2 ∈ B.members) then B.z else 0) +
          blossomDualSum Bs e.1 e.2 := by
      intro e; unfold blossomDualSum
      simp only [List.filter_cons]
      cases h : (decide (e.1 ∈ B.members) && decide (e.2 ∈ B.members)) <;> simp
    have hsplit : ∀ (l : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℤ),
        (l.map fun e => f e + g e).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; ring
    simp only [hstep, hsplit, ih, List.map_cons, List.sum_cons]
    congr 1
    clear ih hstep hsplit
    induction M with
    | nil => simp
    | cons e es ies =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases h : (decide (e.1 ∈ B.members) && decide (e.2 ∈ B.members))
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ies]
      · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, ies]
        ring

/-- **Weak Duality for Edmonds' Odd-Set Duals**: for any feasible state `(y, blossoms)` and any
perfect matching `M'` on `{0, …, N - 1}`, `matchingTotalWeight N W M' ≤ dualObjective N st`. -/
theorem weak_duality_perfectMatching {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hz_nn : ∀ B ∈ st.blossoms, 0 ≤ B.z)
    (hB_mem : ∀ B ∈ st.blossoms, B.members.Nodup ∧ (∀ v ∈ B.members, v < N) ∧
      B.members.length % 2 = 1)
    (hfeas : ∀ u < N, ∀ v < N, u ≠ v → 0 ≤ slack N W st u v)
    {M' : List (ℕ × ℕ)} (hM' : IsPerfectMatchingList N M') :
    matchingTotalWeight N W M' ≤ dualObjective N st := by
  have h1 : matchingTotalWeight N W M' ≤
      (M'.map fun e =>
        st.y.getD e.1 0 + st.y.getD e.2 0 + blossomDualSum st.blossoms e.1 e.2).sum := by
    unfold matchingTotalWeight
    have haux : ∀ (L : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℤ), (∀ e ∈ L, f e ≤ g e) →
        (L.map f).sum ≤ (L.map g).sum := by
      intro L f g hfg; induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hfg a List.mem_cons_self)
          (ih fun e he => hfg e (List.mem_cons_of_mem _ he))
    refine haux M' _ _ fun e he => ?_
    have hlt := hM'.1.1 e he
    have hf := hfeas e.1 (by omega) e.2 hlt.2 (Nat.ne_of_lt hlt.1)
    unfold slack at hf; linarith
  have hsplit : (M'.map fun e =>
        st.y.getD e.1 0 + st.y.getD e.2 0 + blossomDualSum st.blossoms e.1 e.2).sum =
      (M'.map fun e => st.y.getD e.1 0 + st.y.getD e.2 0).sum +
        (M'.map fun e => blossomDualSum st.blossoms e.1 e.2).sum := by
    clear h1 hM'
    induction M' with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsplit, sum_y_perfectMatching hM', sum_blossomDualSum_eq] at h1
  refine h1.trans ?_
  unfold dualObjective
  refine add_le_add le_rfl ?_
  have haux : ∀ (L : List Blossom) (f g : Blossom → ℤ), (∀ B ∈ L, f B ≤ g B) →
      (L.map f).sum ≤ (L.map g).sum := by
    intro L f g hfg; induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hfg a List.mem_cons_self)
        (ih fun B hB => hfg B (List.mem_cons_of_mem _ hB))
  refine haux st.blossoms _ _ fun B hB => ?_
  have ⟨hnd, hlt, hodd⟩ := hB_mem B hB
  have hcard := card_matching_inside_odd_le hM'.1 hnd hlt hodd
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (hz_nn B hB)

/-- **Complementary Slackness**: if `st.matching` is a perfect matching whose edges are all tight
and every active blossom `B` is full (`|M ∩ E(B)| = |B| / 2`), then `st.matching` achieves the
dual objective and hence maximizes total weight over all perfect matchings on `{0, …, N - 1}`. -/
theorem optimal_of_complementary_slackness {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hz_nn : ∀ B ∈ st.blossoms, 0 ≤ B.z)
    (hB_mem : ∀ B ∈ st.blossoms, B.members.Nodup ∧ (∀ v ∈ B.members, v < N) ∧
      B.members.length % 2 = 1)
    (hfeas : ∀ u < N, ∀ v < N, u ≠ v → 0 ≤ slack N W st u v)
    (hM_perf : IsPerfectMatchingList N st.matching)
    (hM_tight : ∀ e ∈ st.matching, slack N W st e.1 e.2 = 0)
    (hB_full : ∀ B ∈ st.blossoms,
      (st.matching.filter fun e => decide (e.1 ∈ B.members) && decide (e.2 ∈ B.members)).length =
        B.members.length / 2) :
    matchingTotalWeight N W st.matching = dualObjective N st ∧
      ∀ M', IsPerfectMatchingList N M' →
        matchingTotalWeight N W M' ≤ matchingTotalWeight N W st.matching := by
  have heq : matchingTotalWeight N W st.matching = dualObjective N st := by
    have h1 : matchingTotalWeight N W st.matching =
        (st.matching.map fun e =>
          st.y.getD e.1 0 + st.y.getD e.2 0 + blossomDualSum st.blossoms e.1 e.2).sum := by
      unfold matchingTotalWeight
      congr 1; refine List.map_congr_left fun e he => ?_
      have ht := hM_tight e he; unfold slack at ht; linarith
    have hsplit : (st.matching.map fun e =>
          st.y.getD e.1 0 + st.y.getD e.2 0 + blossomDualSum st.blossoms e.1 e.2).sum =
        (st.matching.map fun e => st.y.getD e.1 0 + st.y.getD e.2 0).sum +
          (st.matching.map fun e => blossomDualSum st.blossoms e.1 e.2).sum := by
      clear h1 hM_tight hM_perf hB_full
      induction st.matching with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [h1, hsplit, sum_y_perfectMatching hM_perf, sum_blossomDualSum_eq]
    unfold dualObjective
    congr 1; congr 1
    refine List.map_congr_left fun B hB => ?_
    rw [hB_full B hB]
  exact ⟨heq, fun M' hM' => heq ▸ weak_duality_perfectMatching hz_nn hB_mem hfeas hM'⟩

/-! ### Complete algorithmic invariant for Edmonds' algorithm -/

/-- Valid weight matrix preconditions on `K_N` (`N ≥ 2` even, symmetric, zero diagonal,
nonnegative, divisible by `2 ^ T`). -/
@[expose] def ValidWeightMatrix (N : ℕ) (W : List ℤ) (T : ℕ) : Prop :=
  2 ≤ N ∧ N % 2 = 0 ∧ W.length = N * N ∧
    (∀ u < N, ∀ v < N, wGet N W u v = wGet N W v u) ∧
    (∀ u < N, wGet N W u u = 0) ∧
    (∀ u < N, ∀ v < N, 0 ≤ wGet N W u v) ∧
    (∀ u < N, ∀ v < N, (2 : ℤ) ^ T ∣ wGet N W u v)

/-- Blossom hierarchy invariant: unique IDs `∈ [N, nextBid)`, odd vertex subsets `< N`,
topologically ordered odd cycles partitioning `B.members`, tight cycle edges, odd-indexed cycle
edges present in `st.matching`, and every pseudonode appears in at most one parent blossom cycle. -/
@[expose] def BlossomInv (N : ℕ) (W : List ℤ) (st : EdmondsState) : Prop :=
  (∀ B ∈ st.blossoms, N ≤ B.bid ∧ B.bid < st.nextBid) ∧
  (st.blossoms.map Blossom.bid).Nodup ∧
  (∀ B ∈ st.blossoms, B.members.Nodup ∧ (∀ v ∈ B.members, v < N) ∧
    3 ≤ B.members.length ∧ B.members.length % 2 = 1) ∧
  (∀ idx (hidx : idx < st.blossoms.length),
    let B := st.blossoms[idx]
    B.cycle.Nodup ∧ 3 ≤ B.cycle.length ∧ B.cycle.length % 2 = 1 ∧
    B.cycleEdges.length = B.cycle.length ∧
    (∀ c ∈ B.cycle, c < N ∨ ∃ idx', ∃ hlt : idx' < idx,
      (st.blossoms[idx']'(Nat.lt_trans hlt hidx)).bid = c) ∧
    (∀ i < B.cycle.length, ∀ j < B.cycle.length, i ≠ j →
      ∀ v, v ∈ membersOf N st.blossoms (B.cycle.getD i 0) →
        v ∉ membersOf N st.blossoms (B.cycle.getD j 0)) ∧
    (∀ v, v ∈ B.members ↔ ∃ c ∈ B.cycle, v ∈ membersOf N st.blossoms c) ∧
    (∀ j < B.cycle.length,
      let e := B.cycleEdges.getD j (0, 0)
      e.1 ∈ membersOf N st.blossoms (B.cycle.getD j 0) ∧
      e.2 ∈ membersOf N st.blossoms (B.cycle.getD ((j + 1) % B.cycle.length) 0) ∧
      slack N W st e.1 e.2 = 0 ∧
      (j % 2 = 1 → canonEdge e.1 e.2 ∈ st.matching))) ∧
  (∀ i (hi : i < st.blossoms.length), ∀ j (hj : j < st.blossoms.length), i ≠ j →
    ∀ c, c ∈ st.blossoms[i].cycle → c ∉ st.blossoms[j].cycle)

/-- Alternating forest invariant on surface pseudonodes. -/
@[expose] def TreeInv (N : ℕ) (W : List ℤ) (st : EdmondsState) : Prop :=
  (st.tree.map TreeNode.pid).Nodup ∧
  (∀ tn ∈ st.tree, ∃ v < N, surface st.blossoms v = tn.pid) ∧
  (∀ p, (∃ v < N, surface st.blossoms v = p) →
    ((surfaceMate? st.blossoms st.matching p).isNone ↔
      ∃ tn ∈ st.tree, tn.pid = p ∧ tn.parent = none)) ∧
  (∀ tn ∈ st.tree, tn.parent = none → tn.isOdd = false ∧ tn.root = tn.pid) ∧
  (∀ tn ∈ st.tree, ∀ par, tn.parent = some par →
    ∃ tpar ∈ st.tree, tpar.pid = par ∧ tpar.isOdd = !tn.isOdd ∧ tpar.root = tn.root ∧
      tn.parentEdge.1 ∈ membersOf N st.blossoms tn.pid ∧
      tn.parentEdge.2 ∈ membersOf N st.blossoms par ∧
      slack N W st tn.parentEdge.1 tn.parentEdge.2 = 0 ∧
      (tn.isOdd = false → canonEdge tn.parentEdge.1 tn.parentEdge.2 ∈ st.matching)) ∧
  (∀ tn ∈ st.tree, tn.isOdd = true →
    ∃ r a b, surfaceMate? st.blossoms st.matching tn.pid = some (r, (a, b)) ∧
      ∃ tr ∈ st.tree, tr.pid = r ∧ tr.isOdd = false ∧ tr.parent = some tn.pid) ∧
  (∃ rank : ℕ → ℕ, ∀ tn ∈ st.tree, ∀ par, tn.parent = some par → rank par < rank tn.pid)

/-- Full step invariant at iteration `k ≤ 3 * N * N` with initial weight bound `M₀` and scaling
exponent `T = 3 * N * N + 1`. -/
@[expose] def EdmondsInv (N : ℕ) (W : List ℤ) (T k : ℕ) (M₀ : ℤ) (st : EdmondsState) : Prop :=
  IsMatchingList N st.matching ∧
  st.y.length = N ∧
  (∀ B ∈ st.blossoms, 0 ≤ B.z) ∧
  (∀ u < N, ∀ v < N, u ≠ v → 0 ≤ slack N W st u v) ∧
  (∀ e ∈ st.matching, slack N W st e.1 e.2 = 0) ∧
  (∀ v < N, (2 : ℤ) ^ (T - k) ∣ st.y.getD v 0) ∧
  (∀ B ∈ st.blossoms, (2 : ℤ) ^ (T - k) ∣ B.z) ∧
  (∀ v < N, |st.y.getD v 0| ≤ (8 : ℤ) ^ k * M₀) ∧
  (∀ B ∈ st.blossoms, |B.z| ≤ (8 : ℤ) ^ k * M₀) ∧
  st.nextBid ≤ N + k ∧
  BlossomInv N W st ∧
  TreeInv N W st

/-- Phase progress potential: number of original vertices in EVEN surface pseudonodes minus number
of active blossoms not contained in an EVEN surface pseudonode. -/
@[expose] def evenVertexCount (N : ℕ) (st : EdmondsState) : ℕ :=
  ((List.range N).filter fun v => isEven st.tree (surface st.blossoms v)).length

/-- Number of active blossoms whose vertices do not lie in an EVEN surface pseudonode. -/
@[expose] def nonEvenBlossomCount (st : EdmondsState) : ℕ :=
  (st.blossoms.filter fun B =>
    match B.members.head? with
    | none => false
    | some v => !isEven st.tree (surface st.blossoms v)).length

/-- Monotone phase progress measure in `ℤ`, bounded in `[-N, N]`. -/
@[expose] def phasePotential (N : ℕ) (st : EdmondsState) : ℤ :=
  (evenVertexCount N st : ℤ) - (nonEvenBlossomCount st : ℤ)

/-! ### Characterization lemmas for downstream modules -/

theorem encNatList_eq : encNatList = encList encNat := rfl

theorem encTreeNodeList_eq : encTreeNodeList = encList encTreeNode := rfl

theorem encBlossomList_eq : encBlossomList = encList encBlossom := rfl

theorem canonEdge_eq (a b : ℕ) : canonEdge a b = if a ≤ b then (a, b) else (b, a) := rfl

theorem wGet_eq (N : ℕ) (W : List ℤ) (u v : ℕ) : wGet N W u v = W.getD (u * N + v) 0 := rfl

theorem matchingTotalWeight_eq (N : ℕ) (W : List ℤ) (M : List (ℕ × ℕ)) :
    matchingTotalWeight N W M = (M.map fun e => wGet N W e.1 e.2).sum := rfl

theorem blossomDualSum_eq (blossoms : List Blossom) (u v : ℕ) :
    blossomDualSum blossoms u v =
      ((blossoms.filter fun B => decide (u ∈ B.members) && decide (v ∈ B.members)).map
        Blossom.z).sum := rfl

@[simp] theorem blossomDualSum_nil (u v : ℕ) : blossomDualSum [] u v = 0 := rfl

theorem slack_eq (N : ℕ) (W : List ℤ) (st : EdmondsState) (u v : ℕ) :
    slack N W st u v =
      st.y.getD u 0 + st.y.getD v 0 + blossomDualSum st.blossoms u v - wGet N W u v := rfl

theorem surfaceBlossom?_eq (blossoms : List Blossom) (v : ℕ) :
    surfaceBlossom? blossoms v = blossoms.reverse.find? fun B => decide (v ∈ B.members) := rfl

@[simp] theorem surfaceBlossom?_nil (v : ℕ) : surfaceBlossom? [] v = none := rfl

theorem surface_eq (blossoms : List Blossom) (v : ℕ) :
    surface blossoms v = (surfaceBlossom? blossoms v).elim v Blossom.bid := rfl

@[simp] theorem surface_nil (v : ℕ) : surface [] v = v := rfl

theorem membersOf_eq (N : ℕ) (blossoms : List Blossom) (pid : ℕ) :
    membersOf N blossoms pid =
      if pid < N then [pid]
      else (blossoms.find? fun B => B.bid == pid).elim [] Blossom.members := rfl

theorem membersOf_of_lt {N pid : ℕ} (blossoms : List Blossom) (h : pid < N) :
    membersOf N blossoms pid = [pid] := by simp only [membersOf, h, ↓reduceIte]

theorem treeNode?_eq (tree : List TreeNode) (pid : ℕ) :
    treeNode? tree pid = tree.find? fun tn => tn.pid == pid := rfl

theorem isEven_eq (tree : List TreeNode) (pid : ℕ) :
    isEven tree pid = (treeNode? tree pid).elim false fun tn => !tn.isOdd := rfl

theorem isOdd_eq (tree : List TreeNode) (pid : ℕ) :
    isOdd tree pid = (treeNode? tree pid).elim false fun tn => tn.isOdd := rfl

theorem isUnlabeled_eq (tree : List TreeNode) (pid : ℕ) :
    isUnlabeled tree pid = !(treeNode? tree pid).isSome := rfl

theorem isMatchedVertex_eq (M : List (ℕ × ℕ)) (v : ℕ) :
    isMatchedVertex M v = M.any fun e => e.1 == v || e.2 == v := rfl

theorem surfaceMate?_eq (blossoms : List Blossom) (M : List (ℕ × ℕ)) (p : ℕ) :
    surfaceMate? blossoms M p =
      (M.find? fun e =>
        let s1 := surface blossoms e.1
        let s2 := surface blossoms e.2
        (s1 == p && s2 != p) || (s2 == p && s1 != p)).map fun e =>
        if surface blossoms e.1 == p then (surface blossoms e.2, (e.1, e.2))
        else (surface blossoms e.1, (e.2, e.1)) := rfl

@[simp] theorem surfaceMate?_nil (blossoms : List Blossom) (p : ℕ) :
    surfaceMate? blossoms [] p = none := rfl

theorem surfaceIds_eq (N : ℕ) (blossoms : List Blossom) :
    surfaceIds N blossoms =
      ((List.range N).map (surface blossoms)).foldl
        (fun acc p => if decide (p ∈ acc) then acc else acc ++ [p]) [] := rfl

theorem initTree_eq (N : ℕ) (M : List (ℕ × ℕ)) (blossoms : List Blossom) :
    initTree N M blossoms =
      ((surfaceIds N blossoms).filter fun p => !(surfaceMate? blossoms M p).isSome).map fun p =>
        ⟨p, false, none, (0, 0), p⟩ := rfl

theorem pathStep_eq (tree : List TreeNode) (acc : List ℕ) :
    pathStep tree acc =
      match acc.head? with
      | none => []
      | some cur =>
        match (treeNode? tree cur).bind TreeNode.parent with
        | none => acc
        | some par => par :: acc := rfl

theorem pathFromRoot_eq (N : ℕ) (tree : List TreeNode) (p : ℕ) :
    pathFromRoot N tree p = (pathStep tree)^[N] [p] := rfl

theorem commonPrefixLen_eq (l₁ l₂ : List ℕ) :
    commonPrefixLen l₁ l₂ =
      ((List.range l₁.length).filter fun i =>
        decide (i < l₂.length) &&
          (List.range (i + 1)).all fun j => l₁.getD j 0 == l₂.getD j 0).length := rfl

theorem rotateLeft_eq {α : Type*} (l : List α) (k : ℕ) :
    rotateLeft l k = l.drop k ++ l.take k := rfl

theorem swapPair_eq (e : ℕ × ℕ) : swapPair e = (e.2, e.1) := rfl

theorem div2Nonneg_eq (z : ℤ) : div2Nonneg z = ((z.toNat >>> 1 : ℕ) : ℤ) := rfl

theorem expandStep_eq (N : ℕ) (st : EdmondsState) (B : Blossom) (tnB : TreeNode) :
    expandStep N st B tnB =
      let vIn := tnB.parentEdge.1
      let L := B.cycle.length
      let j := ((List.range L).find? fun idx =>
        decide (vIn ∈ membersOf N st.blossoms (B.cycle.getD idx 0))).getD 0
      let c0 := B.cycle.getD 0 0
      let cj := B.cycle.getD j 0
      let entryNode : TreeNode := ⟨cj, true, tnB.parent, tnB.parentEdge, tnB.root⟩
      let chainNodes : List TreeNode :=
        if j % 2 == 0 then
          (List.range (j / 2)).flatMap fun t =>
            let cEven := B.cycle.getD (2 * t + 1) 0
            let cOdd := B.cycle.getD (2 * t) 0
            let cPar := B.cycle.getD (2 * t + 2) 0
            let eM := B.cycleEdges.getD (2 * t + 1) (0, 0)
            let eU := B.cycleEdges.getD (2 * t) (0, 0)
            [⟨cEven, false, some cPar, eM, tnB.root⟩,
             ⟨cOdd, true, some cEven, eU, tnB.root⟩]
        else
          (List.range (L / 2 - j / 2)).flatMap fun s =>
            let idx := j + 2 * s
            let cPrev := B.cycle.getD idx 0
            let cEven := B.cycle.getD (idx + 1) 0
            let cOdd := B.cycle.getD ((idx + 2) % L) 0
            let eM := swapPair (B.cycleEdges.getD idx (0, 0))
            let eU := swapPair (B.cycleEdges.getD (idx + 1) (0, 0))
            [⟨cEven, false, some cPrev, eM, tnB.root⟩,
             ⟨cOdd, true, some cEven, eU, tnB.root⟩]
      let newBlossoms := st.blossoms.filter fun B' => B'.bid != B.bid
      let baseTree := (st.tree.filter fun tn => tn.pid != B.bid).map fun tn =>
        if tn.parent == some B.bid then { tn with parent := some c0 } else tn
      { st with
        blossoms := newBlossoms
        tree := baseTree ++ (entryNode :: chainNodes) } := rfl

theorem growStep_eq (st : EdmondsState) (u v p q r a b rootP : ℕ) :
    growStep st u v p q r a b rootP =
      { st with
        tree := st.tree ++ [⟨q, true, some p, (v, u), rootP⟩,
          ⟨r, false, some q, (b, a), rootP⟩] } := rfl

theorem shrinkStep_eq (N : ℕ) (st : EdmondsState) (u v p q : ℕ) :
    shrinkStep N st u v p q =
      let pathP := pathFromRoot N st.tree p
      let pathQ := pathFromRoot N st.tree q
      let cp := commonPrefixLen pathP pathQ
      let armP := pathP.drop (cp - 1)
      let armQ := pathQ.drop (cp - 1)
      let lca := armP.getD 0 p
      let revQ := (armQ.drop 1).reverse
      let cyc := armP ++ revQ
      let edgesP := (armP.drop 1).map fun x =>
        swapPair ((treeNode? st.tree x).elim (0, 0) TreeNode.parentEdge)
      let edgesQ := revQ.map fun x =>
        (treeNode? st.tree x).elim (0, 0) TreeNode.parentEdge
      let cycEdges := edgesP ++ [(u, v)] ++ edgesQ
      let mems := cyc.flatMap fun c => membersOf N st.blossoms c
      let newBid := st.nextBid
      let newB : Blossom := ⟨newBid, mems, cyc, cycEdges, 0⟩
      let tnLca := (treeNode? st.tree lca).getD ⟨lca, false, none, (0, 0), lca⟩
      let newRoot := if tnLca.parent.isNone then newBid else tnLca.root
      let newLcaNode : TreeNode := ⟨newBid, false, tnLca.parent, tnLca.parentEdge, newRoot⟩
      let keptTree := (st.tree.filter fun tn => !decide (tn.pid ∈ cyc)).map fun tn =>
        let par' := match tn.parent with
          | some par => if decide (par ∈ cyc) then some newBid else some par
          | none => none
        let root' := if tn.root == lca && tnLca.parent.isNone then newBid else tn.root
        { tn with parent := par', root := root' }
      { st with
        blossoms := st.blossoms ++ [newB]
        tree := keptTree ++ [newLcaNode]
        nextBid := newBid + 1 } := rfl

theorem armAugmentData_eq (tree : List TreeNode) (path : List ℕ) (endV : ℕ) :
    armAugmentData tree path endV =
      let a := path.length / 2
      let rem := (List.range a).map fun t =>
        let xEven := path.getD (2 * t + 2) 0
        let pe := (treeNode? tree xEven).elim (0, 0) TreeNode.parentEdge
        canonEdge pe.1 pe.2
      let add := (List.range a).map fun t =>
        let xOdd := path.getD (2 * t + 1) 0
        let pe := (treeNode? tree xOdd).elim (0, 0) TreeNode.parentEdge
        canonEdge pe.1 pe.2
      let reqs := ((List.range a).flatMap fun t =>
        let xEven := path.getD (2 * t) 0
        let xOdd := path.getD (2 * t + 1) 0
        let pe := (treeNode? tree xOdd).elim (0, 0) TreeNode.parentEdge
        [(xEven, pe.2), (xOdd, pe.1)]) ++ [(path.getD (2 * a) 0, endV)]
      (rem, add, reqs) := rfl

theorem rebaseOneBlossom_eq (N : ℕ) (origBlossoms : List Blossom)
    (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List Blossom) (B : Blossom) :
    rebaseOneBlossom N origBlossoms acc B =
      let (M, req, outB) := acc
      match req.find? fun r => r.1 == B.bid with
      | none => (M, req, B :: outB)
      | some (_, v) =>
        let L := B.cycle.length
        let j := ((List.range L).find? fun idx =>
          decide (v ∈ membersOf N origBlossoms (B.cycle.getD idx 0))).getD 0
        let cj := B.cycle.getD j 0
        let (rem, add, newReqs) :=
          if j % 2 == 0 then
            let r := j / 2
            let rem := (List.range r).map fun t =>
              let e := B.cycleEdges.getD (2 * t + 1) (0, 0)
              canonEdge e.1 e.2
            let add := (List.range r).map fun t =>
              let e := B.cycleEdges.getD (2 * t) (0, 0)
              canonEdge e.1 e.2
            let reqs := ((List.range r).flatMap fun t =>
              let e := B.cycleEdges.getD (2 * t) (0, 0)
              [(B.cycle.getD (2 * t) 0, e.1), (B.cycle.getD (2 * t + 1) 0, e.2)]) ++ [(cj, v)]
            (rem, add, reqs)
          else
            let r := j / 2
            let k := L / 2
            let cnt := k - r
            let rem := (List.range cnt).map fun s =>
              let e := B.cycleEdges.getD (2 * (r + s) + 1) (0, 0)
              canonEdge e.1 e.2
            let add := (List.range cnt).map fun s =>
              let e := B.cycleEdges.getD (2 * (r + s) + 2) (0, 0)
              canonEdge e.1 e.2
            let reqs := (cj, v) :: (List.range cnt).flatMap fun s =>
              let idx := 2 * (r + s) + 2
              let e := B.cycleEdges.getD idx (0, 0)
              [(B.cycle.getD idx 0, e.1), (B.cycle.getD ((idx + 1) % L) 0, e.2)]
            (rem, add, reqs)
        let M' := (M.filter fun e => !decide (e ∈ rem)) ++ add
        let B' :=
          { B with cycle := rotateLeft B.cycle j, cycleEdges := rotateLeft B.cycleEdges j }
        (M', req ++ newReqs, B' :: outB) := rfl

theorem augmentStep_eq (N : ℕ) (st : EdmondsState) (u v p q : ℕ) :
    augmentStep N st u v p q =
      let pathP := pathFromRoot N st.tree p
      let pathQ := pathFromRoot N st.tree q
      let (remP, addP, reqP) := armAugmentData st.tree pathP u
      let (remQ, addQ, reqQ) := armAugmentData st.tree pathQ v
      let rem0 := remP ++ remQ
      let add0 := canonEdge u v :: (addP ++ addQ)
      let M0 := (st.matching.filter fun e => !decide (e ∈ rem0)) ++ add0
      let req0 := reqP ++ reqQ
      let (M1, _, blossoms1) :=
        st.blossoms.reverse.foldl (rebaseOneBlossom N st.blossoms) (M0, req0, [])
      { st with matching := M1, blossoms := blossoms1, tree := initTree N M1 blossoms1 } := rfl

theorem dualStep_eq (N : ℕ) (W : List ℤ) (st : EdmondsState) :
    dualStep N W st =
      let pairs := (List.range N).flatMap fun u => (List.range N).map fun v => (u, v)
      let d2List := (pairs.filter fun e =>
        let p := surface st.blossoms e.1
        let q := surface st.blossoms e.2
        p != q && isEven st.tree p && isEven st.tree q).map fun e =>
          div2Nonneg (slack N W st e.1 e.2)
      let d1List := (pairs.filter fun e =>
        let p := surface st.blossoms e.1
        let q := surface st.blossoms e.2
        isEven st.tree p && isUnlabeled st.tree q).map fun e =>
          slack N W st e.1 e.2
      let d3List := (st.blossoms.filter fun B => isOdd st.tree B.bid).map fun B =>
        div2Nonneg B.z
      let delta := listMinInt (d2List ++ d1List ++ d3List) 0
      let y' := (List.range N).map fun v =>
        let p := surface st.blossoms v
        let yv := st.y.getD v 0
        if isEven st.tree p then yv - delta
        else if isOdd st.tree p then yv + delta
        else yv
      let blossoms' := st.blossoms.map fun B =>
        if isEven st.tree B.bid then { B with z := B.z + 2 * delta }
        else if isOdd st.tree B.bid then { B with z := B.z - 2 * delta }
        else B
      { st with y := y', blossoms := blossoms' } := rfl

theorem edmondsStep_eq (N : ℕ) (W : List ℤ) (st : EdmondsState) :
    edmondsStep N W st =
      if 2 * st.matching.length == N then
        st
      else
        match st.tree.find? fun tn =>
          tn.isOdd && decide (N ≤ tn.pid) &&
            ((st.blossoms.find? fun B => B.bid == tn.pid).elim false fun B => B.z == 0) with
        | some tnB =>
          match st.blossoms.find? fun B => B.bid == tnB.pid with
          | some B => expandStep N st B tnB
          | none => st
        | none =>
          let pairs := (List.range N).flatMap fun u => (List.range N).map fun v => (u, v)
          match pairs.find? fun e =>
            let p := surface st.blossoms e.1
            let q := surface st.blossoms e.2
            isEven st.tree p && isUnlabeled st.tree q && (slack N W st e.1 e.2 == 0) with
          | some (u, v) =>
            let p := surface st.blossoms u
            let q := surface st.blossoms v
            let rootP := (treeNode? st.tree p).elim p TreeNode.root
            match surfaceMate? st.blossoms st.matching q with
            | some (r, (a, b)) => growStep st u v p q r a b rootP
            | none => st
          | none =>
            match pairs.find? fun e =>
              let p := surface st.blossoms e.1
              let q := surface st.blossoms e.2
              p != q && isEven st.tree p && isEven st.tree q && (slack N W st e.1 e.2 == 0) with
            | some (u, v) =>
              let p := surface st.blossoms u
              let q := surface st.blossoms v
              let rootP := (treeNode? st.tree p).elim p TreeNode.root
              let rootQ := (treeNode? st.tree q).elim q TreeNode.root
              if rootP != rootQ then
                augmentStep N st u v p q
              else
                shrinkStep N st u v p q
            | none =>
              dualStep N W st := rfl

theorem edmondsInit_eq (N : ℕ) (W : List ℤ) :
    edmondsInit N W =
      let maxW := W.foldl max 0
      let y0 := List.replicate N maxW
      let tree0 := (List.range N).map fun v => (⟨v, false, none, (0, 0), v⟩ : TreeNode)
      ⟨[], y0, [], tree0, N⟩ := rfl

theorem edmondsRun_eq (N : ℕ) (W : List ℤ) :
    edmondsRun N W = (edmondsStep N W)^[3 * N * N] (edmondsInit N W) := rfl

theorem evenVertexCount_eq (N : ℕ) (st : EdmondsState) :
    evenVertexCount N st =
      ((List.range N).filter fun v => isEven st.tree (surface st.blossoms v)).length := rfl

theorem nonEvenBlossomCount_eq (st : EdmondsState) :
    nonEvenBlossomCount st =
      (st.blossoms.filter fun B =>
        match B.members.head? with
        | none => false
        | some v => !isEven st.tree (surface st.blossoms v)).length := rfl

theorem phasePotential_eq (N : ℕ) (st : EdmondsState) :
    phasePotential N st = (evenVertexCount N st : ℤ) - (nonEvenBlossomCount st : ℤ) := rfl

end PaperLib.Complexity.Edmonds
