module

public import PaperLib.GroupTheory.HomotopyBraid.HomotopyWeldedBraid

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Homotopy Arrow Calculus for Homotopy Welded Braids

This module formalizes Meilhan–Yasuhara's homotopy arrow calculus in the $n$-strand homotopy welded
braid group $hWB_n$ (`HomotopyWeldedBraidGroup n`) under standard Lean axioms. Oriented
uni-trivalent $w$-trees
(`WTree n`) with edge twists and endpoint attachment sides (`AttachSide`) act on `hWB_n` via the
iterated commutator expanding rule (`WTreeBranch.surgery`, `WTree.surgery`, `WTree.surgeryProd`,
`WTree.surgeryOn`). We prove arrow isotopy invariance, vanishing of repeated $w$-trees (and of all
$w$-trees of degree $\ge n$), all four local endpoint manipulations (head/tail reversal, tails
exchange, heads exchange, and head/tail exchange), the head-support Artin action, virtual
permutation conjugation, pure generation by $w$-arrows, and head-sorting factorization.

## Main declarations

- `AttachSide`, `AttachSide.flip`, `WTreeBranch`, `WTree`, `WTree.arrow`,
  `WTreeBranch.numTrivalent`, `WTree.degree`, `WTreeBranch.tails`, `WTree.tails`,
  `WTree.endpoints`, `WTree.IsRepeated`, `WTree.isRepeated_of_le_degree`:
  combinatorial $w$-tree carriers, degree, endpoints, and repeatedness.
- `WTreeBranch.surgery`, `WTree.surgery`, `WTree.surgeryProd`, `WTree.surgeryOn`,
  `WTree.surgeryProdOn`, `WTree.surgery_mem_headSubgroup`, `WTree.surgery_mem_pureSubgroup`,
  `WTree.surgeryProd_mem_headRangeSubgroup`: expanding rule and surgery in $hWB_n$.
- `WTreeBranch.ArrowIso`, `WTree.ArrowIso`, `WTree.surgery_eq_of_arrowIso`,
  `WTree.surgeryOn_eq_of_arrowIso`: arrow isotopy equivalence and surgery invariance.
- `WTree.surgery_eq_one_of_isRepeated`, `WTree.surgeryOn_eq_self_of_isRepeated`,
  `WTree.surgery_eq_one_of_le_degree`: vanishing of repeated $w$-trees.
- `WTree.flip`, `WTree.surgery_flip`, `WTree.reverseHead`, `WTree.surgery_reverseHead`,
  `WTreeBranch.reverseTails`, `WTree.reverseTailSides`, `WTree.surgery_reverseTailSides`,
  `WTree.tails_exchange`, `WTree.heads_exchange`, `WTree.head_tail_exchange`:
  local endpoint manipulations up to welded link-homotopy.
- `WTree.artinRep_surgery_of_ne_head`, `WTree.artinRep_surgeryProd_of_forall_ne_head`,
  `WTree.mapPerm`, `WTree.ofPerm_conj_surgery`, `WTree.lambda_conj_surgery`,
  `WTree.lambda_conj_surgeryProd`, `WTree.exists_arrowProd_of_mem_headSubgroup`,
  `WTree.exists_arrowProd_of_mem_pureSubgroup`, `WTree.exists_head_split_surgeryProd`:
  Artin action, permutation conjugation, pure generation, and head-sorting factorization.
- `WTree.nontrivialDegTwoThree`, `WTree.surgery_nontrivialDegTwoThree_ne_one`,
  `WTree.repeatedDegTwoThree`, `WTree.surgery_repeatedDegTwoThree`: non-vacuity witnesses.

## References

* Emmanuel Graff, *Homotopy braid groups are torsion-free*, arXiv:2405.04422 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace HomotopyWeldedBraidGroup

private lemma comm_mem_subgroup {G : Type*} [Group G] {H : Subgroup G} {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : a * b⁻¹ * a⁻¹ * b ∈ H :=
  H.mul_mem (H.mul_mem (H.mul_mem ha (H.inv_mem hb)) (H.inv_mem ha)) hb

/-! ### 1. Combinatorial $w$-Tree Carriers and Invariants -/

section Carriers

/-- Side from which an endpoint of a $w$-tree attaches to a strand of a welded braid diagram. -/
inductive AttachSide : Type
  | /-- Endpoint attaching from the left side of a strand. -/
    left
  | /-- Endpoint attaching from the right side of a strand. -/
    right
  deriving DecidableEq

/-- Reverses an attachment side (`left ↦ right`, `right ↦ left`). -/
def AttachSide.flip : AttachSide → AttachSide
  | .left => .right
  | .right => .left

@[simp, grind =] lemma AttachSide.flip_left : AttachSide.left.flip = .right := (rfl)

@[simp, grind =] lemma AttachSide.flip_right : AttachSide.right.flip = .left := (rfl)

@[simp, grind =] lemma AttachSide.flip_flip (s : AttachSide) : s.flip.flip = s := by
  cases s <;> rfl

/-- Oriented uni-trivalent tree body rooted at the edge entering the head of a $w$-tree.
Each leaf carries a tail strand `tail : Fin n`, attachment side `side : AttachSide`, and edge-twist
count `twists : ℕ`; each internal trivalent vertex merges `left` and `right` with `twists` twists
on its outgoing edge. -/
inductive WTreeBranch (n : ℕ) : Type
  | /-- Univalent tail endpoint on strand `tail`, attaching from `side`, with `twists` twists. -/
    leaf (tail : Fin n) (side : AttachSide) (twists : ℕ)
  | /-- Trivalent vertex merging `left` and `right` into an outgoing edge with `twists` twists. -/
    branch (left right : WTreeBranch n) (twists : ℕ)
  deriving DecidableEq

/-- A $w$-tree for an $n$-strand welded braid diagram, specified by its head strand `head`, the
side `headSide` from which the head attaches, and its oriented uni-trivalent body `body`. -/
@[ext]
structure WTree (n : ℕ) : Type where
  /-- Strand index carrying the unique head endpoint of the $w$-tree. -/
  head : Fin n
  /-- Local attachment side of the head endpoint on strand `head`. -/
  headSide : AttachSide
  /-- Oriented uni-trivalent tree body feeding into the head endpoint. -/
  body : WTreeBranch n
  deriving DecidableEq

namespace WTreeBranch

/-- Number of internal trivalent vertices of a $w$-tree body. -/
def numTrivalent {n : ℕ} : WTreeBranch n → ℕ
  | .leaf _ _ _ => 0
  | .branch l r _ => l.numTrivalent + r.numTrivalent + 1

@[simp, grind =] lemma numTrivalent_leaf {n : ℕ} (tail : Fin n) (side : AttachSide) (twists : ℕ) :
    (leaf tail side twists).numTrivalent = 0 := (rfl)

@[simp, grind =] lemma numTrivalent_branch {n : ℕ} (l r : WTreeBranch n) (twists : ℕ) :
    (branch l r twists).numTrivalent = l.numTrivalent + r.numTrivalent + 1 := (rfl)

/-- Ordered list of tail strand indices of a $w$-tree body. -/
def tails {n : ℕ} : WTreeBranch n → List (Fin n)
  | .leaf tail _ _ => [tail]
  | .branch l r _ => l.tails ++ r.tails

@[simp, grind =] lemma tails_leaf {n : ℕ} (tail : Fin n) (side : AttachSide) (twists : ℕ) :
    (leaf tail side twists).tails = [tail] := (rfl)

@[simp, grind =] lemma tails_branch {n : ℕ} (l r : WTreeBranch n) (twists : ℕ) :
    (branch l r twists).tails = l.tails ++ r.tails := (rfl)

/-- The number of tails of a $w$-tree body equals its number of trivalent vertices plus one. -/
@[simp, grind =] theorem length_tails {n : ℕ} (b : WTreeBranch n) :
    b.tails.length = b.numTrivalent + 1 := by
  induction b with
  | leaf _ _ _ => rfl
  | branch l r _ ihl ihr =>
    simp only [tails_branch, List.length_append, ihl, ihr, numTrivalent_branch]; omega

end WTreeBranch

namespace WTree

/-- Degree-1 $w$-tree (a single $w$-arrow) from `tail` to `head` with `twists` twists and default
left-side attachments. -/
def arrow {n : ℕ} (head tail : Fin n) (twists : ℕ := 0) : WTree n :=
  ⟨head, .left, .leaf tail .left twists⟩

/-- Definitional formula for `WTree.arrow`. -/
lemma arrow_def {n : ℕ} (head tail : Fin n) (twists : ℕ) :
    arrow head tail twists = ⟨head, .left, .leaf tail .left twists⟩ := (rfl)

@[simp, grind =] lemma head_arrow {n : ℕ} (head tail : Fin n) (twists : ℕ) :
    (arrow head tail twists).head = head := (rfl)

@[simp, grind =] lemma headSide_arrow {n : ℕ} (head tail : Fin n) (twists : ℕ) :
    (arrow head tail twists).headSide = .left := (rfl)

@[simp, grind =] lemma body_arrow {n : ℕ} (head tail : Fin n) (twists : ℕ) :
    (arrow head tail twists).body = .leaf tail .left twists := (rfl)

/-- Degree of a $w$-tree, equal to the number of its trivalent vertices plus one. -/
def degree {n : ℕ} (T : WTree n) : ℕ := T.body.numTrivalent + 1

/-- Definitional formula for `WTree.degree`. -/
lemma degree_def {n : ℕ} (T : WTree n) : T.degree = T.body.numTrivalent + 1 := (rfl)

@[simp, grind =] lemma degree_arrow {n : ℕ} (head tail : Fin n) (twists : ℕ) :
    (arrow head tail twists).degree = 1 := (rfl)

/-- Every $w$-tree has degree at least `1`. -/
theorem degree_pos {n : ℕ} (T : WTree n) : 1 ≤ T.degree := by rw [degree_def]; omega

/-- List of tail strand indices of a $w$-tree. -/
def tails {n : ℕ} (T : WTree n) : List (Fin n) := T.body.tails

/-- Definitional formula for `WTree.tails`. -/
lemma tails_def {n : ℕ} (T : WTree n) : T.tails = T.body.tails := (rfl)

@[simp, grind =] lemma tails_arrow {n : ℕ} (head tail : Fin n) (twists : ℕ) :
    (arrow head tail twists).tails = [tail] := (rfl)

/-- List of all endpoint strand indices of a $w$-tree, beginning with its head. -/
def endpoints {n : ℕ} (T : WTree n) : List (Fin n) := T.head :: T.tails

/-- Definitional formula for `WTree.endpoints`. -/
lemma endpoints_def {n : ℕ} (T : WTree n) : T.endpoints = T.head :: T.tails := (rfl)

@[simp, grind =] lemma endpoints_arrow {n : ℕ} (head tail : Fin n) (twists : ℕ) :
    (arrow head tail twists).endpoints = [head, tail] := (rfl)

/-- A $w$-tree is repeated if at least two of its endpoints lie on the same strand. -/
def IsRepeated {n : ℕ} (T : WTree n) : Prop := ¬ T.endpoints.Nodup

/-- Definitional characterization of `WTree.IsRepeated`. -/
lemma isRepeated_iff {n : ℕ} (T : WTree n) : T.IsRepeated ↔ ¬ T.endpoints.Nodup := (Iff.rfl)

/-- The number of tails of a $w$-tree equals its degree. -/
@[simp, grind =] theorem length_tails_eq_degree {n : ℕ} (T : WTree n) :
    T.tails.length = T.degree := by rw [tails_def, degree_def, WTreeBranch.length_tails]

/-- The total number of endpoints of a $w$-tree equals `T.degree + 1`. -/
@[simp, grind =] theorem length_endpoints {n : ℕ} (T : WTree n) :
    T.endpoints.length = T.degree + 1 := by
  rw [endpoints_def, List.length_cons, length_tails_eq_degree]

/-- Any $w$-tree whose head strand also appears among its tails is repeated. -/
theorem isRepeated_of_head_mem_tails {n : ℕ} {T : WTree n} (h : T.head ∈ T.tails) :
    T.IsRepeated := by
  rw [isRepeated_iff, endpoints_def]; exact fun hnd ↦ (List.nodup_cons.mp hnd).1 h

/-- Pigeonhole principle: any $w$-tree on `n` strands of degree `≥ n` is repeated. -/
theorem isRepeated_of_le_degree {n : ℕ} (T : WTree n) (h : n ≤ T.degree) : T.IsRepeated := by
  rw [isRepeated_iff]; intro hnd
  have hcard : T.endpoints.toFinset.card = T.degree + 1 := by
    rw [List.toFinset_card_of_nodup hnd, length_endpoints]
  have hle : T.endpoints.toFinset.card ≤ Fintype.card (Fin n) :=
    Finset.card_le_univ T.endpoints.toFinset
  rw [hcard, Fintype.card_fin] at hle; omega

end WTree

end Carriers

/-! ### 2. Expanding Rule and Surgery in `HomotopyWeldedBraidGroup n` -/

section Surgery

namespace WTreeBranch

/-- Recursive expanding rule and surgery of a $w$-tree body attached to head strand `head` in
`HomotopyWeldedBraidGroup n`. A leaf from `tail` to `head` evaluates to `1` if `head = tail` and
otherwise to `chi head tail h` (inverted when `twists` is odd); a trivalent vertex expands into the
commutator `a * b⁻¹ * a⁻¹ * b` (inverted when `twists` is odd). -/
def surgery {n : ℕ} (head : Fin n) : WTreeBranch n → HomotopyWeldedBraidGroup n
  | .leaf tail _ twists =>
      if h : head = tail then 1
      else if twists % 2 = 0 then chi head tail h else (chi head tail h)⁻¹
  | .branch l r twists =>
      let a := l.surgery head
      let b := r.surgery head
      let c := a * b⁻¹ * a⁻¹ * b
      if twists % 2 = 0 then c else c⁻¹

@[simp, grind =] lemma surgery_leaf {n : ℕ} (head tail : Fin n) (side : AttachSide) (twists : ℕ) :
    (leaf tail side twists).surgery head =
      if h : head = tail then 1
      else if twists % 2 = 0 then chi head tail h else (chi head tail h)⁻¹ := (rfl)

@[simp, grind =] lemma surgery_branch {n : ℕ} (head : Fin n) (l r : WTreeBranch n) (twists : ℕ) :
    (branch l r twists).surgery head =
      let a := l.surgery head
      let b := r.surgery head
      let c := a * b⁻¹ * a⁻¹ * b
      if twists % 2 = 0 then c else c⁻¹ := (rfl)

/-- Surgery of any $w$-tree body with head `head` lies in `headSubgroup n head`. -/
theorem surgery_mem_headSubgroup {n : ℕ} (head : Fin n) (b : WTreeBranch n) :
    b.surgery head ∈ headSubgroup n head := by
  induction b with
  | leaf tail _ _ =>
    simp only [surgery_leaf]; split_ifs with h _
    · exact (headSubgroup n head).one_mem
    · exact chi_mem_headSubgroup head tail h
    · exact (headSubgroup n head).inv_mem (chi_mem_headSubgroup head tail h)
  | branch _ _ _ ihl ihr =>
    simp only [surgery_branch]; have hc := comm_mem_subgroup ihl ihr
    split_ifs; exacts [hc, (headSubgroup n head).inv_mem hc]

/-- Surgery of any $w$-tree body lies in `pureSubgroup n`. -/
theorem surgery_mem_pureSubgroup {n : ℕ} (head : Fin n) (b : WTreeBranch n) :
    b.surgery head ∈ pureSubgroup n :=
  headSubgroup_le_pureSubgroup n head (surgery_mem_headSubgroup head b)

end WTreeBranch

namespace WTree

/-- Surgery on the trivial braid along a $w$-tree `T`, accounting for the head attachment side. -/
def surgery {n : ℕ} (T : WTree n) : HomotopyWeldedBraidGroup n :=
  match T.headSide with
  | .left => T.body.surgery T.head
  | .right => (T.body.surgery T.head)⁻¹

/-- Definitional formula for `WTree.surgery`. -/
lemma surgery_def {n : ℕ} (T : WTree n) :
    T.surgery = match T.headSide with
      | .left => T.body.surgery T.head
      | .right => (T.body.surgery T.head)⁻¹ := (rfl)

@[simp, grind =] lemma surgery_mk_left {n : ℕ} (head : Fin n) (b : WTreeBranch n) :
    (⟨head, .left, b⟩ : WTree n).surgery = b.surgery head := (rfl)

@[simp, grind =] lemma surgery_mk_right {n : ℕ} (head : Fin n) (b : WTreeBranch n) :
    (⟨head, .right, b⟩ : WTree n).surgery = (b.surgery head)⁻¹ := (rfl)

/-- Surgery along a non-repeated $w$-arrow gives `chi head tail h` or its inverse. -/
theorem surgery_arrow {n : ℕ} (head tail : Fin n) (h : head ≠ tail) (twists : ℕ) :
    (arrow head tail twists).surgery =
      if twists % 2 = 0 then chi head tail h else (chi head tail h)⁻¹ := by
  simp [arrow_def, h]

/-- Surgery along a product (ordered list) of $w$-trees on the trivial braid. -/
def surgeryProd {n : ℕ} (F : List (WTree n)) : HomotopyWeldedBraidGroup n :=
  (F.map WTree.surgery).prod

/-- Definitional formula for `WTree.surgeryProd`. -/
lemma surgeryProd_def {n : ℕ} (F : List (WTree n)) :
    surgeryProd F = (F.map WTree.surgery).prod := (rfl)

@[simp, grind =] lemma surgeryProd_nil {n : ℕ} : surgeryProd ([] : List (WTree n)) = 1 := (rfl)

@[simp, grind =] lemma surgeryProd_cons {n : ℕ} (T : WTree n) (F : List (WTree n)) :
    surgeryProd (T :: F) = T.surgery * surgeryProd F := (rfl)

@[simp, grind =] lemma surgeryProd_append {n : ℕ} (F₁ F₂ : List (WTree n)) :
    surgeryProd (F₁ ++ F₂) = surgeryProd F₁ * surgeryProd F₂ := by simp [surgeryProd_def]

/-- Surgery along a single $w$-tree `T` applied to a homotopy welded braid `β`. -/
def surgeryOn {n : ℕ} (β : HomotopyWeldedBraidGroup n) (T : WTree n) :
    HomotopyWeldedBraidGroup n := β * T.surgery

/-- Definitional formula for `WTree.surgeryOn`. -/
lemma surgeryOn_def {n : ℕ} (β : HomotopyWeldedBraidGroup n) (T : WTree n) :
    surgeryOn β T = β * T.surgery := (rfl)

/-- Surgery along a list `F` of $w$-trees applied to a homotopy welded braid `β`. -/
def surgeryProdOn {n : ℕ} (β : HomotopyWeldedBraidGroup n) (F : List (WTree n)) :
    HomotopyWeldedBraidGroup n := β * surgeryProd F

/-- Definitional formula for `WTree.surgeryProdOn`. -/
lemma surgeryProdOn_def {n : ℕ} (β : HomotopyWeldedBraidGroup n) (F : List (WTree n)) :
    surgeryProdOn β F = β * surgeryProd F := (rfl)

@[simp, grind =] lemma surgeryProdOn_nil {n : ℕ} (β : HomotopyWeldedBraidGroup n) :
    surgeryProdOn β [] = β := by simp [surgeryProdOn_def]

@[simp, grind =] lemma surgeryProdOn_cons {n : ℕ} (β : HomotopyWeldedBraidGroup n)
    (T : WTree n) (F : List (WTree n)) :
    surgeryProdOn β (T :: F) = surgeryProdOn (surgeryOn β T) F := by
  simp [surgeryProdOn_def, surgeryOn_def, mul_assoc]

/-- Surgery along any $w$-tree `T` lies in the head subgroup `headSubgroup n T.head`. -/
theorem surgery_mem_headSubgroup {n : ℕ} (T : WTree n) : T.surgery ∈ headSubgroup n T.head := by
  rcases T with ⟨head, side, body⟩; cases side
  · exact body.surgery_mem_headSubgroup head
  · exact (headSubgroup n head).inv_mem (body.surgery_mem_headSubgroup head)

/-- Surgery along any $w$-tree `T` lies in `pureSubgroup n`. -/
theorem surgery_mem_pureSubgroup {n : ℕ} (T : WTree n) : T.surgery ∈ pureSubgroup n :=
  headSubgroup_le_pureSubgroup n T.head (surgery_mem_headSubgroup T)

/-- Surgery along a list of $w$-trees whose heads all satisfy `P` lies in `headRangeSubgroup P`. -/
theorem surgeryProd_mem_headRangeSubgroup {n : ℕ} {P : Fin n → Prop} {F : List (WTree n)}
    (hF : ∀ T ∈ F, P T.head) : surgeryProd F ∈ headRangeSubgroup P := by
  induction F with
  | nil => exact (headRangeSubgroup P).one_mem
  | cons T F ih =>
    rw [surgeryProd_cons]
    exact (headRangeSubgroup P).mul_mem
      (headSubgroup_le_headRangeSubgroup (hF T List.mem_cons_self) (surgery_mem_headSubgroup T))
      (ih fun S hS ↦ hF S (List.mem_cons_of_mem T hS))

/-- Surgery along a list of $w$-trees all having head `i` lies in `headSubgroup n i`. -/
theorem surgeryProd_mem_headSubgroup {n : ℕ} {i : Fin n} {F : List (WTree n)}
    (hF : ∀ T ∈ F, T.head = i) : surgeryProd F ∈ headSubgroup n i := by
  induction F with
  | nil => exact (headSubgroup n i).one_mem
  | cons T F ih =>
    rw [surgeryProd_cons]
    exact (headSubgroup n i).mul_mem (hF T List.mem_cons_self ▸ surgery_mem_headSubgroup T)
      (ih fun S hS ↦ hF S (List.mem_cons_of_mem T hS))

/-- Surgery along any list of $w$-trees lies in `pureSubgroup n`. -/
theorem surgeryProd_mem_pureSubgroup {n : ℕ} (F : List (WTree n)) :
    surgeryProd F ∈ pureSubgroup n := by
  rw [pureSubgroup_eq_headRangeSubgroup]; exact surgeryProd_mem_headRangeSubgroup fun _ _ ↦ trivial

end WTree

end Surgery

/-! ### 3. Arrow Isotopy Invariance -/

section ArrowIso

namespace WTreeBranch

/-- Arrow isotopy on $w$-tree bodies, generated as an equivalence relation by involutive
double-twist cancellation on leaf and internal edges and congruence under branching. -/
inductive ArrowIso {n : ℕ} : WTreeBranch n → WTreeBranch n → Prop
  | /-- Reflexivity of arrow isotopy. -/
    refl (b : WTreeBranch n) : ArrowIso b b
  | /-- Symmetry of arrow isotopy. -/
    symm {b₁ b₂ : WTreeBranch n} : ArrowIso b₁ b₂ → ArrowIso b₂ b₁
  | /-- Transitivity of arrow isotopy. -/
    trans {b₁ b₂ b₃ : WTreeBranch n} : ArrowIso b₁ b₂ → ArrowIso b₂ b₃ → ArrowIso b₁ b₃
  | /-- Involutive cancellation of two twists on a leaf edge. -/
    leaf_twist_cancel (tail : Fin n) (side : AttachSide) (twists : ℕ) :
      ArrowIso (.leaf tail side (twists + 2)) (.leaf tail side twists)
  | /-- Involutive cancellation of two twists on an internal outgoing edge. -/
    branch_twist_cancel (l r : WTreeBranch n) (twists : ℕ) :
      ArrowIso (.branch l r (twists + 2)) (.branch l r twists)
  | /-- Congruence of arrow isotopy under trivalent branching. -/
    branch_congr {l₁ l₂ r₁ r₂ : WTreeBranch n} (twists : ℕ) :
      ArrowIso l₁ l₂ → ArrowIso r₁ r₂ → ArrowIso (.branch l₁ r₁ twists) (.branch l₂ r₂ twists)

/-- `WTreeBranch.ArrowIso` is an equivalence relation. -/
theorem arrowIso_equivalence (n : ℕ) : Equivalence (@ArrowIso n) :=
  ⟨ArrowIso.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Arrow-isotopic $w$-tree bodies yield identical surgery classes in `HomotopyWeldedBraidGroup n`.
-/
theorem surgery_eq_of_arrowIso {n : ℕ} (head : Fin n) {b₁ b₂ : WTreeBranch n}
    (h : b₁.ArrowIso b₂) : b₁.surgery head = b₂.surgery head := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | leaf_twist_cancel _ _ _ => simp [surgery_leaf, Nat.add_mod_right]
  | branch_twist_cancel _ _ _ => simp [surgery_branch, Nat.add_mod_right]
  | branch_congr _ _ _ ihl ihr => simp [surgery_branch, ihl, ihr]

end WTreeBranch

namespace WTree

/-- Arrow isotopy on $w$-trees, lifting `WTreeBranch.ArrowIso` on trees with matching head strand
and head attachment side. -/
inductive ArrowIso {n : ℕ} : WTree n → WTree n → Prop
  | /-- Lift a branch arrow isotopy to $w$-trees sharing `head` and `headSide`. -/
    body (head : Fin n) (headSide : AttachSide) {b₁ b₂ : WTreeBranch n} :
      b₁.ArrowIso b₂ → ArrowIso ⟨head, headSide, b₁⟩ ⟨head, headSide, b₂⟩

/-- Reflexivity of `WTree.ArrowIso`. -/
theorem ArrowIso.refl {n : ℕ} (T : WTree n) : T.ArrowIso T :=
  ArrowIso.body T.head T.headSide (.refl T.body)

/-- Symmetry of `WTree.ArrowIso`. -/
theorem ArrowIso.symm {n : ℕ} {T₁ T₂ : WTree n} (h : T₁.ArrowIso T₂) : T₂.ArrowIso T₁ := by
  cases h with | body head headSide hb => exact ArrowIso.body head headSide hb.symm

/-- Transitivity of `WTree.ArrowIso`. -/
theorem ArrowIso.trans {n : ℕ} {T₁ T₂ T₃ : WTree n} (h₁ : T₁.ArrowIso T₂) (h₂ : T₂.ArrowIso T₃) :
    T₁.ArrowIso T₃ := by
  cases h₁ with
  | body head headSide hb₁ =>
    cases h₂ with | body _ _ hb₂ => exact ArrowIso.body head headSide (hb₁.trans hb₂)

/-- `WTree.ArrowIso` is an equivalence relation. -/
theorem arrowIso_equivalence (n : ℕ) : Equivalence (@ArrowIso n) :=
  ⟨ArrowIso.refl, ArrowIso.symm, ArrowIso.trans⟩

/-- Arrow isotopy invariance: arrow-isotopic $w$-trees produce the same surgery in `hWB_n`. -/
theorem surgery_eq_of_arrowIso {n : ℕ} {T₁ T₂ : WTree n} (h : T₁.ArrowIso T₂) :
    T₁.surgery = T₂.surgery := by
  cases h with
  | body head headSide hb =>
    cases headSide
    · exact WTreeBranch.surgery_eq_of_arrowIso head hb
    · exact congrArg Inv.inv (WTreeBranch.surgery_eq_of_arrowIso head hb)

/-- Arrow isotopy invariance for surgery on an arbitrary homotopy welded braid `β`. -/
theorem surgeryOn_eq_of_arrowIso {n : ℕ} (β : HomotopyWeldedBraidGroup n) {T₁ T₂ : WTree n}
    (h : T₁.ArrowIso T₂) : surgeryOn β T₁ = surgeryOn β T₂ := by
  rw [surgeryOn_def, surgeryOn_def, surgery_eq_of_arrowIso h]

end WTree

end ArrowIso

/-! ### 4. Vanishing of Repeated $w$-Trees -/

section RepeatedVanishing

private def pureNormalChi {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Subgroup (HomotopyWeldedBraidGroup n) :=
  Subgroup.closure { x | ∃ w ∈ pureSubgroup n, x = w * chi i j hij * w⁻¹ }

private lemma conj_mem_pureNormalChi {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {w x : HomotopyWeldedBraidGroup n} (hw : w ∈ pureSubgroup n)
    (hx : x ∈ pureNormalChi i j hij) : w * x * w⁻¹ ∈ pureNormalChi i j hij := by
  refine Subgroup.closure_induction (fun y hy ↦ ?_) (by simp)
    (fun y z _ _ ihy ihz ↦ by
      rw [show w * (y * z) * w⁻¹ = (w * y * w⁻¹) * (w * z * w⁻¹) by group]
      exact (pureNormalChi i j hij).mul_mem ihy ihz)
    (fun y _ ihy ↦ by
      rw [show w * y⁻¹ * w⁻¹ = (w * y * w⁻¹)⁻¹ by group]
      exact (pureNormalChi i j hij).inv_mem ihy) hx
  rcases hy with ⟨v, hv, rfl⟩
  exact Subgroup.subset_closure ⟨w * v, (pureSubgroup n).mul_mem hw hv, by group⟩

private lemma commute_of_mem_pureNormalChi {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {a b : HomotopyWeldedBraidGroup n}
    (ha : a ∈ pureNormalChi i j hij) (hb : b ∈ pureNormalChi i j hij) : Commute a b := by
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (Commute.one_left b)
    (fun _ _ _ _ ihx ihy ↦ ihx.mul_left ihy) (fun _ _ ihx ↦ ihx.inv_left) ha
  refine Subgroup.closure_induction (fun y hy ↦ ?_) (Commute.one_right x)
    (fun _ _ _ _ ihy ihz ↦ ihy.mul_right ihz) (fun _ _ ihy ↦ ihy.inv_right) hb
  rcases hx with ⟨w₁, hw₁, rfl⟩; rcases hy with ⟨w₂, hw₂, rfl⟩
  have hw12 := (pureSubgroup n).mul_mem ((pureSubgroup n).inv_mem hw₁) hw₂
  have h := congrArg (MulAut.conj w₁) (commute_chi_conj_chi i j hij hw12).eq
  simpa [Commute, SemiconjBy, MulAut.conj_apply, mul_assoc] using h

private lemma surgery_mem_pureNormalChi {n : ℕ} {head j : Fin n} (hij : head ≠ j)
    {b : WTreeBranch n} (hj : j ∈ b.tails) : b.surgery head ∈ pureNormalChi head j hij := by
  induction b with
  | leaf tail _ _ =>
    rcases List.mem_singleton.mp hj with rfl
    have hgen : chi head j hij ∈ pureNormalChi head j hij :=
      Subgroup.subset_closure ⟨1, (pureSubgroup n).one_mem, by simp⟩
    simp only [WTreeBranch.surgery_leaf, hij, ↓reduceDIte]
    split_ifs; exacts [hgen, (pureNormalChi head j hij).inv_mem hgen]
  | branch l r _ ihl ihr =>
    simp only [WTreeBranch.tails_branch, List.mem_append] at hj
    have hc : l.surgery head * (r.surgery head)⁻¹ * (l.surgery head)⁻¹ * r.surgery head ∈
        pureNormalChi head j hij := by
      rcases hj with hjl | hjr
      · have hal := ihl hjl
        have hconj := conj_mem_pureNormalChi hij
          ((pureSubgroup n).inv_mem (r.surgery_mem_pureSubgroup head))
          ((pureNormalChi head j hij).inv_mem hal)
        rw [inv_inv] at hconj
        rw [show l.surgery head * (r.surgery head)⁻¹ * (l.surgery head)⁻¹ * r.surgery head =
            l.surgery head * ((r.surgery head)⁻¹ * (l.surgery head)⁻¹ * r.surgery head) by group]
        exact (pureNormalChi head j hij).mul_mem hal hconj
      · have hbr := ihr hjr
        exact (pureNormalChi head j hij).mul_mem
          (conj_mem_pureNormalChi hij (l.surgery_mem_pureSubgroup head)
            ((pureNormalChi head j hij).inv_mem hbr)) hbr
    simp only [WTreeBranch.surgery_branch]
    split_ifs; exacts [hc, (pureNormalChi head j hij).inv_mem hc]

private lemma surgery_eq_one_of_head_mem_tails {n : ℕ} {head : Fin n} {b : WTreeBranch n}
    (h : head ∈ b.tails) : b.surgery head = 1 := by
  induction b with
  | leaf _ _ _ => simp [WTreeBranch.surgery_leaf, List.mem_singleton.mp h]
  | branch l r _ ihl ihr =>
    simp only [WTreeBranch.tails_branch, List.mem_append] at h
    rcases h with hl | hr
    · simp [WTreeBranch.surgery_branch, ihl hl]
    · simp [WTreeBranch.surgery_branch, ihr hr]

private lemma surgery_eq_one_of_not_nodup_tails {n : ℕ} (head : Fin n) {b : WTreeBranch n}
    (h : ¬ b.tails.Nodup) : b.surgery head = 1 := by
  induction b with
  | leaf tail _ _ => exact absurd (List.nodup_singleton tail) h
  | branch l r _ ihl ihr =>
    rw [WTreeBranch.tails_branch, List.nodup_append] at h
    by_cases hl : l.tails.Nodup
    · by_cases hr : r.tails.Nodup
      · have hex : ∃ j ∈ l.tails, j ∈ r.tails := by
          by_contra hnone; push Not at hnone
          exact h ⟨hl, hr, fun a ha b hb hab ↦ hnone a ha (hab ▸ hb)⟩
        rcases hex with ⟨j, hjl, hjr⟩
        by_cases hij : head = j
        · subst hij; simp [WTreeBranch.surgery_branch, surgery_eq_one_of_head_mem_tails hjl]
        · have hcomm := commute_of_mem_pureNormalChi hij
            (surgery_mem_pureNormalChi hij hjl) (surgery_mem_pureNormalChi hij hjr)
          have h1 : l.surgery head * (r.surgery head)⁻¹ * (l.surgery head)⁻¹ * r.surgery head =
              1 := by rw [hcomm.inv_right.eq]; group
          simp [WTreeBranch.surgery_branch, h1]
      · simp [WTreeBranch.surgery_branch, ihr hr]
    · simp [WTreeBranch.surgery_branch, ihl hl]

namespace WTree

/-- Vanishing of repeated $w$-trees: surgery along any repeated $w$-tree is trivial in `hWB_n`. -/
theorem surgery_eq_one_of_isRepeated {n : ℕ} {T : WTree n} (h : T.IsRepeated) :
    T.surgery = 1 := by
  rw [isRepeated_iff, endpoints_def, tails_def, List.nodup_cons] at h
  have hbody : T.body.surgery T.head = 1 := by
    by_cases hmem : T.head ∈ T.body.tails
    · exact surgery_eq_one_of_head_mem_tails hmem
    · exact surgery_eq_one_of_not_nodup_tails T.head fun hnd ↦ h ⟨hmem, hnd⟩
  rcases T with ⟨head, side, body⟩; cases side <;> simp [hbody]

/-- Surgery along a repeated $w$-tree leaves any homotopy welded braid unchanged in `hWB_n`. -/
theorem surgeryOn_eq_self_of_isRepeated {n : ℕ} (β : HomotopyWeldedBraidGroup n) {T : WTree n}
    (h : T.IsRepeated) : surgeryOn β T = β := by
  rw [surgeryOn_def, surgery_eq_one_of_isRepeated h, mul_one]

/-- Every $w$-tree on `n` strands of degree `≥ n` has trivial surgery in `hWB_n`. -/
theorem surgery_eq_one_of_le_degree {n : ℕ} {T : WTree n} (h : n ≤ T.degree) : T.surgery = 1 :=
  surgery_eq_one_of_isRepeated (isRepeated_of_le_degree T h)

end WTree

end RepeatedVanishing

/-! ### 5. Local Endpoint Manipulations (Reversal and Exchanges) -/

section EndpointManipulations

namespace WTreeBranch

/-- Adds `k` twists to the root (outgoing) edge of a $w$-tree body. -/
def addRootTwists {n : ℕ} (k : ℕ) : WTreeBranch n → WTreeBranch n
  | .leaf tail side twists => .leaf tail side (twists + k)
  | .branch l r twists => .branch l r (twists + k)

@[simp, grind =] lemma numTrivalent_addRootTwists {n : ℕ} (k : ℕ) (b : WTreeBranch n) :
    (b.addRootTwists k).numTrivalent = b.numTrivalent := by cases b <;> rfl

@[simp, grind =] lemma tails_addRootTwists {n : ℕ} (k : ℕ) (b : WTreeBranch n) :
    (b.addRootTwists k).tails = b.tails := by cases b <;> rfl

/-- Adding a single twist to the root edge of a $w$-tree body inverts its surgery in `hWB_n`. -/
@[simp, grind =] theorem surgery_addRootTwists_one {n : ℕ} (head : Fin n) (b : WTreeBranch n) :
    (b.addRootTwists 1).surgery head = (b.surgery head)⁻¹ := by
  cases b with
  | leaf tail side twists =>
    simp only [addRootTwists, surgery_leaf]
    split_ifs with h h1 h2; exacts [inv_one.symm, by omega, (inv_inv _).symm, rfl, by omega]
  | branch l r twists =>
    simp only [addRootTwists, surgery_branch]
    split_ifs with h1 h2; exacts [by omega, (inv_inv _).symm, rfl, by omega]

/-- Flips the attachment side of every tail leaf in a $w$-tree body. -/
def reverseTails {n : ℕ} : WTreeBranch n → WTreeBranch n
  | .leaf tail side twists => .leaf tail side.flip twists
  | .branch l r twists => .branch l.reverseTails r.reverseTails twists

@[simp, grind =] lemma numTrivalent_reverseTails {n : ℕ} (b : WTreeBranch n) :
    b.reverseTails.numTrivalent = b.numTrivalent := by
  induction b with | leaf _ _ _ => rfl | branch _ _ _ ihl ihr => simp [reverseTails, ihl, ihr]

@[simp, grind =] lemma tails_reverseTails {n : ℕ} (b : WTreeBranch n) :
    b.reverseTails.tails = b.tails := by
  induction b with | leaf _ _ _ => rfl | branch _ _ _ ihl ihr => simp [reverseTails, ihl, ihr]

/-- Reversing tail attachment sides leaves the surgery class of a $w$-tree body unchanged. -/
@[simp, grind =] theorem surgery_reverseTails {n : ℕ} (head : Fin n) (b : WTreeBranch n) :
    b.reverseTails.surgery head = b.surgery head := by
  induction b with | leaf _ _ _ => rfl | branch _ _ _ ihl ihr => simp [reverseTails, ihl, ihr]

end WTreeBranch

namespace WTree

/-- Flips the sign of a $w$-tree by inserting one twist on its root edge, preserving `head`,
`headSide`, `degree`, and `tails`. -/
def flip {n : ℕ} (T : WTree n) : WTree n := ⟨T.head, T.headSide, T.body.addRootTwists 1⟩

/-- Definitional formula for `WTree.flip`. -/
lemma flip_def {n : ℕ} (T : WTree n) :
    T.flip = ⟨T.head, T.headSide, T.body.addRootTwists 1⟩ := (rfl)

@[simp, grind =] lemma head_flip {n : ℕ} (T : WTree n) : T.flip.head = T.head := (rfl)

@[simp, grind =] lemma headSide_flip {n : ℕ} (T : WTree n) : T.flip.headSide = T.headSide := (rfl)

@[simp, grind =] lemma degree_flip {n : ℕ} (T : WTree n) : T.flip.degree = T.degree := by
  simp [flip_def, degree_def]

@[simp, grind =] lemma tails_flip {n : ℕ} (T : WTree n) : T.flip.tails = T.tails := by
  simp [flip_def, tails_def]

/-- Flipping a $w$-tree inverts its surgery in `HomotopyWeldedBraidGroup n`. -/
@[simp, grind =] theorem surgery_flip {n : ℕ} (T : WTree n) : T.flip.surgery = (T.surgery)⁻¹ := by
  rcases T with ⟨head, side, body⟩; cases side <;> simp [flip_def]

/-- Head reversal: flips the head attachment side and inserts a compensating twist at the root. -/
def reverseHead {n : ℕ} (T : WTree n) : WTree n :=
  ⟨T.head, T.headSide.flip, T.body.addRootTwists 1⟩

/-- Definitional formula for `WTree.reverseHead`. -/
lemma reverseHead_def {n : ℕ} (T : WTree n) :
    T.reverseHead = ⟨T.head, T.headSide.flip, T.body.addRootTwists 1⟩ := (rfl)

@[simp, grind =] lemma head_reverseHead {n : ℕ} (T : WTree n) : T.reverseHead.head = T.head := (rfl)

@[simp, grind =] lemma degree_reverseHead {n : ℕ} (T : WTree n) :
    T.reverseHead.degree = T.degree := by simp [reverseHead_def, degree_def]

@[simp, grind =] lemma tails_reverseHead {n : ℕ} (T : WTree n) :
    T.reverseHead.tails = T.tails := by simp [reverseHead_def, tails_def]

/-- Head reversal preserves the surgery class of a $w$-tree in `HomotopyWeldedBraidGroup n`. -/
@[simp, grind =] theorem surgery_reverseHead {n : ℕ} (T : WTree n) :
    T.reverseHead.surgery = T.surgery := by
  rcases T with ⟨head, side, body⟩; cases side <;> simp [reverseHead_def]

/-- Tail reversal: reverses the attachment sides of all tails of a $w$-tree. -/
def reverseTailSides {n : ℕ} (T : WTree n) : WTree n := ⟨T.head, T.headSide, T.body.reverseTails⟩

/-- Definitional formula for `WTree.reverseTailSides`. -/
lemma reverseTailSides_def {n : ℕ} (T : WTree n) :
    T.reverseTailSides = ⟨T.head, T.headSide, T.body.reverseTails⟩ := (rfl)

@[simp, grind =] lemma head_reverseTailSides {n : ℕ} (T : WTree n) :
    T.reverseTailSides.head = T.head := (rfl)

@[simp, grind =] lemma degree_reverseTailSides {n : ℕ} (T : WTree n) :
    T.reverseTailSides.degree = T.degree := by simp [reverseTailSides_def, degree_def]

@[simp, grind =] lemma tails_reverseTailSides {n : ℕ} (T : WTree n) :
    T.reverseTailSides.tails = T.tails := by simp [reverseTailSides_def, tails_def]

/-- Tail reversal preserves the surgery class of a $w$-tree in `HomotopyWeldedBraidGroup n`. -/
@[simp, grind =] theorem surgery_reverseTailSides {n : ℕ} (T : WTree n) :
    T.reverseTailSides.surgery = T.surgery := by
  rcases T with ⟨head, side, body⟩; cases side <;> simp [reverseTailSides_def]

end WTree

private def headAvoid {n : ℕ} (i k : Fin n) : Subgroup (HomotopyWeldedBraidGroup n) :=
  Subgroup.closure { x | ∃ (j : Fin n) (hij : i ≠ j), j ≠ k ∧ x = chi i j hij }

private lemma commute_headAvoid {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {u v : HomotopyWeldedBraidGroup n} (hu : u ∈ headAvoid i k) (hv : v ∈ headAvoid k i) :
    Commute u v := by
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (Commute.one_left v)
    (fun _ _ _ _ ihx ihy ↦ ihx.mul_left ihy) (fun _ _ ihx ↦ ihx.inv_left) hu
  refine Subgroup.closure_induction (fun y hy ↦ ?_) (Commute.one_right x)
    (fun _ _ _ _ ihy ihz ↦ ihy.mul_right ihz) (fun _ _ ihy ↦ ihy.inv_right) hv
  rcases hx with ⟨j, hij, hjk, rfl⟩; rcases hy with ⟨l, hkl, hli, rfl⟩
  by_cases hjl : j = l
  · subst hjl; exact commute_chi_same_tail hij hkl hik
  · exact commute_chi_of_disjoint hij hkl hik hli.symm hjk hjl

private lemma surgery_mem_headAvoid {n : ℕ} {head k : Fin n} {b : WTreeBranch n}
    (hk : k ∉ b.tails) : b.surgery head ∈ headAvoid head k := by
  induction b with
  | leaf tail _ _ =>
    have htk : tail ≠ k := fun h ↦ hk (h ▸ List.mem_singleton_self tail)
    simp only [WTreeBranch.surgery_leaf]; split_ifs with h _
    · exact (headAvoid head k).one_mem
    · exact Subgroup.subset_closure ⟨tail, h, htk, rfl⟩
    · exact (headAvoid head k).inv_mem (Subgroup.subset_closure ⟨tail, h, htk, rfl⟩)
  | branch _ _ _ ihl ihr =>
    simp only [WTreeBranch.tails_branch, List.mem_append, not_or] at hk
    have hc := comm_mem_subgroup (ihl hk.1) (ihr hk.2)
    simp only [WTreeBranch.surgery_branch]; split_ifs; exacts [hc, (headAvoid head k).inv_mem hc]

private lemma tree_surgery_mem_headAvoid {n : ℕ} {T : WTree n} {k : Fin n}
    (hk : k ∉ T.tails) : T.surgery ∈ headAvoid T.head k := by
  rcases T with ⟨head, side, body⟩; cases side
  · exact surgery_mem_headAvoid hk
  · exact (headAvoid head k).inv_mem (surgery_mem_headAvoid hk)

private def WTree.normBody {n : ℕ} (T : WTree n) : WTreeBranch n :=
  match T.headSide with | .left => T.body | .right => T.body.addRootTwists 1

private lemma WTree.numTrivalent_normBody {n : ℕ} (T : WTree n) :
    T.normBody.numTrivalent = T.body.numTrivalent := by
  rcases T with ⟨_, side, _⟩; cases side <;> simp [WTree.normBody]

private lemma WTree.tails_normBody {n : ℕ} (T : WTree n) : T.normBody.tails = T.tails := by
  rcases T with ⟨_, side, _⟩; cases side <;> simp [WTree.normBody, WTree.tails_def]

private lemma WTree.surgery_normBody {n : ℕ} (T : WTree n) :
    T.normBody.surgery T.head = T.surgery := by
  rcases T with ⟨_, side, _⟩; cases side <;> simp [WTree.normBody]

private def repeatedBranch {n : ℕ} (k : Fin n) : ℕ → WTreeBranch n
  | 0 => .leaf k .left 0
  | m + 1 => .branch (.leaf k .left 0) (repeatedBranch k m) 0

private lemma numTrivalent_repeatedBranch {n : ℕ} (k : Fin n) (m : ℕ) :
    (repeatedBranch k m).numTrivalent = m := by
  induction m with | zero => rfl | succ m ih => simp [repeatedBranch, ih]

private lemma mem_tails_repeatedBranch {n : ℕ} (k : Fin n) (m : ℕ) :
    k ∈ (repeatedBranch k m).tails := by cases m <;> simp [repeatedBranch]

private lemma chi_conj_chi_of_ne {n : ℕ} {i j k : Fin n} (hik : i ≠ k) (hij : i ≠ j)
    (hjk : j ≠ k) :
    chi i j hij * chi k i hik.symm * (chi i j hij)⁻¹ =
      (chi k j hjk.symm)⁻¹ * chi k i hik.symm * chi k j hjk.symm := by
  have hcomm1 := (commute_chi_mul_chi hik.symm hij hjk.symm).eq
  calc chi i j hij * chi k i hik.symm * (chi i j hij)⁻¹
      = (chi k j hjk.symm)⁻¹ * ((chi k j hjk.symm * chi i j hij) * chi k i hik.symm) *
          (chi i j hij)⁻¹ := by group
    _ = (chi k j hjk.symm)⁻¹ * (chi k i hik.symm * (chi k j hjk.symm * chi i j hij)) *
          (chi i j hij)⁻¹ := by rw [hcomm1]
    _ = (chi k j hjk.symm)⁻¹ * chi k i hik.symm * chi k j hjk.symm := by group

private lemma conj_chi_headAvoid_inv {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {x a : HomotopyWeldedBraidGroup n} (hx : x ∈ headAvoid i k) (ha : a ∈ headAvoid k i)
    (h : x * chi k i hik.symm * x⁻¹ = a⁻¹ * chi k i hik.symm * a) :
    x⁻¹ * chi k i hik.symm * x = a * chi k i hik.symm * a⁻¹ := by
  have hxa := commute_headAvoid hik hx ha
  have h1 : x * (a * chi k i hik.symm * a⁻¹) * x⁻¹ = chi k i hik.symm := by
    calc x * (a * chi k i hik.symm * a⁻¹) * x⁻¹
        = (x * a) * chi k i hik.symm * (a⁻¹ * x⁻¹) := by group
      _ = (a * x) * chi k i hik.symm * (x⁻¹ * a⁻¹) := by rw [hxa.eq, hxa.inv_left.inv_right.eq]
      _ = a * (x * chi k i hik.symm * x⁻¹) * a⁻¹ := by group
      _ = a * (a⁻¹ * chi k i hik.symm * a) * a⁻¹ := by rw [h]
      _ = chi k i hik.symm := by group
  calc x⁻¹ * chi k i hik.symm * x
      = x⁻¹ * (x * (a * chi k i hik.symm * a⁻¹) * x⁻¹) * x := by rw [h1]
    _ = a * chi k i hik.symm * a⁻¹ := by group

private lemma conj_chi_headAvoid_mul {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {x y a b : HomotopyWeldedBraidGroup n} (hx : x ∈ headAvoid i k) (hb : b ∈ headAvoid k i)
    (h1 : x * chi k i hik.symm * x⁻¹ = a⁻¹ * chi k i hik.symm * a)
    (h2 : y * chi k i hik.symm * y⁻¹ = b⁻¹ * chi k i hik.symm * b) :
    (x * y) * chi k i hik.symm * (x * y)⁻¹ = (a * b)⁻¹ * chi k i hik.symm * (a * b) := by
  have hxb := commute_headAvoid hik hx hb
  calc (x * y) * chi k i hik.symm * (x * y)⁻¹
      = x * (y * chi k i hik.symm * y⁻¹) * x⁻¹ := by group
    _ = (x * b⁻¹) * chi k i hik.symm * (b * x⁻¹) := by rw [h2]; group
    _ = (b⁻¹ * x) * chi k i hik.symm * (x⁻¹ * b) := by rw [hxb.inv_right.eq, hxb.inv_left.eq]
    _ = b⁻¹ * (x * chi k i hik.symm * x⁻¹) * b := by group
    _ = (a * b)⁻¹ * chi k i hik.symm * (a * b) := by rw [h1]; group

private lemma branch_surgery_conj_chi {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {u : WTreeBranch n} (hi : i ∉ u.tails) (hk : k ∉ u.tails) :
    u.surgery i * chi k i hik.symm * (u.surgery i)⁻¹ =
      (u.surgery k)⁻¹ * chi k i hik.symm * u.surgery k := by
  induction u with
  | leaf tail _ _ =>
    have hij : i ≠ tail := fun h ↦ hi (h ▸ List.mem_singleton_self tail)
    have hkj : k ≠ tail := fun h ↦ hk (h ▸ List.mem_singleton_self tail)
    simp only [WTreeBranch.surgery_leaf, hij, hkj, ↓reduceDIte]
    have hbase := chi_conj_chi_of_ne hik hij hkj.symm
    split_ifs
    · exact hbase
    · simpa only [inv_inv] using conj_chi_headAvoid_inv hik
        (Subgroup.subset_closure ⟨tail, hij, hkj.symm, rfl⟩)
        (Subgroup.subset_closure ⟨tail, hkj, hij.symm, rfl⟩) hbase
  | branch l r _ ihl ihr =>
    simp only [WTreeBranch.tails_branch, List.mem_append, not_or] at hi hk
    have hl_eq := ihl hi.1 hk.1; have hr_eq := ihr hi.2 hk.2
    have hxl := surgery_mem_headAvoid (head := i) hk.1
    have hxr := surgery_mem_headAvoid (head := i) hk.2
    have hal := surgery_mem_headAvoid (head := k) hi.1
    have har := surgery_mem_headAvoid (head := k) hi.2
    have hxl_inv : (l.surgery i)⁻¹ * chi k i hik.symm * ((l.surgery i)⁻¹)⁻¹ =
        ((l.surgery k)⁻¹)⁻¹ * chi k i hik.symm * (l.surgery k)⁻¹ := by
      simpa only [inv_inv] using conj_chi_headAvoid_inv hik hxl hal hl_eq
    have hxr_inv : (r.surgery i)⁻¹ * chi k i hik.symm * ((r.surgery i)⁻¹)⁻¹ =
        ((r.surgery k)⁻¹)⁻¹ * chi k i hik.symm * (r.surgery k)⁻¹ := by
      simpa only [inv_inv] using conj_chi_headAvoid_inv hik hxr har hr_eq
    have h12 := conj_chi_headAvoid_mul hik hxl ((headAvoid k i).inv_mem har) hl_eq hxr_inv
    have h123 := conj_chi_headAvoid_mul hik
      ((headAvoid i k).mul_mem hxl ((headAvoid i k).inv_mem hxr))
      ((headAvoid k i).inv_mem hal) h12 hxl_inv
    have hcomm := conj_chi_headAvoid_mul hik
      ((headAvoid i k).mul_mem ((headAvoid i k).mul_mem hxl ((headAvoid i k).inv_mem hxr))
        ((headAvoid i k).inv_mem hxl)) har h123 hr_eq
    simp only [WTreeBranch.surgery_branch]; split_ifs
    · exact hcomm
    · simpa only [inv_inv] using conj_chi_headAvoid_inv hik
        (comm_mem_subgroup hxl hxr) (comm_mem_subgroup hal har) hcomm

private def graftBranch {n : ℕ} (i : Fin n) (u : WTreeBranch n) :
    WTreeBranch n → WTreeBranch n
  | .leaf tail side twists =>
      if tail = i then .branch u (.leaf tail side twists) 0 else .leaf tail side twists
  | .branch l r twists => .branch (graftBranch i u l) (graftBranch i u r) twists

private lemma graftBranch_eq_self_of_not_mem {n : ℕ} {i : Fin n} (u : WTreeBranch n)
    {b : WTreeBranch n} (hi : i ∉ b.tails) : graftBranch i u b = b := by
  induction b with
  | leaf tail _ _ =>
    have hne : tail ≠ i := fun h ↦ hi (h ▸ List.mem_singleton_self tail)
    simp [graftBranch, hne]
  | branch _ _ _ ihl ihr =>
    simp only [WTreeBranch.tails_branch, List.mem_append, not_or] at hi
    simp [graftBranch, ihl hi.1, ihr hi.2]

private lemma numTrivalent_graftBranch {n : ℕ} {i : Fin n} (u : WTreeBranch n)
    {b : WTreeBranch n} (hnd : b.tails.Nodup) (hi : i ∈ b.tails) :
    (graftBranch i u b).numTrivalent = b.numTrivalent + u.numTrivalent + 1 := by
  induction b with
  | leaf _ _ _ => simp [graftBranch, (List.mem_singleton.mp hi).symm]
  | branch l r _ ihl ihr =>
    rw [WTreeBranch.tails_branch, List.nodup_append] at hnd
    simp only [WTreeBranch.tails_branch, List.mem_append] at hi
    rcases hi with hil | hir
    · have hnir : i ∉ r.tails := fun hr ↦ hnd.2.2 i hil i hr rfl
      rw [graftBranch, graftBranch_eq_self_of_not_mem u hnir, WTreeBranch.numTrivalent_branch,
        ihl hnd.1 hil, WTreeBranch.numTrivalent_branch]; omega
    · have hnil : i ∉ l.tails := fun hl ↦ hnd.2.2 i hl i hir rfl
      rw [graftBranch, graftBranch_eq_self_of_not_mem u hnil, WTreeBranch.numTrivalent_branch,
        ihr hnd.2.1 hir, WTreeBranch.numTrivalent_branch]; omega

private lemma parity_comm_of_conj_eq {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {x c c' : HomotopyWeldedBraidGroup n} (twists : ℕ)
    (hc : c ∈ pureNormalChi k i hik.symm) (hc' : c' ∈ pureNormalChi k i hik.symm)
    (hxc : x⁻¹ * c * x = c * c'⁻¹) :
    (if twists % 2 = 0 then c' else c'⁻¹) =
      x⁻¹ * (if twists % 2 = 0 then c else c⁻¹)⁻¹ * x *
        (if twists % 2 = 0 then c else c⁻¹) := by
  split_ifs
  · exact Eq.symm <| calc x⁻¹ * c⁻¹ * x * c = (x⁻¹ * c * x)⁻¹ * c := by group
      _ = (c * c'⁻¹)⁻¹ * c := by rw [hxc]
      _ = c' := by group
  · have hcc' := commute_of_mem_pureNormalChi hik.symm hc
      ((pureNormalChi k i hik.symm).inv_mem hc')
    exact Eq.symm <| calc x⁻¹ * (c⁻¹)⁻¹ * x * c⁻¹ = (x⁻¹ * c * x) * c⁻¹ := by group
      _ = (c * c'⁻¹) * c⁻¹ := by rw [hxc]
      _ = (c'⁻¹ * c) * c⁻¹ := by rw [hcc'.eq]
      _ = c'⁻¹ := by group

private lemma surgery_graftBranch {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {u : WTreeBranch n} (hui : i ∉ u.tails) (huk : k ∉ u.tails)
    {b : WTreeBranch n} (hnd : b.tails.Nodup) (hbi : i ∈ b.tails) :
    (graftBranch i u b).surgery k =
      (u.surgery i)⁻¹ * (b.surgery k)⁻¹ * u.surgery i * b.surgery k := by
  set x := u.surgery i; set a := u.surgery k
  have hx_av : x ∈ headAvoid i k := surgery_mem_headAvoid huk
  have ha_av : a ∈ headAvoid k i := surgery_mem_headAvoid hui
  have hx_pure : x ∈ pureSubgroup n := u.surgery_mem_pureSubgroup i
  have hconj_chi : x⁻¹ * chi k i hik.symm * x = a * chi k i hik.symm * a⁻¹ :=
    conj_chi_headAvoid_inv hik hx_av ha_av (branch_surgery_conj_chi hik hui huk)
  have hinv_conj : ∀ {w y : HomotopyWeldedBraidGroup n}, w ∈ pureSubgroup n →
      y ∈ pureNormalChi k i hik.symm → w⁻¹ * y * w ∈ pureNormalChi k i hik.symm := fun hw hy ↦ by
    simpa only [inv_inv] using conj_mem_pureNormalChi hik.symm ((pureSubgroup n).inv_mem hw) hy
  induction b with
  | leaf tail side twists =>
    rcases (List.mem_singleton.mp hbi).symm with rfl
    simp only [graftBranch, ↓reduceIte, WTreeBranch.surgery_branch, Nat.zero_mod,
      WTreeBranch.surgery_leaf, hik.symm, ↓reduceDIte]
    split_ifs
    · calc a * (chi k tail hik.symm)⁻¹ * a⁻¹ * chi k tail hik.symm
          = (a * chi k tail hik.symm * a⁻¹)⁻¹ * chi k tail hik.symm := by group
        _ = (x⁻¹ * chi k tail hik.symm * x)⁻¹ * chi k tail hik.symm := by rw [← hconj_chi]
        _ = x⁻¹ * (chi k tail hik.symm)⁻¹ * x * chi k tail hik.symm := by group
    · calc a * ((chi k tail hik.symm)⁻¹)⁻¹ * a⁻¹ * (chi k tail hik.symm)⁻¹
          = (a * chi k tail hik.symm * a⁻¹) * (chi k tail hik.symm)⁻¹ := by group
        _ = (x⁻¹ * chi k tail hik.symm * x) * (chi k tail hik.symm)⁻¹ := by rw [← hconj_chi]
        _ = x⁻¹ * ((chi k tail hik.symm)⁻¹)⁻¹ * x * (chi k tail hik.symm)⁻¹ := by group
  | branch l r twists ihl ihr =>
    rw [WTreeBranch.tails_branch, List.nodup_append] at hnd
    simp only [WTreeBranch.tails_branch, List.mem_append] at hbi
    set p := l.surgery k; set q := r.surgery k
    have hp_pure : p ∈ pureSubgroup n := l.surgery_mem_pureSubgroup k
    have hq_pure : q ∈ pureSubgroup n := r.surgery_mem_pureSubgroup k
    rcases hbi with hil | hir
    · have hnir : i ∉ r.tails := fun hr ↦ hnd.2.2 i hil i hr rfl
      have hxq := commute_headAvoid hik hx_av (surgery_mem_headAvoid hnir)
      have hp_norm : p ∈ pureNormalChi k i hik.symm := surgery_mem_pureNormalChi hik.symm hil
      set p' := (graftBranch i u l).surgery k
      have hp'_eq : p' = x⁻¹ * p⁻¹ * x * p := ihl hnd.1 hil
      have hp'_norm : p' ∈ pureNormalChi k i hik.symm := by
        rw [hp'_eq]
        exact (pureNormalChi k i hik.symm).mul_mem
          (hinv_conj hx_pure ((pureNormalChi k i hik.symm).inv_mem hp_norm)) hp_norm
      have hxp : x⁻¹ * p * x = p * p'⁻¹ := by rw [hp'_eq]; group
      have hqp_norm := hinv_conj hq_pure ((pureNormalChi k i hik.symm).inv_mem hp_norm)
      have hqp'_norm := hinv_conj hq_pure hp'_norm
      have hqp'i_norm := hinv_conj hq_pure ((pureNormalChi k i hik.symm).inv_mem hp'_norm)
      set c := p * q⁻¹ * p⁻¹ * q; set c' := p' * q⁻¹ * p'⁻¹ * q
      have hc_norm : c ∈ pureNormalChi k i hik.symm := by
        rw [show c = p * (q⁻¹ * p⁻¹ * q) by simp only [c]; group]
        exact (pureNormalChi k i hik.symm).mul_mem hp_norm hqp_norm
      have hc'_norm : c' ∈ pureNormalChi k i hik.symm := by
        rw [show c' = p' * (q⁻¹ * p'⁻¹ * q) by simp only [c']; group]
        exact (pureNormalChi k i hik.symm).mul_mem hp'_norm hqp'i_norm
      have hxc : x⁻¹ * c * x = c * c'⁻¹ := by
        have hstep : x⁻¹ * c * x = p * p'⁻¹ * (q⁻¹ * p' * q) * (q⁻¹ * p⁻¹ * q) := by
          calc x⁻¹ * (p * q⁻¹ * p⁻¹ * q) * x
              = (x⁻¹ * p * x) * (x⁻¹ * q⁻¹ * x) * (x⁻¹ * p * x)⁻¹ * (x⁻¹ * q * x) := by group
            _ = (p * p'⁻¹) * q⁻¹ * (p * p'⁻¹)⁻¹ * q := by
                rw [hxp, hxq.inv_left.inv_right.eq, inv_mul_cancel_right,
                  hxq.inv_left.eq, inv_mul_cancel_right]
            _ = p * p'⁻¹ * (q⁻¹ * p' * q) * (q⁻¹ * p⁻¹ * q) := by group
        have h1 := commute_of_mem_pureNormalChi hik.symm
          ((pureNormalChi k i hik.symm).inv_mem hp'_norm) hqp_norm
        have h2 := commute_of_mem_pureNormalChi hik.symm hqp'_norm hqp_norm
        have h3 := commute_of_mem_pureNormalChi hik.symm
          ((pureNormalChi k i hik.symm).inv_mem hp'_norm) hqp'_norm
        calc x⁻¹ * c * x
            = p * (p'⁻¹ * ((q⁻¹ * p' * q) * (q⁻¹ * p⁻¹ * q))) := by rw [hstep]; group
          _ = p * ((p'⁻¹ * (q⁻¹ * p⁻¹ * q)) * (q⁻¹ * p' * q)) := by rw [h2.eq]; group
          _ = (p * (q⁻¹ * p⁻¹ * q)) * (p'⁻¹ * (q⁻¹ * p' * q)) := by rw [h1.eq]; group
          _ = (p * (q⁻¹ * p⁻¹ * q)) * ((q⁻¹ * p' * q) * p'⁻¹) := by rw [h3.eq]
          _ = c * c'⁻¹ := by simp only [c, c']; group
      rw [graftBranch, graftBranch_eq_self_of_not_mem u hnir, WTreeBranch.surgery_branch,
        WTreeBranch.surgery_branch]
      exact parity_comm_of_conj_eq hik twists hc_norm hc'_norm hxc
    · have hnil : i ∉ l.tails := fun hl ↦ hnd.2.2 i hl i hir rfl
      have hxp := commute_headAvoid hik hx_av (surgery_mem_headAvoid hnil)
      have hq_norm : q ∈ pureNormalChi k i hik.symm := surgery_mem_pureNormalChi hik.symm hir
      set q' := (graftBranch i u r).surgery k
      have hq'_eq : q' = x⁻¹ * q⁻¹ * x * q := ihr hnd.2.1 hir
      have hq'_norm : q' ∈ pureNormalChi k i hik.symm := by
        rw [hq'_eq]
        exact (pureNormalChi k i hik.symm).mul_mem
          (hinv_conj hx_pure ((pureNormalChi k i hik.symm).inv_mem hq_norm)) hq_norm
      have hxq_inv : x⁻¹ * q⁻¹ * x = q' * q⁻¹ := by rw [hq'_eq]; group
      have hxq : x⁻¹ * q * x = q * q'⁻¹ := by rw [hq'_eq]; group
      have hpq_norm := conj_mem_pureNormalChi hik.symm hp_pure
        ((pureNormalChi k i hik.symm).inv_mem hq_norm)
      have hpq'_norm := conj_mem_pureNormalChi hik.symm hp_pure hq'_norm
      set c := p * q⁻¹ * p⁻¹ * q; set c' := p * q'⁻¹ * p⁻¹ * q'
      have hc_norm : c ∈ pureNormalChi k i hik.symm :=
        (pureNormalChi k i hik.symm).mul_mem hpq_norm hq_norm
      have hc'_norm : c' ∈ pureNormalChi k i hik.symm :=
        (pureNormalChi k i hik.symm).mul_mem
          (conj_mem_pureNormalChi hik.symm hp_pure ((pureNormalChi k i hik.symm).inv_mem hq'_norm))
          hq'_norm
      have hxc : x⁻¹ * c * x = c * c'⁻¹ := by
        have hstep : x⁻¹ * c * x = (p * q' * p⁻¹) * (p * q⁻¹ * p⁻¹) * q * q'⁻¹ := by
          calc x⁻¹ * (p * q⁻¹ * p⁻¹ * q) * x
              = (x⁻¹ * p * x) * (x⁻¹ * q⁻¹ * x) * (x⁻¹ * p⁻¹ * x) * (x⁻¹ * q * x) := by group
            _ = p * (q' * q⁻¹) * p⁻¹ * (q * q'⁻¹) := by
                rw [hxp.inv_left.eq, inv_mul_cancel_right, hxp.inv_left.inv_right.eq,
                  inv_mul_cancel_right, hxq_inv, hxq]
            _ = (p * q' * p⁻¹) * (p * q⁻¹ * p⁻¹) * q * q'⁻¹ := by group
        have h1 := commute_of_mem_pureNormalChi hik.symm hpq'_norm hpq_norm
        have h2 := commute_of_mem_pureNormalChi hik.symm hpq'_norm hq_norm
        have h3 := commute_of_mem_pureNormalChi hik.symm hpq'_norm
          ((pureNormalChi k i hik.symm).inv_mem hq'_norm)
        calc x⁻¹ * c * x
            = ((p * q' * p⁻¹) * (p * q⁻¹ * p⁻¹)) * q * q'⁻¹ := by rw [hstep]
          _ = (p * q⁻¹ * p⁻¹) * ((p * q' * p⁻¹) * q) * q'⁻¹ := by rw [h1.eq]; group
          _ = (p * q⁻¹ * p⁻¹ * q) * ((p * q' * p⁻¹) * q'⁻¹) := by rw [h2.eq]; group
          _ = (p * q⁻¹ * p⁻¹ * q) * (q'⁻¹ * (p * q' * p⁻¹)) := by rw [h3.eq]
          _ = c * c'⁻¹ := by simp only [c, c']; group
      rw [graftBranch, graftBranch_eq_self_of_not_mem u hnil, WTreeBranch.surgery_branch,
        WTreeBranch.surgery_branch]
      exact parity_comm_of_conj_eq hik twists hc_norm hc'_norm hxc

namespace WTree

/-- Tails exchange: two $w$-trees with distinct heads such that neither head appears among the
other's tails commute in `HomotopyWeldedBraidGroup n`. -/
theorem tails_exchange {n : ℕ} {T S : WTree n} (hhead : T.head ≠ S.head)
    (hTS : T.head ∉ S.tails) (hST : S.head ∉ T.tails) :
    T.surgery * S.surgery = S.surgery * T.surgery :=
  (commute_headAvoid hhead (tree_surgery_mem_headAvoid hST) (tree_surgery_mem_headAvoid hTS)).eq

/-- Heads exchange: two $w$-trees sharing the same head commute up to a higher-degree error
$w$-tree of degree `T.degree + S.degree` on the same head strand. -/
theorem heads_exchange {n : ℕ} {T S : WTree n} (h : T.head = S.head) :
    ∃ T' : WTree n, T'.head = T.head ∧ T'.degree = T.degree + S.degree ∧
      T.surgery * S.surgery = S.surgery * T.surgery * T'.surgery := by
  let T' : WTree n := ⟨T.head, .left, .branch (T.normBody.addRootTwists 1) S.normBody 0⟩
  refine ⟨T', rfl, ?_, ?_⟩
  · simp only [T', degree_def, WTreeBranch.numTrivalent_branch,
      WTreeBranch.numTrivalent_addRootTwists, numTrivalent_normBody]; omega
  · have hT' : T'.surgery = T.surgery⁻¹ * S.surgery⁻¹ * T.surgery * S.surgery := by
      simp only [T', surgery_mk_left, WTreeBranch.surgery_branch, Nat.zero_mod, ↓reduceIte,
        WTreeBranch.surgery_addRootTwists_one, surgery_normBody, inv_inv]
      rw [h, surgery_normBody]
    rw [hT']; group

/-- Head/tail exchange: if `T` and `S` have distinct heads and `S.head ∉ T.tails`, then
`T.surgery * S.surgery = S.surgery * T.surgery * T'.surgery` for a $w$-tree `T'` with head
`S.head` and degree `T.degree + S.degree`. -/
theorem head_tail_exchange {n : ℕ} {T S : WTree n} (hhead : T.head ≠ S.head)
    (hnot : S.head ∉ T.tails) :
    ∃ T' : WTree n, T'.head = S.head ∧ T'.degree = T.degree + S.degree ∧
      T.surgery * S.surgery = S.surgery * T.surgery * T'.surgery := by
  let R : WTree n := ⟨S.head, .left, repeatedBranch S.head (T.degree + S.degree - 1)⟩
  have hR_deg : R.degree = T.degree + S.degree := by
    have hTpos := T.degree_pos; have hSpos := S.degree_pos
    simp only [R, degree_def, numTrivalent_repeatedBranch]; omega
  have hR_one : R.surgery = 1 :=
    surgery_eq_one_of_isRepeated (isRepeated_of_head_mem_tails (mem_tails_repeatedBranch S.head _))
  by_cases hTrep : T.IsRepeated
  · refine ⟨R, rfl, hR_deg, ?_⟩
    rw [surgery_eq_one_of_isRepeated hTrep, hR_one, one_mul, mul_one, mul_one]
  · by_cases hSrep : S.IsRepeated
    · refine ⟨R, rfl, hR_deg, ?_⟩
      rw [surgery_eq_one_of_isRepeated hSrep, hR_one, mul_one, one_mul, mul_one]
    · by_cases hmem : T.head ∈ S.tails
      · have hTnot : T.head ∉ T.normBody.tails := by
          rw [tails_normBody]; exact fun hm ↦ hTrep (isRepeated_of_head_mem_tails hm)
        have hSnot : S.head ∉ T.normBody.tails := by rw [tails_normBody]; exact hnot
        have hSnd : S.normBody.tails.Nodup := by
          rw [tails_normBody]; exact (List.nodup_cons.mp (not_not.mp hSrep)).2
        have hSmem : T.head ∈ S.normBody.tails := by rw [tails_normBody]; exact hmem
        let T' : WTree n := ⟨S.head, .left, graftBranch T.head T.normBody S.normBody⟩
        refine ⟨T', rfl, ?_, ?_⟩
        · simp only [T', degree_def, numTrivalent_graftBranch T.normBody hSnd hSmem,
            numTrivalent_normBody]; omega
        · have hT'_surg : T'.surgery = T.surgery⁻¹ * S.surgery⁻¹ * T.surgery * S.surgery := by
            simp only [T', surgery_mk_left, surgery_graftBranch hhead hTnot hSnot hSnd hSmem,
              surgery_normBody]
          rw [hT'_surg]; group
      · refine ⟨R, rfl, hR_deg, ?_⟩
        rw [hR_one, mul_one, tails_exchange hhead hmem hnot]

end WTree

end EndpointManipulations

/-! ### 6. Artin Action, Permutation Conjugation, Pure Generation, and Head-Sorting -/

section ActionAndFactorization

namespace WTreeBranch

/-- Transports all tail indices of a $w$-tree body along a strand permutation `π`. -/
def mapPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : WTreeBranch n → WTreeBranch n
  | .leaf tail side twists => .leaf (π tail) side twists
  | .branch l r twists => .branch (l.mapPerm π) (r.mapPerm π) twists

@[simp, grind =] lemma numTrivalent_mapPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (b : WTreeBranch n) :
    (b.mapPerm π).numTrivalent = b.numTrivalent := by
  induction b with | leaf _ _ _ => rfl | branch _ _ _ ihl ihr => simp [mapPerm, ihl, ihr]

@[simp, grind =] lemma tails_mapPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (b : WTreeBranch n) :
    (b.mapPerm π).tails = b.tails.map π := by
  induction b with | leaf _ _ _ => rfl | branch _ _ _ ihl ihr => simp [mapPerm, ihl, ihr]

/-- Conjugating the surgery of a $w$-tree body by `ofPerm n π` transports both the head and all
tails by `π`. -/
theorem ofPerm_conj_surgery {n : ℕ} (π : Equiv.Perm (Fin n)) (head : Fin n) (b : WTreeBranch n) :
    ofPerm n π * b.surgery head * (ofPerm n π)⁻¹ = (b.mapPerm π).surgery (π head) := by
  induction b with
  | leaf tail _ _ =>
    simp only [mapPerm, surgery_leaf]
    by_cases h : head = tail
    · subst h; simp
    · have hπ : π head ≠ π tail := π.injective.ne h
      simp only [h, hπ, ↓reduceDIte]; split_ifs
      · exact ofPerm_mul_chi_mul_ofPerm_inv π head tail h
      · calc ofPerm n π * (chi head tail h)⁻¹ * (ofPerm n π)⁻¹
            = (ofPerm n π * chi head tail h * (ofPerm n π)⁻¹)⁻¹ := by group
          _ = (chi (π head) (π tail) hπ)⁻¹ := by rw [ofPerm_mul_chi_mul_ofPerm_inv]
  | branch l r _ ihl ihr =>
    simp only [mapPerm, surgery_branch]
    have hcomm : ofPerm n π *
        (l.surgery head * (r.surgery head)⁻¹ * (l.surgery head)⁻¹ * r.surgery head) *
        (ofPerm n π)⁻¹ =
        (l.mapPerm π).surgery (π head) * ((r.mapPerm π).surgery (π head))⁻¹ *
        ((l.mapPerm π).surgery (π head))⁻¹ * (r.mapPerm π).surgery (π head) := by
      calc ofPerm n π *
            (l.surgery head * (r.surgery head)⁻¹ * (l.surgery head)⁻¹ * r.surgery head) *
            (ofPerm n π)⁻¹
          = (ofPerm n π * l.surgery head * (ofPerm n π)⁻¹) *
            (ofPerm n π * r.surgery head * (ofPerm n π)⁻¹)⁻¹ *
            (ofPerm n π * l.surgery head * (ofPerm n π)⁻¹)⁻¹ *
            (ofPerm n π * r.surgery head * (ofPerm n π)⁻¹) := by group
        _ = _ := by rw [ihl, ihr]
    split_ifs
    · exact hcomm
    · calc ofPerm n π *
          (l.surgery head * (r.surgery head)⁻¹ * (l.surgery head)⁻¹ * r.surgery head)⁻¹ *
          (ofPerm n π)⁻¹
          = (ofPerm n π *
              (l.surgery head * (r.surgery head)⁻¹ * (l.surgery head)⁻¹ * r.surgery head) *
              (ofPerm n π)⁻¹)⁻¹ := by group
        _ = _ := by rw [hcomm]

end WTreeBranch

namespace WTree

/-- If `k ≠ T.head`, then `artinRep n T.surgery` fixes `ReducedFreeGroup.of k`. -/
theorem artinRep_surgery_of_ne_head {n : ℕ} {T : WTree n} {k : Fin n} (hk : k ≠ T.head) :
    artinRep n T.surgery (ReducedFreeGroup.of k) = ReducedFreeGroup.of k :=
  artinRep_of_mem_headSubgroup_ne hk (surgery_mem_headSubgroup T)

/-- If no $w$-tree in `F` has head `k`, then `artinRep n (surgeryProd F)` fixes
`ReducedFreeGroup.of k`. -/
theorem artinRep_surgeryProd_of_forall_ne_head {n : ℕ} {F : List (WTree n)} {k : Fin n}
    (hF : ∀ T ∈ F, k ≠ T.head) :
    artinRep n (surgeryProd F) (ReducedFreeGroup.of k) = ReducedFreeGroup.of k :=
  artinRep_of_mem_headRangeSubgroup_not (P := fun i ↦ k ≠ i) (not_not.mpr rfl)
    (surgeryProd_mem_headRangeSubgroup hF)

/-- Transports a $w$-tree along a strand permutation `π : Equiv.Perm (Fin n)`. -/
def mapPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (T : WTree n) : WTree n :=
  ⟨π T.head, T.headSide, T.body.mapPerm π⟩

/-- Definitional formula for `WTree.mapPerm`. -/
lemma mapPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) (T : WTree n) :
    T.mapPerm π = ⟨π T.head, T.headSide, T.body.mapPerm π⟩ := (rfl)

@[simp, grind =] lemma head_mapPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (T : WTree n) :
    (T.mapPerm π).head = π T.head := (rfl)

@[simp, grind =] lemma degree_mapPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (T : WTree n) :
    (T.mapPerm π).degree = T.degree := by simp [mapPerm_def, degree_def]

@[simp, grind =] lemma tails_mapPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (T : WTree n) :
    (T.mapPerm π).tails = T.tails.map π := by simp [mapPerm_def, tails_def]

/-- Conjugating the surgery of a $w$-tree `T` by `ofPerm n π` yields the surgery of
`T.mapPerm π`. -/
theorem ofPerm_conj_surgery {n : ℕ} (π : Equiv.Perm (Fin n)) (T : WTree n) :
    ofPerm n π * T.surgery * (ofPerm n π)⁻¹ = (T.mapPerm π).surgery := by
  rcases T with ⟨head, side, body⟩; cases side
  · exact body.ofPerm_conj_surgery π head
  · calc ofPerm n π * (body.surgery head)⁻¹ * (ofPerm n π)⁻¹
        = (ofPerm n π * body.surgery head * (ofPerm n π)⁻¹)⁻¹ := by group
      _ = ((body.mapPerm π).surgery (π head))⁻¹ := by rw [body.ofPerm_conj_surgery]

/-- Conjugating `T.surgery` by the cyclic virtual braid `lambda n` transports `T` by
`TauCeti.BraidGroup.cyclicShiftPerm n`. -/
theorem lambda_conj_surgery {n : ℕ} (T : WTree n) :
    lambda n * T.surgery * (lambda n)⁻¹ =
      (T.mapPerm (TauCeti.BraidGroup.cyclicShiftPerm n)).surgery := by
  rw [← ofPerm_cyclicShiftPerm, ofPerm_conj_surgery]

/-- Conjugating `surgeryProd F` by `lambda n` equals the surgery product of the cyclically
transported list `F.map (mapPerm (cyclicShiftPerm n))`. -/
theorem lambda_conj_surgeryProd {n : ℕ} (F : List (WTree n)) :
    lambda n * surgeryProd F * (lambda n)⁻¹ =
      surgeryProd (F.map (mapPerm (TauCeti.BraidGroup.cyclicShiftPerm n))) := by
  induction F with
  | nil => simp
  | cons T F ih =>
    simp only [List.map_cons, surgeryProd_cons]
    calc lambda n * (T.surgery * surgeryProd F) * (lambda n)⁻¹
        = (lambda n * T.surgery * (lambda n)⁻¹) * (lambda n * surgeryProd F * (lambda n)⁻¹) := by
          group
      _ = _ := by rw [lambda_conj_surgery, ih]

/-- If every $w$-tree in `F` has head `k`, then every $w$-tree in
`F.map (mapPerm (cyclicShiftPerm n))` has head `TauCeti.BraidGroup.cyclicShiftPerm n k`. -/
theorem forall_head_map_cyclicShift {n : ℕ} {k : Fin n} {F : List (WTree n)}
    (hF : ∀ T ∈ F, T.head = k) :
    ∀ T ∈ F.map (mapPerm (TauCeti.BraidGroup.cyclicShiftPerm n)),
      T.head = TauCeti.BraidGroup.cyclicShiftPerm n k := by
  intro T hT; rcases List.mem_map.mp hT with ⟨S, hS, rfl⟩; rw [head_mapPerm, hF S hS]

private lemma artinRep_chi_inv_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : Fin n) :
    (artinRep n (chi i j hij))⁻¹ (ReducedFreeGroup.of k) =
      if k = i then ReducedFreeGroup.of j * ReducedFreeGroup.of i * (ReducedFreeGroup.of j)⁻¹
      else ReducedFreeGroup.of k := by
  apply (artinRep n (chi i j hij)).injective
  rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte, map_mul, map_inv, artinRep_chi, hij.symm]; group
  · simp [hki, artinRep_chi]

private def arrowListOfWord {n : ℕ} (i : Fin n) : List (Fin n × Bool) → List (WTree n)
  | [] => []
  | (j, b) :: rest =>
      if j = i then arrowListOfWord i rest
      else arrowListOfWord i rest ++ [arrow i j (if b then 1 else 0)]

private lemma forall_mem_arrowListOfWord {n : ℕ} (i : Fin n) (l : List (Fin n × Bool)) :
    ∀ T ∈ arrowListOfWord i l, T.head = i ∧ T.degree = 1 := by
  induction l with
  | nil => intro T hT; cases hT
  | cons jb rest ih =>
    rcases jb with ⟨j, b⟩
    simp only [arrowListOfWord]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; exact ih
    · simp only [hji, ↓reduceIte]
      intro T hT
      rcases List.mem_append.mp hT with h | h
      · exact ih T h
      · rcases List.mem_singleton.mp h with rfl; exact ⟨rfl, rfl⟩

private lemma artinRep_arrowListOfWord {n : ℕ} (i : Fin n) (l : List (Fin n × Bool)) :
    artinRep n (surgeryProd (arrowListOfWord i l)) (ReducedFreeGroup.of i) =
      ReducedFreeGroup.mk n (FreeGroup.mk l) * ReducedFreeGroup.of i *
        (ReducedFreeGroup.mk n (FreeGroup.mk l))⁻¹ := by
  induction l with
  | nil => simp [arrowListOfWord, ← FreeGroup.one_eq_mk]
  | cons jb rest ih =>
    rcases jb with ⟨j, b⟩
    have hsplit : FreeGroup.mk ((j, b) :: rest) =
        FreeGroup.mk [(j, b)] * FreeGroup.mk rest := rfl
    have hgen : ReducedFreeGroup.mk n (FreeGroup.mk [(j, b)]) =
        if b then ReducedFreeGroup.of j else (ReducedFreeGroup.of j)⁻¹ := by
      cases b
      · change ReducedFreeGroup.mk n (FreeGroup.of j)⁻¹ = _
        rw [map_inv, ← ReducedFreeGroup.of_def]; rfl
      · change ReducedFreeGroup.mk n (FreeGroup.of j) = _
        rw [← ReducedFreeGroup.of_def]; rfl
    rw [hsplit, map_mul, hgen]
    simp only [arrowListOfWord]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      have hc := ReducedFreeGroup.commute_conj_of j (ReducedFreeGroup.mk n (FreeGroup.mk rest))
      rw [ih]; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc ReducedFreeGroup.mk n (FreeGroup.mk rest) * ReducedFreeGroup.of j *
              (ReducedFreeGroup.mk n (FreeGroup.mk rest))⁻¹
            = (ReducedFreeGroup.of j)⁻¹ * (ReducedFreeGroup.mk n (FreeGroup.mk rest) *
                ReducedFreeGroup.of j * (ReducedFreeGroup.mk n (FreeGroup.mk rest))⁻¹) *
                ReducedFreeGroup.of j := by
              rw [← hc.inv_right.eq]; group
          _ = _ := by group
      · simp only [↓reduceIte]
        calc ReducedFreeGroup.mk n (FreeGroup.mk rest) * ReducedFreeGroup.of j *
              (ReducedFreeGroup.mk n (FreeGroup.mk rest))⁻¹
            = ReducedFreeGroup.of j * (ReducedFreeGroup.mk n (FreeGroup.mk rest) *
                ReducedFreeGroup.of j * (ReducedFreeGroup.mk n (FreeGroup.mk rest))⁻¹) *
                (ReducedFreeGroup.of j)⁻¹ := by
              rw [← hc.eq]; group
          _ = _ := by group
    · have hij : i ≠ j := Ne.symm hji
      simp only [hji, ↓reduceIte, surgeryProd_append, surgeryProd_cons, surgeryProd_nil, mul_one,
        map_mul, MulAut.mul_apply]
      have hfix : artinRep n (surgeryProd (arrowListOfWord i rest)) (ReducedFreeGroup.of j) =
          ReducedFreeGroup.of j :=
        artinRep_surgeryProd_of_forall_ne_head fun T hT ↦
          (forall_mem_arrowListOfWord i rest T hT).1 ▸ hji
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [surgery_arrow i j hij 0]
        simp only [Nat.zero_mod, ↓reduceIte, artinRep_chi, map_mul, map_inv, hfix, ih]
        group
      · simp only [↓reduceIte]
        rw [surgery_arrow i j hij 1]
        simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, map_inv, artinRep_chi_inv_apply,
          map_mul, hfix, ih]
        group

/-- Every element of `headSubgroup n i` is the surgery product of a list of degree-1 $w$-arrows
all having head `i`. -/
theorem exists_arrowProd_of_mem_headSubgroup {n : ℕ} {i : Fin n}
    {u : HomotopyWeldedBraidGroup n} (hu : u ∈ headSubgroup n i) :
    ∃ F : List (WTree n), (∀ T ∈ F, T.head = i ∧ T.degree = 1) ∧ u = surgeryProd F := by
  obtain ⟨w, hw⟩ := exists_conj_artinRep_of u i
  rw [mem_pureSubgroup_iff.mp (headSubgroup_le_pureSubgroup n i hu), Equiv.Perm.one_apply] at hw
  obtain ⟨v, rfl⟩ := ReducedFreeGroup.mk_surjective n w
  refine ⟨arrowListOfWord i v.toWord, forall_mem_arrowListOfWord i v.toWord, ?_⟩
  apply artinRep_injective n
  refine MulEquiv.toMonoidHom_injective (ReducedFreeGroup.hom_ext fun k ↦ ?_)
  change artinRep n u (ReducedFreeGroup.of k) =
    artinRep n (surgeryProd (arrowListOfWord i v.toWord)) (ReducedFreeGroup.of k)
  by_cases hki : k = i
  · subst hki
    rw [hw, artinRep_arrowListOfWord, FreeGroup.mk_toWord]
  · rw [artinRep_of_mem_headSubgroup_ne hki hu,
      artinRep_surgeryProd_of_forall_ne_head fun T hT ↦
        (forall_mem_arrowListOfWord i v.toWord T hT).1 ▸ hki]

/-- Every element of `headRangeSubgroup P` is the surgery product of a list of degree-1 $w$-arrows
whose heads all satisfy `P`. -/
theorem exists_arrowProd_of_mem_headRangeSubgroup {n : ℕ} {P : Fin n → Prop}
    {β : HomotopyWeldedBraidGroup n} (hβ : β ∈ headRangeSubgroup P) :
    ∃ F : List (WTree n), (∀ T ∈ F, P T.head ∧ T.degree = 1) ∧ β = surgeryProd F := by
  classical
  suffices h : ∀ (m : ℕ) (Q : Fin n → Prop) [DecidablePred Q],
      (Finset.univ.filter Q).card = m →
      ∀ b ∈ headRangeSubgroup Q,
        ∃ F : List (WTree n), (∀ T ∈ F, Q T.head ∧ T.degree = 1) ∧ b = surgeryProd F from
    h _ P rfl β hβ
  intro m
  induction m with
  | zero =>
    intro Q _ hcard b hb
    have hnone : ∀ k : Fin n, ¬ Q k := fun k hk ↦ by
      have hmem : k ∈ Finset.univ.filter Q := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [Finset.card_eq_zero.mp hcard] at hmem; exact Finset.notMem_empty k hmem
    have hb1 : b = 1 := artinRep_injective n <|
      MulEquiv.toMonoidHom_injective <| ReducedFreeGroup.hom_ext fun k ↦ by
        change artinRep n b (ReducedFreeGroup.of k) = artinRep n 1 (ReducedFreeGroup.of k)
        rw [map_one, MulAut.one_apply, artinRep_of_mem_headRangeSubgroup_not (hnone k) hb]
    exact ⟨[], by simp, hb1.trans surgeryProd_nil.symm⟩
  | succ m ih =>
    intro Q _ hcard b hb
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter Q).card)
    have hQk : Q k := (Finset.mem_filter.mp hk).2
    obtain ⟨u, hu, v, hv, rfl⟩ := exists_headSubgroup_split Q k hb
    obtain ⟨F₁, hF₁, rfl⟩ := exists_arrowProd_of_mem_headSubgroup hu
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ Q i ∧ i ≠ k) =
        (Finset.univ.filter Q).erase k := by ext i; simp [and_comm]
    have hcard' : (Finset.univ.filter (fun i : Fin n ↦ Q i ∧ i ≠ k)).card = m := by
      rw [hfilt, Finset.card_erase_of_mem hk, hcard]; simp
    obtain ⟨F₂, hF₂, rfl⟩ := ih (fun i ↦ Q i ∧ i ≠ k) hcard' v hv
    refine ⟨F₁ ++ F₂, fun T hT ↦ ?_, (surgeryProd_append F₁ F₂).symm⟩
    rcases List.mem_append.mp hT with h | h
    · exact ⟨(hF₁ T h).1 ▸ hQk, (hF₁ T h).2⟩
    · exact ⟨(hF₂ T h).1.1, (hF₂ T h).2⟩

/-- Pure generation: every pure homotopy welded braid `β ∈ pureSubgroup n` is the surgery product
of a list of degree-1 $w$-arrows. -/
theorem exists_arrowProd_of_mem_pureSubgroup {n : ℕ} {β : HomotopyWeldedBraidGroup n}
    (hβ : β ∈ pureSubgroup n) :
    ∃ F : List (WTree n), (∀ T ∈ F, T.degree = 1) ∧ β = surgeryProd F := by
  rw [pureSubgroup_eq_headRangeSubgroup] at hβ
  obtain ⟨F, hF, rfl⟩ := exists_arrowProd_of_mem_headRangeSubgroup hβ
  exact ⟨F, fun T hT ↦ (hF T hT).2, rfl⟩

/-- Head-sorting factorization of products of $w$-trees: any product `F` of $w$-trees whose heads
satisfy `P` factors in `hWB_n` as `surgeryProd F' * surgeryProd F''`, where every tree in `F'` has
head `k` and every tree in `F''` has head satisfying `P` and distinct from `k`. -/
theorem exists_head_split_surgeryProd {n : ℕ} (P : Fin n → Prop) (k : Fin n)
    (F : List (WTree n)) (hF : ∀ T ∈ F, P T.head) :
    ∃ F' F'' : List (WTree n),
      (∀ T ∈ F', T.head = k) ∧
      (∀ T ∈ F'', P T.head ∧ T.head ≠ k) ∧
      surgeryProd F = surgeryProd F' * surgeryProd F'' := by
  obtain ⟨u, hu, v, hv, hsplit⟩ :=
    exists_headSubgroup_split P k (surgeryProd_mem_headRangeSubgroup hF)
  obtain ⟨F', hF', rfl⟩ := exists_arrowProd_of_mem_headSubgroup hu
  obtain ⟨F'', hF'', rfl⟩ := exists_arrowProd_of_mem_headRangeSubgroup hv
  exact ⟨F', F'', fun T hT ↦ (hF' T hT).1, fun T hT ↦ (hF'' T hT).1, hsplit⟩

end WTree

end ActionAndFactorization

/-! ### 7. Non-Vacuity Witnesses -/

section Witnesses

open ReducedFreeGroup ReducedMagnusAlg

namespace WTree

/-- Concrete non-repeated degree-2 $w$-tree in `HomotopyWeldedBraidGroup 3` with head `0` and
distinct tails `1` and `2`. -/
def nontrivialDegTwoThree : WTree 3 :=
  ⟨(0 : Fin 3), .left, .branch (.leaf (1 : Fin 3) .left 0) (.leaf (2 : Fin 3) .left 0) 0⟩

/-- `nontrivialDegTwoThree` has degree `2`. -/
theorem degree_nontrivialDegTwoThree : nontrivialDegTwoThree.degree = 2 := (rfl)

/-- `nontrivialDegTwoThree` is not repeated. -/
theorem not_isRepeated_nontrivialDegTwoThree : ¬ nontrivialDegTwoThree.IsRepeated := by
  rw [isRepeated_iff, not_not]; decide

/-- Non-vacuity witness: the non-repeated degree-2 $w$-tree `nontrivialDegTwoThree` has nontrivial
surgery in `HomotopyWeldedBraidGroup 3`. -/
theorem surgery_nontrivialDegTwoThree_ne_one : nontrivialDegTwoThree.surgery ≠ 1 := by
  intro h1
  set c01 : HomotopyWeldedBraidGroup 3 := chi (0 : Fin 3) (1 : Fin 3) (by decide)
  set c02 : HomotopyWeldedBraidGroup 3 := chi (0 : Fin 3) (2 : Fin 3) (by decide)
  set x0 : ReducedFreeGroup 3 := of (0 : Fin 3)
  set x1 : ReducedFreeGroup 3 := of (1 : Fin 3)
  set x2 : ReducedFreeGroup 3 := of (2 : Fin 3)
  have hsurg : nontrivialDegTwoThree.surgery = c01 * c02⁻¹ * c01⁻¹ * c02 := rfl
  have hc01_1 : artinRep 3 c01 x1 = x1 := by simp [c01, x1, artinRep_chi]
  have hc01_2 : artinRep 3 c01 x2 = x2 := by simp [c01, x2, artinRep_chi]
  have hc01_0 : artinRep 3 c01 x0 = x1⁻¹ * x0 * x1 := by simp [c01, x0, x1, artinRep_chi]
  have hc02_0 : artinRep 3 c02 x0 = x2⁻¹ * x0 * x2 := by simp [c02, x0, x2, artinRep_chi]
  have hc01i_2 : (artinRep 3 c01)⁻¹ x2 = x2 := by rw [artinRep_chi_inv_apply]; simp [x2]
  have hc01i_0 : (artinRep 3 c01)⁻¹ x0 = x1 * x0 * x1⁻¹ := by rw [artinRep_chi_inv_apply]; rfl
  have hc02i_1 : (artinRep 3 c02)⁻¹ x1 = x1 := by rw [artinRep_chi_inv_apply]; simp [x1]
  have hc02i_2 : (artinRep 3 c02)⁻¹ x2 = x2 := by rw [artinRep_chi_inv_apply]; simp [x2]
  have hc02i_0 : (artinRep 3 c02)⁻¹ x0 = x2 * x0 * x2⁻¹ := by rw [artinRep_chi_inv_apply]; rfl
  set u : ReducedFreeGroup 3 := x1 * x2⁻¹ * x1⁻¹ * x2
  have hact : artinRep 3 nontrivialDegTwoThree.surgery x0 = u⁻¹ * x0 * u := by
    have hstep1 : (artinRep 3 c01)⁻¹ (x2⁻¹ * x0 * x2) = x2⁻¹ * (x1 * x0 * x1⁻¹) * x2 := by
      simp only [map_mul, map_inv, hc01i_2, hc01i_0]
    have hstep2 : (artinRep 3 c02)⁻¹ (x2⁻¹ * (x1 * x0 * x1⁻¹) * x2) =
        x2⁻¹ * (x1 * (x2 * x0 * x2⁻¹) * x1⁻¹) * x2 := by
      simp only [map_mul, map_inv, hc02i_1, hc02i_2, hc02i_0]
    have hstep3 : artinRep 3 c01 (x2⁻¹ * (x1 * (x2 * x0 * x2⁻¹) * x1⁻¹) * x2) =
        x2⁻¹ * (x1 * (x2 * (x1⁻¹ * x0 * x1) * x2⁻¹) * x1⁻¹) * x2 := by
      simp only [map_mul, map_inv, hc01_1, hc01_2, hc01_0]
    calc artinRep 3 nontrivialDegTwoThree.surgery x0
        = artinRep 3 c01 ((artinRep 3 c02)⁻¹ ((artinRep 3 c01)⁻¹ (artinRep 3 c02 x0))) := by
          rw [hsurg, map_mul, map_mul, map_mul, map_inv, map_inv]; rfl
      _ = x2⁻¹ * (x1 * (x2 * (x1⁻¹ * x0 * x1) * x2⁻¹) * x1⁻¹) * x2 := by
          rw [hc02_0, hstep1, hstep2, hstep3]
      _ = u⁻¹ * x0 * u := by simp only [u]; group
  have hfix : u⁻¹ * x0 * u = x0 := by rw [← hact, h1, map_one, MulAut.one_apply]
  have hu_mem : u ∈ Subgroup.closure { g : ReducedFreeGroup 3 | ∃ j ≠ (0 : Fin 3), g = of j } :=
    comm_mem_subgroup (Subgroup.subset_closure ⟨(1 : Fin 3), by decide, rfl⟩)
      (Subgroup.subset_closure ⟨(2 : Fin 3), by decide, rfl⟩)
  have hu1 : u = 1 := ReducedFreeGroup.conj_of_eq_self_of_mem_closure_ne (0 : Fin 3) hu_mem hfix
  have hcoeff := congrArg (fun g : ReducedFreeGroup 3 ↦
    (magnusHom 3 g).val.coeff ⟨[(2 : Fin 3), (1 : Fin 3)], by decide⟩) hu1
  have h121 : var (1 : Fin 3) * var (2 : Fin 3) * var (1 : Fin 3) = 0 :=
    mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var (1 : Fin 3))) (hasLetter_var _)
  have h212 : var (2 : Fin 3) * var (1 : Fin 3) * var (2 : Fin 3) = 0 :=
    mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var (2 : Fin 3))) (hasLetter_var _)
  have h122 : var (1 : Fin 3) * var (2 : Fin 3) * var (2 : Fin 3) = 0 := by
    rw [mul_assoc, var_mul_var_self, mul_zero]
  have hmag : (magnusHom 3 u).val =
      1 - var (1 : Fin 3) * var (2 : Fin 3) + var (2 : Fin 3) * var (1 : Fin 3) := by
    simp only [u, x1, x2, map_mul, map_inv, magnusHom_of, Units.val_mul, val_genUnit, inv_genUnit]
    have hfirst : (1 + var (1 : Fin 3)) * (1 - var (2 : Fin 3)) * (1 - var (1 : Fin 3)) =
        1 - var (2 : Fin 3) - var (1 : Fin 3) * var (2 : Fin 3) +
          var (2 : Fin 3) * var (1 : Fin 3) := by
      simp only [sub_mul, add_mul, mul_sub, one_mul, mul_one, var_mul_var_self, h121]; abel
    rw [hfirst]
    simp only [sub_mul, add_mul, mul_add, one_mul, mul_one, var_mul_var_self, h122, h212]; abel
  have h12 : var (1 : Fin 3) * var (2 : Fin 3) = basis ⟨[(1 : Fin 3), (2 : Fin 3)], by decide⟩ :=
    (basis_cons (1 : Fin 3) ⟨[(2 : Fin 3)], List.nodup_singleton _⟩ (by decide)).symm
  have h21 : var (2 : Fin 3) * var (1 : Fin 3) = basis ⟨[(2 : Fin 3), (1 : Fin 3)], by decide⟩ :=
    (basis_cons (2 : Fin 3) ⟨[(1 : Fin 3)], List.nodup_singleton _⟩ (by decide)).symm
  rw [hmag, h12, h21, map_one, Units.val_one] at hcoeff
  simp [Subtype.ext_iff] at hcoeff

/-- Concrete repeated degree-2 $w$-tree in `HomotopyWeldedBraidGroup 3` with head `0` and
repeated tail `1`. -/
def repeatedDegTwoThree : WTree 3 :=
  ⟨(0 : Fin 3), .left, .branch (.leaf (1 : Fin 3) .left 0) (.leaf (1 : Fin 3) .right 1) 0⟩

/-- `repeatedDegTwoThree` has degree `2`. -/
theorem degree_repeatedDegTwoThree : repeatedDegTwoThree.degree = 2 := (rfl)

/-- `repeatedDegTwoThree` is repeated. -/
theorem isRepeated_repeatedDegTwoThree : repeatedDegTwoThree.IsRepeated := by
  rw [isRepeated_iff]; decide

/-- Non-vacuity witness: the repeated degree-2 $w$-tree `repeatedDegTwoThree` has trivial surgery
in `HomotopyWeldedBraidGroup 3`. -/
theorem surgery_repeatedDegTwoThree : repeatedDegTwoThree.surgery = 1 :=
  surgery_eq_one_of_isRepeated isRepeated_repeatedDegTwoThree

end WTree

end Witnesses

end HomotopyWeldedBraidGroup
