module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Perfect Binary Trees: Combinatorial, Metric, and Structural Theory

Canonical inductive formalization of the perfect binary tree $BT_h$ of height $h \in \mathbb{N}$
on $2^{h + 1} - 1$ vertices inside the `SimpleGraph` namespace:

1. **Vertex family and navigation (`SimpleGraph.PerfectBinaryTreeVertex`)**: inductive vertices
   `.root`, `.left`, `.right` with `DecidableEq`, recursive `Fintype` enumeration of size
   $2^{h + 1} - 1$, `depth`, `branchSide`, `parent`, extremal leaves `leftmostLeaf` and
   `rightmostLeaf`, and combinatorial tree distance `treeDist`.
2. **Graph, embeddings, and symmetries (`SimpleGraph.perfectBinaryTree`)**: recursive
   `SimpleGraph` with computable `DecidableRel`, subtree embeddings `perfectBinaryTreeLeftEmb` and
   `perfectBinaryTreeRightEmb`, branch-swap involution `swapBranchesIso`, and height-$1$
   isomorphism `perfectBinaryTreeOneIsoPathGraph` to `pathGraph 3`.
3. **Walks, shortest-path metric, degrees, and tree characterization**: canonical root walks
   `walkFromRoot`, exact `edist`/`dist` equal to `treeDist`, extremal path distance bounds, exact
   vertex degrees, edge count $2^{h + 1} - 2$, connectedness, acyclicity, and `IsTree`.
4. **Metric invariants and witnesses**: exact eccentricity $h + \mathrm{depth}(v)$, radius $h$,
   diameter $2h$, unique center `{.root}`, and concrete witnesses at heights $h = 1$ and $h = 2$.

## Main declarations

- `SimpleGraph.PerfectBinaryTreeVertex`, `SimpleGraph.instFintypePerfectBinaryTreeVertex`,
  `SimpleGraph.card_perfectBinaryTreeVertex`
- `SimpleGraph.PerfectBinaryTreeVertex.depth`, `SimpleGraph.PerfectBinaryTreeVertex.depth_le`,
  `SimpleGraph.PerfectBinaryTreeVertex.depth_eq_zero_iff`,
  `SimpleGraph.PerfectBinaryTreeVertex.branchSide`, `SimpleGraph.PerfectBinaryTreeVertex.parent`,
  `SimpleGraph.PerfectBinaryTreeVertex.depth_parent_of_ne_root`,
  `SimpleGraph.PerfectBinaryTreeVertex.adj_parent_of_ne_root`,
  `SimpleGraph.PerfectBinaryTreeVertex.leftmostLeaf`,
  `SimpleGraph.PerfectBinaryTreeVertex.rightmostLeaf`,
  `SimpleGraph.PerfectBinaryTreeVertex.treeDist`,
  `SimpleGraph.PerfectBinaryTreeVertex.treeDist_triangle`,
  `SimpleGraph.PerfectBinaryTreeVertex.treeDist_eq_one_iff_adj`
- `SimpleGraph.perfectBinaryTree`, `SimpleGraph.instDecidableRelPerfectBinaryTreeAdj`,
  `SimpleGraph.perfectBinaryTreeLeftEmb`, `SimpleGraph.perfectBinaryTreeRightEmb`,
  `SimpleGraph.swapBranchesIso`, `SimpleGraph.perfectBinaryTreeOneIsoPathGraph`
- `SimpleGraph.walkFromRoot`, `SimpleGraph.walkFromRoot_length`,
  `SimpleGraph.le_dist_leftmostLeaf_of_mem_walkFromRoot_rightmostLeaf`,
  `SimpleGraph.le_dist_rightmostLeaf_of_mem_walkFromRoot_leftmostLeaf`
- `SimpleGraph.connected_perfectBinaryTree`, `SimpleGraph.isAcyclic_perfectBinaryTree`,
  `SimpleGraph.isTree_perfectBinaryTree`, `SimpleGraph.edist_perfectBinaryTree`,
  `SimpleGraph.dist_perfectBinaryTree`
- `SimpleGraph.degree_perfectBinaryTree_root`, `SimpleGraph.degree_perfectBinaryTree_eq_one_iff`,
  `SimpleGraph.degree_perfectBinaryTree_eq_three_iff`
- `SimpleGraph.eccent_perfectBinaryTree`, `SimpleGraph.radius_perfectBinaryTree`,
  `SimpleGraph.toNat_radius_perfectBinaryTree`, `SimpleGraph.diam_perfectBinaryTree`,
  `SimpleGraph.center_perfectBinaryTree`

## References

* Thomas M. Lewis, Fabian Salinas, *Optimal pebbling of complete binary trees and a
  meta-Fibonacci sequence*, arXiv:2109.07328 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ## Inductive Vertex Family and Enumeration -/

/-- Vertices of the perfect binary tree $BT_h$ of height $h \in \mathbb{N}$. -/
inductive PerfectBinaryTreeVertex : ℕ → Type
  | root {h : ℕ} : PerfectBinaryTreeVertex h
  | left {h : ℕ} : PerfectBinaryTreeVertex h → PerfectBinaryTreeVertex (h + 1)
  | right {h : ℕ} : PerfectBinaryTreeVertex h → PerfectBinaryTreeVertex (h + 1)
  deriving DecidableEq

/-- The root vertex makes `PerfectBinaryTreeVertex h` canonically inhabited. -/
instance instInhabitedPerfectBinaryTreeVertex (h : ℕ) :
    Inhabited (PerfectBinaryTreeVertex h) :=
  ⟨.root⟩

/-- At height `0`, the perfect binary tree has a single vertex. -/
instance instSubsingletonPerfectBinaryTreeVertexZero :
    Subsingleton (PerfectBinaryTreeVertex 0) where
  allEq u v := by cases u; cases v; rfl

/-- At height `h + 1`, the perfect binary tree has at least two distinct vertices. -/
instance instNontrivialPerfectBinaryTreeVertexSucc (h : ℕ) :
    Nontrivial (PerfectBinaryTreeVertex (h + 1)) :=
  ⟨⟨.root, .left .root, by simp⟩⟩

/-- Canonical equivalence between the vertices of $BT_0$ and `Unit`. -/
def perfectBinaryTreeVertexZeroEquiv : PerfectBinaryTreeVertex 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .root
  left_inv v := by cases v; rfl
  right_inv u := by cases u; rfl

/-- Recursive decomposition of $BT_{h + 1}$ into the root and two copies of $BT_h$. -/
def perfectBinaryTreeVertexSuccEquiv (h : ℕ) :
    PerfectBinaryTreeVertex (h + 1) ≃
      Unit ⊕ (PerfectBinaryTreeVertex h ⊕ PerfectBinaryTreeVertex h) where
  toFun
    | .root => Sum.inl ()
    | .left u => Sum.inr (Sum.inl u)
    | .right u => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl u) => .left u
    | Sum.inr (Sum.inr u) => .right u
  left_inv | .root | .left _ | .right _ => rfl
  right_inv | Sum.inl () | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl

/-- Canonical `Fintype` instance on `PerfectBinaryTreeVertex h` by recursion on `h`. -/
instance instFintypePerfectBinaryTreeVertex : (h : ℕ) → Fintype (PerfectBinaryTreeVertex h)
  | 0 => Fintype.ofEquiv Unit perfectBinaryTreeVertexZeroEquiv.symm
  | h + 1 =>
    let _ : Fintype (PerfectBinaryTreeVertex h) := instFintypePerfectBinaryTreeVertex h
    Fintype.ofEquiv (Unit ⊕ (PerfectBinaryTreeVertex h ⊕ PerfectBinaryTreeVertex h))
      (perfectBinaryTreeVertexSuccEquiv h).symm

/-- The perfect binary tree $BT_h$ of height $h$ has exactly $2^{h + 1} - 1$ vertices. -/
theorem card_perfectBinaryTreeVertex (h : ℕ) :
    Fintype.card (PerfectBinaryTreeVertex h) = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => rw [Fintype.card_congr perfectBinaryTreeVertexZeroEquiv]; rfl
  | succ h ih =>
    rw [Fintype.card_congr (perfectBinaryTreeVertexSuccEquiv h)]
    simp only [Fintype.card_sum, Fintype.card_unique, ih]
    have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-! ## Vertex Structure, Navigation, and Combinatorial Tree Distance -/

namespace PerfectBinaryTreeVertex

/-- Depth (distance from the root) of a vertex in $BT_h$. -/
def depth : {h : ℕ} → PerfectBinaryTreeVertex h → ℕ
  | _, .root => 0
  | _, .left u => u.depth + 1
  | _, .right u => u.depth + 1

@[simp] theorem depth_root {h : ℕ} : (.root : PerfectBinaryTreeVertex h).depth = 0 := rfl

@[simp] theorem depth_left {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    (PerfectBinaryTreeVertex.left u).depth = u.depth + 1 := rfl

@[simp] theorem depth_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    (PerfectBinaryTreeVertex.right u).depth = u.depth + 1 := rfl

/-- Every vertex in $BT_h$ has depth at most $h$. -/
theorem depth_le {h : ℕ} (v : PerfectBinaryTreeVertex h) : v.depth ≤ h := by
  induction h with
  | zero => cases v; exact le_rfl
  | succ h ih =>
    cases v with
    | root => exact Nat.zero_le _
    | left u => exact Nat.succ_le_succ (ih u)
    | right u => exact Nat.succ_le_succ (ih u)

/-- A vertex has depth `0` if and only if it is the root. -/
@[simp] theorem depth_eq_zero_iff {h : ℕ} {v : PerfectBinaryTreeVertex h} :
    v.depth = 0 ↔ v = .root := by
  cases v <;> simp

/-- Every non-root vertex has strictly positive depth. -/
theorem depth_pos_of_ne_root {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v ≠ .root) :
    0 < v.depth :=
  Nat.pos_of_ne_zero (mt depth_eq_zero_iff.mp hv)

/-- Top-level branch indicator in $BT_{h + 1}$: `0` at `.root`, `-1` in `.left`, `1` in
`.right`. -/
def branchSide : {h : ℕ} → PerfectBinaryTreeVertex (h + 1) → ℤ
  | _, .root => 0
  | _, .left _ => -1
  | _, .right _ => 1

@[simp] theorem branchSide_root {h : ℕ} :
    (.root : PerfectBinaryTreeVertex (h + 1)).branchSide = 0 := rfl

@[simp] theorem branchSide_left {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    (PerfectBinaryTreeVertex.left u).branchSide = -1 := rfl

@[simp] theorem branchSide_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    (PerfectBinaryTreeVertex.right u).branchSide = 1 := rfl

/-- Parent of a vertex in $BT_h$, fixing the root. -/
def parent : {h : ℕ} → PerfectBinaryTreeVertex h → PerfectBinaryTreeVertex h
  | _, .root => .root
  | _, .left u => if u = .root then .root else .left u.parent
  | _, .right u => if u = .root then .root else .right u.parent

@[simp] theorem parent_root {h : ℕ} :
    (.root : PerfectBinaryTreeVertex h).parent = .root := rfl

@[simp] theorem parent_left_root {h : ℕ} :
    (PerfectBinaryTreeVertex.left (.root : PerfectBinaryTreeVertex h)).parent = .root := rfl

@[simp] theorem parent_right_root {h : ℕ} :
    (PerfectBinaryTreeVertex.right (.root : PerfectBinaryTreeVertex h)).parent = .root := rfl

/-- Parent of a non-root vertex in the left subtree. -/
theorem parent_left_of_ne_root {h : ℕ} {u : PerfectBinaryTreeVertex h} (hu : u ≠ .root) :
    (PerfectBinaryTreeVertex.left u).parent = .left u.parent := by
  simp [parent, hu]

/-- Parent of a non-root vertex in the right subtree. -/
theorem parent_right_of_ne_root {h : ℕ} {u : PerfectBinaryTreeVertex h} (hu : u ≠ .root) :
    (PerfectBinaryTreeVertex.right u).parent = .right u.parent := by
  simp [parent, hu]

/-- Moving to the parent decreases the depth of any non-root vertex by `1`. -/
theorem depth_parent_of_ne_root {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v ≠ .root) :
    v.parent.depth = v.depth - 1 := by
  induction h with
  | zero => cases v; exact (hv rfl).elim
  | succ h ih =>
    cases v with
    | root => exact (hv rfl).elim
    | left u =>
      by_cases hu : u = .root
      · subst hu; rfl
      · rw [parent_left_of_ne_root hu, depth_left, ih hu, depth_left]
        have := depth_pos_of_ne_root hu; omega
    | right u =>
      by_cases hu : u = .root
      · subst hu; rfl
      · rw [parent_right_of_ne_root hu, depth_right, ih hu, depth_right]
        have := depth_pos_of_ne_root hu; omega

/-- The leftmost leaf of $BT_h$ (depth $h$, branching left at every step). -/
def leftmostLeaf : (h : ℕ) → PerfectBinaryTreeVertex h
  | 0 => .root
  | h + 1 => .left (leftmostLeaf h)

/-- The rightmost leaf of $BT_h$ (depth $h$, branching right at every step). -/
def rightmostLeaf : (h : ℕ) → PerfectBinaryTreeVertex h
  | 0 => .root
  | h + 1 => .right (rightmostLeaf h)

@[simp] theorem leftmostLeaf_zero : leftmostLeaf 0 = .root := rfl

@[simp] theorem leftmostLeaf_succ (h : ℕ) : leftmostLeaf (h + 1) = .left (leftmostLeaf h) := rfl

@[simp] theorem rightmostLeaf_zero : rightmostLeaf 0 = .root := rfl

@[simp] theorem rightmostLeaf_succ (h : ℕ) : rightmostLeaf (h + 1) = .right (rightmostLeaf h) := rfl

/-- The leftmost leaf of $BT_h$ lies at depth $h$. -/
@[simp] theorem depth_leftmostLeaf : (h : ℕ) → (leftmostLeaf h).depth = h
  | 0 => rfl
  | h + 1 => by simp [depth_leftmostLeaf h]

/-- The rightmost leaf of $BT_h$ lies at depth $h$. -/
@[simp] theorem depth_rightmostLeaf : (h : ℕ) → (rightmostLeaf h).depth = h
  | 0 => rfl
  | h + 1 => by simp [depth_rightmostLeaf h]

/-- For $h \ge 1$, the leftmost leaf is distinct from the root. -/
theorem leftmostLeaf_ne_root {h : ℕ} (hh : 1 ≤ h) : leftmostLeaf h ≠ .root := by
  cases h with | zero => omega | succ h => simp

/-- For $h \ge 1$, the rightmost leaf is distinct from the root. -/
theorem rightmostLeaf_ne_root {h : ℕ} (hh : 1 ≤ h) : rightmostLeaf h ≠ .root := by
  cases h with | zero => omega | succ h => simp

/-- Combinatorial shortest-path distance between two vertices of $BT_h$. -/
def treeDist : {h : ℕ} → PerfectBinaryTreeVertex h → PerfectBinaryTreeVertex h → ℕ
  | _, .root, v => v.depth
  | _, u, .root => u.depth
  | _, .left u, .left v => u.treeDist v
  | _, .right u, .right v => u.treeDist v
  | _, .left u, .right v => u.depth + v.depth + 2
  | _, .right u, .left v => u.depth + v.depth + 2

@[simp] theorem treeDist_root_left {h : ℕ} (v : PerfectBinaryTreeVertex h) :
    (.root : PerfectBinaryTreeVertex h).treeDist v = v.depth := by cases v <;> rfl

@[simp] theorem treeDist_root_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    u.treeDist .root = u.depth := by cases u <;> rfl

@[simp] theorem treeDist_left_left {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (PerfectBinaryTreeVertex.left u).treeDist (.left v) = u.treeDist v := rfl

@[simp] theorem treeDist_right_right {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (PerfectBinaryTreeVertex.right u).treeDist (.right v) = u.treeDist v := rfl

@[simp] theorem treeDist_left_right {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (PerfectBinaryTreeVertex.left u).treeDist (.right v) = u.depth + v.depth + 2 := rfl

@[simp] theorem treeDist_right_left {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (PerfectBinaryTreeVertex.right u).treeDist (.left v) = u.depth + v.depth + 2 := rfl

/-- The tree distance from any vertex to itself is `0`. -/
@[simp] theorem treeDist_self : {h : ℕ} → (v : PerfectBinaryTreeVertex h) → v.treeDist v = 0
  | _, .root => rfl
  | _, .left u => treeDist_self u
  | _, .right u => treeDist_self u

/-- Tree distance is symmetric. -/
theorem treeDist_comm {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    u.treeDist v = v.treeDist u := by
  induction h with
  | zero => cases u; cases v; rfl
  | succ h ih => cases u <;> cases v <;> simp [ih, add_comm]

/-- Tree distance is bounded above by the sum of vertex depths. -/
theorem treeDist_le_depth_add_depth {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    u.treeDist v ≤ u.depth + v.depth := by
  induction h with
  | zero => cases u; cases v; exact le_rfl
  | succ h ih =>
    match u, v with
    | .root, _ | _, .root => simp
    | .left u, .left v | .right u, .right v =>
      have := ih u v
      simp only [treeDist_left_left, treeDist_right_right, depth_left, depth_right]; omega
    | .left _, .right _ | .right _, .left _ =>
      simp only [treeDist_left_right, treeDist_right_left, depth_left, depth_right]; omega

private theorem depth_le_depth_add_treeDist {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    v.depth ≤ u.depth + u.treeDist v := by
  induction h with
  | zero => cases u; cases v; exact le_rfl
  | succ h ih =>
    match u, v with
    | .root, _ | _, .root => simp
    | .left u, .left v | .right u, .right v =>
      have := ih u v
      simp only [treeDist_left_left, treeDist_right_right, depth_left, depth_right]; omega
    | .left _, .right _ | .right _, .left _ =>
      simp only [treeDist_left_right, treeDist_right_left, depth_left, depth_right]; omega

/-- Tree distance satisfies the triangle inequality. -/
theorem treeDist_triangle {h : ℕ} (u v w : PerfectBinaryTreeVertex h) :
    u.treeDist w ≤ u.treeDist v + v.treeDist w := by
  induction h with
  | zero => cases u; cases v; cases w; exact le_rfl
  | succ h ih =>
    match u, v, w with
    | .root, v, w => simpa using depth_le_depth_add_treeDist v w
    | u, v, .root =>
      have h' := depth_le_depth_add_treeDist v u
      rw [treeDist_comm] at h'; simpa [add_comm] using h'
    | .left u, .left v, .left w | .right u, .right v, .right w => exact ih u v w
    | .left u, .root, .left w | .left u, .right _, .left w
    | .right u, .root, .right w | .right u, .left _, .right w =>
      have := treeDist_le_depth_add_depth u w
      simp only [treeDist_left_left, treeDist_right_right, treeDist_root_right, treeDist_root_left,
        treeDist_left_right, treeDist_right_left, depth_left, depth_right]; omega
    | .left _, .root, .right _ | .right _, .root, .left _ =>
      simp only [treeDist_left_right, treeDist_right_left, treeDist_root_right, treeDist_root_left,
        depth_left, depth_right]; omega
    | .left u, .left v, .right _ | .right u, .right v, .left _ =>
      have h' := depth_le_depth_add_treeDist v u
      rw [treeDist_comm] at h'
      simp only [treeDist_left_right, treeDist_right_left, treeDist_left_left,
        treeDist_right_right]; omega
    | .left _, .right v, .right w | .right _, .left v, .left w =>
      have := depth_le_depth_add_treeDist v w
      simp only [treeDist_left_right, treeDist_right_left, treeDist_left_left,
        treeDist_right_right]; omega

/-- The tree distance between the leftmost and rightmost leaves of $BT_h$ equals $2h$. -/
@[simp] theorem treeDist_leftmostLeaf_rightmostLeaf (h : ℕ) :
    (leftmostLeaf h).treeDist (rightmostLeaf h) = 2 * h := by
  cases h with
  | zero => rfl
  | succ h =>
    simp only [leftmostLeaf_succ, rightmostLeaf_succ, treeDist_left_right,
      depth_leftmostLeaf, depth_rightmostLeaf]; omega

/-- Any two vertices of $BT_h$ have tree distance at most $2h$. -/
theorem treeDist_le_two_mul {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    u.treeDist v ≤ 2 * h := by
  have := treeDist_le_depth_add_depth u v; have := u.depth_le; have := v.depth_le; omega

end PerfectBinaryTreeVertex

/-! ## Perfect Binary Tree Graph, Embeddings, and Symmetries -/

/-- The perfect binary tree $BT_h$ of height $h$, defined recursively as a simple graph on
`PerfectBinaryTreeVertex h`. -/
def perfectBinaryTree : (h : ℕ) → SimpleGraph (PerfectBinaryTreeVertex h)
  | 0 => ⊥
  | h + 1 =>
    { Adj
        | .root, .left v => v = .root
        | .root, .right v => v = .root
        | .left u, .root => u = .root
        | .right u, .root => u = .root
        | .left u, .left v => (perfectBinaryTree h).Adj u v
        | .right u, .right v => (perfectBinaryTree h).Adj u v
        | _, _ => False
      symm := ⟨fun u v huv ↦ by
        cases u <;> cases v <;> first | exact huv | exact (perfectBinaryTree h).symm.symm _ _ huv⟩
      loopless := ⟨fun u hu ↦ by
        cases u with
        | root => exact hu
        | left u => exact (perfectBinaryTree h).loopless.irrefl u hu
        | right u => exact (perfectBinaryTree h).loopless.irrefl u hu⟩ }

/-- Computable decidability of adjacency in `perfectBinaryTree h`. -/
instance instDecidableRelPerfectBinaryTreeAdj :
    (h : ℕ) → DecidableRel (perfectBinaryTree h).Adj
  | 0, _, _ => isFalse id
  | _ + 1, .root, .root => isFalse id
  | _ + 1, .root, .left v => inferInstanceAs (Decidable (v = .root))
  | _ + 1, .root, .right v => inferInstanceAs (Decidable (v = .root))
  | _ + 1, .left u, .root => inferInstanceAs (Decidable (u = .root))
  | _ + 1, .right u, .root => inferInstanceAs (Decidable (u = .root))
  | h + 1, .left u, .left v => instDecidableRelPerfectBinaryTreeAdj h u v
  | h + 1, .right u, .right v => instDecidableRelPerfectBinaryTreeAdj h u v
  | _ + 1, .left _, .right _ => isFalse id
  | _ + 1, .right _, .left _ => isFalse id

@[simp] theorem perfectBinaryTree_zero : perfectBinaryTree 0 = ⊥ := rfl

@[simp] theorem perfectBinaryTree_adj_root_iff {h : ℕ} {v : PerfectBinaryTreeVertex (h + 1)} :
    (perfectBinaryTree (h + 1)).Adj .root v ↔ v = .left .root ∨ v = .right .root := by
  cases v <;> simp [perfectBinaryTree]

@[simp] theorem perfectBinaryTree_adj_left_root {h : ℕ} {u : PerfectBinaryTreeVertex h} :
    (perfectBinaryTree (h + 1)).Adj (.left u) .root ↔ u = .root := Iff.rfl

@[simp] theorem perfectBinaryTree_adj_right_root {h : ℕ} {u : PerfectBinaryTreeVertex h} :
    (perfectBinaryTree (h + 1)).Adj (.right u) .root ↔ u = .root := Iff.rfl

@[simp] theorem perfectBinaryTree_adj_left_left {h : ℕ} {u v : PerfectBinaryTreeVertex h} :
    (perfectBinaryTree (h + 1)).Adj (.left u) (.left v) ↔ (perfectBinaryTree h).Adj u v :=
  Iff.rfl

@[simp] theorem perfectBinaryTree_adj_right_right {h : ℕ} {u v : PerfectBinaryTreeVertex h} :
    (perfectBinaryTree (h + 1)).Adj (.right u) (.right v) ↔ (perfectBinaryTree h).Adj u v :=
  Iff.rfl

@[simp] theorem not_perfectBinaryTree_adj_left_right {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    ¬ (perfectBinaryTree (h + 1)).Adj (.left u) (.right v) := id

@[simp] theorem not_perfectBinaryTree_adj_right_left {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    ¬ (perfectBinaryTree (h + 1)).Adj (.right u) (.left v) := id

/-- No vertex of depth at least `2` is adjacent to the root of $BT_h$. -/
theorem not_perfectBinaryTree_adj_root_of_two_le_depth {h : ℕ} {v : PerfectBinaryTreeVertex h}
    (hv : 2 ≤ v.depth) : ¬ (perfectBinaryTree h).Adj .root v := by
  cases h with
  | zero => cases v; simp at hv
  | succ h =>
    rw [perfectBinaryTree_adj_root_iff]
    rintro (rfl | rfl) <;> simp at hv

namespace PerfectBinaryTreeVertex

/-- Every non-root vertex is adjacent to its parent in `perfectBinaryTree h`. -/
theorem adj_parent_of_ne_root {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v ≠ .root) :
    (perfectBinaryTree h).Adj v v.parent := by
  induction h with
  | zero => cases v; exact (hv rfl).elim
  | succ h ih =>
    cases v with
    | root => exact (hv rfl).elim
    | left u =>
      by_cases hu : u = .root
      · subst hu; simp
      · rw [parent_left_of_ne_root hu, perfectBinaryTree_adj_left_left]; exact ih hu
    | right u =>
      by_cases hu : u = .root
      · subst hu; simp
      · rw [parent_right_of_ne_root hu, perfectBinaryTree_adj_right_right]; exact ih hu

/-- Two vertices of $BT_h$ have tree distance `1` if and only if they are adjacent. -/
theorem treeDist_eq_one_iff_adj {h : ℕ} {u v : PerfectBinaryTreeVertex h} :
    u.treeDist v = 1 ↔ (perfectBinaryTree h).Adj u v := by
  induction h with
  | zero => cases u; cases v; simp
  | succ h ih => cases u <;> cases v <;> simp [ih]

end PerfectBinaryTreeVertex

/-- Induced subgraph embedding of $BT_h$ as the left subtree of $BT_{h + 1}$. -/
def perfectBinaryTreeLeftEmb (h : ℕ) :
    perfectBinaryTree h ↪g perfectBinaryTree (h + 1) where
  toFun := .left
  inj' _ _ hEq := PerfectBinaryTreeVertex.left.inj hEq
  map_rel_iff' := Iff.rfl

@[simp] theorem perfectBinaryTreeLeftEmb_apply (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    perfectBinaryTreeLeftEmb h u = .left u := rfl

/-- Induced subgraph embedding of $BT_h$ as the right subtree of $BT_{h + 1}$. -/
def perfectBinaryTreeRightEmb (h : ℕ) :
    perfectBinaryTree h ↪g perfectBinaryTree (h + 1) where
  toFun := .right
  inj' _ _ hEq := PerfectBinaryTreeVertex.right.inj hEq
  map_rel_iff' := Iff.rfl

@[simp] theorem perfectBinaryTreeRightEmb_apply (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    perfectBinaryTreeRightEmb h u = .right u := rfl

/-- Involution automorphism of $BT_{h + 1}$ swapping the left and right subtrees while fixing
the root. -/
def swapBranchesIso (h : ℕ) :
    perfectBinaryTree (h + 1) ≃g perfectBinaryTree (h + 1) where
  toFun | .root => .root | .left u => .right u | .right u => .left u
  invFun | .root => .root | .left u => .right u | .right u => .left u
  left_inv | .root | .left _ | .right _ => rfl
  right_inv | .root | .left _ | .right _ => rfl
  map_rel_iff' := by intro u v; cases u <;> cases v <;> simp

@[simp] theorem swapBranchesIso_root (h : ℕ) : swapBranchesIso h .root = .root := rfl

@[simp] theorem swapBranchesIso_left (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    swapBranchesIso h (.left u) = .right u := rfl

@[simp] theorem swapBranchesIso_right (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    swapBranchesIso h (.right u) = .left u := rfl

@[simp] theorem swapBranchesIso_symm (h : ℕ) :
    (swapBranchesIso h).symm = swapBranchesIso h := rfl

/-- Graph isomorphism between $BT_1$ and `pathGraph 3`, mapping `.left .root ↦ 0`, `.root ↦ 1`,
and `.right .root ↦ 2`. -/
def perfectBinaryTreeOneIsoPathGraph : perfectBinaryTree 1 ≃g pathGraph 3 where
  toFun | .left _ => 0 | .root => 1 | .right _ => 2
  invFun | ⟨0, _⟩ => .left .root | ⟨1, _⟩ => .root | ⟨2, _⟩ => .right .root
  left_inv
    | .root => rfl
    | .left .root => rfl
    | .right .root => rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    intro u v
    match u, v with
    | .root, .root | .left .root, .left .root | .right .root, .right .root => simp
    | .root, .left .root | .root, .right .root | .left .root, .root | .right .root, .root
    | .left .root, .right .root | .right .root, .left .root => simp [pathGraph_adj]

@[simp] theorem perfectBinaryTreeOneIsoPathGraph_left_root :
    perfectBinaryTreeOneIsoPathGraph (.left .root) = 0 := rfl

@[simp] theorem perfectBinaryTreeOneIsoPathGraph_root :
    perfectBinaryTreeOneIsoPathGraph .root = 1 := rfl

@[simp] theorem perfectBinaryTreeOneIsoPathGraph_right_root :
    perfectBinaryTreeOneIsoPathGraph (.right .root) = 2 := rfl

@[simp] theorem perfectBinaryTreeOneIsoPathGraph_symm_zero :
    perfectBinaryTreeOneIsoPathGraph.symm 0 = .left .root := rfl

@[simp] theorem perfectBinaryTreeOneIsoPathGraph_symm_one :
    perfectBinaryTreeOneIsoPathGraph.symm 1 = .root := rfl

@[simp] theorem perfectBinaryTreeOneIsoPathGraph_symm_two :
    perfectBinaryTreeOneIsoPathGraph.symm 2 = .right .root := rfl

/-! ## Canonical Root Walks, Connectedness, and Exact Graph Metric -/

/-- Evaluation of `(perfectBinaryTreeLeftEmb h).toHom` on a vertex. -/
theorem perfectBinaryTreeLeftEmb_toHom_apply (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    (perfectBinaryTreeLeftEmb h).toHom u = .left u := rfl

/-- Evaluation of `(perfectBinaryTreeRightEmb h).toHom` on a vertex. -/
theorem perfectBinaryTreeRightEmb_toHom_apply (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    (perfectBinaryTreeRightEmb h).toHom u = .right u := rfl

/-- Canonical shortest walk from `.root` to `v` in `perfectBinaryTree h`. -/
def walkFromRoot : {h : ℕ} → (v : PerfectBinaryTreeVertex h) →
    (perfectBinaryTree h).Walk .root v
  | _, .root => .nil
  | h + 1, .left u =>
    .cons (by simp)
      (((walkFromRoot u).map (perfectBinaryTreeLeftEmb h).toHom).copy
        (perfectBinaryTreeLeftEmb_toHom_apply h .root)
        (perfectBinaryTreeLeftEmb_toHom_apply h u))
  | h + 1, .right u =>
    .cons (by simp)
      (((walkFromRoot u).map (perfectBinaryTreeRightEmb h).toHom).copy
        (perfectBinaryTreeRightEmb_toHom_apply h .root)
        (perfectBinaryTreeRightEmb_toHom_apply h u))

@[simp] theorem walkFromRoot_root {h : ℕ} :
    walkFromRoot (.root : PerfectBinaryTreeVertex h) = .nil := rfl

theorem walkFromRoot_left {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    walkFromRoot (.left u) =
      .cons (by simp)
        (((walkFromRoot u).map (perfectBinaryTreeLeftEmb h).toHom).copy
          (perfectBinaryTreeLeftEmb_toHom_apply h .root)
          (perfectBinaryTreeLeftEmb_toHom_apply h u)) := rfl

theorem walkFromRoot_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    walkFromRoot (.right u) =
      .cons (by simp)
        (((walkFromRoot u).map (perfectBinaryTreeRightEmb h).toHom).copy
          (perfectBinaryTreeRightEmb_toHom_apply h .root)
          (perfectBinaryTreeRightEmb_toHom_apply h u)) := rfl

/-- The canonical walk from the root to `v` has length equal to `v.depth`. -/
@[simp] theorem walkFromRoot_length {h : ℕ} (v : PerfectBinaryTreeVertex h) :
    (walkFromRoot v).length = v.depth := by
  induction h with
  | zero => cases v; rfl
  | succ h ih =>
    cases v with
    | root => rfl
    | left u =>
      rw [walkFromRoot_left, Walk.length_cons, Walk.length_copy, Walk.length_map, ih u]
      rfl
    | right u =>
      rw [walkFromRoot_right, Walk.length_cons, Walk.length_copy, Walk.length_map, ih u]
      rfl

@[simp] theorem support_walkFromRoot_left {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    (walkFromRoot (.left u)).support = .root :: (walkFromRoot u).support.map .left := by
  rw [walkFromRoot_left, Walk.support_cons, Walk.support_copy, Walk.support_map]
  rfl

@[simp] theorem support_walkFromRoot_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    (walkFromRoot (.right u)).support = .root :: (walkFromRoot u).support.map .right := by
  rw [walkFromRoot_right, Walk.support_cons, Walk.support_copy, Walk.support_map]
  rfl

/-- The perfect binary tree $BT_h$ is connected for every height $h$. -/
theorem connected_perfectBinaryTree (h : ℕ) : (perfectBinaryTree h).Connected :=
  ⟨fun u v ↦ ((walkFromRoot u).reverse.append (walkFromRoot v)).reachable⟩

private theorem treeDist_le_walk_length {h : ℕ} {u v : PerfectBinaryTreeVertex h}
    (p : (perfectBinaryTree h).Walk u v) : u.treeDist v ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hstep := PerfectBinaryTreeVertex.treeDist_eq_one_iff_adj.mpr hadj
    have htri := PerfectBinaryTreeVertex.treeDist_triangle a b c
    simp only [Walk.length_cons]
    omega

private theorem exists_walk_length_eq_treeDist {h : ℕ}
    (u v : PerfectBinaryTreeVertex h) :
    ∃ p : (perfectBinaryTree h).Walk u v, p.length = u.treeDist v := by
  induction h with
  | zero => cases u; cases v; exact ⟨.nil, rfl⟩
  | succ h ih =>
    match u, v with
    | .root, v => exact ⟨walkFromRoot v, by simp⟩
    | u, .root => exact ⟨(walkFromRoot u).reverse, by simp⟩
    | .left u, .left v =>
      obtain ⟨p, hp⟩ := ih u v
      refine ⟨(p.map (perfectBinaryTreeLeftEmb h).toHom).copy
        (perfectBinaryTreeLeftEmb_toHom_apply h u)
        (perfectBinaryTreeLeftEmb_toHom_apply h v), ?_⟩
      rw [Walk.length_copy, Walk.length_map, hp]; rfl
    | .right u, .right v =>
      obtain ⟨p, hp⟩ := ih u v
      refine ⟨(p.map (perfectBinaryTreeRightEmb h).toHom).copy
        (perfectBinaryTreeRightEmb_toHom_apply h u)
        (perfectBinaryTreeRightEmb_toHom_apply h v), ?_⟩
      rw [Walk.length_copy, Walk.length_map, hp]; rfl
    | .left u, .right v =>
      refine ⟨(walkFromRoot (.left u)).reverse.append (walkFromRoot (.right v)), ?_⟩
      simp only [Walk.length_append, Walk.length_reverse, walkFromRoot_length,
        PerfectBinaryTreeVertex.depth_left, PerfectBinaryTreeVertex.depth_right,
        PerfectBinaryTreeVertex.treeDist_left_right]
      omega
    | .right u, .left v =>
      refine ⟨(walkFromRoot (.right u)).reverse.append (walkFromRoot (.left v)), ?_⟩
      simp only [Walk.length_append, Walk.length_reverse, walkFromRoot_length,
        PerfectBinaryTreeVertex.depth_right, PerfectBinaryTreeVertex.depth_left,
        PerfectBinaryTreeVertex.treeDist_right_left]
      omega

/-- The extended graph distance in `perfectBinaryTree h` equals `treeDist`. -/
theorem edist_perfectBinaryTree {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree h).edist u v = u.treeDist v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_length_eq_treeDist u v
    simpa [hp] using p.edist_le
  · refine le_iInf fun p ↦ ?_
    exact_mod_cast treeDist_le_walk_length p

/-- The natural-valued graph distance in `perfectBinaryTree h` equals `treeDist`. -/
theorem dist_perfectBinaryTree {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree h).dist u v = u.treeDist v := by
  simp [SimpleGraph.dist, edist_perfectBinaryTree]

@[simp] theorem dist_perfectBinaryTree_root {h : ℕ} (v : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree h).dist .root v = v.depth := by
  rw [dist_perfectBinaryTree, PerfectBinaryTreeVertex.treeDist_root_left]

@[simp] theorem dist_perfectBinaryTree_root_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree h).dist u .root = u.depth := by
  rw [dist_perfectBinaryTree, PerfectBinaryTreeVertex.treeDist_root_right]

@[simp] theorem dist_perfectBinaryTree_left_left {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree (h + 1)).dist (.left u) (.left v) = (perfectBinaryTree h).dist u v := by
  simp [dist_perfectBinaryTree]

@[simp] theorem dist_perfectBinaryTree_right_right {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree (h + 1)).dist (.right u) (.right v) = (perfectBinaryTree h).dist u v := by
  simp [dist_perfectBinaryTree]

@[simp] theorem dist_perfectBinaryTree_left_right {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree (h + 1)).dist (.left u) (.right v) = u.depth + v.depth + 2 := by
  simp [dist_perfectBinaryTree]

@[simp] theorem dist_perfectBinaryTree_right_left {h : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree (h + 1)).dist (.right u) (.left v) = u.depth + v.depth + 2 := by
  simp [dist_perfectBinaryTree]

@[simp] theorem dist_perfectBinaryTree_leftmostLeaf_rightmostLeaf (h : ℕ) :
    (perfectBinaryTree h).dist (PerfectBinaryTreeVertex.leftmostLeaf h)
      (PerfectBinaryTreeVertex.rightmostLeaf h) = 2 * h := by
  simp [dist_perfectBinaryTree]

/-- Every vertex on the canonical root-to-rightmost-leaf path of $BT_k$ is at distance at least
$k$ from the leftmost leaf. -/
theorem le_dist_leftmostLeaf_of_mem_walkFromRoot_rightmostLeaf {k : ℕ}
    {y : PerfectBinaryTreeVertex k}
    (hy : y ∈ (walkFromRoot (PerfectBinaryTreeVertex.rightmostLeaf k)).support) :
    k ≤ (perfectBinaryTree k).dist (PerfectBinaryTreeVertex.leftmostLeaf k) y := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ h =>
    simp only [PerfectBinaryTreeVertex.rightmostLeaf_succ, support_walkFromRoot_right,
      List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨z, _, rfl⟩
    · simp
    · simp only [PerfectBinaryTreeVertex.leftmostLeaf_succ, dist_perfectBinaryTree_left_right,
        PerfectBinaryTreeVertex.depth_leftmostLeaf]
      omega

/-- Every vertex on the canonical root-to-leftmost-leaf path of $BT_k$ is at distance at least
$k$ from the rightmost leaf. -/
theorem le_dist_rightmostLeaf_of_mem_walkFromRoot_leftmostLeaf {k : ℕ}
    {y : PerfectBinaryTreeVertex k}
    (hy : y ∈ (walkFromRoot (PerfectBinaryTreeVertex.leftmostLeaf k)).support) :
    k ≤ (perfectBinaryTree k).dist (PerfectBinaryTreeVertex.rightmostLeaf k) y := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ h =>
    simp only [PerfectBinaryTreeVertex.leftmostLeaf_succ, support_walkFromRoot_left,
      List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨z, _, rfl⟩
    · simp
    · simp only [PerfectBinaryTreeVertex.rightmostLeaf_succ, dist_perfectBinaryTree_right_left,
        PerfectBinaryTreeVertex.depth_rightmostLeaf]
      omega

/-! ## Vertex Degrees, Edge Count, and Acyclicity -/

/-- The root of $BT_h$ has degree `0` when `h = 0` and degree `2` when `h ≥ 1`. -/
theorem degree_perfectBinaryTree_root (h : ℕ) :
    (perfectBinaryTree h).degree .root = if h = 0 then 0 else 2 := by
  cases h with
  | zero =>
    rw [← card_neighborFinset_eq_degree]
    simp only [↓reduceIte, Finset.card_eq_zero]
    ext v; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]; exact id
  | succ h =>
    have hnf : (perfectBinaryTree (h + 1)).neighborFinset .root = {.left .root, .right .root} := by
      ext v; simp [mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, hnf]
    simp

private theorem degree_perfectBinaryTree_left (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree (h + 1)).degree (.left u) =
      (perfectBinaryTree h).degree u + if u = .root then 1 else 0 := by
  by_cases hu : u = .root
  · subst hu
    have hnf : (perfectBinaryTree (h + 1)).neighborFinset (.left .root) =
        insert .root (((perfectBinaryTree h).neighborFinset .root).map
          (perfectBinaryTreeLeftEmb h).toEmbedding) := by
      ext v; cases v <;> simp [mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem (by simp),
      Finset.card_map, card_neighborFinset_eq_degree]
    simp
  · have hnf : (perfectBinaryTree (h + 1)).neighborFinset (.left u) =
        ((perfectBinaryTree h).neighborFinset u).map (perfectBinaryTreeLeftEmb h).toEmbedding := by
      ext v; cases v <;> simp [mem_neighborFinset, hu]
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_map, card_neighborFinset_eq_degree]
    simp [hu]

private theorem degree_perfectBinaryTree_right (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree (h + 1)).degree (.right u) =
      (perfectBinaryTree h).degree u + if u = .root then 1 else 0 := by
  have hdeg := (swapBranchesIso h).degree_eq (.left u)
  rw [swapBranchesIso_left] at hdeg
  rw [hdeg, degree_perfectBinaryTree_left]

private theorem degree_perfectBinaryTree_formula {h : ℕ} (hh : 1 ≤ h)
    (v : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree h).degree v =
      if v.depth = 0 then 2 else if v.depth = h then 1 else 3 := by
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      cases v with
      | root => simp [degree_perfectBinaryTree_root]
      | left u => cases u; rw [degree_perfectBinaryTree_left, degree_perfectBinaryTree_root]; simp
      | right u => cases u; rw [degree_perfectBinaryTree_right, degree_perfectBinaryTree_root]; simp
    | succ h =>
      have hsub : ∀ u : PerfectBinaryTreeVertex (h + 1),
          (perfectBinaryTree (h + 1)).degree u + (if u = .root then 1 else 0) =
            if u.depth + 1 = 0 then 2 else if u.depth + 1 = h + 2 then 1 else 3 := by
        intro u
        rw [ih (Nat.succ_le_succ (Nat.zero_le h))]
        by_cases hu : u = .root
        · subst hu; simp
        · have h0 : u.depth ≠ 0 := mt PerfectBinaryTreeVertex.depth_eq_zero_iff.mp hu
          simp only [hu, h0, ↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_right_cancel_iff]
      cases v with
      | root => simp [degree_perfectBinaryTree_root]
      | left u =>
        rw [degree_perfectBinaryTree_left, PerfectBinaryTreeVertex.depth_left]; exact hsub u
      | right u =>
        rw [degree_perfectBinaryTree_right, PerfectBinaryTreeVertex.depth_right]; exact hsub u

/-- In $BT_h$ ($h \ge 1$), a vertex has degree `1` if and only if it is a leaf (depth `h`). -/
theorem degree_perfectBinaryTree_eq_one_iff {h : ℕ} (hh : 1 ≤ h)
    {v : PerfectBinaryTreeVertex h} :
    (perfectBinaryTree h).degree v = 1 ↔ v.depth = h := by
  rw [degree_perfectBinaryTree_formula hh]
  split_ifs <;> omega

/-- In $BT_h$ ($h \ge 1$), a vertex has degree `3` if and only if it is a non-root interior
vertex (`0 < v.depth < h`). -/
theorem degree_perfectBinaryTree_eq_three_iff {h : ℕ} (hh : 1 ≤ h)
    {v : PerfectBinaryTreeVertex h} :
    (perfectBinaryTree h).degree v = 3 ↔ 0 < v.depth ∧ v.depth < h := by
  rw [degree_perfectBinaryTree_formula hh]
  have := v.depth_le
  split_ifs <;> omega

private theorem sum_perfectBinaryTreeVertex_succ {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    ∑ v, f v = f .root + (∑ u, f (.left u) + ∑ u, f (.right u)) := by
  rw [Fintype.sum_equiv (perfectBinaryTreeVertexSuccEquiv h) f
    (fun
      | Sum.inl () => f .root
      | Sum.inr (Sum.inl u) => f (.left u)
      | Sum.inr (Sum.inr u) => f (.right u))
    (fun v ↦ by cases v <;> rfl)]
  simp [Fintype.sum_sum_type]

private theorem sum_degree_perfectBinaryTree (h : ℕ) :
    ∑ v : PerfectBinaryTreeVertex h, (perfectBinaryTree h).degree v = 2 * (2 ^ (h + 1) - 2) := by
  induction h with
  | zero =>
    rw [Fintype.sum_equiv perfectBinaryTreeVertexZeroEquiv _ (fun _ ↦ 0) (fun v ↦ by
      cases v; exact degree_perfectBinaryTree_root 0)]
    simp
  | succ h ih =>
    rw [sum_perfectBinaryTreeVertex_succ (fun v ↦ (perfectBinaryTree (h + 1)).degree v),
      degree_perfectBinaryTree_root]
    simp_rw [degree_perfectBinaryTree_left, degree_perfectBinaryTree_right,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ih]
    have hpow : 2 ≤ 2 ^ (h + 1) := by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.succ_le_succ (Nat.zero_le h)))
    rw [pow_succ]; omega

/-- The perfect binary tree $BT_h$ has exactly $2^{h + 1} - 2$ edges. -/
theorem card_edgeFinset_perfectBinaryTree (h : ℕ) :
    (perfectBinaryTree h).edgeFinset.card = 2 ^ (h + 1) - 2 := by
  have hshake := (perfectBinaryTree h).sum_degrees_eq_twice_card_edges
  rw [sum_degree_perfectBinaryTree] at hshake
  omega

/-- The perfect binary tree $BT_h$ is a tree (connected and acyclic) for every height $h$. -/
theorem isTree_perfectBinaryTree (h : ℕ) : (perfectBinaryTree h).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_perfectBinaryTree h, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    card_edgeFinset_perfectBinaryTree, card_perfectBinaryTreeVertex]
  have hpow : 2 ≤ 2 ^ (h + 1) := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.succ_le_succ (Nat.zero_le h)))
  omega

/-- The perfect binary tree $BT_h$ is acyclic for every height $h$. -/
theorem isAcyclic_perfectBinaryTree (h : ℕ) : (perfectBinaryTree h).IsAcyclic :=
  (isTree_perfectBinaryTree h).isAcyclic

/-! ## Eccentricity, Radius, Diameter, and Center -/

/-- Every vertex $v$ of $BT_h$ has eccentricity $h + \mathrm{depth}(v)$. -/
theorem eccent_perfectBinaryTree {h : ℕ} (v : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree h).eccent v = ↑(h + v.depth) := by
  apply le_antisymm
  · rw [eccent_le_iff]
    intro w
    rw [edist_perfectBinaryTree]
    have := PerfectBinaryTreeVertex.treeDist_le_depth_add_depth v w
    have := w.depth_le
    exact_mod_cast (by omega : v.treeDist w ≤ h + v.depth)
  · cases h with
    | zero => cases v; simp
    | succ k =>
      cases v with
      | root =>
        simpa [edist_perfectBinaryTree] using (perfectBinaryTree (k + 1)).edist_le_eccent
          (u := .root) (v := PerfectBinaryTreeVertex.leftmostLeaf (k + 1))
      | left u =>
        have hle := (perfectBinaryTree (k + 1)).edist_le_eccent
          (u := .left u) (v := PerfectBinaryTreeVertex.rightmostLeaf (k + 1))
        rw [edist_perfectBinaryTree] at hle
        have hval : (PerfectBinaryTreeVertex.left u).treeDist
            (PerfectBinaryTreeVertex.rightmostLeaf (k + 1)) =
            (k + 1) + (PerfectBinaryTreeVertex.left u).depth := by
          simp only [PerfectBinaryTreeVertex.rightmostLeaf_succ,
            PerfectBinaryTreeVertex.treeDist_left_right,
            PerfectBinaryTreeVertex.depth_rightmostLeaf,
            PerfectBinaryTreeVertex.depth_left]; omega
        rwa [hval] at hle
      | right u =>
        have hle := (perfectBinaryTree (k + 1)).edist_le_eccent
          (u := .right u) (v := PerfectBinaryTreeVertex.leftmostLeaf (k + 1))
        rw [edist_perfectBinaryTree] at hle
        have hval : (PerfectBinaryTreeVertex.right u).treeDist
            (PerfectBinaryTreeVertex.leftmostLeaf (k + 1)) =
            (k + 1) + (PerfectBinaryTreeVertex.right u).depth := by
          simp only [PerfectBinaryTreeVertex.leftmostLeaf_succ,
            PerfectBinaryTreeVertex.treeDist_right_left,
            PerfectBinaryTreeVertex.depth_leftmostLeaf,
            PerfectBinaryTreeVertex.depth_right]; omega
        rwa [hval] at hle

/-- The radius of $BT_h$ equals its height $h$. -/
theorem radius_perfectBinaryTree (h : ℕ) : (perfectBinaryTree h).radius = h := by
  apply le_antisymm
  · have hle := (perfectBinaryTree h).radius_le_eccent (u := .root)
    simpa [eccent_perfectBinaryTree] using hle
  · refine le_iInf fun v ↦ ?_
    rw [eccent_perfectBinaryTree]
    exact_mod_cast Nat.le_add_right h v.depth

/-- The natural-valued radius of $BT_h$ equals $h$. -/
theorem toNat_radius_perfectBinaryTree (h : ℕ) : (perfectBinaryTree h).radius.toNat = h := by
  simp [radius_perfectBinaryTree]

/-- The extended diameter of $BT_h$ equals $2h$. -/
theorem ediam_perfectBinaryTree (h : ℕ) : (perfectBinaryTree h).ediam = ↑(2 * h) := by
  apply le_antisymm
  · refine iSup_le fun v ↦ ?_
    rw [eccent_perfectBinaryTree]
    have := v.depth_le
    exact_mod_cast (by omega : h + v.depth ≤ 2 * h)
  · have hle := (perfectBinaryTree h).edist_le_ediam
      (u := PerfectBinaryTreeVertex.leftmostLeaf h)
      (v := PerfectBinaryTreeVertex.rightmostLeaf h)
    simpa [edist_perfectBinaryTree] using hle

/-- The diameter of $BT_h$ equals $2h$. -/
theorem diam_perfectBinaryTree (h : ℕ) : (perfectBinaryTree h).diam = 2 * h := by
  simp [SimpleGraph.diam, ediam_perfectBinaryTree]

/-- The center of $BT_h$ is the singleton `{.root}`. -/
theorem center_perfectBinaryTree (h : ℕ) : (perfectBinaryTree h).center = {.root} := by
  ext v
  simp only [mem_center_iff, eccent_perfectBinaryTree, radius_perfectBinaryTree,
    Set.mem_singleton_iff, Nat.cast_inj, add_eq_left,
    PerfectBinaryTreeVertex.depth_eq_zero_iff]

/-! ## Non-Vacuity and Concrete Witnesses -/

/-- Concrete witness at height `1`: $BT_1$ has `3` vertices, radius `1`, diameter `2`, a
degree-`2` root, and degree-`1` leaves. -/
theorem perfectBinaryTree_height_one_witness :
    Fintype.card (PerfectBinaryTreeVertex 1) = 3 ∧
    (perfectBinaryTree 1).radius = 1 ∧
    (perfectBinaryTree 1).diam = 2 ∧
    (perfectBinaryTree 1).degree .root = 2 ∧
    (perfectBinaryTree 1).degree (.left .root) = 1 ∧
    (perfectBinaryTree 1).degree (.right .root) = 1 :=
  ⟨by simp [card_perfectBinaryTreeVertex], by simp [radius_perfectBinaryTree],
    by simp [diam_perfectBinaryTree], by simp [degree_perfectBinaryTree_root],
    (degree_perfectBinaryTree_eq_one_iff le_rfl).mpr rfl,
    (degree_perfectBinaryTree_eq_one_iff le_rfl).mpr rfl⟩

/-- Concrete witness at height `2`: $BT_2$ has `7` vertices, radius `2`, diameter `4`, a
degree-`2` root, degree-`3` interior vertices, and degree-`1` leaves. -/
theorem perfectBinaryTree_height_two_witness :
    Fintype.card (PerfectBinaryTreeVertex 2) = 7 ∧
    (perfectBinaryTree 2).radius = 2 ∧
    (perfectBinaryTree 2).diam = 4 ∧
    (perfectBinaryTree 2).degree .root = 2 ∧
    (perfectBinaryTree 2).degree (.left .root) = 3 ∧
    (perfectBinaryTree 2).degree (.right .root) = 3 ∧
    (perfectBinaryTree 2).degree (.left (.left .root)) = 1 :=
  ⟨by simp [card_perfectBinaryTreeVertex], by simp [radius_perfectBinaryTree],
    by simp [diam_perfectBinaryTree], by simp [degree_perfectBinaryTree_root],
    (degree_perfectBinaryTree_eq_three_iff (by omega)).mpr (by simp),
    (degree_perfectBinaryTree_eq_three_iff (by omega)).mpr (by simp),
    (degree_perfectBinaryTree_eq_one_iff (by omega)).mpr rfl⟩

end SimpleGraph
