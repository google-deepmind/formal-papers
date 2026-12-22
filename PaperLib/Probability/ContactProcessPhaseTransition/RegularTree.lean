module

public import PaperLib.Probability.ContactProcessPhaseTransition.PhaseTransition
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Canonical Regular Trees, Integer Line Maps, and Contact Process Critical Bounds

This module develops canonical graph maps between finite path graphs, the integer line
$\mathbb{Z}$, and the one-dimensional lattice $\mathbb{Z}^1$, constructs the canonical
$d$-regular tree $\mathbb{T}^d$ (`SimpleGraph.regularTreeGraph`) for every $d \in \mathbb{N}$,
establishes its regularity, tree structure, connectedness, and embeddings/isomorphisms with
`SimpleGraph.intLineGraph`, and derives (under standard Lean axioms) contact process critical-rate
bounds and
equivalences on $\mathbb{T}^d$, $\mathbb{Z}$, and $\mathbb{Z}^1$.

## Main declarations
* `SimpleGraph.intLineGraph_adj_iff_eq_add_or_sub`, `SimpleGraph.intLatticeOneIso`,
  `SimpleGraph.pathGraphIntEmbedding`: canonical adjacency, $\mathbb{Z}^1 \simeq_g \mathbb{Z}$
  isomorphism, and finite path embeddings $P_{n+1} \hookrightarrow_g \mathbb{Z}$.
* `SimpleGraph.RegularTreeBranch`, `SimpleGraph.RegularTreeVertex`,
  `SimpleGraph.regularTreeRoot`, `SimpleGraph.regularTreeBranchGraph`,
  `SimpleGraph.regularTreeGraph`: canonical vertex type, root, and $d$-regular tree $\mathbb{T}^d$
  for all $d \in \mathbb{N}$.
* `SimpleGraph.nontrivial_regularTreeVertex`, `SimpleGraph.finite_regularTreeVertex_of_le_one`,
  `SimpleGraph.infinite_regularTreeVertex`, `SimpleGraph.degree_regularTreeGraph`,
  `SimpleGraph.isRegularOfDegree_regularTreeGraph`, `SimpleGraph.isTree_regularTreeGraph`,
  `SimpleGraph.connected_regularTreeGraph`, `SimpleGraph.card_adj_regularTreeGraph_le`:
  cardinality, regularity, acyclicity, connectedness, and neighborhood-bound properties of
  $\mathbb{T}^d$.
* `SimpleGraph.intLineToRegularTreeEmbedding`, `SimpleGraph.regularTreeTwoIsoIntLine`:
  bi-infinite geodesic embedding $\mathbb{Z} \hookrightarrow_g \mathbb{T}^d$ for $d \ge 2$ and
  canonical isomorphism $\mathbb{T}^2 \simeq_g \mathbb{Z}$.
* `ProbabilityTheory.contactThetaVert_regularTreeGraph_eq_zero_of_le_one`,
  `ProbabilityTheory.contactCritRate_regularTreeGraph_eq_top_of_le_one`,
  `ProbabilityTheory.contactCritRate_regularTreeGraph_eq`,
  `ProbabilityTheory.one_div_le_contactCritRate_regularTreeGraph`,
  `ProbabilityTheory.contactCritRate_regularTreeGraph_pos`,
  `ProbabilityTheory.contactCritRate_regularTreeGraph_le`,
  `ProbabilityTheory.contactCritRate_regularTreeGraph_lt_top`,
  `ProbabilityTheory.contactCritRate_regularTreeGraph_two_eq_intLineGraph`,
  `ProbabilityTheory.contactCritRate_intLineGraph_eq_intLatticeGraph_one`: proved in Lean with
  standard axioms, contact process critical-rate bounds and identifications on $\mathbb{T}^d$,
  $\mathbb{Z}$, and $\mathbb{Z}^1$.

## References

* Joel M. Cohen, Mauro Pagliacci, Massimo A Picardello, *Universal properties of the isotropic
  Laplace operator on homogeneous trees*, arXiv:2202.07772 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped ENNReal

namespace SimpleGraph

/-! ### Canonical lattice, line, and finite-path maps -/

section LatticeLineMaps

/-- Adjacency in `SimpleGraph.intLineGraph` is equivalent to $y = x + 1$ or $y = x - 1$. -/
theorem intLineGraph_adj_iff_eq_add_or_sub (x y : ℤ) :
    intLineGraph.Adj x y ↔ y = x + 1 ∨ y = x - 1 := by
  rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
  omega

/-- Canonical graph isomorphism `intLatticeGraph 1 ≃g intLineGraph` evaluating at coordinate $0$. -/
def intLatticeOneIso : intLatticeGraph 1 ≃g intLineGraph where
  toFun x := x 0
  invFun z _ := z
  left_inv x := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl
  map_rel_iff' := by simp [intLatticeGraph_adj, intLineGraph_adj]

/-- Underlying function formula for `intLatticeOneIso`. -/
theorem intLatticeOneIso_def :
    (intLatticeOneIso : (Fin 1 → ℤ) → ℤ) = fun x ↦ x 0 := rfl

/-- Evaluating `intLatticeOneIso` at `x : Fin 1 → ℤ` returns `x 0`. -/
@[simp, grind =]
theorem intLatticeOneIso_apply (x : Fin 1 → ℤ) : intLatticeOneIso x = x 0 := rfl

/-- Evaluating `intLatticeOneIso.symm` at `z : ℤ` returns the constant function `fun _ ↦ z`. -/
@[simp, grind =]
theorem intLatticeOneIso_symm_apply (z : ℤ) : intLatticeOneIso.symm z = fun _ ↦ z := rfl

/-- Canonical induced graph embedding `pathGraph (n + 1) ↪g intLineGraph` sending
$i \in \mathrm{Fin}\,(n + 1)$ to $(i : \mathbb{Z})$. -/
def pathGraphIntEmbedding (n : ℕ) : pathGraph (n + 1) ↪g intLineGraph where
  toFun i := (i.val : ℤ)
  inj' := fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)
  map_rel_iff' {i j} := by
    change intLineGraph.Adj (i.val : ℤ) (j.val : ℤ) ↔ (pathGraph (n + 1)).Adj i j
    rw [pathGraph_adj, intLineGraph_adj_iff_eq_add_or_sub]
    omega

/-- Underlying function formula for `pathGraphIntEmbedding n`. -/
theorem pathGraphIntEmbedding_def (n : ℕ) :
    (pathGraphIntEmbedding n : Fin (n + 1) → ℤ) = fun i ↦ (i.val : ℤ) := rfl

/-- Evaluating `pathGraphIntEmbedding n` at `i : Fin (n + 1)` returns `(i.val : ℤ)`. -/
@[simp, grind =]
theorem pathGraphIntEmbedding_apply (n : ℕ) (i : Fin (n + 1)) :
    pathGraphIntEmbedding n i = (i.val : ℤ) := rfl

end LatticeLineMaps

/-! ### Canonical $d$-regular tree $\mathbb{T}^d$ -/

section RegularTree

/-- Vertex type of the canonical $(k + 1)$-regular tree $\mathbb{T}^{k + 1}$: either the root
`base`, or a non-root vertex `branch dir path` indexed by the initial branch direction
`dir : Fin (k + 1)` and the reversed list `path : List (Fin k)` of subsequent child choices. -/
inductive RegularTreeBranch (k : ℕ)
  /-- Root vertex of the $(k + 1)$-regular tree. -/
  | base
  /-- Non-root vertex reached from `base` via initial direction `dir` and subsequent steps
  `path` (stored head-first from the vertex back toward the root). -/
  | branch (dir : Fin (k + 1)) (path : List (Fin k))
  deriving DecidableEq

/-- Inhabited instance on `RegularTreeBranch k` pointed at `RegularTreeBranch.base`. -/
instance instInhabitedRegularTreeBranch (k : ℕ) : Inhabited (RegularTreeBranch k) :=
  ⟨.base⟩

/-- Canonical vertex type of the $d$-regular tree $\mathbb{T}^d$: `Unit` for $d = 0$ and
`RegularTreeBranch k` for $d = k + 1$. -/
def RegularTreeVertex : ℕ → Type
  | 0 => Unit
  | k + 1 => RegularTreeBranch k

/-- Canonical root vertex of `RegularTreeVertex d`. -/
def regularTreeRoot : (d : ℕ) → RegularTreeVertex d
  | 0 => ()
  | _ + 1 => RegularTreeBranch.base

/-- The canonical root `regularTreeRoot 0` of `RegularTreeVertex 0` is `()`. -/
@[simp, grind =]
theorem regularTreeRoot_zero : regularTreeRoot 0 = () := rfl

/-- The canonical root `regularTreeRoot (k + 1)` is `RegularTreeBranch.base`. -/
@[simp, grind =]
theorem regularTreeRoot_succ (k : ℕ) :
    regularTreeRoot (k + 1) = RegularTreeBranch.base := rfl

/-- Definitional pattern-match unfolding of `regularTreeRoot d`. -/
theorem regularTreeRoot_def (d : ℕ) :
    regularTreeRoot d = match d with
      | 0 => ()
      | _ + 1 => RegularTreeBranch.base := by
  cases d <;> rfl

/-- Inhabited instance on `RegularTreeVertex d` pointed at `regularTreeRoot d`. -/
instance instInhabitedRegularTreeVertex (d : ℕ) : Inhabited (RegularTreeVertex d) :=
  ⟨regularTreeRoot d⟩

/-- Decidable equality on `RegularTreeVertex d`. -/
@[instance_reducible]
instance instDecidableEqRegularTreeVertex : (d : ℕ) → DecidableEq (RegularTreeVertex d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => inferInstanceAs (DecidableEq (RegularTreeBranch k))

/-- Countability of `RegularTreeBranch k`. -/
instance instCountableRegularTreeBranch (k : ℕ) : Countable (RegularTreeBranch k) := by
  refine Function.Injective.countable (f := fun v : RegularTreeBranch k ↦
    match v with
    | .base => (none : Option (Fin (k + 1) × List (Fin k)))
    | .branch j l => some (j, l)) ?_
  intro u v h
  cases u <;> cases v <;> simp_all

/-- Countability of `RegularTreeVertex d` for all $d \in \mathbb{N}$. -/
instance instCountableRegularTreeVertex : (d : ℕ) → Countable (RegularTreeVertex d)
  | 0 => inferInstanceAs (Countable Unit)
  | k + 1 => inferInstanceAs (Countable (RegularTreeBranch k))

/-- For every $d \ge 1$, the vertex type `RegularTreeVertex d` is nontrivial. -/
theorem nontrivial_regularTreeVertex {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (RegularTreeVertex d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact ⟨⟨RegularTreeBranch.base, RegularTreeBranch.branch ⟨0, Nat.succ_pos k⟩ [],
    fun h ↦ by cases h⟩⟩

private lemma list_fin_zero_eq_nil (l : List (Fin 0)) : l = [] := by
  cases l with
  | nil => rfl
  | cons c _ => exact Fin.elim0 c

/-- For $d \le 1$, the vertex type `RegularTreeVertex d` is finite (cardinality $1$ for $d = 0$
and $2$ for $d = 1$). -/
theorem finite_regularTreeVertex_of_le_one {d : ℕ} (hd : d ≤ 1) :
    Finite (RegularTreeVertex d) := by
  match d, hd with
  | 0, _ => exact inferInstanceAs (Finite Unit)
  | 1, _ =>
    refine Finite.of_injective (fun v : RegularTreeBranch 0 ↦
      match v with
      | .base => false
      | .branch _ _ => true) ?_
    intro u v h
    cases u with
    | base =>
      cases v with
      | base => rfl
      | branch _ _ => simp at h
    | branch j₁ l₁ =>
      cases v with
      | base => simp at h
      | branch j₂ l₂ =>
        have hj : j₁ = j₂ := Fin.ext (by
          have h₁ : j₁.val < 1 := j₁.isLt
          have h₂ : j₂.val < 1 := j₂.isLt
          omega)
        rw [hj, list_fin_zero_eq_nil l₁, list_fin_zero_eq_nil l₂]

/-- For every $d \ge 2$, the vertex type `RegularTreeVertex d` is infinite. -/
theorem infinite_regularTreeVertex {d : ℕ} (hd : 2 ≤ d) :
    Infinite (RegularTreeVertex d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine Infinite.of_injective
    (fun n : ℕ ↦ RegularTreeBranch.branch (k := m + 1) ⟨0, by omega⟩
      (List.replicate n ⟨0, by omega⟩)) ?_
  intro n₁ n₂ h
  have hrep := (RegularTreeBranch.branch.inj h).2
  simpa using congrArg List.length hrep

/-- Parent of a vertex in `RegularTreeBranch k` toward the root `base`. -/
def RegularTreeBranch.parent {k : ℕ} : RegularTreeBranch k → Option (RegularTreeBranch k)
  | .base => none
  | .branch _ [] => some .base
  | .branch j (_ :: l) => some (.branch j l)

/-- The root `RegularTreeBranch.base` has no parent (`none`). -/
@[simp, grind =]
theorem RegularTreeBranch.parent_base (k : ℕ) :
    (RegularTreeBranch.base (k := k)).parent = none := rfl

/-- The parent of a depth-1 vertex `RegularTreeBranch.branch j []` is `some .base`. -/
@[simp, grind =]
theorem RegularTreeBranch.parent_branch_nil {k : ℕ} (j : Fin (k + 1)) :
    (RegularTreeBranch.branch j []).parent = some .base := rfl

/-- The parent of `RegularTreeBranch.branch j (c :: l)` is `some (.branch j l)`. -/
@[simp, grind =]
theorem RegularTreeBranch.parent_branch_cons {k : ℕ} (j : Fin (k + 1)) (c : Fin k)
    (l : List (Fin k)) :
    (RegularTreeBranch.branch j (c :: l)).parent = some (.branch j l) := rfl

/-- Definitional pattern-match unfolding of `RegularTreeBranch.parent`. -/
theorem RegularTreeBranch.parent_def {k : ℕ} (v : RegularTreeBranch k) :
    v.parent = match v with
      | .base => none
      | .branch _ [] => some .base
      | .branch j (_ :: l) => some (.branch j l) := by
  cases v with
  | base => rfl
  | branch j l => cases l <;> rfl

/-- Depth (graph distance from `base`) of a vertex in `RegularTreeBranch k`. -/
def RegularTreeBranch.depth {k : ℕ} : RegularTreeBranch k → ℕ
  | .base => 0
  | .branch _ l => l.length + 1

/-- The depth of the root `RegularTreeBranch.base` is $0$. -/
@[simp, grind =]
theorem RegularTreeBranch.depth_base (k : ℕ) :
    (RegularTreeBranch.base (k := k)).depth = 0 := rfl

/-- The depth of `RegularTreeBranch.branch j l` is `l.length + 1`. -/
@[simp, grind =]
theorem RegularTreeBranch.depth_branch {k : ℕ} (j : Fin (k + 1)) (l : List (Fin k)) :
    (RegularTreeBranch.branch j l).depth = l.length + 1 := rfl

/-- Definitional pattern-match unfolding of `RegularTreeBranch.depth`. -/
theorem RegularTreeBranch.depth_def {k : ℕ} (v : RegularTreeBranch k) :
    v.depth = match v with
      | .base => 0
      | .branch _ l => l.length + 1 := by
  cases v <;> rfl

/-- Taking a parent in `RegularTreeBranch k` decreases `depth` by exactly $1$. -/
theorem RegularTreeBranch.depth_of_parent_eq_some {k : ℕ} {u v : RegularTreeBranch k}
    (h : v.parent = some u) : v.depth = u.depth + 1 := by
  cases v with
  | base => simp at h
  | branch j l =>
    cases l with
    | nil =>
      simp only [parent_branch_nil, Option.some.injEq] at h
      subst h; simp
    | cons c l' =>
      simp only [parent_branch_cons, Option.some.injEq] at h
      subst h; simp

/-- The canonical $(k + 1)$-regular tree graph on `RegularTreeBranch k`, in which two vertices
are adjacent if and only if one is the `parent` of the other. -/
def regularTreeBranchGraph (k : ℕ) : SimpleGraph (RegularTreeBranch k) where
  Adj u v := v.parent = some u ∨ u.parent = some v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h <;>
      have hdepth := RegularTreeBranch.depth_of_parent_eq_some h <;> omega⟩

/-- Adjacency relation definition of `regularTreeBranchGraph k`. -/
theorem regularTreeBranchGraph_def (k : ℕ) :
    (regularTreeBranchGraph k).Adj = fun u v ↦ v.parent = some u ∨ u.parent = some v := rfl

/-- Two vertices in `regularTreeBranchGraph k` are adjacent iff one is the parent of the other. -/
@[simp, grind =]
theorem regularTreeBranchGraph_adj {k : ℕ} {u v : RegularTreeBranch k} :
    (regularTreeBranchGraph k).Adj u v ↔ v.parent = some u ∨ u.parent = some v := Iff.rfl

/-- Decidable adjacency relation on `regularTreeBranchGraph k`. -/
instance instDecidableRelRegularTreeBranchGraphAdj (k : ℕ) :
    DecidableRel (regularTreeBranchGraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v.parent = some u ∨ u.parent = some v))

/-- Explicit $(k + 1)$-element neighbor finset of a vertex in `regularTreeBranchGraph k`. -/
def regularTreeBranchNeighbors {k : ℕ} : RegularTreeBranch k → Finset (RegularTreeBranch k)
  | .base => Finset.univ.image fun j : Fin (k + 1) ↦ RegularTreeBranch.branch j []
  | .branch j [] =>
      insert RegularTreeBranch.base
        (Finset.univ.image fun c : Fin k ↦ RegularTreeBranch.branch j [c])
  | .branch j (c₀ :: l) =>
      insert (RegularTreeBranch.branch j l)
        (Finset.univ.image fun c : Fin k ↦ RegularTreeBranch.branch j (c :: c₀ :: l))

/-- Definitional pattern-match unfolding of `regularTreeBranchNeighbors u`. -/
theorem regularTreeBranchNeighbors_def {k : ℕ} (u : RegularTreeBranch k) :
    regularTreeBranchNeighbors u = match u with
      | .base => Finset.univ.image fun j : Fin (k + 1) ↦ RegularTreeBranch.branch j []
      | .branch j [] =>
          insert RegularTreeBranch.base
            (Finset.univ.image fun c : Fin k ↦ RegularTreeBranch.branch j [c])
      | .branch j (c₀ :: l) =>
          insert (RegularTreeBranch.branch j l)
            (Finset.univ.image fun c : Fin k ↦ RegularTreeBranch.branch j (c :: c₀ :: l)) := by
  cases u with
  | base => rfl
  | branch j l => cases l <;> rfl

/-- Membership in `regularTreeBranchNeighbors u` is equivalent to adjacency to `u` in
`regularTreeBranchGraph k`. -/
@[simp, grind =]
theorem mem_regularTreeBranchNeighbors {k : ℕ} {u v : RegularTreeBranch k} :
    v ∈ regularTreeBranchNeighbors u ↔ (regularTreeBranchGraph k).Adj u v := by
  cases u with
  | base =>
    simp only [regularTreeBranchNeighbors, Finset.mem_image, Finset.mem_univ, true_and,
      regularTreeBranchGraph_adj, RegularTreeBranch.parent_base, reduceCtorEq, or_false]
    cases v with
    | base => simp
    | branch j l =>
      cases l with
      | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨j, rfl⟩⟩
      | cons c l' => simp
  | branch j l =>
    cases l with
    | nil =>
      simp only [regularTreeBranchNeighbors, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and, regularTreeBranchGraph_adj,
        RegularTreeBranch.parent_branch_nil, Option.some.injEq]
      cases v with
      | base => simp
      | branch j' l' =>
        cases l' with
        | nil => simp
        | cons c l'' =>
          simp only [reduceCtorEq, RegularTreeBranch.branch.injEq, List.cons.injEq, false_or,
            RegularTreeBranch.parent_branch_cons, Option.some.injEq, or_false]
          constructor
          · rintro ⟨c', rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨c, rfl, rfl, rfl⟩
    | cons c₀ l =>
      simp only [regularTreeBranchNeighbors, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and, regularTreeBranchGraph_adj,
        RegularTreeBranch.parent_branch_cons, Option.some.injEq]
      cases v with
      | base => simp
      | branch j' l' =>
        cases l' with
        | nil =>
          simp only [RegularTreeBranch.branch.injEq, reduceCtorEq, and_false, exists_false,
            or_false, RegularTreeBranch.parent_branch_nil, Option.some.injEq, false_or]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        | cons c l'' =>
          simp only [RegularTreeBranch.branch.injEq, List.cons.injEq,
            RegularTreeBranch.parent_branch_cons, Option.some.injEq]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨c', rfl, rfl, rfl⟩)
            · exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inr ⟨c, rfl, rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩

/-- Every vertex in `regularTreeBranchGraph k` has exactly `k + 1` elements in
`regularTreeBranchNeighbors`. -/
@[simp, grind =]
theorem card_regularTreeBranchNeighbors {k : ℕ} (u : RegularTreeBranch k) :
    (regularTreeBranchNeighbors u).card = k + 1 := by
  cases u with
  | base =>
    rw [regularTreeBranchNeighbors, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_fin]
  | branch j l =>
    cases l with
    | nil =>
      rw [regularTreeBranchNeighbors, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Finset.card_fin]
    | cons c₀ l =>
      have hnotmem : RegularTreeBranch.branch j l ∉
          Finset.univ.image (fun c : Fin k ↦ RegularTreeBranch.branch j (c :: c₀ :: l)) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, RegularTreeBranch.branch.injEq,
          true_and, not_exists]
        intro c h
        have hlen := congrArg List.length h
        simp only [List.length_cons] at hlen
        omega
      rw [regularTreeBranchNeighbors, Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Finset.card_fin]

/-- Local finiteness of `regularTreeBranchGraph k`. -/
instance instLocallyFiniteRegularTreeBranchGraph (k : ℕ) :
    (regularTreeBranchGraph k).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (regularTreeBranchNeighbors u) fun _ ↦ mem_regularTreeBranchNeighbors

private lemma degree_regularTreeBranchGraph (k : ℕ) (v : RegularTreeBranch k) :
    (regularTreeBranchGraph k).degree v = k + 1 := by
  rw [← (regularTreeBranchGraph k).card_neighborFinset_eq_degree]
  have heq : (regularTreeBranchGraph k).neighborFinset v = regularTreeBranchNeighbors v := by
    ext w
    rw [mem_neighborFinset, mem_regularTreeBranchNeighbors]
  rw [heq, card_regularTreeBranchNeighbors]

/-- The canonical $d$-regular tree graph $\mathbb{T}^d$ on `RegularTreeVertex d`: `⊥` on `Unit`
for $d = 0$, and `regularTreeBranchGraph k` on `RegularTreeBranch k` for $d = k + 1$. -/
def regularTreeGraph : (d : ℕ) → SimpleGraph (RegularTreeVertex d)
  | 0 => ⊥
  | k + 1 => regularTreeBranchGraph k

/-- The $0$-regular tree `regularTreeGraph 0` is the edgeless graph `⊥`. -/
@[simp, grind =]
theorem regularTreeGraph_zero : regularTreeGraph 0 = ⊥ := rfl

/-- The $(k + 1)$-regular tree `regularTreeGraph (k + 1)` equals `regularTreeBranchGraph k`. -/
@[simp, grind =]
theorem regularTreeGraph_succ (k : ℕ) :
    regularTreeGraph (k + 1) = regularTreeBranchGraph k := rfl

/-- Definitional pattern-match unfolding of `regularTreeGraph d`. -/
theorem regularTreeGraph_def (d : ℕ) :
    regularTreeGraph d = match d with
      | 0 => ⊥
      | k + 1 => regularTreeBranchGraph k := by
  cases d <;> rfl

/-- Local finiteness of `regularTreeGraph d` for all $d \in \mathbb{N}$. -/
@[instance_reducible]
instance instLocallyFiniteRegularTreeGraph : (d : ℕ) → (regularTreeGraph d).LocallyFinite
  | 0 => fun _ ↦ Fintype.ofFinset ∅ fun _ ↦ by simp
  | k + 1 => instLocallyFiniteRegularTreeBranchGraph k

/-- Every vertex in `regularTreeGraph d` has degree $d$. -/
@[simp]
theorem degree_regularTreeGraph (d : ℕ) (v : RegularTreeVertex d) :
    (regularTreeGraph d).degree v = d := by
  cases d with
  | zero =>
    rw [← (regularTreeGraph 0).card_neighborFinset_eq_degree]
    have hEmpty : (regularTreeGraph 0).neighborFinset v = ∅ := by
      ext w
      rw [mem_neighborFinset]
      simp
    rw [hEmpty, Finset.card_empty]
  | succ k => exact degree_regularTreeBranchGraph k v

/-- `regularTreeGraph d` is regular of degree $d$. -/
theorem isRegularOfDegree_regularTreeGraph (d : ℕ) :
    (regularTreeGraph d).IsRegularOfDegree d :=
  degree_regularTreeGraph d

private lemma reachable_base_regularTreeBranchGraph {k : ℕ} (v : RegularTreeBranch k) :
    (regularTreeBranchGraph k).Reachable RegularTreeBranch.base v := by
  cases v with
  | base => exact Reachable.refl _
  | branch j l =>
    induction l with
    | nil =>
      exact Adj.reachable (regularTreeBranchGraph_adj.mpr (Or.inl rfl))
    | cons c l ih =>
      exact ih.trans (Adj.reachable (regularTreeBranchGraph_adj.mpr (Or.inl rfl)))

private lemma isTree_regularTreeBranchGraph (k : ℕ) :
    (regularTreeBranchGraph k).IsTree := by
  refine ⟨⟨fun u v ↦ (reachable_base_regularTreeBranchGraph u).symm.trans
    (reachable_base_regularTreeBranchGraph v)⟩, ?_⟩
  intro v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_fin, hw_max⟩ := Finset.exists_max_image c.support.toFinset
    RegularTreeBranch.depth hne
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_fin
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hparent_of_adj : ∀ {x : RegularTreeBranch k},
      (regularTreeBranchGraph k).Adj w x → x ∈ c'.support → w.parent = some x := by
    intro x hadj hx
    have hx_le : x.depth ≤ w.depth :=
      hw_max x (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c w hw).mp hx))
    rcases regularTreeBranchGraph_adj.mp hadj with hchild | hpar
    · have hlt := RegularTreeBranch.depth_of_parent_eq_some hchild
      omega
    · exact hpar
  have hsnd : w.parent = some c'.snd :=
    hparent_of_adj (c'.adj_snd hc'.not_nil)
      (List.mem_of_mem_tail (c'.snd_mem_tail_support hc'.not_nil))
  have hpen : w.parent = some c'.penultimate :=
    hparent_of_adj (c'.adj_penultimate hc'.not_nil).symm
      (List.mem_of_mem_dropLast (c'.penultimate_mem_dropLast_support hc'.not_nil))
  exact hc'.snd_ne_penultimate (Option.some.inj (hsnd.symm.trans hpen))

/-- `regularTreeGraph d` is a tree for every $d \in \mathbb{N}$. -/
theorem isTree_regularTreeGraph (d : ℕ) : (regularTreeGraph d).IsTree := by
  cases d with
  | zero =>
    have : Subsingleton (RegularTreeVertex 0) := inferInstanceAs (Subsingleton Unit)
    exact IsTree.of_subsingleton
  | succ k => exact isTree_regularTreeBranchGraph k

/-- `regularTreeGraph d` is connected for every $d \in \mathbb{N}$. -/
theorem connected_regularTreeGraph (d : ℕ) : (regularTreeGraph d).Connected :=
  (isTree_regularTreeGraph d).connected

/-- Any finite set of neighbors of a vertex $u$ in `regularTreeGraph d` has cardinality at most
$d$. -/
theorem card_adj_regularTreeGraph_le (d : ℕ) (u : RegularTreeVertex d)
    (s : Finset (RegularTreeVertex d)) (hs : ∀ v ∈ s, (regularTreeGraph d).Adj u v) :
    s.card ≤ d := by
  have hsub : s ⊆ (regularTreeGraph d).neighborFinset u :=
    fun v hv ↦ (mem_neighborFinset ..).mpr (hs v hv)
  calc
    s.card ≤ ((regularTreeGraph d).neighborFinset u).card := Finset.card_le_card hsub
    _ = (regularTreeGraph d).degree u := (regularTreeGraph d).card_neighborFinset_eq_degree u
    _ = d := degree_regularTreeGraph d u

end RegularTree

/-! ### Embeddings and isomorphisms between `intLineGraph` and `regularTreeGraph d` -/

section IntLineRegularTreeMaps

/-- Canonical induced graph embedding `intLineGraph ↪g regularTreeGraph d` for $d \ge 2$,
sending $0 \in \mathbb{Z}$ to `regularTreeRoot d`, positive integers along branch direction $0$,
and negative integers along branch direction $1$. -/
def intLineToRegularTreeEmbedding : ∀ {d : ℕ}, 2 ≤ d → intLineGraph ↪g regularTreeGraph d
  | 0, hd => absurd hd (by omega)
  | 1, hd => absurd hd (by omega)
  | m + 2, _ =>
    let f : ℤ → RegularTreeBranch (m + 1)
      | (0 : ℤ) => RegularTreeBranch.base
      | Int.ofNat (n + 1) =>
          RegularTreeBranch.branch ⟨0, by omega⟩ (List.replicate n ⟨0, by omega⟩)
      | Int.negSucc n =>
          RegularTreeBranch.branch ⟨1, by omega⟩ (List.replicate n ⟨0, by omega⟩)
    have hf_inj : Function.Injective f := by
      intro x y h
      cases x with
      | ofNat a =>
        cases a with
        | zero =>
          cases y with
          | ofNat b =>
            cases b with
            | zero => rfl
            | succ b => dsimp only [f] at h; cases h
          | negSucc b => dsimp only [f] at h; cases h
        | succ a =>
          cases y with
          | ofNat b =>
            cases b with
            | zero => dsimp only [f] at h; cases h
            | succ b =>
              dsimp only [f] at h
              have hlen := congrArg List.length (RegularTreeBranch.branch.inj h).2
              simp only [List.length_replicate] at hlen
              rw [hlen]
          | negSucc b => dsimp only [f] at h; cases h
      | negSucc a =>
        cases y with
        | ofNat b =>
          cases b with
          | zero => dsimp only [f] at h; cases h
          | succ b => dsimp only [f] at h; cases h
        | negSucc b =>
          dsimp only [f] at h
          have hlen := congrArg List.length (RegularTreeBranch.branch.inj h).2
          simp only [List.length_replicate] at hlen
          rw [hlen]
    have hpar : ∀ x y : ℤ,
        (f y).parent = some (f x) ↔ (0 < y ∧ x = y - 1) ∨ (y < 0 ∧ x = y + 1) := by
      intro x y
      cases y with
      | ofNat b =>
        cases b with
        | zero => simp [f]
        | succ b =>
          cases b with
          | zero =>
            change some (f 0) = some (f x) ↔ _
            simp only [Option.some.injEq, hf_inj.eq_iff, Int.ofNat_eq_natCast]
            omega
          | succ b =>
            change some (f (Int.ofNat (b + 1))) = some (f x) ↔ _
            simp only [Option.some.injEq, hf_inj.eq_iff, Int.ofNat_eq_natCast]
            omega
      | negSucc b =>
        cases b with
        | zero =>
          change some (f 0) = some (f x) ↔ _
          simp only [Option.some.injEq, hf_inj.eq_iff, Int.negSucc_eq]
          omega
        | succ b =>
          change some (f (Int.negSucc b)) = some (f x) ↔ _
          simp only [Option.some.injEq, hf_inj.eq_iff, Int.negSucc_eq]
          omega
    { toFun := f
      inj' := hf_inj
      map_rel_iff' {x y} := by
        change (regularTreeBranchGraph (m + 1)).Adj (f x) (f y) ↔ intLineGraph.Adj x y
        rw [regularTreeBranchGraph_adj, hpar, hpar, intLineGraph_adj_iff_eq_add_or_sub]
        omega }

/-- The geodesic embedding `intLineToRegularTreeEmbedding hd` sends $0 \in \mathbb{Z}$ to
`regularTreeRoot d` for all $d \ge 2$. -/
@[simp, grind =]
theorem intLineToRegularTreeEmbedding_zero {d : ℕ} (hd : 2 ≤ d) :
    intLineToRegularTreeEmbedding hd 0 = regularTreeRoot d := by
  match d, hd with
  | m + 2, _ => rfl

/-- Canonical graph isomorphism `regularTreeGraph 2 ≃g intLineGraph` sending
`regularTreeRoot 2` to $0 \in \mathbb{Z}$. -/
def regularTreeTwoIsoIntLine : regularTreeGraph 2 ≃g intLineGraph :=
  let toInt : RegularTreeBranch 1 → ℤ
    | .base => 0
    | .branch j l => if j.val = 0 then (l.length + 1 : ℤ) else -((l.length + 1 : ℤ))
  let emb := intLineToRegularTreeEmbedding (d := 2) le_rfl
  have hlist : ∀ l : List (Fin 1), l = List.replicate l.length ⟨0, by omega⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      have hc : c = ⟨0, by omega⟩ := Subsingleton.elim c ⟨0, by omega⟩
      rw [hc, List.length_cons, List.replicate_succ]
      exact congrArg (List.cons _) ih
  have hleft : ∀ v : RegularTreeBranch 1, emb (toInt v) = v := by
    intro v
    cases v with
    | base => rfl
    | branch j l =>
      fin_cases j
      · change emb (Int.ofNat (l.length + 1)) = _
        change RegularTreeBranch.branch ⟨0, by omega⟩ (List.replicate l.length ⟨0, by omega⟩) = _
        exact congrArg (RegularTreeBranch.branch ⟨0, by omega⟩) (hlist l).symm
      · change emb (-((l.length + 1 : ℤ))) = _
        rw [show -((l.length + 1 : ℤ)) = Int.negSucc l.length by omega]
        change RegularTreeBranch.branch ⟨1, by omega⟩ (List.replicate l.length ⟨0, by omega⟩) = _
        exact congrArg (RegularTreeBranch.branch ⟨1, by omega⟩) (hlist l).symm
  have hright : ∀ z : ℤ, toInt (emb z) = z := by
    intro z
    cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        change toInt (RegularTreeBranch.branch ⟨0, by omega⟩ (List.replicate n ⟨0, by omega⟩)) = _
        simp [toInt]
    | negSucc n =>
      change toInt (RegularTreeBranch.branch ⟨1, by omega⟩ (List.replicate n ⟨0, by omega⟩)) = _
      simp only [toInt, List.length_replicate, one_ne_zero, ↓reduceIte, Int.negSucc_eq]
  { toFun := toInt
    invFun := emb
    left_inv := hleft
    right_inv := hright
    map_rel_iff' {u v} := by
      change intLineGraph.Adj (toInt u) (toInt v) ↔ (regularTreeGraph 2).Adj u v
      have h := (emb.map_rel_iff (a := toInt u) (b := toInt v)).symm
      rwa [hleft u, hleft v] at h }

/-- `regularTreeTwoIsoIntLine` sends the canonical root `regularTreeRoot 2` to
$0 \in \mathbb{Z}$. -/
theorem regularTreeTwoIsoIntLine_root :
    regularTreeTwoIsoIntLine (regularTreeRoot 2) = 0 := rfl

/-- `regularTreeTwoIsoIntLine` sends `RegularTreeBranch.base` to $0 \in \mathbb{Z}$. -/
@[simp, grind =]
theorem regularTreeTwoIsoIntLine_base :
    regularTreeTwoIsoIntLine RegularTreeBranch.base = 0 := rfl

/-- The inverse isomorphism `regularTreeTwoIsoIntLine.symm` sends $0 \in \mathbb{Z}$ to
`regularTreeRoot 2`. -/
@[simp, grind =]
theorem regularTreeTwoIsoIntLine_symm_zero :
    regularTreeTwoIsoIntLine.symm 0 = regularTreeRoot 2 := rfl

end IntLineRegularTreeMaps

end SimpleGraph

namespace ProbabilityTheory

open SimpleGraph

/-! ### Contact process critical-rate bounds on $\mathbb{T}^d$, $\mathbb{Z}$, and $\mathbb{Z}^1$ -/

section RegularTreeContactProcess

/-- Extinction of the contact process on `regularTreeGraph d` for every $d \le 1$, since
$\mathbb{T}^0$ and $\mathbb{T}^1$ are finite graphs. -/
theorem contactThetaVert_regularTreeGraph_eq_zero_of_le_one {d : ℕ} (hd : d ≤ 1) (rate : ℝ)
    (v : RegularTreeVertex d) :
    contactThetaVert (regularTreeGraph d) rate v = 0 := by
  have : Finite (RegularTreeVertex d) := finite_regularTreeVertex_of_le_one hd
  exact contactTheta_eq_zero_of_finite (regularTreeGraph d) rate {v}

/-- Infinite critical infection rate $\lambda_c^{\mathrm{cp}}(\mathbb{T}^d, v) = \infty$ for
every $d \le 1$. -/
theorem contactCritRate_regularTreeGraph_eq_top_of_le_one {d : ℕ} (hd : d ≤ 1)
    (v : RegularTreeVertex d) :
    contactCritRate (regularTreeGraph d) v = ⊤ := by
  have : Finite (RegularTreeVertex d) := finite_regularTreeVertex_of_le_one hd
  exact contactCritRate_eq_top_of_finite (regularTreeGraph d) v

/-- Vertex independence of the contact process critical rate on `regularTreeGraph d` for all
$d \in \mathbb{N}$. -/
theorem contactCritRate_regularTreeGraph_eq (d : ℕ) (u v : RegularTreeVertex d) :
    contactCritRate (regularTreeGraph d) u = contactCritRate (regularTreeGraph d) v :=
  (connected_regularTreeGraph d).contactCritRate_eq u v

/-- Hammersley lower bound $\mathrm{ofReal}(1 / d) \le \lambda_c^{\mathrm{cp}}(\mathbb{T}^d, v)$
for every $d \ge 1$ and $v \in \mathbb{T}^d$. -/
theorem one_div_le_contactCritRate_regularTreeGraph {d : ℕ} (hd : 1 ≤ d)
    (v : RegularTreeVertex d) :
    ENNReal.ofReal (1 / (d : ℝ)) ≤ contactCritRate (regularTreeGraph d) v := by
  simpa [one_div] using (isRegularOfDegree_regularTreeGraph d).le_contactCritRate hd v

/-- Strict positivity $0 < \lambda_c^{\mathrm{cp}}(\mathbb{T}^d, v)$ for every $d \ge 1$ and
$v \in \mathbb{T}^d$. -/
theorem contactCritRate_regularTreeGraph_pos {d : ℕ} (hd : 1 ≤ d) (v : RegularTreeVertex d) :
    0 < contactCritRate (regularTreeGraph d) v := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact (ENNReal.ofReal_pos.mpr (div_pos zero_lt_one hd_pos)).trans_le
    (one_div_le_contactCritRate_regularTreeGraph hd v)

/-- Brickwork upper critical bound $\lambda_c^{\mathrm{cp}}(\mathbb{T}^d, v) \le 45056$ for every
$d \ge 2$ and $v \in \mathbb{T}^d$, obtained via the bi-infinite geodesic embedding
$\mathbb{Z} \hookrightarrow_g \mathbb{T}^d$. -/
theorem contactCritRate_regularTreeGraph_le {d : ℕ} (hd : 2 ≤ d) (v : RegularTreeVertex d) :
    contactCritRate (regularTreeGraph d) v ≤ 45056 := by
  rw [contactCritRate_regularTreeGraph_eq d v (regularTreeRoot d),
    ← intLineToRegularTreeEmbedding_zero hd]
  exact ((intLineToRegularTreeEmbedding hd).toHom.le_contactCritRate_of_injective
    (intLineToRegularTreeEmbedding hd).injective 0).trans (contactCritRate_intLineGraph_le 0)

/-- Finiteness $\lambda_c^{\mathrm{cp}}(\mathbb{T}^d, v) < \infty$ for every $d \ge 2$ and
$v \in \mathbb{T}^d$. -/
theorem contactCritRate_regularTreeGraph_lt_top {d : ℕ} (hd : 2 ≤ d) (v : RegularTreeVertex d) :
    contactCritRate (regularTreeGraph d) v < ⊤ :=
  (contactCritRate_regularTreeGraph_le hd v).trans_lt ENNReal.coe_lt_top

/-- Equality of contact process critical rates on $\mathbb{T}^2$ and $\mathbb{Z}$ via the
canonical graph isomorphism `regularTreeTwoIsoIntLine`. -/
theorem contactCritRate_regularTreeGraph_two_eq_intLineGraph :
    contactCritRate (regularTreeGraph 2) (regularTreeRoot 2) =
      contactCritRate intLineGraph 0 := by
  rw [← regularTreeTwoIsoIntLine_root]
  exact regularTreeTwoIsoIntLine.contactCritRate_eq (regularTreeRoot 2)

/-- Equality of contact process critical rates on $\mathbb{Z}$ and $\mathbb{Z}^1$ via the
canonical graph isomorphism `intLatticeOneIso`. -/
theorem contactCritRate_intLineGraph_eq_intLatticeGraph_one :
    contactCritRate intLineGraph 0 = contactCritRate (intLatticeGraph 1) 0 := by
  symm
  simpa using intLatticeOneIso.contactCritRate_eq 0

end RegularTreeContactProcess

end ProbabilityTheory
