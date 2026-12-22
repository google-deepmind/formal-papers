module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

/-!
# Butcher Rooted Trees, Elementary Weights, and Arbitrary-Order Conditions

Rooted planar Butcher trees, order, density, ordered combinatorial coefficients, computable
enumeration up to arbitrary order, unordered tree isomorphism invariance, Banach-space elementary
differentials, Runge–Kutta elementary weights and tree weights, exact equivalence with classical
Runge–Kutta order conditions up to order 5, Butcher's adjoint simplifying assumption $D(1)$, and
canonical order-separation witnesses.

## Main declarations

- `ButcherTree`, `ButcherTree.leaf`, `ButcherTree.order`, `ButcherTree.density`,
  `ButcherTree.ordCoeff`, `ButcherTree.forestsOfOrder`, `ButcherTree.treesOfOrder`,
  `ButcherTree.treesUpToOrder`, `ButcherTree.mem_treesOfOrder_iff`,
  `ButcherTree.nodup_treesOfOrder`, `ButcherTree.mem_treesUpToOrder_iff`,
  `ButcherTree.IsTreeIso`, `ButcherTree.elemDiff`.
- `ButcherTableau.elemWeight`, `ButcherTableau.treeWeight`, `ButcherTableau.IsOrder`,
  `ButcherTableau.isOrder_zero_iff`, `ButcherTableau.isOrder_one_iff_isOrderOne`,
  `ButcherTableau.isOrder_two_iff_isOrderTwo`, `ButcherTableau.isOrder_three_iff_isOrderThree`,
  `ButcherTableau.isOrder_four_iff`, `ButcherTableau.isOrder_five_iff`,
  `ButcherTableau.HasAdjointOrderOne`.
- `classicRK4Tableau`, `forwardEulerTableau_isOrder_one`, `not_forwardEulerTableau_isOrder_two`,
  `implicitMidpointTableau_isOrder_two`, `not_implicitMidpointTableau_isOrder_three`,
  `shuOsherRK3Tableau_isOrder_three`, `not_shuOsherRK3Tableau_isOrder_four`,
  `classicRK4Tableau_isOrder_four`, `not_classicRK4Tableau_isOrder_five`.

## References

* Manuel Calvo, Juan I. Montijano, Luis Rández, *On the order of Runge Kutta methods reusing
  last stage*, arXiv:2607.06788 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

/-! ### Rooted Butcher Trees, Density, Enumeration, and Isomorphism -/

/-- A planar rooted Butcher tree whose root has an ordered list of child subtrees. -/
inductive ButcherTree : Type
  | node (children : List ButcherTree) : ButcherTree
  deriving Repr

namespace ButcherTree

mutual
/-- Structural equality decision procedure for child lists of `ButcherTree`. -/
@[expose] def decEqList : (l₁ l₂ : List ButcherTree) → Decidable (l₁ = l₂)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | a :: l₁, b :: l₂ =>
    match decEq a b, decEqList l₁ l₂ with
    | isTrue ha, isTrue hl => isTrue (by rw [ha, hl])
    | isFalse ha, _ => isFalse (by intro h; cases h; exact ha rfl)
    | _, isFalse hl => isFalse (by intro h; cases h; exact hl rfl)
termination_by l₁ => sizeOf l₁

/-- Structural equality decision procedure for `ButcherTree`. -/
@[expose] def decEq : (a b : ButcherTree) → Decidable (a = b)
  | .node cs₁, .node cs₂ =>
    match decEqList cs₁ cs₂ with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
termination_by a => sizeOf a
end

/-- Decidable equality on planar rooted Butcher trees. -/
instance : DecidableEq ButcherTree := decEq

/-- Default inhabitant of `ButcherTree`, given by the single-vertex leaf. -/
instance : Inhabited ButcherTree := ⟨.node []⟩

/-- The unique 1-vertex rooted Butcher tree (leaf) `.node []`. -/
@[expose] def leaf : ButcherTree := .node []

/-- Definitional unfolding of `ButcherTree.leaf`. -/
lemma leaf_def : leaf = .node [] := rfl

/-- The order (vertex count) `|τ|` of a rooted Butcher tree, given by
`|(node cs)| = 1 + ∑ c ∈ cs, |c|`. -/
@[expose] def order : ButcherTree → ℕ
  | .node cs => 1 + (cs.map order).sum

/-- Recursive formula for `ButcherTree.order` at a node. -/
@[simp, grind =] lemma order_node (cs : List ButcherTree) :
    (node cs).order = 1 + (cs.map order).sum := by rw [order]

/-- The leaf tree has order `1`. -/
@[simp, grind =] lemma order_leaf : leaf.order = 1 := by
  rw [leaf_def, order_node, List.map_nil, List.sum_nil, add_zero]

/-- Every Butcher tree has order at least `1`. -/
theorem order_pos (τ : ButcherTree) : 1 ≤ τ.order := by
  cases τ with | node cs => rw [order_node]; exact Nat.le_add_right 1 _

/-- Every child subtree has strictly smaller order than its parent node. -/
theorem order_mem_lt {cs : List ButcherTree} {c : ButcherTree} (hc : c ∈ cs) :
    c.order < (node cs).order := by
  rw [order_node]
  have hle : c.order ≤ (cs.map order).sum := List.le_sum_of_mem (List.mem_map_of_mem hc)
  omega

/-- A Butcher tree has order `1` if and only if it is `leaf`. -/
theorem order_eq_one_iff {τ : ButcherTree} : τ.order = 1 ↔ τ = leaf := by
  cases τ with
  | node cs =>
    rw [order_node, leaf_def]
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h; simp⟩
    cases cs with
    | nil => rfl
    | cons c _ => simp only [List.map_cons, List.sum_cons] at h; have := order_pos c; omega

/-- A Butcher tree has order at most `1` if and only if it is `leaf`. -/
theorem order_le_one_iff {τ : ButcherTree} : τ.order ≤ 1 ↔ τ = leaf :=
  ⟨fun h ↦ order_eq_one_iff.mp (le_antisymm h (order_pos τ)), fun h ↦ by rw [h, order_leaf]⟩

/-- The Butcher density `γ(τ)` of a rooted tree `τ`, given recursively by
`γ(node cs) = |(node cs)| * ∏ c ∈ cs, γ(c)`. -/
@[expose] def density : ButcherTree → ℕ
  | .node cs => (node cs).order * (cs.map density).prod

/-- Recursive formula for `ButcherTree.density` at a node. -/
@[simp, grind =] lemma density_node (cs : List ButcherTree) :
    (node cs).density = (node cs).order * (cs.map density).prod := by rw [density]

/-- The leaf tree has density `1`. -/
@[simp, grind =] lemma density_leaf : leaf.density = 1 := by
  rw [leaf_def, density_node, ← leaf_def, order_leaf, List.map_nil, List.prod_nil, mul_one]

/-- Every Butcher tree has density at least `1`. -/
theorem density_pos (τ : ButcherTree) : 1 ≤ τ.density := by
  match τ with
  | .node cs =>
    rw [density_node]
    refine Nat.mul_pos (order_pos (.node cs)) (Nat.pos_of_ne_zero (List.prod_ne_zero ?_))
    intro hmem
    rcases List.mem_map.mp hmem with ⟨c, _, hc0⟩
    have := density_pos c; omega

/-- The ordered-tree combinatorial coefficient `(cs.length ! : ℝ)⁻¹ * ∏ c ∈ cs, ordCoeff c`. -/
noncomputable def ordCoeff : ButcherTree → ℝ
  | .node cs => (cs.length.factorial : ℝ)⁻¹ * (cs.map ordCoeff).prod

/-- Recursive formula for `ButcherTree.ordCoeff` at a node. -/
@[simp, grind =] lemma ordCoeff_node (cs : List ButcherTree) :
    (node cs).ordCoeff = (cs.length.factorial : ℝ)⁻¹ * (cs.map ordCoeff).prod := by rw [ordCoeff]

/-- The leaf tree has ordered coefficient `1`. -/
@[simp, grind =] lemma ordCoeff_leaf : leaf.ordCoeff = 1 := by
  rw [leaf_def, ordCoeff_node, List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one,
    List.map_nil, List.prod_nil, mul_one]

/-- Every Butcher tree has strictly positive ordered coefficient `0 < τ.ordCoeff`. -/
theorem ordCoeff_pos (τ : ButcherTree) : 0 < τ.ordCoeff := by
  match τ with
  | .node cs =>
    rw [ordCoeff_node]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))) (List.prod_pos ?_)
    intro r hr; rcases List.mem_map.mp hr with ⟨c, _, rfl⟩; exact ordCoeff_pos c

mutual
/-- Computable list of all ordered forests of Butcher trees whose orders sum to `k`. -/
@[expose] def forestsOfOrder : ℕ → List (List ButcherTree)
  | 0 => [[]]
  | k + 1 =>
    (List.finRange (k + 1)).flatMap fun i ↦
      (treesOfOrder (i.val + 1)).flatMap fun c ↦ (forestsOfOrder (k - i.val)).map (c :: ·)
termination_by k => 2 * k + 1

/-- Computable list of all ordered Butcher trees of exact order `n`. -/
@[expose] def treesOfOrder : ℕ → List ButcherTree
  | 0 => []
  | m + 1 => (forestsOfOrder m).map node
termination_by n => 2 * n
end

private lemma treesOfOrder_zero : treesOfOrder 0 = [] := by rw [treesOfOrder]

private lemma treesOfOrder_succ (m : ℕ) : treesOfOrder (m + 1) = (forestsOfOrder m).map node := by
  rw [treesOfOrder]

private lemma forestsOfOrder_zero : forestsOfOrder 0 = [[]] := by rw [forestsOfOrder]

private lemma forestsOfOrder_succ (k : ℕ) :
    forestsOfOrder (k + 1) =
      (List.finRange (k + 1)).flatMap fun i ↦
        (treesOfOrder (i.val + 1)).flatMap fun c ↦ (forestsOfOrder (k - i.val)).map (c :: ·) := by
  rw [forestsOfOrder]

private lemma treesOfOrder_and_forestsOfOrder_spec :
    ∀ N : ℕ,
      (∀ n, 2 * n ≤ N →
        (∀ τ, τ ∈ treesOfOrder n ↔ τ.order = n) ∧ (treesOfOrder n).Nodup) ∧
      (∀ k, 2 * k + 1 ≤ N →
        (∀ cs, cs ∈ forestsOfOrder k ↔ (cs.map order).sum = k) ∧ (forestsOfOrder k).Nodup) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    refine ⟨fun n hn ↦ ?_, fun k hk ↦ ?_⟩
    · cases n with
      | zero =>
        rw [treesOfOrder_zero]
        exact ⟨fun τ ↦ by simp only [List.not_mem_nil, false_iff]; have := order_pos τ; omega,
          List.nodup_nil⟩
      | succ m =>
        have hfor := (ih (2 * m + 1) (by omega)).2 m le_rfl
        rw [treesOfOrder_succ]
        refine ⟨fun τ ↦ ?_, hfor.2.map fun _ _ h ↦ by cases h; rfl⟩
        rw [List.mem_map]
        refine ⟨fun ⟨cs, hcs, hEq⟩ ↦ hEq ▸ by rw [order_node, (hfor.1 cs).mp hcs]; omega,
          fun hord ↦ ?_⟩
        cases τ with | node cs =>
        rw [order_node] at hord; exact ⟨cs, (hfor.1 cs).mpr (by omega), rfl⟩
    · cases k with
      | zero =>
        rw [forestsOfOrder_zero]
        refine ⟨fun cs ↦ ?_, List.nodup_singleton []⟩
        rw [List.mem_singleton]
        refine ⟨by rintro rfl; simp, fun hsum ↦ ?_⟩
        cases cs with
        | nil => rfl
        | cons c _ => simp only [List.map_cons, List.sum_cons] at hsum; have := order_pos c; omega
      | succ k =>
        have htree : ∀ i : Fin (k + 1),
            (∀ τ, τ ∈ treesOfOrder (i.val + 1) ↔ τ.order = i.val + 1) ∧
              (treesOfOrder (i.val + 1)).Nodup :=
          fun i ↦ (ih (2 * (i.val + 1)) (by have := i.isLt; omega)).1 (i.val + 1) le_rfl
        have hrem : ∀ i : Fin (k + 1),
            (∀ cs, cs ∈ forestsOfOrder (k - i.val) ↔ (cs.map order).sum = k - i.val) ∧
              (forestsOfOrder (k - i.val)).Nodup :=
          fun i ↦ (ih (2 * (k - i.val) + 1) (by omega)).2 (k - i.val) le_rfl
        rw [forestsOfOrder_succ]
        refine ⟨fun cs ↦ ?_, ?_⟩
        · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          refine ⟨?_, fun hsum ↦ ?_⟩
          · rintro ⟨i, c, hc, cs', hcs', rfl⟩
            simp only [List.map_cons, List.sum_cons]
            rw [(htree i).1 c |>.mp hc, (hrem i).1 cs' |>.mp hcs']
            have := i.isLt; omega
          · cases cs with
            | nil => simp at hsum
            | cons c cs' =>
              simp only [List.map_cons, List.sum_cons] at hsum
              have := order_pos c
              let i : Fin (k + 1) := ⟨c.order - 1, by omega⟩
              exact ⟨i, c, (htree i).1 c |>.mpr (by simp [i]; omega), cs',
                (hrem i).1 cs' |>.mpr (by simp [i]; omega), rfl⟩
        · rw [List.nodup_flatMap]
          refine ⟨fun i _ ↦ ?_, ?_⟩
          · rw [List.nodup_flatMap]
            refine ⟨fun c _ ↦ ((hrem i).2.map fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
            refine (htree i).2.imp fun {c₁ c₂} hne cs hm₁ hm₂ ↦ ?_
            rcases List.mem_map.mp hm₁ with ⟨_, _, rfl⟩
            rcases List.mem_map.mp hm₂ with ⟨_, _, heq⟩
            exact hne (List.cons.inj heq).1.symm
          · refine (List.nodup_finRange (k + 1)).imp fun {i₁ i₂} hne cs hm₁ hm₂ ↦ ?_
            simp only [List.mem_flatMap, List.mem_map] at hm₁ hm₂
            rcases hm₁ with ⟨c₁, hc₁, _, _, rfl⟩
            rcases hm₂ with ⟨c₂, hc₂, _, _, heq⟩
            have hc12 : c₁ = c₂ := (List.cons.inj heq).1.symm
            have h1 := (htree i₁).1 c₁ |>.mp hc₁
            have h2 := (htree i₂).1 c₂ |>.mp hc₂
            rw [hc12] at h1; exact hne (Fin.ext (by omega))

/-- A Butcher tree `τ` belongs to `treesOfOrder n` if and only if `τ.order = n`. -/
theorem mem_treesOfOrder_iff {n : ℕ} {τ : ButcherTree} : τ ∈ treesOfOrder n ↔ τ.order = n :=
  (treesOfOrder_and_forestsOfOrder_spec (2 * n)).1 n le_rfl |>.1 τ

/-- The enumerated list `treesOfOrder n` contains no duplicates. -/
theorem nodup_treesOfOrder (n : ℕ) : (treesOfOrder n).Nodup :=
  (treesOfOrder_and_forestsOfOrder_spec (2 * n)).1 n le_rfl |>.2

/-- Computable finite set of all ordered Butcher trees of order at most `p`. -/
def treesUpToOrder (p : ℕ) : Finset ButcherTree :=
  ((List.range (p + 1)).flatMap treesOfOrder).toFinset

/-- A Butcher tree `τ` belongs to `treesUpToOrder p` if and only if `τ.order ≤ p`. -/
theorem mem_treesUpToOrder_iff {p : ℕ} {τ : ButcherTree} : τ ∈ treesUpToOrder p ↔ τ.order ≤ p := by
  simp only [treesUpToOrder, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    mem_treesOfOrder_iff]
  exact ⟨fun ⟨_, hn, hord⟩ ↦ hord ▸ Nat.lt_succ_iff.mp hn,
    fun h ↦ ⟨τ.order, Nat.lt_succ_of_le h, rfl⟩⟩

/-- Canonical unordered equivalence of Butcher trees: two trees are isomorphic iff their child
lists match up to permutation and recursive childwise isomorphism. -/
inductive IsTreeIso : ButcherTree → ButcherTree → Prop
  | node {cs₁ cs₂ cs' : List ButcherTree} :
      cs₁.Perm cs' → List.Forall₂ IsTreeIso cs' cs₂ → IsTreeIso (.node cs₁) (.node cs₂)

private lemma forall₂_perm_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ l₂' : List β}, List.Forall₂ R l₁ l₂ → l₂.Perm l₂' →
      ∃ l₁', l₁.Perm l₁' ∧ List.Forall₂ R l₁' l₂' := by
  intro l₁ l₂ l₂' hf hperm
  induction hperm generalizing l₁ with
  | nil => cases hf; exact ⟨[], .nil, .nil⟩
  | cons _ _ ih =>
    cases hf with | cons hxy hrest =>
      obtain ⟨l₁', hp1, hf1⟩ := ih hrest; exact ⟨_ :: l₁', .cons _ hp1, .cons hxy hf1⟩
  | swap _ _ _ =>
    cases hf with | cons hx hf1 => cases hf1 with | cons hy hf2 =>
      exact ⟨_ :: _ :: _, .swap _ _ _, .cons hy (.cons hx hf2)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨m, hm, hfm⟩ := ih₁ hf; obtain ⟨r, hr, hfr⟩ := ih₂ hfm; exact ⟨r, hm.trans hr, hfr⟩

private lemma forall₂_of_mem {α : Type*} {R : α → α → Prop}
    {l : List α} (h : ∀ x ∈ l, R x x) : List.Forall₂ R l l := by
  induction l with
  | nil => exact .nil
  | cons x _ ih =>
    exact .cons (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- `IsTreeIso` is reflexive. -/
theorem IsTreeIso.refl (τ : ButcherTree) : τ.IsTreeIso τ := by
  match τ with | .node cs => exact .node (.refl cs) (forall₂_of_mem fun c _ ↦ refl c)

private lemma isTreeIso_invariant {α : Type*} (f : ButcherTree → α)
    (hstep : ∀ cs₁ cs₂ cs' : List ButcherTree, cs₁.Perm cs' →
      List.Forall₂ (fun a b ↦ IsTreeIso a b ∧ f a = f b) cs' cs₂ →
      f (.node cs₁) = f (.node cs₂))
    {τ₁ τ₂ : ButcherTree} (h : τ₁.IsTreeIso τ₂) : f τ₁ = f τ₂ := by
  suffices haux : ∀ n : ℕ, ∀ t₁ t₂ : ButcherTree, sizeOf t₁ = n →
      t₁.IsTreeIso t₂ → f t₁ = f t₂ from haux (sizeOf τ₁) τ₁ τ₂ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ hn ht
    cases t₁ with | node cs₁ =>
    cases t₂ with | node cs₂ =>
    cases ht
    rename_i cs' hp hf
    have hmem : ∀ a ∈ cs', ∀ b, IsTreeIso a b → IsTreeIso a b ∧ f a = f b := fun a ha b hab ↦ by
      have h1 := List.sizeOf_lt_of_mem (hp.mem_iff.mpr ha)
      have h2 : sizeOf (node cs₁) = 1 + sizeOf cs₁ := by simp
      exact ⟨hab, ih _ (by omega) _ _ rfl hab⟩
    have hf' : List.Forall₂ (fun a b ↦ IsTreeIso a b ∧ f a = f b) cs' cs₂ := by
      clear hp
      induction hf with
      | nil => exact .nil
      | cons ha _ ihl =>
        exact .cons (hmem _ List.mem_cons_self _ ha)
          (ihl fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
    exact hstep cs₁ cs₂ cs' hp hf'

private lemma list_map_sum_eq_of_forall₂ {α : Type*} {R : α → α → Prop}
    (f : α → ℕ) {l₁ l₂ : List α} (hf : List.Forall₂ R l₁ l₂)
    (hmap : ∀ a b, R a b → f a = f b) : (l₁.map f).sum = (l₂.map f).sum := by
  induction hf with
  | nil => rfl
  | cons ha _ ih => simp only [List.map_cons, List.sum_cons, hmap _ _ ha, ih]

private lemma list_map_prod_eq_of_forall₂ {α β : Type*} [CommMonoid β] {R : α → α → Prop}
    (f : α → β) {l₁ l₂ : List α} (hf : List.Forall₂ R l₁ l₂)
    (hmap : ∀ a b, R a b → f a = f b) : (l₁.map f).prod = (l₂.map f).prod := by
  induction hf with
  | nil => rfl
  | cons ha _ ih => simp only [List.map_cons, List.prod_cons, hmap _ _ ha, ih]

/-- Unordered tree isomorphism preserves tree order. -/
theorem IsTreeIso.order_eq {τ₁ τ₂ : ButcherTree} (h : τ₁.IsTreeIso τ₂) : τ₁.order = τ₂.order :=
  isTreeIso_invariant order (fun _ _ _ hp hf ↦ by
    rw [order_node, order_node, (hp.map order).sum_eq]
    exact congrArg (1 + ·) (list_map_sum_eq_of_forall₂ order hf fun _ _ hab ↦ hab.2)) h

/-- Unordered tree isomorphism preserves Butcher density. -/
theorem IsTreeIso.density_eq {τ₁ τ₂ : ButcherTree} (h : τ₁.IsTreeIso τ₂) :
    τ₁.density = τ₂.density :=
  isTreeIso_invariant density (fun cs₁ cs₂ cs' hp hf ↦ by
    have hord : (ButcherTree.node cs₁).order = (ButcherTree.node cs₂).order :=
      (IsTreeIso.node hp (hf.imp fun _ _ hab ↦ hab.1)).order_eq
    rw [density_node, density_node, hord, (hp.map density).prod_eq]
    exact congrArg (_ * ·) (list_map_prod_eq_of_forall₂ density hf fun _ _ hab ↦ hab.2)) h

/-- Unordered tree isomorphism preserves the ordered combinatorial coefficient `ordCoeff`. -/
theorem IsTreeIso.ordCoeff_eq {τ₁ τ₂ : ButcherTree} (h : τ₁.IsTreeIso τ₂) :
    τ₁.ordCoeff = τ₂.ordCoeff :=
  isTreeIso_invariant ordCoeff (fun _ _ _ hp hf ↦ by
    rw [ordCoeff_node, ordCoeff_node, hp.length_eq, hf.length_eq, (hp.map ordCoeff).prod_eq]
    exact congrArg (_ * ·) (list_map_prod_eq_of_forall₂ ordCoeff hf fun _ _ hab ↦ hab.2)) h

private lemma isTreeIso_symm_aux :
    ∀ n : ℕ, ∀ τ₁ τ₂ : ButcherTree, τ₁.order = n → τ₁.IsTreeIso τ₂ → τ₂.IsTreeIso τ₁ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ₁ τ₂ hn h
    cases τ₁ with | node cs₁ =>
    cases τ₂ with | node cs₂ =>
    cases h
    rename_i cs' hp hf
    have hflip : ∀ l₁ l₂ : List ButcherTree,
        (∀ c ∈ l₁, c.order < n) → List.Forall₂ IsTreeIso l₁ l₂ → List.Forall₂ IsTreeIso l₂ l₁ := by
      intro l₁ l₂ hl₁ hfl
      induction hfl with
      | nil => exact .nil
      | cons ha _ ihl =>
        exact .cons (ih _ (hl₁ _ List.mem_cons_self) _ _ rfl ha)
          (ihl fun x hx ↦ hl₁ x (List.mem_cons_of_mem _ hx))
    obtain ⟨cs'', hperm'', hf''⟩ :=
      forall₂_perm_right (hflip _ _ (fun c hc ↦ hn ▸ order_mem_lt (hp.mem_iff.mpr hc)) hf) hp.symm
    exact .node hperm'' hf''

/-- `IsTreeIso` is symmetric. -/
theorem IsTreeIso.symm {τ₁ τ₂ : ButcherTree} (h : τ₁.IsTreeIso τ₂) : τ₂.IsTreeIso τ₁ :=
  isTreeIso_symm_aux τ₁.order τ₁ τ₂ rfl h

private lemma isTreeIso_trans_aux :
    ∀ n : ℕ, ∀ τ₁ τ₂ τ₃ : ButcherTree, τ₁.order = n →
      τ₁.IsTreeIso τ₂ → τ₂.IsTreeIso τ₃ → τ₁.IsTreeIso τ₃ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ₁ τ₂ τ₃ hn h₁₂ h₂₃
    cases τ₁ with | node cs₁ => cases τ₂ with | node cs₂ => cases τ₃ with | node cs₃ =>
    cases h₁₂; rename_i cs' hp₁ hf₁; cases h₂₃; rename_i cs'' hp₂ hf₂
    obtain ⟨cs''', hperm''', hf'''⟩ := forall₂_perm_right hf₁ hp₂
    have hcomp : ∀ l₁ l₂ l₃ : List ButcherTree,
        List.Forall₂ IsTreeIso l₁ l₂ → List.Forall₂ IsTreeIso l₂ l₃ →
        (∀ c ∈ l₁, c.order < n) → List.Forall₂ IsTreeIso l₁ l₃ := by
      intro l₁ l₂ l₃ hfl₁ hfl₂ hl₁
      induction hfl₁ generalizing l₃ with
      | nil => cases hfl₂; exact .nil
      | cons ha _ ihl => cases hfl₂ with | cons hb hrest =>
        exact .cons (ih _ (hl₁ _ List.mem_cons_self) _ _ _ rfl ha hb)
          (ihl _ hrest fun x hx ↦ hl₁ x (List.mem_cons_of_mem _ hx))
    exact .node (hp₁.trans hperm''') (hcomp _ _ _ hf''' hf₂ fun c hc ↦
      hn ▸ order_mem_lt (hp₁.mem_iff.mpr (hperm'''.mem_iff.mpr hc)))

/-- `IsTreeIso` is transitive. -/
theorem IsTreeIso.trans {τ₁ τ₂ τ₃ : ButcherTree}
    (h₁₂ : τ₁.IsTreeIso τ₂) (h₂₃ : τ₂.IsTreeIso τ₃) : τ₁.IsTreeIso τ₃ :=
  isTreeIso_trans_aux τ₁.order τ₁ τ₂ τ₃ rfl h₁₂ h₂₃

/-- Elementary differential `F(τ)(f)(y)` of a vector field `f : E → E` along a Butcher tree `τ`
at `y : E`, defined recursively via `iteratedFDeriv ℝ cs.length f y`. -/
noncomputable def elemDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) : ButcherTree → E → E
  | .node cs, y =>
      iteratedFDeriv ℝ cs.length f y (fun i : Fin cs.length ↦ elemDiff f cs[i] y)
termination_by τ => sizeOf τ
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  have hspec : sizeOf (node cs) = 1 + sizeOf cs := by simp
  simp only [Fin.getElem_fin] at *; omega

/-- Definitional unfolding of `ButcherTree.elemDiff`. -/
lemma elemDiff_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (τ : ButcherTree) (y : E) :
    elemDiff f τ y = match τ with
      | .node cs =>
        iteratedFDeriv ℝ cs.length f y (fun i : Fin cs.length ↦ elemDiff f cs[i] y) := by
  cases τ with | node cs => conv_lhs => unfold elemDiff

/-- Recursive formula for `ButcherTree.elemDiff` at a node. -/
@[simp, grind =] lemma elemDiff_node {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (cs : List ButcherTree) (y : E) :
    elemDiff f (.node cs) y =
      iteratedFDeriv ℝ cs.length f y (fun i : Fin cs.length ↦ elemDiff f cs[i] y) :=
  elemDiff_def f (.node cs) y

/-- At the leaf tree, `ButcherTree.elemDiff f leaf y = f y`. -/
@[simp, grind =] lemma elemDiff_leaf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (y : E) : elemDiff f leaf y = f y := by
  rw [leaf_def, elemDiff_node]; simp only [List.length_nil, iteratedFDeriv_zero_apply]

end ButcherTree

/-! ### Elementary Weights, Order Conditions up to Order 5, and Adjoint Simplifying Assumption -/

namespace ButcherTableau

section ElementaryWeights
open ButcherTree
variable {s : ℕ}

/-- Elementary weight `Φ_i(τ)` of a Butcher tableau `T` at stage `i : Fin s` for a tree `τ`,
defined recursively by `Φ_i(node cs) = ∏ c ∈ cs, ∑ j, a_{ij} Φ_j(c)`. -/
@[expose] def elemWeight (T : ButcherTableau s) : ButcherTree → Fin s → ℝ
  | .node cs, i => (cs.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod

/-- Definitional unfolding of `ButcherTableau.elemWeight`. -/
lemma elemWeight_def (T : ButcherTableau s) (τ : ButcherTree) (i : Fin s) :
    T.elemWeight τ i = match τ with
      | .node cs => (cs.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod := by
  cases τ with | node cs => conv_lhs => unfold elemWeight

/-- The elementary weight of `ButcherTree.leaf` is `1` at every stage. -/
@[simp, grind =] lemma elemWeight_leaf (T : ButcherTableau s) (i : Fin s) :
    T.elemWeight leaf i = 1 := by
  rw [leaf_def, elemWeight_def]; simp

/-- Recursive evaluation of `ButcherTableau.elemWeight` at a node. -/
@[simp, grind =] lemma elemWeight_node (T : ButcherTableau s) (cs : List ButcherTree) (i : Fin s) :
    T.elemWeight (.node cs) i =
      (cs.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod := by
  simpa using T.elemWeight_def (.node cs) i

/-- Total Runge–Kutta tree weight `Φ(τ) = ∑ i, b_i Φ_i(τ)` associated with a Butcher tree `τ`. -/
@[expose] def treeWeight (T : ButcherTableau s) (τ : ButcherTree) : ℝ :=
  ∑ i : Fin s, T.weights i * T.elemWeight τ i

/-- Definitional unfolding of `ButcherTableau.treeWeight`. -/
lemma treeWeight_def (T : ButcherTableau s) :
    T.treeWeight = fun τ ↦ ∑ i : Fin s, T.weights i * T.elemWeight τ i := rfl

/-- Evaluation formula for `ButcherTableau.treeWeight`. -/
@[simp, grind =] lemma treeWeight_apply (T : ButcherTableau s) (τ : ButcherTree) :
    T.treeWeight τ = ∑ i : Fin s, T.weights i * T.elemWeight τ i := rfl

end ElementaryWeights
end ButcherTableau

namespace ButcherTree.IsTreeIso

/-- Unordered tree isomorphism preserves elementary weights at every stage. -/
theorem elemWeight_eq {τ₁ τ₂ : ButcherTree}
    (h : τ₁.IsTreeIso τ₂) {s : ℕ} (T : ButcherTableau s) (i : Fin s) :
    T.elemWeight τ₁ i = T.elemWeight τ₂ i :=
  congrFun (isTreeIso_invariant T.elemWeight (fun _ _ _ hp hf ↦ by
    ext j
    rw [ButcherTableau.elemWeight_node, ButcherTableau.elemWeight_node,
      (hp.map fun c ↦ ∑ k : Fin s, T.matrix j k * T.elemWeight c k).prod_eq]
    exact list_map_prod_eq_of_forall₂ _ hf fun a b hab ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [congrFun hab.2 k]) h) i

/-- Unordered tree isomorphism preserves total Runge–Kutta tree weights. -/
theorem treeWeight_eq {τ₁ τ₂ : ButcherTree}
    (h : τ₁.IsTreeIso τ₂) {s : ℕ} (T : ButcherTableau s) : T.treeWeight τ₁ = T.treeWeight τ₂ := by
  simp only [ButcherTableau.treeWeight_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h.elemWeight_eq T i]

end ButcherTree.IsTreeIso

namespace ButcherTableau

section ElementaryWeights
open ButcherTree
variable {s : ℕ}

private lemma elemWeight_cons_leaf {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (cs : List ButcherTree) (i : Fin s) :
    T.elemWeight (.node (leaf :: cs)) i = T.nodes i * T.elemWeight (.node cs) i := by
  simp [isNodeConsistent_iff.mp hnc i]

private lemma elemWeight_singleton (T : ButcherTableau s) (c : ButcherTree) (i : Fin s) :
    T.elemWeight (.node [c]) i = (T.matrix *ᵥ T.elemWeight c) i := by
  simp [Matrix.mulVec, dotProduct]

/-- Elementary weight of `[leaf]`: `Φ_i([leaf]) = c_i`. -/
lemma elemWeight_bushy1 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [leaf]) i = T.nodes i := by simp [elemWeight_cons_leaf hnc]

/-- Elementary weight of `[leaf, leaf]`: `Φ_i([leaf, leaf]) = c_i^2`. -/
lemma elemWeight_bushy2 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [leaf, leaf]) i = T.nodes i ^ 2 := by
  simp [elemWeight_cons_leaf hnc, sq]

/-- Elementary weight of `[[leaf]]`: `Φ_i([[leaf]]) = (A c)_i`. -/
lemma elemWeight_tall3 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [.node [leaf]]) i = (T.matrix *ᵥ T.nodes) i := by
  rw [elemWeight_singleton]; congr 1; ext j; exact elemWeight_bushy1 hnc j

/-- Elementary weight of `[leaf, leaf, leaf]`. -/
lemma elemWeight_bushy3 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [leaf, leaf, leaf]) i = T.nodes i ^ 3 := by
  simp [elemWeight_cons_leaf hnc]; ring

/-- Elementary weight of `[[leaf, leaf]]`. -/
lemma elemWeight_tallBushy4 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [.node [leaf, leaf]]) i = (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i := by
  rw [elemWeight_singleton]; congr 1; ext j; exact elemWeight_bushy2 hnc j

/-- Elementary weight of `[[leaf], leaf]`. -/
lemma elemWeight_fork4 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [.node [leaf], leaf]) i = T.nodes i * (T.matrix *ᵥ T.nodes) i := by
  simp [isNodeConsistent_iff.mp hnc i, Matrix.mulVec, dotProduct, elemWeight_bushy1 hnc, mul_comm]

/-- Elementary weight of `[[[leaf]]]`. -/
lemma elemWeight_tall4 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [.node [.node [leaf]]]) i = (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i := by
  rw [elemWeight_singleton]; congr 1; ext j; exact elemWeight_tall3 hnc j

/-- Elementary weight of `[leaf, leaf, leaf, leaf]`. -/
lemma elemWeight_bushy4 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [leaf, leaf, leaf, leaf]) i = T.nodes i ^ 4 := by
  simp [elemWeight_cons_leaf hnc]; ring

/-- Elementary weight of `[[leaf], leaf, leaf]`. -/
lemma elemWeight_order5_twoLeafFork {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [.node [leaf], leaf, leaf]) i =
      T.nodes i ^ 2 * (T.matrix *ᵥ T.nodes) i := by
  simp [isNodeConsistent_iff.mp hnc i, Matrix.mulVec, dotProduct, elemWeight_bushy1 hnc]; ring

/-- Elementary weight of `[[leaf], [leaf]]`. -/
lemma elemWeight_order5_doubleBranch {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (i : Fin s) :
    T.elemWeight (.node [.node [leaf], .node [leaf]]) i = (T.matrix *ᵥ T.nodes) i ^ 2 := by
  simp only [elemWeight_node, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    elemWeight_bushy1 hnc, sq]
  rfl

/-- Elementary weight of `[[leaf, leaf], leaf]`. -/
lemma elemWeight_order5_leafTallBushy {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (i : Fin s) :
    T.elemWeight (.node [.node [leaf, leaf], leaf]) i =
      T.nodes i * (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i := by
  simp [isNodeConsistent_iff.mp hnc i, Matrix.mulVec, dotProduct, elemWeight_bushy2 hnc, mul_comm]

/-- Elementary weight of `[[[leaf]], leaf]`. -/
lemma elemWeight_order5_leafTall3 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [.node [.node [leaf]], leaf]) i =
      T.nodes i * (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i := by
  simp [isNodeConsistent_iff.mp hnc i, Matrix.mulVec, dotProduct, elemWeight_tall3 hnc, mul_comm]

/-- Elementary weight of `[[leaf, leaf, leaf]]`. -/
lemma elemWeight_order5_tallBushy3 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [.node [leaf, leaf, leaf]]) i =
      (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 3)) i := by
  rw [elemWeight_singleton]; congr 1; ext j; exact elemWeight_bushy3 hnc j

/-- Elementary weight of `[[[leaf], leaf]]`. -/
lemma elemWeight_order5_tallFork {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [.node [.node [leaf], leaf]]) i =
      (T.matrix *ᵥ (fun j ↦ T.nodes j * (T.matrix *ᵥ T.nodes) j)) i := by
  rw [elemWeight_singleton]; congr 1; ext j; exact elemWeight_fork4 hnc j

/-- Elementary weight of `[[[leaf, leaf]]]`. -/
lemma elemWeight_order5_tall2Bushy2 {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (i : Fin s) :
    T.elemWeight (.node [.node [.node [leaf, leaf]]]) i =
      (T.matrix *ᵥ (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2))) i := by
  rw [elemWeight_singleton]; congr 1; ext j; exact elemWeight_tallBushy4 hnc j

/-- Elementary weight of `[[[[leaf]]]]`. -/
lemma elemWeight_tall5 {T : ButcherTableau s} (hnc : T.IsNodeConsistent) (i : Fin s) :
    T.elemWeight (.node [.node [.node [.node [leaf]]]]) i =
      (T.matrix *ᵥ (T.matrix *ᵥ (T.matrix *ᵥ T.nodes))) i := by
  rw [elemWeight_singleton]; congr 1; ext j; exact elemWeight_tall4 hnc j

end ElementaryWeights

section ArbitraryOrderConditions
open ButcherTree
variable {s : ℕ}

/-- A Butcher tableau `T` has Butcher-tree order `p` if `T.treeWeight τ = 1 / τ.density` for every
Butcher tree `τ` of order at most `p`. -/
@[expose] def IsOrder (T : ButcherTableau s) (p : ℕ) : Prop :=
  ∀ τ : ButcherTree, τ.order ≤ p → T.treeWeight τ = 1 / (τ.density : ℝ)

/-- Definitional unfolding of `ButcherTableau.IsOrder`. -/
lemma isOrder_def (T : ButcherTableau s) (p : ℕ) :
    T.IsOrder p = (∀ τ : ButcherTree, τ.order ≤ p → T.treeWeight τ = 1 / (τ.density : ℝ)) := rfl

/-- Characterization of `ButcherTableau.IsOrder`. -/
@[simp, grind =] lemma isOrder_iff {T : ButcherTableau s} {p : ℕ} :
    T.IsOrder p ↔ ∀ τ : ButcherTree, τ.order ≤ p → T.treeWeight τ = 1 / (τ.density : ℝ) :=
  Iff.rfl

/-- Downward monotonicity of `ButcherTableau.IsOrder`. -/
theorem IsOrder.mono {T : ButcherTableau s} {p q : ℕ} (h : T.IsOrder q) (hpq : p ≤ q) :
    T.IsOrder p :=
  fun τ hτ ↦ h τ (hτ.trans hpq)

/-- Extracting the tree-weight equation from `T.IsOrder p`. -/
theorem IsOrder.treeWeight_eq {T : ButcherTableau s} {p : ℕ} (h : T.IsOrder p)
    {τ : ButcherTree} (hτ : τ.order ≤ p) : T.treeWeight τ = 1 / (τ.density : ℝ) :=
  h τ hτ

/-- `IsOrder` at order `p + 1` decomposes into `IsOrder p` plus the trees of order `p + 1`. -/
theorem isOrder_succ_iff {T : ButcherTableau s} {p : ℕ} :
    T.IsOrder (p + 1) ↔
      T.IsOrder p ∧ ∀ τ ∈ treesOfOrder (p + 1), T.treeWeight τ = 1 / (τ.density : ℝ) := by
  refine ⟨fun h ↦ ⟨h.mono (Nat.le_succ p),
    fun τ hτ ↦ h τ (le_of_eq (mem_treesOfOrder_iff.mp hτ))⟩, fun ⟨hp, hsucc⟩ τ hτ ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le hτ with hlt | heq
  · exact hp τ (Nat.lt_succ_iff.mp hlt)
  · exact hsucc τ (mem_treesOfOrder_iff.mpr heq)

/-- Order-0 Butcher conditions hold vacuously for every tableau. -/
theorem isOrder_zero_iff (T : ButcherTableau s) : T.IsOrder 0 ↔ True := by
  simp only [isOrder_iff, iff_true]; intro τ hτ; have := order_pos τ; omega

/-- Equivalence between `T.IsOrder 1` and `T.IsOrderOne`. -/
theorem isOrder_one_iff_isOrderOne (T : ButcherTableau s) : T.IsOrder 1 ↔ T.IsOrderOne := by
  rw [isOrder_iff, isOrderOne_iff]
  exact ⟨fun h ↦ by simpa using h leaf (by simp),
    fun h τ hτ ↦ by rw [order_le_one_iff.mp hτ]; simpa using h⟩

private lemma treesOfOrder_two_eq : treesOfOrder 2 = [.node [leaf]] := by
  simp [treesOfOrder_succ, forestsOfOrder_succ, forestsOfOrder_zero, List.finRange_succ,
    List.finRange_zero, leaf_def]

private lemma treesOfOrder_three_eq :
    treesOfOrder 3 = [.node [leaf, leaf], .node [.node [leaf]]] := by
  simp [treesOfOrder_succ, forestsOfOrder_succ, forestsOfOrder_zero, List.finRange_succ,
    List.finRange_zero, leaf_def]

private lemma treesOfOrder_four_eq :
    treesOfOrder 4 =
      [.node [leaf, leaf, leaf], .node [leaf, .node [leaf]], .node [.node [leaf], leaf],
       .node [.node [leaf, leaf]], .node [.node [.node [leaf]]]] := by
  simp [treesOfOrder_succ, forestsOfOrder_succ, forestsOfOrder_zero, List.finRange_succ,
    List.finRange_zero, leaf_def]

private lemma treesOfOrder_five_eq :
    treesOfOrder 5 =
      [.node [leaf, leaf, leaf, leaf], .node [leaf, leaf, .node [leaf]],
       .node [leaf, .node [leaf], leaf], .node [leaf, .node [leaf, leaf]],
       .node [leaf, .node [.node [leaf]]], .node [.node [leaf], leaf, leaf],
       .node [.node [leaf], .node [leaf]], .node [.node [leaf, leaf], leaf],
       .node [.node [.node [leaf]], leaf], .node [.node [leaf, leaf, leaf]],
       .node [.node [leaf, .node [leaf]]], .node [.node [.node [leaf], leaf]],
       .node [.node [.node [leaf, leaf]]], .node [.node [.node [.node [leaf]]]]] := by
  simp [treesOfOrder_succ, forestsOfOrder_succ, forestsOfOrder_zero, List.finRange_succ,
    List.finRange_zero, leaf_def]

/-- Equivalence between `T.IsOrder 2` and `T.IsOrderTwo` for node-consistent tableaus. -/
theorem isOrder_two_iff_isOrderTwo {T : ButcherTableau s} (hnc : T.IsNodeConsistent) :
    T.IsOrder 2 ↔ T.IsOrderTwo := by
  rw [isOrder_succ_iff, isOrder_one_iff_isOrderOne, isOrderTwo_iff, treesOfOrder_two_eq]
  simp [elemWeight_bushy1 hnc]

/-- Equivalence between `T.IsOrder 3` and `T.IsOrderThree` for node-consistent tableaus. -/
theorem isOrder_three_iff_isOrderThree {T : ButcherTableau s} (hnc : T.IsNodeConsistent) :
    T.IsOrder 3 ↔ T.IsOrderThree := by
  rw [isOrder_succ_iff, isOrder_two_iff_isOrderTwo hnc, isOrderThree_iff, treesOfOrder_three_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    treeWeight_apply, elemWeight_bushy2 hnc, elemWeight_tall3 hnc, density_node, order_node,
    order_leaf, density_leaf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, mul_one, add_zero, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
  congr! 1; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Exact characterization of `T.IsOrder 4` in terms of `T.IsOrderThree` and the four order-4
Butcher conditions. -/
theorem isOrder_four_iff {T : ButcherTableau s} (hnc : T.IsNodeConsistent) :
    T.IsOrder 4 ↔
      T.IsOrderThree ∧
        (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
        (∑ i : Fin s, T.weights i * (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i) = 1 / 12 ∧
        (∑ i : Fin s, T.weights i * T.nodes i * (T.matrix *ᵥ T.nodes) i) = 1 / 8 ∧
        (∑ i : Fin s, T.weights i * (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i) = 1 / 24 := by
  have hiso : IsTreeIso (.node [leaf, .node [leaf]]) (.node [.node [leaf], leaf]) :=
    .node (.swap _ _ _) (forall₂_of_mem fun _ _ ↦ IsTreeIso.refl _)
  rw [isOrder_succ_iff, isOrder_three_iff_isOrderThree hnc, treesOfOrder_four_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [hiso.treeWeight_eq T, hiso.density_eq]
  simp only [treeWeight_apply, elemWeight_bushy3 hnc, elemWeight_fork4 hnc,
    elemWeight_tallBushy4 hnc, elemWeight_tall4 hnc, density_node, order_node, order_leaf,
    density_leaf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, mul_one, add_zero, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat, mul_assoc]
  tauto

/-- Exact characterization of `T.IsOrder 5` in terms of `T.IsOrder 4` and the nine order-5
Butcher conditions. -/
theorem isOrder_five_iff {T : ButcherTableau s} (hnc : T.IsNodeConsistent) :
    T.IsOrder 5 ↔
      T.IsOrder 4 ∧
        (∑ i : Fin s, T.weights i * T.nodes i ^ 4) = 1 / 5 ∧
        (∑ i : Fin s, T.weights i * T.nodes i ^ 2 * (T.matrix *ᵥ T.nodes) i) = 1 / 10 ∧
        (∑ i : Fin s, T.weights i * (T.matrix *ᵥ T.nodes) i ^ 2) = 1 / 20 ∧
        (∑ i : Fin s, T.weights i * T.nodes i *
          (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i) = 1 / 15 ∧
        (∑ i : Fin s, T.weights i * T.nodes i *
          (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i) = 1 / 30 ∧
        (∑ i : Fin s, T.weights i * (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 3)) i) = 1 / 20 ∧
        (∑ i : Fin s, T.weights i *
          (T.matrix *ᵥ (fun j ↦ T.nodes j * (T.matrix *ᵥ T.nodes) j)) i) = 1 / 40 ∧
        (∑ i : Fin s, T.weights i *
          (T.matrix *ᵥ (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2))) i) = 1 / 60 ∧
        (∑ i : Fin s, T.weights i *
          (T.matrix *ᵥ (T.matrix *ᵥ (T.matrix *ᵥ T.nodes))) i) = 1 / 120 := by
  have hi1 : IsTreeIso (.node [leaf, .node [leaf], leaf]) (.node [.node [leaf], leaf, leaf]) :=
    .node (.swap _ _ _) (forall₂_of_mem fun _ _ ↦ IsTreeIso.refl _)
  have hi2 : IsTreeIso (.node [leaf, leaf, .node [leaf]]) (.node [.node [leaf], leaf, leaf]) :=
    .node ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
      (forall₂_of_mem fun _ _ ↦ IsTreeIso.refl _)
  have hi3 : IsTreeIso (.node [leaf, .node [leaf, leaf]]) (.node [.node [leaf, leaf], leaf]) :=
    .node (.swap _ _ _) (forall₂_of_mem fun _ _ ↦ IsTreeIso.refl _)
  have hi4 : IsTreeIso (.node [leaf, .node [.node [leaf]]])
      (.node [.node [.node [leaf]], leaf]) :=
    .node (.swap _ _ _) (forall₂_of_mem fun _ _ ↦ IsTreeIso.refl _)
  have hi5 : IsTreeIso (.node [.node [leaf, .node [leaf]]])
      (.node [.node [.node [leaf], leaf]]) :=
    .node (.refl _) (.cons (.node (.swap _ _ _) (forall₂_of_mem fun _ _ ↦ IsTreeIso.refl _)) .nil)
  rw [isOrder_succ_iff, treesOfOrder_five_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [hi1.treeWeight_eq T, hi1.density_eq, hi2.treeWeight_eq T, hi2.density_eq,
    hi3.treeWeight_eq T, hi3.density_eq, hi4.treeWeight_eq T, hi4.density_eq,
    hi5.treeWeight_eq T, hi5.density_eq]
  simp only [treeWeight_apply, elemWeight_bushy4 hnc, elemWeight_order5_twoLeafFork hnc,
    elemWeight_order5_doubleBranch hnc, elemWeight_order5_leafTallBushy hnc,
    elemWeight_order5_leafTall3 hnc, elemWeight_order5_tallBushy3 hnc,
    elemWeight_order5_tallFork hnc, elemWeight_order5_tall2Bushy2 hnc,
    elemWeight_tall5 hnc, density_node, order_node, order_leaf, density_leaf, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, mul_one, add_zero,
    Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat, mul_assoc]
  tauto

end ArbitraryOrderConditions

section AdjointOrderOne
variable {s : ℕ}

/-- Butcher's adjoint simplifying assumption `D(1)`: `∑_i b_i a_{ij} = b_j (1 - c_j)` for every
stage `j : Fin s`. -/
@[expose] def HasAdjointOrderOne (T : ButcherTableau s) : Prop :=
  ∀ j : Fin s, (∑ i : Fin s, T.weights i * T.matrix i j) = T.weights j * (1 - T.nodes j)

/-- Definitional unfolding of `ButcherTableau.HasAdjointOrderOne`. -/
lemma hasAdjointOrderOne_def (T : ButcherTableau s) :
    T.HasAdjointOrderOne =
      (∀ j : Fin s, (∑ i : Fin s, T.weights i * T.matrix i j) = T.weights j * (1 - T.nodes j)) :=
  rfl

/-- Characterization of `ButcherTableau.HasAdjointOrderOne`. -/
@[simp, grind =] lemma hasAdjointOrderOne_iff {T : ButcherTableau s} :
    T.HasAdjointOrderOne ↔
      ∀ j : Fin s, (∑ i : Fin s, T.weights i * T.matrix i j) = T.weights j * (1 - T.nodes j) :=
  Iff.rfl

/-- Under `HasAdjointOrderOne`, `bᵀ (A v) = ∑ j, b_j (1 - c_j) v_j` for every `v : Fin s → ℝ`. -/
theorem HasAdjointOrderOne.sum_weights_mulVec {T : ButcherTableau s} (hD : T.HasAdjointOrderOne)
    (v : Fin s → ℝ) :
    (∑ i : Fin s, T.weights i * (T.matrix *ᵥ v) i) =
      ∑ j : Fin s, T.weights j * (1 - T.nodes j) * v j := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    (∑ i : Fin s, T.weights i * (T.matrix i j * v j))
        = (∑ i : Fin s, T.weights i * T.matrix i j) * v j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = T.weights j * (1 - T.nodes j) * v j := by rw [hD j]

/-- Under `HasAdjointOrderOne` and node consistency, order-1 quadrature implies order 2. -/
theorem HasAdjointOrderOne.isOrderTwo_of_isOrderOne {T : ButcherTableau s}
    (hnc : T.IsNodeConsistent) (hD : T.HasAdjointOrderOne) (h1 : T.IsOrderOne) :
    T.IsOrderTwo := by
  refine ⟨h1, ?_⟩
  have hsum := hD.sum_weights_mulVec (fun _ ↦ 1)
  have hAv : ∀ i : Fin s, (T.matrix *ᵥ (fun _ ↦ (1 : ℝ))) i = T.nodes i := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, isNodeConsistent_iff.mp hnc i]
  simp only [hAv, mul_one] at hsum
  have hrhs : (∑ j : Fin s, T.weights j * (1 - T.nodes j)) =
      (∑ j : Fin s, T.weights j) - ∑ j : Fin s, T.weights j * T.nodes j := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs, isOrderOne_iff.mp h1] at hsum; linarith

/-- Under `HasAdjointOrderOne`, order 2 plus `∑ b_i c_i^2 = 1/3` implies order 3. -/
theorem HasAdjointOrderOne.isOrderThree_of_isOrderTwo {T : ButcherTableau s}
    (hD : T.HasAdjointOrderOne) (h2 : T.IsOrderTwo)
    (hc2 : (∑ i : Fin s, T.weights i * T.nodes i ^ 2) = 1 / 3) : T.IsOrderThree := by
  refine ⟨h2, hc2, ?_⟩
  have hsum := hD.sum_weights_mulVec T.nodes
  have hsplit : (∑ j : Fin s, T.weights j * (1 - T.nodes j) * T.nodes j) =
      (∑ j : Fin s, T.weights j * T.nodes j) - ∑ j : Fin s, T.weights j * T.nodes j ^ 2 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, (isOrderTwo_iff.mp h2).2, hc2] at hsum
  have hlhs : (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j) =
      ∑ i : Fin s, T.weights i * (T.matrix *ᵥ T.nodes) i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hlhs, hsum]; norm_num

/-- Under `HasAdjointOrderOne` and node consistency, order 3 plus `∑ b_i c_i^3 = 1/4` and
`∑ b_i c_i (A c)_i = 1/8` implies order 4. -/
theorem HasAdjointOrderOne.isOrder_four_of_isOrderThree {T : ButcherTableau s}
    (hnc : T.IsNodeConsistent) (hD : T.HasAdjointOrderOne) (h3 : T.IsOrderThree)
    (hc3 : (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4)
    (hfork : (∑ i : Fin s, T.weights i * T.nodes i * (T.matrix *ᵥ T.nodes) i) = 1 / 8) :
    T.IsOrder 4 := by
  rw [isOrder_four_iff hnc]
  refine ⟨h3, hc3, ?_, hfork, ?_⟩
  · have hsum := hD.sum_weights_mulVec (fun j ↦ T.nodes j ^ 2)
    have hsplit : (∑ j : Fin s, T.weights j * (1 - T.nodes j) * T.nodes j ^ 2) =
        (∑ j : Fin s, T.weights j * T.nodes j ^ 2) - ∑ j : Fin s, T.weights j * T.nodes j ^ 3 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, (isOrderThree_iff.mp h3).2.1, hc3] at hsum; rw [hsum]; norm_num
  · have hsum := hD.sum_weights_mulVec (T.matrix *ᵥ T.nodes)
    have hsplit : (∑ j : Fin s, T.weights j * (1 - T.nodes j) * (T.matrix *ᵥ T.nodes) j) =
        (∑ j : Fin s, T.weights j * (T.matrix *ᵥ T.nodes) j) -
          ∑ j : Fin s, T.weights j * T.nodes j * (T.matrix *ᵥ T.nodes) j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h3tall : (∑ j : Fin s, T.weights j * (T.matrix *ᵥ T.nodes) j) = 1 / 6 := by
      simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using
        (isOrderThree_iff.mp h3).2.2
    rw [hsplit, h3tall, hfork] at hsum; rw [hsum]; norm_num

end AdjointOrderOne

end ButcherTableau

/-! ### Order-Separation and Adjoint Witnesses -/

section OrderWitnesses

/-- Forward Euler has Butcher-tree order `1`. -/
theorem forwardEulerTableau_isOrder_one : forwardEulerTableau.IsOrder 1 :=
  (ButcherTableau.isOrder_one_iff_isOrderOne forwardEulerTableau).mpr forwardEulerTableau_isOrderOne

/-- Forward Euler does not have Butcher-tree order `2`. -/
theorem not_forwardEulerTableau_isOrder_two : ¬ forwardEulerTableau.IsOrder 2 := by
  rw [ButcherTableau.isOrder_two_iff_isOrderTwo forwardEulerTableau_isNodeConsistent]
  exact not_forwardEulerTableau_isOrderTwo

/-- Forward Euler violates the adjoint simplifying assumption `D(1)`. -/
theorem not_forwardEulerTableau_hasAdjointOrderOne : ¬ forwardEulerTableau.HasAdjointOrderOne := by
  intro hD; have h0 := hD 0
  norm_num [forwardEulerTableau_weights_apply, forwardEulerTableau_matrix_apply,
    forwardEulerTableau_nodes_apply] at h0

/-- Implicit Midpoint has Butcher-tree order `2`. -/
theorem implicitMidpointTableau_isOrder_two : implicitMidpointTableau.IsOrder 2 :=
  (ButcherTableau.isOrder_two_iff_isOrderTwo implicitMidpointTableau_isNodeConsistent).mpr
    implicitMidpointTableau_isOrderTwo

/-- Implicit Midpoint does not have Butcher-tree order `3`. -/
theorem not_implicitMidpointTableau_isOrder_three : ¬ implicitMidpointTableau.IsOrder 3 := by
  rw [ButcherTableau.isOrder_three_iff_isOrderThree implicitMidpointTableau_isNodeConsistent]
  exact not_implicitMidpointTableau_isOrderThree

/-- Implicit Midpoint satisfies the adjoint simplifying assumption `D(1)`. -/
theorem implicitMidpointTableau_hasAdjointOrderOne :
    implicitMidpointTableau.HasAdjointOrderOne := fun j ↦ by
  fin_cases j
  norm_num [implicitMidpointTableau_weights_apply, implicitMidpointTableau_matrix_apply,
    implicitMidpointTableau_nodes_apply]

/-- The 3-stage Shu–Osher RK3 tableau has Butcher-tree order `3`. -/
theorem shuOsherRK3Tableau_isOrder_three : shuOsherRK3Tableau.IsOrder 3 :=
  (ButcherTableau.isOrder_three_iff_isOrderThree shuOsherRK3Tableau_isNodeConsistent).mpr
    shuOsherRK3Tableau_isOrderThree

/-- The 3-stage Shu–Osher RK3 tableau does not have Butcher-tree order `4`. -/
theorem not_shuOsherRK3Tableau_isOrder_four : ¬ shuOsherRK3Tableau.IsOrder 4 := by
  rw [ButcherTableau.isOrder_four_iff shuOsherRK3Tableau_isNodeConsistent]
  intro h; have hchain := h.2.2.2.2
  simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, shuOsherRK3Tableau_weights_zero,
    shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_weights_two,
    shuOsherRK3Tableau_matrix_of_le (le_refl (0 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (by decide : (0 : Fin 3) ≤ 1),
    shuOsherRK3Tableau_matrix_of_le (by decide : (0 : Fin 3) ≤ 2),
    shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2),
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)),
    shuOsherRK3Tableau_matrix_one_zero, shuOsherRK3Tableau_matrix_two_zero,
    shuOsherRK3Tableau_matrix_two_one, shuOsherRK3Tableau_nodes_zero,
    shuOsherRK3Tableau_nodes_one, shuOsherRK3Tableau_nodes_two] at hchain
  norm_num at hchain

/-- The 3-stage Shu–Osher RK3 tableau violates the adjoint simplifying assumption `D(1)`. -/
theorem not_shuOsherRK3Tableau_hasAdjointOrderOne : ¬ shuOsherRK3Tableau.HasAdjointOrderOne := by
  intro hD; have h0 := hD 0
  simp only [Fin.sum_univ_three, shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, shuOsherRK3Tableau_matrix_of_le (le_refl (0 : Fin 3)),
    shuOsherRK3Tableau_matrix_one_zero, shuOsherRK3Tableau_matrix_two_zero,
    shuOsherRK3Tableau_nodes_zero] at h0
  norm_num at h0

/-- The classical 4-stage explicit 4th-order Runge–Kutta tableau. -/
@[expose] noncomputable def classicRK4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun i ↦ match i.val with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1

lemma classicRK4Tableau_def : classicRK4Tableau =
    ⟨Matrix.of fun i j ↦
      match i.val, j.val with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
      fun i ↦ match i.val with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
      fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl

@[simp, grind =] lemma classicRK4Tableau_matrix_apply (i j : Fin 4) :
    classicRK4Tableau.matrix i j =
      match i.val, j.val with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0 := rfl

@[simp, grind =] lemma classicRK4Tableau_weights_apply (i : Fin 4) :
    classicRK4Tableau.weights i =
      match i.val with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6 := rfl

@[simp, grind =] lemma classicRK4Tableau_nodes_apply (i : Fin 4) :
    classicRK4Tableau.nodes i =
      match i.val with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1 := rfl

/-- The classical RK4 tableau is node-consistent. -/
theorem classicRK4Tableau_isNodeConsistent : classicRK4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i
  rw [Fin.sum_univ_four]; fin_cases i <;> norm_num

/-- The classical RK4 tableau is explicit. -/
theorem classicRK4Tableau_isExplicit : classicRK4Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The classical RK4 tableau satisfies the adjoint simplifying assumption `D(1)`. -/
theorem classicRK4Tableau_hasAdjointOrderOne : classicRK4Tableau.HasAdjointOrderOne := by
  intro j; rw [Fin.sum_univ_four]; fin_cases j <;> norm_num

/-- The classical RK4 tableau has Butcher-tree order `4`. -/
theorem classicRK4Tableau_isOrder_four : classicRK4Tableau.IsOrder 4 := by
  have h1 : classicRK4Tableau.IsOrderOne := by
    rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]; norm_num
  have h2 := classicRK4Tableau_hasAdjointOrderOne.isOrderTwo_of_isOrderOne
    classicRK4Tableau_isNodeConsistent h1
  have h3 := classicRK4Tableau_hasAdjointOrderOne.isOrderThree_of_isOrderTwo h2 (by
    rw [Fin.sum_univ_four]; norm_num)
  refine classicRK4Tableau_hasAdjointOrderOne.isOrder_four_of_isOrderThree
    classicRK4Tableau_isNodeConsistent h3 (by rw [Fin.sum_univ_four]; norm_num) ?_
  simp only [Fin.sum_univ_four, Matrix.mulVec, dotProduct, classicRK4Tableau_weights_apply,
    classicRK4Tableau_nodes_apply, classicRK4Tableau_matrix_apply]
  norm_num

/-- The classical RK4 tableau does not have Butcher-tree order `5`. -/
theorem not_classicRK4Tableau_isOrder_five : ¬ classicRK4Tableau.IsOrder 5 := by
  rw [ButcherTableau.isOrder_five_iff classicRK4Tableau_isNodeConsistent]
  intro h; have hc4 := h.2.1; rw [Fin.sum_univ_four] at hc4; norm_num at hc4

end OrderWitnesses
