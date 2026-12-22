module

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Antichain
public import Mathlib.Order.Lattice.Nat

/-!
# Comparison Trees and Selection Complexity on Finite Posets

Decision-tree theory of order-statistic selection on finite posets: `Order.discretePartialOrder`,
`Order.ComparisonTree`, `Order.ComparisonTree.SelectsRank`, unreachable-branch pruning,
`Order.posetSelectionComplexity`, `Order.selectionComplexity`, order-dual symmetry,
$V_1(n) = V_n(n) = n - 1$, and the Hadian--Sobel bound (`Order.selectionComplexity_le_hadianSobel`).

## References

* Jonathan Cremer, *Selecting the 7th Smallest of 16 Elements Takes Exactly 28 Comparisons*,
  arXiv:2610.18740 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
universe u v
namespace Order

/-- The discrete (antichain) partial order on $\alpha$, in which $a \le b \iff a = b$. -/
@[instance_reducible] def discretePartialOrder (α : Type u) : PartialOrder α where
  le a b := a = b
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ hab hbc := hab.trans hbc
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h1, h2⟩ ↦ h2 h1.symm⟩
  le_antisymm _ _ hab _ := hab

@[simp, grind =] lemma discretePartialOrder_le_iff {α : Type u} {a b : α} :
    (discretePartialOrder α).le a b ↔ a = b := Iff.rfl

@[simp, grind =] lemma discretePartialOrder_lt_iff {α : Type u} {a b : α} :
    (discretePartialOrder α).lt a b ↔ False := Iff.rfl

/-- Under `Order.discretePartialOrder`, `Set.univ` is an antichain. -/
@[simp] theorem isAntichain_univ_discretePartialOrder (α : Type u) :
    IsAntichain (discretePartialOrder α).le Set.univ := fun _ _ _ _ hne hle ↦ hne hle

/-- A partial order $P$ equals `Order.discretePartialOrder α` iff `Set.univ` is an antichain. -/
theorem eq_discretePartialOrder_iff_isAntichain {α : Type u} {P : PartialOrder α} :
    P = discretePartialOrder α ↔ IsAntichain P.le Set.univ := by
  refine ⟨fun h ↦ h ▸ isAntichain_univ_discretePartialOrder α, fun hanti ↦
    PartialOrder.ext fun a b ↦ ⟨fun hab ↦ ?_, fun hab ↦ hab ▸ P.le_refl a⟩⟩
  by_contra hne; exact hanti (Set.mem_univ a) (Set.mem_univ b) hne hab

/-- Every bijection from a preorder into $\alpha$ is a linear extension of the discrete order. -/
lemma isLinearExtension_discretePartialOrder {α : Type u} {β : Type v} [Preorder β]
    (e : β ≃ α) : @Equiv.IsLinearExtension β α _ (discretePartialOrder α).toLE e :=
  fun _ _ hij ↦ (e.injective hij).le

@[instance_reducible]
private def extendPair {α : Type u} (P : PartialOrder α) {x y : α} (hnot : ¬ P.le y x) :
    PartialOrder α where
  le u v := P.le u v ∨ (P.le u x ∧ P.le y v)
  lt u v := (P.le u v ∨ (P.le u x ∧ P.le y v)) ∧ ¬ (P.le v u ∨ (P.le v x ∧ P.le y u))
  le_refl u := Or.inl (P.le_refl u)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_trans u v w huv hvw := by
    rcases huv with huv | ⟨hux, hyv⟩ <;> rcases hvw with hvw | ⟨hvx, hyw⟩
    exacts [Or.inl (P.le_trans u v w huv hvw), Or.inr ⟨P.le_trans u v x huv hvx, hyw⟩,
      Or.inr ⟨hux, P.le_trans y v w hyv hvw⟩, (hnot (P.le_trans y v x hyv hvx)).elim]
  le_antisymm u v huv hvu := by
    rcases huv with huv | ⟨hux, hyv⟩ <;> rcases hvu with hvu | ⟨hvx, hyu⟩
    exacts [P.le_antisymm u v huv hvu,
      (hnot (P.le_trans y u x hyu (P.le_trans u v x huv hvx))).elim,
      (hnot (P.le_trans y v x hyv (P.le_trans v u x hvu hux))).elim,
      (hnot (P.le_trans y v x hyv hvx)).elim]

private lemma isLinearExtension_extendPair_iff {α : Type u} {β : Type v} [Preorder β]
    (P : PartialOrder α) {x y : α} (hnot : ¬ P.le y x) (e : β ≃ α) :
    @Equiv.IsLinearExtension β α _ (extendPair P hnot).toLE e ↔
      @Equiv.IsLinearExtension β α _ P.toLE e ∧ e.symm x ≤ e.symm y := by
  refine ⟨fun he ↦ ⟨fun _ _ hij ↦ he (Or.inl hij), he ?_⟩, fun ⟨he, hxy⟩ i j hij ↦ ?_⟩
  · simp only [Equiv.apply_symm_apply]; exact Or.inr ⟨P.le_refl x, P.le_refl y⟩
  · refine hij.elim (fun h ↦ he h) fun ⟨hix, hyj⟩ ↦ ?_
    have h1 := @Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE e he _ _ hix
    have h2 := @Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE e he _ _ hyj
    exact (by simpa using h1 : i ≤ e.symm x).trans (hxy.trans (by simpa using h2))

/-- A finite binary pairwise-comparison decision tree over $\alpha$. -/
inductive ComparisonTree (α : Type u) : Type u where
  /-- Output leaf returning `val`. -/
  | leaf (val : α) : ComparisonTree α
  /-- Internal comparison query comparing `lhs` against `rhs`. -/
  | node (lhs rhs : α) (ltBranch gtBranch : ComparisonTree α) : ComparisonTree α
  deriving DecidableEq, Repr

namespace ComparisonTree
variable {α : Type u} {β : Type v}
/-- Default one-leaf comparison tree on an inhabited type. -/
instance instInhabited [Inhabited α] : Inhabited (ComparisonTree α) := ⟨.leaf default⟩

/-- Evaluates a comparison tree `T` under a Boolean comparison oracle `lt : α → α → Bool`. -/
def eval : ComparisonTree α → (α → α → Bool) → α
  | .leaf val, _ => val | .node lhs rhs l r, lt => if lt lhs rhs then l.eval lt else r.eval lt

@[simp, grind =] lemma eval_leaf (v : α) (lt : α → α → Bool) : (leaf v).eval lt = v := rfl

@[simp, grind =] lemma eval_node (x y : α) (l r : ComparisonTree α) (lt : α → α → Bool) :
    (node x y l r).eval lt = if lt x y then l.eval lt else r.eval lt := rfl

/-- Number of comparisons performed along the execution path of `T` under `lt`. -/
def pathCost : ComparisonTree α → (α → α → Bool) → ℕ
  | .leaf _, _ => 0
  | .node lhs rhs l r, lt => 1 + if lt lhs rhs then l.pathCost lt else r.pathCost lt

@[simp, grind =] lemma pathCost_leaf (v : α) (lt : α → α → Bool) : (leaf v).pathCost lt = 0 := rfl

@[simp, grind =] lemma pathCost_node (x y : α) (l r : ComparisonTree α) (lt : α → α → Bool) :
    (node x y l r).pathCost lt = 1 + if lt x y then l.pathCost lt else r.pathCost lt := rfl

/-- Worst-case height (maximum root-to-leaf path length) of a comparison tree `T`. -/
def depth : ComparisonTree α → ℕ | .leaf _ => 0 | .node _ _ l r => 1 + max l.depth r.depth

@[simp, grind =] lemma depth_leaf (v : α) : (leaf v).depth = 0 := rfl

@[simp, grind =] lemma depth_node (x y : α) (l r : ComparisonTree α) :
    (node x y l r).depth = 1 + max l.depth r.depth := rfl

/-- Total number of leaves in a comparison tree `T`. -/
def numLeaves : ComparisonTree α → ℕ | .leaf _ => 1 | .node _ _ l r => l.numLeaves + r.numLeaves

@[simp, grind =] lemma numLeaves_leaf (v : α) : (leaf v).numLeaves = 1 := rfl

@[simp, grind =] lemma numLeaves_node (x y : α) (l r : ComparisonTree α) :
    (node x y l r).numLeaves = l.numLeaves + r.numLeaves := rfl

/-- Functorial relabeling of elements in a comparison tree along `f : α → β`. -/
def map (f : α → β) : ComparisonTree α → ComparisonTree β
  | .leaf v => .leaf (f v) | .node x y l r => .node (f x) (f y) (l.map f) (r.map f)

@[simp, grind =] lemma map_leaf (f : α → β) (v : α) : (leaf v).map f = leaf (f v) := rfl

@[simp, grind =] lemma map_node (f : α → β) (x y : α) (l r : ComparisonTree α) :
    (node x y l r).map f = node (f x) (f y) (l.map f) (r.map f) := rfl

@[simp, grind =] lemma map_id (T : ComparisonTree α) : T.map id = T := by induction T <;> simp [*]

lemma map_comp {γ : Type*} (g : β → γ) (f : α → β) (T : ComparisonTree α) :
    (T.map f).map g = T.map (g ∘ f) := by induction T <;> simp [*]

/-- Order-dual comparison tree obtained by swapping `(lhs, rhs)` at every internal query node. -/
def flip : ComparisonTree α → ComparisonTree α
  | .leaf v => .leaf v | .node x y l r => .node y x l.flip r.flip

@[simp, grind =] lemma flip_leaf (v : α) : (leaf v).flip = leaf v := rfl

@[simp, grind =] lemma flip_node (x y : α) (l r : ComparisonTree α) :
    (node x y l r).flip = node y x l.flip r.flip := rfl

@[simp, grind =] lemma flip_flip (T : ComparisonTree α) : T.flip.flip = T := by
  induction T <;> simp [*]

/-- Every comparison tree has at least one leaf. -/
theorem numLeaves_pos (T : ComparisonTree α) : 0 < T.numLeaves := by
  induction T with
  | leaf _ => exact zero_lt_one | node _ _ _ _ ihl _ => exact Nat.add_pos_left ihl _

/-- Along every comparison oracle `lt`, the execution path cost is bounded by the tree depth. -/
theorem pathCost_le_depth (T : ComparisonTree α) (lt : α → α → Bool) :
    T.pathCost lt ≤ T.depth := by
  induction T with
  | leaf _ => exact le_rfl
  | node x y _ _ ihl ihr =>
    cases h : lt x y <;> simp only [pathCost_node, depth_node, h, Bool.false_eq_true, ↓reduceIte]
    exacts [Nat.add_le_add_left (ihr.trans (le_max_right _ _)) 1,
      Nat.add_le_add_left (ihl.trans (le_max_left _ _)) 1]

/-- Binary tree leaf bound: `T.numLeaves ≤ 2 ^ T.depth`. -/
theorem numLeaves_le_two_pow_depth (T : ComparisonTree α) : T.numLeaves ≤ 2 ^ T.depth := by
  induction T with
  | leaf _ => simp
  | node _ _ l r ihl ihr =>
    have hl := ihl.trans (Nat.pow_le_pow_right (by omega) (le_max_left l.depth r.depth))
    have hr := ihr.trans (Nat.pow_le_pow_right (by omega) (le_max_right l.depth r.depth))
    simpa only [numLeaves_node, depth_node, Nat.add_comm 1, Nat.pow_succ, Nat.mul_two] using
      Nat.add_le_add hl hr

@[simp, grind =] lemma depth_map (f : α → β) (T : ComparisonTree α) :
    (T.map f).depth = T.depth := by induction T <;> simp [*]

@[simp, grind =] lemma numLeaves_map (f : α → β) (T : ComparisonTree α) :
    (T.map f).numLeaves = T.numLeaves := by induction T <;> simp [*]

@[simp, grind =] lemma eval_map (f : α → β) (T : ComparisonTree α) (lt : β → β → Bool) :
    (T.map f).eval lt = f (T.eval fun x y ↦ lt (f x) (f y)) := by
  induction T with
  | leaf _ => rfl | node x y _ _ ihl ihr => cases h : lt (f x) (f y) <;> simp [h, ihl, ihr]

@[simp, grind =] lemma pathCost_map (f : α → β) (T : ComparisonTree α) (lt : β → β → Bool) :
    (T.map f).pathCost lt = T.pathCost fun x y ↦ lt (f x) (f y) := by induction T <;> simp [*]

@[simp, grind =] lemma depth_flip (T : ComparisonTree α) : T.flip.depth = T.depth := by
  induction T <;> simp [*]

@[simp, grind =] lemma numLeaves_flip (T : ComparisonTree α) : T.flip.numLeaves = T.numLeaves := by
  induction T <;> simp [*]

@[simp, grind =] lemma eval_flip (T : ComparisonTree α) (lt : α → α → Bool) :
    T.flip.eval lt = T.eval fun x y ↦ lt y x := by induction T <;> simp [*]

@[simp, grind =] lemma pathCost_flip (T : ComparisonTree α) (lt : α → α → Bool) :
    T.flip.pathCost lt = T.pathCost fun x y ↦ lt y x := by induction T <;> simp [*]

private def pathComparisons : ComparisonTree α → (α → α → Bool) → List (α × α)
  | .leaf _, _ => []
  | .node x y l r, lt => (x, y) :: if lt x y then l.pathComparisons lt else r.pathComparisons lt

private lemma length_pathComparisons (T : ComparisonTree α) (lt : α → α → Bool) :
    (T.pathComparisons lt).length = T.pathCost lt := by
  induction T with
  | leaf _ => rfl
  | node x y _ _ ihl ihr => cases h : lt x y <;> simp [pathComparisons, h, ihl, ihr, Nat.add_comm]

private lemma eval_eq_of_eq_on_pathComparisons (T : ComparisonTree α) {lt₁ lt₂ : α → α → Bool}
    (heq : ∀ p ∈ T.pathComparisons lt₁, lt₂ p.1 p.2 = lt₁ p.1 p.2) :
    T.eval lt₂ = T.eval lt₁ := by
  induction T with
  | leaf _ => rfl
  | node x y _ _ ihl ihr =>
    rw [eval_node, eval_node, heq (x, y) List.mem_cons_self]; cases h : lt₁ x y
    exacts [ihr fun p hp ↦ heq p (List.mem_cons_of_mem _ (by simpa [pathComparisons, h] using hp)),
      ihl fun p hp ↦ heq p (List.mem_cons_of_mem _ (by simpa [pathComparisons, h] using hp))]
end ComparisonTree

private lemma card_filter_lt_equiv_fin {α : Type u} [Fintype α] {m : ℕ} (f : α ≃ Fin m)
    (k : Fin m) : (Finset.univ.filter fun x : α ↦ f x < k).card = (k : ℕ) := by
  rw [← Fintype.card_fin (k : ℕ), ← Finset.card_univ]
  refine Finset.card_bij (fun x hx ↦ (⟨(f x : ℕ), (Finset.mem_filter.mp hx).2⟩ : Fin (k : ℕ)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ f.injective (Fin.ext (congr_arg (Fin.val : Fin (k : ℕ) → ℕ) h))) fun j _ ↦
    ⟨f.symm ⟨j.val, j.isLt.trans k.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact j.isLt⟩, by
          simp⟩

private lemma card_filter_ge_equiv_fin {α : Type u} [Fintype α] {m : ℕ} (f : α ≃ Fin m)
    (k : Fin m) : (Finset.univ.filter fun x : α ↦ k ≤ f x).card = m - (k : ℕ) := by
  have hc : Fintype.card α = m := (Fintype.card_congr f).trans (Fintype.card_fin m)
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    fun x ↦ k ≤ f x
  simp only [not_le, Finset.card_univ, hc, card_filter_lt_equiv_fin f k] at htot; omega

namespace ComparisonTree
variable {α : Type u} [Fintype α]
/-- `T` selects the `i`-th smallest element ($1 \le i \le |\alpha|$) on $(\alpha, P)$. -/
def SelectsRank (P : PartialOrder α) (i : ℕ) (T : ComparisonTree α) : Prop :=
  ∃ hi : 1 ≤ i ∧ i ≤ Fintype.card α,
    ∀ e : Fin (Fintype.card α) ≃ α, @Equiv.IsLinearExtension _ _ _ P.toLE e →
      T.eval (fun x y ↦ decide (e.symm x < e.symm y)) = e ⟨i - 1, by omega⟩

@[simp, grind =] lemma selectsRank_iff {P : PartialOrder α} {i : ℕ} {T : ComparisonTree α} :
    T.SelectsRank P i ↔ ∃ hi : 1 ≤ i ∧ i ≤ Fintype.card α,
      ∀ e : Fin (Fintype.card α) ≃ α, @Equiv.IsLinearExtension _ _ _ P.toLE e →
        T.eval (fun x y ↦ decide (e.symm x < e.symm y)) = e ⟨i - 1, by omega⟩ := Iff.rfl

lemma SelectsRank.one_le {P : PartialOrder α} {i : ℕ} {T : ComparisonTree α}
    (h : T.SelectsRank P i) : 1 ≤ i := h.1.1

lemma SelectsRank.le_card {P : PartialOrder α} {i : ℕ} {T : ComparisonTree α}
    (h : T.SelectsRank P i) : i ≤ Fintype.card α := h.1.2

lemma SelectsRank.eval_eq {P : PartialOrder α} {i : ℕ} {T : ComparisonTree α}
    (h : T.SelectsRank P i) (e : Fin (Fintype.card α) ≃ α)
    (he : @Equiv.IsLinearExtension _ _ _ P.toLE e) :
    T.eval (fun x y ↦ decide (e.symm x < e.symm y)) =
      e ⟨i - 1, by have := h.one_le; have := h.le_card; omega⟩ := h.2 e he

/-- `T` has worst-case active path cost at most `d` across all linear extensions of `P`. -/
def HasWorstCostLe (P : PartialOrder α) (d : ℕ) (T : ComparisonTree α) : Prop :=
  ∀ e : Fin (Fintype.card α) ≃ α, @Equiv.IsLinearExtension _ _ _ P.toLE e →
    T.pathCost (fun x y ↦ decide (e.symm x < e.symm y)) ≤ d

@[simp, grind =] lemma hasWorstCostLe_iff {P : PartialOrder α} {d : ℕ} {T : ComparisonTree α} :
    T.HasWorstCostLe P d ↔ ∀ e : Fin (Fintype.card α) ≃ α,
      @Equiv.IsLinearExtension _ _ _ P.toLE e →
        T.pathCost (fun x y ↦ decide (e.symm x < e.symm y)) ≤ d := Iff.rfl

lemma HasWorstCostLe.mono {P : PartialOrder α} {d₁ d₂ : ℕ} {T : ComparisonTree α}
    (h : T.HasWorstCostLe P d₁) (hd : d₁ ≤ d₂) :
    T.HasWorstCostLe P d₂ := fun e he ↦ (h e he).trans hd

lemma hasWorstCostLe_of_depth_le {P : PartialOrder α} {d : ℕ} {T : ComparisonTree α}
    (hd : T.depth ≤ d) : T.HasWorstCostLe P d := fun _ _ ↦ (T.pathCost_le_depth _).trans hd

/-- Characterization of `SelectsRank P i` via all linear orders $L$ on $\alpha$ extending $P$. -/
theorem selectsRank_iff_forall_linearOrder (P : PartialOrder α) (i : ℕ) (T : ComparisonTree α) :
    T.SelectsRank P i ↔ (1 ≤ i ∧ i ≤ Fintype.card α) ∧
      ∀ [L : LinearOrder α], (∀ x y, P.le x y → L.le x y) →
        (Finset.univ.filter (L.lt · (T.eval fun a b ↦ decide (L.lt a b)))).card = i - 1 := by
  refine ⟨fun ⟨hi, hsel⟩ ↦ ⟨hi, fun {L} hPL ↦ ?_⟩, fun ⟨hi, hall⟩ ↦ ⟨hi, fun e he ↦ ?_⟩⟩
  · let iso := @Fintype.orderIsoFinOfCardEq α L _ _ rfl
    have he : @Equiv.IsLinearExtension _ _ _ P.toLE iso.toEquiv :=
      fun j k hjk ↦ (@OrderIso.le_iff_le _ _ _ L.toLE iso).mp (hPL _ _ hjk)
    have hle (x y : α) : L.le x y ↔ iso.toEquiv.symm x ≤ iso.toEquiv.symm y := by
      have h : L.le (iso.toEquiv (iso.toEquiv.symm x)) (iso.toEquiv (iso.toEquiv.symm y)) ↔
          iso.toEquiv.symm x ≤ iso.toEquiv.symm y :=
        @OrderIso.le_iff_le _ _ _ L.toLE iso (iso.toEquiv.symm x) (iso.toEquiv.symm y)
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    have hlt_iff (a b : α) : L.lt a b ↔ iso.toEquiv.symm a < iso.toEquiv.symm b := by
      rw [L.lt_iff_le_not_ge, lt_iff_le_not_ge, hle a b, hle b a]
    have hlt_eq : (fun a b : α ↦ @decide (L.lt a b) (L.toDecidableLT a b)) =
        fun a b ↦ decide (iso.toEquiv.symm a < iso.toEquiv.symm b) := by
      funext a b; exact @decide_eq_decide _ _ (L.toDecidableLT a b) _ |>.mpr (hlt_iff a b)
    rw [hlt_eq, hsel iso.toEquiv he]; let idx : Fin (Fintype.card α) := ⟨i - 1, by omega⟩
    have hfilt : (@Finset.filter α (L.lt · (iso.toEquiv idx)) (L.toDecidableLT · _) Finset.univ) =
        Finset.univ.filter (fun x ↦ iso.toEquiv.symm x < idx) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt_iff,
        Equiv.symm_apply_apply]
    rw [hfilt, card_filter_lt_equiv_fin iso.toEquiv.symm idx]
  · let L : LinearOrder α := LinearOrder.lift' e.symm e.symm.injective
    have hcard := @hall L fun x y ↦ @Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE e he x y
    change (Finset.univ.filter fun x ↦
      e.symm x < e.symm (T.eval fun a b ↦ decide (e.symm a < e.symm b))).card = i - 1 at hcard
    rw [card_filter_lt_equiv_fin e.symm] at hcard
    exact (e.eq_symm_apply.mp (Fin.ext hcard.symm)).symm

/-- **Unreachable-branch pruning**: any `T` selecting rank `i` on `P` with worst-case active cost
`≤ d` can be pruned to `T'` with `T'.depth ≤ d` and `T'.numLeaves ≤ T.numLeaves`. -/
theorem exists_depth_le_of_hasWorstCostLe {P : PartialOrder α} {i d : ℕ} {T : ComparisonTree α}
    (hsel : T.SelectsRank P i) (hcost : T.HasWorstCostLe P d) :
    ∃ T' : ComparisonTree α, T'.SelectsRank P i ∧ T'.depth ≤ d ∧ T'.numLeaves ≤ T.numLeaves := by
  obtain ⟨hi, hsel_fn⟩ := hsel
  induction T generalizing P d with
  | leaf val => exact ⟨.leaf val, ⟨hi, hsel_fn⟩, Nat.zero_le d, le_rfl⟩
  | node x y l r ihl ihr =>
    have pruneL {Q : PartialOrder α} (hQ : ∀ e : Fin (Fintype.card α) ≃ α,
        @Equiv.IsLinearExtension _ _ _ Q.toLE e →
          @Equiv.IsLinearExtension _ _ _ P.toLE e ∧ e.symm x < e.symm y) :
        ∃ l' : ComparisonTree α,
          l'.SelectsRank Q i ∧ l'.depth ≤ d - 1 ∧ l'.numLeaves ≤ l.numLeaves :=
      ihl (P := Q) (d := d - 1) (fun e he ↦ by
        have hc := hcost e (hQ e he).1; rw [pathCost_node, decide_eq_true (hQ e he).2] at hc
        dsimp at hc; omega) fun e he ↦ by
        have hev := hsel_fn e (hQ e he).1; rwa [eval_node, decide_eq_true (hQ e he).2] at hev
    have pruneR {Q : PartialOrder α} (hQ : ∀ e : Fin (Fintype.card α) ≃ α,
        @Equiv.IsLinearExtension _ _ _ Q.toLE e →
          @Equiv.IsLinearExtension _ _ _ P.toLE e ∧ ¬ (e.symm x < e.symm y)) :
        ∃ r' : ComparisonTree α,
          r'.SelectsRank Q i ∧ r'.depth ≤ d - 1 ∧ r'.numLeaves ≤ r.numLeaves :=
      ihr (P := Q) (d := d - 1) (fun e he ↦ by
        have hc := hcost e (hQ e he).1; rw [pathCost_node, decide_eq_false (hQ e he).2] at hc
        dsimp at hc; omega) fun e he ↦ by
        have hev := hsel_fn e (hQ e he).1; rwa [eval_node, decide_eq_false (hQ e he).2] at hev
    by_cases hlt_ex : ∃ e : Fin (Fintype.card α) ≃ α,
        @Equiv.IsLinearExtension _ _ _ P.toLE e ∧ e.symm x < e.symm y
    · by_cases hge_ex : ∃ e : Fin (Fintype.card α) ≃ α,
          @Equiv.IsLinearExtension _ _ _ P.toLE e ∧ ¬ (e.symm x < e.symm y)
      · obtain ⟨e₁, he₁, hlt₁⟩ := hlt_ex; obtain ⟨e₂, he₂, hge₂⟩ := hge_ex
        have hxy_ne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hlt₁
        have hnot_yx : ¬ P.le y x := fun hyx ↦
          not_le_of_gt hlt₁ (@Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE e₁ he₁ y x hyx)
        have hnot_xy : ¬ P.le x y := fun hxy ↦ hge₂ (lt_of_le_of_ne
          (@Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE e₂ he₂ x y hxy)
          fun h ↦ hxy_ne (e₂.symm.injective h))
        obtain ⟨l', hl'_sel, hl'_d, hl'_lv⟩ := pruneL (Q := extendPair P hnot_yx) fun e he ↦
          let ⟨heP, hxy⟩ := (isLinearExtension_extendPair_iff P hnot_yx e).mp he
          ⟨heP, lt_of_le_of_ne hxy fun h ↦ hxy_ne (e.symm.injective h)⟩
        obtain ⟨r', hr'_sel, hr'_d, hr'_lv⟩ := pruneR (Q := extendPair P hnot_xy) fun e he ↦
          let ⟨heP, hyx⟩ := (isLinearExtension_extendPair_iff P hnot_xy e).mp he
          ⟨heP, not_lt_of_ge hyx⟩
        have hc₁ := hcost e₁ he₁; rw [pathCost_node, decide_eq_true hlt₁] at hc₁
        refine ⟨.node x y l' r', ⟨hi, fun e he ↦ ?_⟩,
          by simp only [depth_node]; dsimp at hc₁; omega, Nat.add_le_add hl'_lv hr'_lv⟩
        by_cases hlt : e.symm x < e.symm y <;> simp only [eval_node, hlt, decide_true, decide_false]
        exacts [hl'_sel.2 e ((isLinearExtension_extendPair_iff P hnot_yx e).mpr ⟨he, hlt.le⟩),
          hr'_sel.2 e ((isLinearExtension_extendPair_iff P hnot_xy e).mpr ⟨he, le_of_not_gt hlt⟩)]
      · obtain ⟨l', hl', hd', hlv'⟩ := pruneL (Q := P) fun e he ↦
          ⟨he, Decidable.byContradiction fun hn ↦ hge_ex ⟨e, he, hn⟩⟩
        exact ⟨l', hl', hd'.trans (Nat.sub_le d 1), hlv'.trans (Nat.le_add_right _ _)⟩
    · obtain ⟨r', hr', hd', hlv'⟩ := pruneR (Q := P) fun e he ↦ ⟨he, fun h ↦ hlt_ex ⟨e, he, h⟩⟩
      exact ⟨r', hr', hd'.trans (Nat.sub_le d 1), hlv'.trans (Nat.le_add_left _ _)⟩
end ComparisonTree
private def countLtTree {α : Type u} (x : α) : List α → (ℕ → ComparisonTree α) → ComparisonTree α
  | [], k => k 0
  | y :: ys, k => .node y x (countLtTree x ys fun c ↦ k (c + 1)) (countLtTree x ys k)

private lemma eval_countLtTree {α : Type u} (x : α) (ys : List α) (k : ℕ → ComparisonTree α)
    (lt : α → α → Bool) : (countLtTree x ys k).eval lt = (k (ys.countP (lt · x))).eval lt := by
  induction ys generalizing k with
  | nil => rfl | cons y _ ih => cases h : lt y x <;> simp [countLtTree, h, ih, Nat.add_comm]

private def findRankTree {α : Type u} (all : List α) (t : ℕ) (fb : α) : List α → ComparisonTree α
  | [] => .leaf fb
  | x :: xs => countLtTree x all fun c ↦ if c = t then .leaf x else findRankTree all t fb xs

private lemma eval_findRankTree {α : Type u} {all : List α} {t : ℕ} {fb : α} {lt : α → α → Bool}
    {ans : α} (huniq : ∀ x, all.countP (lt · x) = t ↔ x = ans) :
    ∀ {xs : List α}, ans ∈ xs → (findRankTree all t fb xs).eval lt = ans
  | [], hmem => nomatch hmem
  | x :: _, hmem => by
    simp only [findRankTree, eval_countLtTree]; by_cases hx : all.countP (lt · x) = t
    · simp only [hx, ↓reduceIte, ComparisonTree.eval_leaf]; exact (huniq x).mp hx
    · simp only [hx, ↓reduceIte]; exact (List.mem_cons.mp hmem).elim
        (fun h ↦ (hx ((huniq x).mpr h.symm)).elim) (eval_findRankTree huniq)

/-- For every finite poset $(\alpha, P)$ and $1 \le i \le |\alpha|$, some tree selects rank `i`. -/
theorem exists_comparisonTree_selectsRank {α : Type u} [Fintype α] (P : PartialOrder α)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    ∃ T : ComparisonTree α, T.SelectsRank P i := by
  classical
  let all := (Finset.univ : Finset α).toList
  refine ⟨findRankTree all (i - 1) (Classical.choice (Fintype.card_pos_iff.mp (by omega))) all,
    ⟨hi1, hi2⟩, fun e _ ↦ ?_⟩
  let idx : Fin (Fintype.card α) := ⟨i - 1, by omega⟩
  refine eval_findRankTree (fun x ↦ ?_) (Finset.mem_toList.mpr (Finset.mem_univ (e idx)))
  let p : α → Bool := fun y ↦ decide (e.symm y < e.symm x)
  have hnd : (all.filter p).Nodup := (Finset.nodup_toList _).filter p
  have htf : (all.filter p).toFinset = Finset.univ.filter (fun y ↦ e.symm y < e.symm x) := by
    ext y; simp [all, p]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd, htf,
    card_filter_lt_equiv_fin e.symm (e.symm x)]
  exact ⟨fun h ↦ (e.eq_symm_apply.mp (Fin.ext h : e.symm x = idx).symm).symm, fun h ↦ by simp [h]⟩

/-- Worst-case comparison complexity $V_i(P)$ of selecting rank $i$ on $(\alpha, P)$. -/
noncomputable def posetSelectionComplexity {α : Type u} [Fintype α] (P : PartialOrder α) (i : ℕ) :
    ℕ := sInf {d : ℕ | ∃ T : ComparisonTree α, T.SelectsRank P i ∧ T.depth ≤ d}

lemma posetSelectionComplexity_def {α : Type u} [Fintype α] (P : PartialOrder α) (i : ℕ) :
    posetSelectionComplexity P i =
      sInf {d : ℕ | ∃ T : ComparisonTree α, T.SelectsRank P i ∧ T.depth ≤ d} := rfl

/-- Worst-case comparison complexity $V_i(n)$ of selecting rank $i$ of $n$ unstructured items. -/
noncomputable def selectionComplexity (n i : ℕ) : ℕ :=
  posetSelectionComplexity (discretePartialOrder (Fin n)) i

lemma selectionComplexity_def (n i : ℕ) :
    selectionComplexity n i = posetSelectionComplexity (discretePartialOrder (Fin n)) i := rfl

private lemma selectsRank_map_equiv {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    {P : PartialOrder α} {Q : PartialOrder β} (f : α ≃ β)
    (hf : ∀ x y, P.le x y ↔ Q.le (f x) (f y)) {i : ℕ} {T : ComparisonTree α}
    (hsel : T.SelectsRank P i) : (T.map f).SelectsRank Q i := by
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr f
  obtain ⟨hi, hT⟩ := hsel; refine ⟨⟨hi.1, hcard ▸ hi.2⟩, fun eb heb ↦ ?_⟩
  let ea : Fin (Fintype.card α) ≃ α := (finCongr hcard).trans (eb.trans f.symm)
  have hea : @Equiv.IsLinearExtension _ _ _ P.toLE ea := fun _ _ hjk ↦
    Fin.le_def.mpr (Fin.le_def.mp (heb (by simpa [ea] using (hf _ _).mp hjk)))
  have hlt : (fun x y : α ↦ decide (eb.symm (f x) < eb.symm (f y))) =
      fun x y ↦ decide (ea.symm x < ea.symm y) := by
    funext x y; exact decide_eq_decide.mpr (by simp [ea])
  rw [ComparisonTree.eval_map, hlt, hT ea hea]; simp [ea]

/-- Order-isomorphic finite partial orders have identical selection complexity. -/
theorem posetSelectionComplexity_congr {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    {P : PartialOrder α} {Q : PartialOrder β} (f : α ≃ β)
    (hf : ∀ x y, P.le x y ↔ Q.le (f x) (f y)) (i : ℕ) :
    posetSelectionComplexity P i = posetSelectionComplexity Q i := by
  rw [posetSelectionComplexity_def, posetSelectionComplexity_def]; congr 1; ext d
  refine ⟨fun ⟨T, hsel, hd⟩ ↦ ⟨T.map f, selectsRank_map_equiv f hf hsel, by simpa using hd⟩,
    fun ⟨T, hsel, hd⟩ ↦ ⟨T.map f.symm, selectsRank_map_equiv f.symm ?_ hsel, by simpa using hd⟩⟩
  intro x y; simpa using (hf (f.symm x) (f.symm y)).symm

section PosetLemmas
variable {α : Type u} [Fintype α]
lemma posetSelectionComplexity_le_of_depth_le {P : PartialOrder α} {i d : ℕ} {T : ComparisonTree α}
    (hsel : T.SelectsRank P i) (hd : T.depth ≤ d) :
    posetSelectionComplexity P i ≤ d := Nat.sInf_le ⟨T, hsel, hd⟩

/-- Existence of an optimal comparison tree achieving depth `posetSelectionComplexity P i`. -/
theorem exists_selectsRank_depth_eq_posetSelectionComplexity (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    ∃ T : ComparisonTree α, T.SelectsRank P i ∧ T.depth = posetSelectionComplexity P i := by
  obtain ⟨T₀, hT₀⟩ := exists_comparisonTree_selectsRank P hi1 hi2
  obtain ⟨T, hsel, hle⟩ := Nat.sInf_mem (s := {d | ∃ T, T.SelectsRank P i ∧ T.depth ≤ d})
    ⟨T₀.depth, T₀, hT₀, le_rfl⟩
  exact ⟨T, hsel, le_antisymm hle (posetSelectionComplexity_le_of_depth_le hsel le_rfl)⟩

/-- Upper-bound characterization of `posetSelectionComplexity P i` via tree depth. -/
theorem posetSelectionComplexity_le_iff {P : PartialOrder α} {i d : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    posetSelectionComplexity P i ≤ d ↔
      ∃ T : ComparisonTree α, T.SelectsRank P i ∧ T.depth ≤ d := by
  refine ⟨fun hd ↦ ?_, fun ⟨_, hsel, hd⟩ ↦ posetSelectionComplexity_le_of_depth_le hsel hd⟩
  obtain ⟨T, hsel, hdepth⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity P hi1 hi2
  exact ⟨T, hsel, hdepth.le.trans hd⟩

/-- Upper-bound characterization of `posetSelectionComplexity P i` via `HasWorstCostLe`. -/
theorem posetSelectionComplexity_le_iff_hasWorstCostLe {P : PartialOrder α} {i d : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    posetSelectionComplexity P i ≤ d ↔
      ∃ T : ComparisonTree α, T.SelectsRank P i ∧ T.HasWorstCostLe P d := by
  rw [posetSelectionComplexity_le_iff hi1 hi2]
  refine ⟨fun ⟨T, hsel, hd⟩ ↦ ⟨T, hsel, ComparisonTree.hasWorstCostLe_of_depth_le hd⟩,
    fun ⟨T, hsel, hcost⟩ ↦ ?_⟩
  obtain ⟨T', hsel', hd', _⟩ := ComparisonTree.exists_depth_le_of_hasWorstCostLe hsel hcost
  exact ⟨T', hsel', hd'⟩

/-- Lower-bound characterization of `posetSelectionComplexity P i`. -/
theorem le_posetSelectionComplexity_iff {P : PartialOrder α} {i d : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    d ≤ posetSelectionComplexity P i ↔
      ∀ T : ComparisonTree α, T.SelectsRank P i → d ≤ T.depth := by
  refine ⟨fun hd T hsel ↦ hd.trans (posetSelectionComplexity_le_of_depth_le hsel le_rfl),
    fun hall ↦ ?_⟩
  obtain ⟨T, hsel, hdepth⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity P hi1 hi2
  exact hdepth ▸ hall T hsel

/-- Refining a partial order ($x \le_P y \implies x \le_Q y$) satisfies $V_i(Q) \le V_i(P)$. -/
theorem posetSelectionComplexity_anti {P Q : PartialOrder α}
    (hPQ : ∀ x y, P.le x y → Q.le x y) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    posetSelectionComplexity Q i ≤ posetSelectionComplexity P i := by
  obtain ⟨T, hsel, hdepth⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity P hi1 hi2
  exact hdepth ▸ posetSelectionComplexity_le_of_depth_le
    ⟨hsel.1, fun e he ↦ hsel.2 e fun _ _ h ↦ he (hPQ _ _ h)⟩ le_rfl

/-- If `Set.univ` is an antichain under $P$, then $V_i(P) = V_i(|\alpha|)$. -/
theorem posetSelectionComplexity_eq_selectionComplexity (P : PartialOrder α)
    (hanti : IsAntichain P.le Set.univ) (i : ℕ) :
    posetSelectionComplexity P i = selectionComplexity (Fintype.card α) i := by
  rw [eq_discretePartialOrder_iff_isAntichain.mpr hanti, selectionComplexity_def]
  exact posetSelectionComplexity_congr (Fintype.equivFin α)
    (fun x y ↦ by simp [(Fintype.equivFin α).injective.eq_iff]) i

/-- Cardinality-indexed form of `Order.posetSelectionComplexity_eq_selectionComplexity`. -/
theorem posetSelectionComplexity_eq_selectionComplexity_of_card_eq (P : PartialOrder α)
    (hanti : IsAntichain P.le Set.univ) {n : ℕ} (hcard : Fintype.card α = n) (i : ℕ) :
    posetSelectionComplexity P i = selectionComplexity n i := by
  subst hcard; exact posetSelectionComplexity_eq_selectionComplexity P hanti i

/-- Every finite poset $P$ on $n$ elements satisfies $V_i(P) \le V_i(n)$ for $1 \le i \le n$. -/
theorem posetSelectionComplexity_le_selectionComplexity (P : PartialOrder α) {n i : ℕ}
    (hcard : Fintype.card α = n) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    posetSelectionComplexity P i ≤ selectionComplexity n i := by
  subst hcard
  exact (posetSelectionComplexity_anti (fun x _ h ↦ h ▸ P.le_refl x) hi1 hi2).trans_eq
    (posetSelectionComplexity_eq_selectionComplexity (discretePartialOrder α)
      (isAntichain_univ_discretePartialOrder α) i)

private lemma posetSelectionComplexity_orderDual_le (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    posetSelectionComplexity (@OrderDual.instPartialOrder α P) (Fintype.card α + 1 - i) ≤
      posetSelectionComplexity P i := by
  obtain ⟨T, hsel, hdepth⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity P hi1 hi2
  let T' : ComparisonTree αᵒᵈ := T.flip.map OrderDual.toDual
  have hcard_od : Fintype.card αᵒᵈ = Fintype.card α := rfl
  refine posetSelectionComplexity_le_of_depth_le (T := T') ⟨⟨by omega, by omega⟩, fun e' he' ↦ ?_⟩
    (by simp [T', hdepth])
  let e : Fin (Fintype.card α) ≃ α :=
    Fin.revPerm.trans ((finCongr hcard_od.symm).trans (e'.trans OrderDual.ofDual))
  have he : @Equiv.IsLinearExtension _ _ _ P.toLE e := fun _ _ hab ↦
    Fin.rev_le_rev.mp (Fin.le_def.mpr (Fin.le_def.mp (he' hab)))
  have hlt_eq : (fun x y : α ↦ decide (e'.symm (OrderDual.toDual y) <
      e'.symm (OrderDual.toDual x))) = fun x y ↦ decide (e.symm x < e.symm y) := by
    funext x y; refine decide_eq_decide.mpr ?_
    change e'.symm (OrderDual.toDual y) < e'.symm (OrderDual.toDual x) ↔
      Fin.revPerm (finCongr hcard_od (e'.symm (OrderDual.toDual x))) <
        Fin.revPerm (finCongr hcard_od (e'.symm (OrderDual.toDual y)))
    rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]; exact Iff.rfl
  simp only [T', ComparisonTree.eval_map, ComparisonTree.eval_flip, hlt_eq, hsel.2 e he, e,
    Equiv.trans_apply, OrderDual.toDual_ofDual]
  congr 1; ext; simp only [finCongr_apply, Fin.val_cast, Fin.revPerm_apply, Fin.val_rev]; omega

/-- **Order-dual symmetry**: $V_i(P) = V_{|\alpha| + 1 - i}(P^{\mathrm{op}})$. -/
theorem posetSelectionComplexity_orderDual (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    posetSelectionComplexity P i =
      posetSelectionComplexity (@OrderDual.instPartialOrder α P) (Fintype.card α + 1 - i) := by
  refine le_antisymm ?_ (posetSelectionComplexity_orderDual_le P hi1 hi2)
  have h1 := posetSelectionComplexity_orderDual_le (@OrderDual.instPartialOrder α P)
    (i := Fintype.card α + 1 - i) (by omega)
    (by change Fintype.card α + 1 - i ≤ Fintype.card α; omega)
  rwa [show Fintype.card αᵒᵈ + 1 - (Fintype.card α + 1 - i) = i by
    change Fintype.card α + 1 - (Fintype.card α + 1 - i) = i; omega] at h1
end PosetLemmas

/-- On any finite linear order, $V_i(P) = 0$. -/
@[simp] theorem posetSelectionComplexity_of_linearOrder {α : Type u} [LinearOrder α] [Fintype α]
    (i : ℕ) : posetSelectionComplexity (inferInstance : PartialOrder α) i = 0 := by
  by_cases hi : 1 ≤ i ∧ i ≤ Fintype.card α
  · let iso := Fintype.orderIsoFinOfCardEq α rfl
    refine Nat.eq_zero_of_le_zero (posetSelectionComplexity_le_of_depth_le
      (T := .leaf (iso ⟨i - 1, by omega⟩)) ⟨hi, fun e he ↦ ?_⟩ le_rfl)
    simp [(Equiv.isLinearExtension_iff_eq_orderIsoFinOfCardEq e).mp he, iso]
  · rw [posetSelectionComplexity_def, show {d : ℕ | ∃ T : ComparisonTree α,
        T.SelectsRank (inferInstance : PartialOrder α) i ∧ T.depth ≤ d} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hT, _⟩ ↦ hi hT.1]
    exact Nat.sInf_empty

/-- **Rank symmetry of unstructured selection**: $V_i(n) = V_{n + 1 - i}(n)$ for $1 \le i \le n$. -/
theorem selectionComplexity_symm {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    selectionComplexity n i = selectionComplexity n (n + 1 - i) := by
  rw [selectionComplexity_def, posetSelectionComplexity_orderDual _ hi1 (by simpa using hi2),
    Fintype.card_fin]
  refine posetSelectionComplexity_eq_selectionComplexity_of_card_eq
    (@OrderDual.instPartialOrder (Fin n) (discretePartialOrder (Fin n))) ?_
    (Fintype.card_fin n) (n + 1 - i)
  exact fun _ _ _ _ hne hle ↦
    hne (congr_arg OrderDual.toDual ((discretePartialOrder_le_iff.mp hle).symm))

private inductive Tour (α : Type u) : Type u where
  | leaf (x : α) : Tour α | branch (winSub loseSub : Tour α) : Tour α

section TourHelpers
variable {α : Type u} {β : Type*} [LinearOrder β]
private def Tour.winner : Tour α → α | .leaf x => x | .branch w _ => w.winner

private def Tour.height : Tour α → ℕ | .leaf _ => 0 | .branch w l => 1 + max w.height l.height

private def Tour.leaves : Tour α → List α | .leaf x => [x] | .branch w l => w.leaves ++ l.leaves

private def Tour.spineLosers : Tour α → List α
  | .leaf _ => [] | .branch w l => l.winner :: w.spineLosers

private def Tour.Valid (f : α → β) : Tour α → Prop
  | .leaf _ => True | .branch w l => w.Valid f ∧ l.Valid f ∧ f w.winner ≤ f l.winner

private lemma Tour.winner_mem_and_le {f : α → β} {t : Tour α} (hv : t.Valid f) :
    t.winner ∈ t.leaves ∧ ∀ z ∈ t.leaves, f t.winner ≤ f z := by
  induction t with
  | leaf _ => simp [Tour.winner, Tour.leaves]
  | branch w l ihw ihl =>
    obtain ⟨hw, hl, hwl⟩ := hv; obtain ⟨hmw, hlew⟩ := ihw hw; obtain ⟨_, hlel⟩ := ihl hl
    exact ⟨List.mem_append_left _ hmw, fun z hz ↦
      (List.mem_append.mp hz).elim (hlew z) fun h ↦ hwl.trans (hlel z h)⟩

private lemma Tour.length_spineLosers_le (t : Tour α) : t.spineLosers.length ≤ t.height := by
  induction t with
  | leaf _ => simp [Tour.spineLosers, Tour.height]
  | branch _ _ _ _ => simp only [Tour.spineLosers, List.length_cons, Tour.height]; omega

private lemma Tour.spineLosers_spec {f : α → β} {t : Tour α} (hv : t.Valid f)
    (hnodup : t.leaves.Nodup) : (∀ u ∈ t.spineLosers, u ∈ t.leaves ∧ u ≠ t.winner) ∧
      ∀ z ∈ t.leaves, z ≠ t.winner → ∃ u ∈ t.spineLosers, f u ≤ f z := by
  induction t with
  | leaf _ => simp [Tour.spineLosers, Tour.leaves, Tour.winner]
  | branch w l ihw _ =>
    obtain ⟨hnw, _, hdisj⟩ := List.nodup_append.mp hnodup; obtain ⟨hw, hl, _⟩ := hv
    obtain ⟨hmw, _⟩ := w.winner_mem_and_le hw; obtain ⟨hml, hlel⟩ := l.winner_mem_and_le hl
    obtain ⟨hsub_w, hex_w⟩ := ihw hw hnw
    exact ⟨fun u hu ↦ (List.mem_cons.mp hu).elim
      (fun h ↦ h ▸ ⟨List.mem_append_right _ hml, fun heq ↦ hdisj _ hmw _ hml heq.symm⟩)
      (fun hu ↦ ⟨List.mem_append_left _ (hsub_w u hu).1, (hsub_w u hu).2⟩),
      fun z hz hzne ↦ (List.mem_append.mp hz).elim
        (fun hz ↦ let ⟨u, hu, hfu⟩ := hex_w z hz hzne; ⟨u, List.mem_cons_of_mem _ hu, hfu⟩)
        fun hz ↦ ⟨l.winner, List.mem_cons_self, hlel z hz⟩⟩

private def RunsTo (f : α → β) (ans : α) (B : ℕ) (T : ComparisonTree α) : Prop :=
  T.eval (fun x y ↦ decide (f x < f y)) = ans ∧ T.pathCost (fun x y ↦ decide (f x < f y)) ≤ B

private lemma RunsTo.mono {f : α → β} {ans : α} {B₁ B₂ : ℕ} {T : ComparisonTree α}
    (h : RunsTo f ans B₁ T) (hB : B₁ ≤ B₂) : RunsTo f ans B₂ T := ⟨h.1, h.2.trans hB⟩

private def combineTour (l r : Tour α) (cont : Tour α → ComparisonTree α) : ComparisonTree α :=
  .node l.winner r.winner (cont (.branch l r)) (cont (.branch r l))

private lemma combineTour_spec (f : α → β) (l r : Tour α) (cont : Tour α → ComparisonTree α)
    {ans : α} {B : ℕ} (hl : l.Valid f) (hr : r.Valid f)
    (hcont : ∀ t, t.Valid f → t.height = 1 + max l.height r.height →
      List.Perm t.leaves (l.leaves ++ r.leaves) → RunsTo f ans B (cont t)) :
    RunsTo f ans (1 + B) (combineTour l r cont) := by
  by_cases h : f l.winner < f r.winner
  · obtain ⟨hev, hc⟩ := hcont (.branch l r) ⟨hl, hr, h.le⟩ rfl .rfl
    exact ⟨by rw [combineTour, ComparisonTree.eval_node, decide_eq_true h]; exact hev,
      by rw [combineTour, ComparisonTree.pathCost_node, decide_eq_true h]; dsimp; omega⟩
  · obtain ⟨hev, hc⟩ := hcont (.branch r l) ⟨hr, hl, le_of_not_gt h⟩
      (by simp [Tour.height, Nat.max_comm]) List.perm_append_comm
    exact ⟨by rw [combineTour, ComparisonTree.eval_node, decide_eq_false h]; exact hev,
      by rw [combineTour, ComparisonTree.pathCost_node, decide_eq_false h]; dsimp; omega⟩

private def initTour (fb : α) : ℕ → List α → (Tour α → ComparisonTree α) → ComparisonTree α
  | 0, xs, cont => cont (.leaf (xs.headD fb))
  | r + 1, xs, cont =>
    if xs.length ≤ 1 then cont (.leaf (xs.headD fb))
    else initTour fb r (xs.take (xs.length / 2)) fun tl ↦
      initTour fb r (xs.drop (xs.length / 2)) fun tr ↦ combineTour tl tr cont

private lemma initTour_spec (f : α → β) (fb : α) :
    ∀ (r : ℕ) (xs : List α) (cont : Tour α → ComparisonTree α) {ans : α} {B : ℕ},
      1 ≤ xs.length → xs.length ≤ 2 ^ r →
      (∀ t₀, t₀.Valid f → t₀.height ≤ r → List.Perm t₀.leaves xs → RunsTo f ans B (cont t₀)) →
      RunsTo f ans ((xs.length - 1) + B) (initTour fb r xs cont)
  | 0, xs, cont, _, _, h1, h2, hcont => by
    match xs with
    | [] => simp at h1 | [x] => simpa [initTour] using hcont (.leaf x) True.intro le_rfl .rfl
    | _ :: _ :: _ => simp at h2
  | r + 1, xs, cont, _, _, h1, h2, hcont => by
    rw [initTour]; split_ifs with hle1
    · match xs with
      | [] => simp at h1 | [x] => simpa using hcont (.leaf x) True.intro (Nat.zero_le _) .rfl
      | _ :: _ :: _ => simp at hle1
    · have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
      have htk : (xs.take (xs.length / 2)).length = xs.length / 2 := by simp; omega
      have hdp : (xs.drop (xs.length / 2)).length = xs.length - xs.length / 2 := List.length_drop
      exact (initTour_spec f fb r _ _ (by omega) (by omega) fun tl hvl hhl hpl ↦
        initTour_spec f fb r _ _ (by omega) (by omega) fun tr hvr hhr hpr ↦
          combineTour_spec f tl tr cont hvl hvr fun t₀ hv₀ hh₀ hp₀ ↦
            hcont t₀ hv₀ (by omega)
              (hp₀.trans ((hpl.append hpr).trans (by rw [List.take_append_drop])))).mono
        (by rw [htk, hdp]; omega)

private def replaceWinner (z : α) : Tour α → (Tour α → ComparisonTree α) → ComparisonTree α
  | .leaf _, cont => cont (.leaf z)
  | .branch w l, cont => replaceWinner z w fun w' ↦ combineTour w' l cont

private lemma replaceWinner_spec (f : α → β) (z : α) :
    ∀ (t : Tour α) (cont : Tour α → ComparisonTree α) {ans : α} {B : ℕ}, t.Valid f →
      (∀ t', t'.Valid f → t'.height ≤ t.height → List.Perm (t.winner :: t'.leaves) (z :: t.leaves) →
        RunsTo f ans B (cont t')) →
      RunsTo f ans (t.height + B) (replaceWinner z t cont)
  | .leaf x, cont, _, _, _, hcont => by
    simpa [replaceWinner, Tour.height] using
      hcont (.leaf z) True.intro le_rfl (List.Perm.swap z x [])
  | .branch w l, cont, _, _, ⟨hw, hl, _⟩, hcont =>
    (replaceWinner_spec f z w _ hw fun w' hw' hhw' hperm ↦
      combineTour_spec f w' l cont hw' hl fun t' ht' hht' hlt' ↦
        hcont t' ht' (by simp only [Tour.height, hht']; omega)
          ((List.Perm.cons _ hlt').trans (hperm.append_right l.leaves))).mono
      (by simp only [Tour.height]; omega)

private def streamReplace : List α → Tour α → (Tour α → ComparisonTree α) → ComparisonTree α
  | [], t, cont => cont t | z :: zs, t, cont => replaceWinner z t fun t' ↦ streamReplace zs t' cont
end TourHelpers

/-- Minimum selection ($i = 1$) on any nonempty finite poset takes $\le |\alpha| - 1$ queries. -/
theorem posetSelectionComplexity_one_le {α : Type u} [Fintype α] (P : PartialOrder α)
    (hpos : 1 ≤ Fintype.card α) : posetSelectionComplexity P 1 ≤ Fintype.card α - 1 := by
  classical
  let xs := (Finset.univ : Finset α).toList
  have hlen : xs.length = Fintype.card α := Finset.length_toList _
  let fb : α := Classical.choice (Fintype.card_pos_iff.mp hpos)
  rw [posetSelectionComplexity_le_iff_hasWorstCostLe le_rfl hpos]
  have hrun (e : Fin (Fintype.card α) ≃ α) : RunsTo e.symm (e ⟨0, hpos⟩) (Fintype.card α - 1)
      (initTour fb (Nat.clog 2 xs.length) xs fun t ↦ .leaf t.winner) := by
    refine (initTour_spec e.symm fb _ xs _ (B := 0) (by omega)
      ((Nat.clog_le_iff_le_pow (by omega)).mp le_rfl) fun t hv _ hp ↦ ⟨?_, le_rfl⟩).mono (by omega)
    have hle := (t.winner_mem_and_le hv).2 (e ⟨0, hpos⟩)
      (hp.symm.subset (Finset.mem_toList.mpr (Finset.mem_univ _)))
    simp only [ComparisonTree.eval_leaf]; simp only [Equiv.symm_apply_apply] at hle
    exact (e.eq_symm_apply.mp
      (Fin.ext (Nat.le_zero.mp (Fin.le_def.mp hle)) : _ = ⟨0, hpos⟩).symm).symm
  exact ⟨_, ⟨⟨le_rfl, hpos⟩, fun e _ ↦ (hrun e).1⟩, fun e _ ↦ (hrun e).2⟩

/-- **Exact minimum selection complexity**: for every $n \ge 1$, $V_1(n) = n - 1$. -/
theorem selectionComplexity_one {n : ℕ} (hn : 1 ≤ n) : selectionComplexity n 1 = n - 1 := by
  refine le_antisymm (by simpa [selectionComplexity_def] using
    posetSelectionComplexity_one_le (discretePartialOrder (Fin n)) (by simpa using hn)) ?_
  rw [selectionComplexity_def, le_posetSelectionComplexity_iff le_rfl (by simpa using hn)]
  intro T hsel; let lt₀ : Fin n → Fin n → Bool := fun x y ↦ decide (x < y)
  suffices hcost : n - 1 ≤ T.pathCost lt₀ from hcost.trans (T.pathCost_le_depth lt₀)
  by_contra! hlt_cost
  let e₀ : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have hev₀ : T.eval lt₀ = ⟨0, by omega⟩ := by
    simpa [lt₀, e₀] using hsel.eval_eq e₀ (isLinearExtension_discretePartialOrder e₀)
  let path := T.pathComparisons lt₀
  have hplen : path.length < n - 1 := by rwa [ComparisonTree.length_pathComparisons]
  let losers : Finset (Fin n) := insert ⟨0, by omega⟩ (path.map fun p ↦ max p.1 p.2).toFinset
  have hcard_lt : losers.card < (Finset.univ : Finset (Fin n)).card := by
    have h1 : losers.card ≤ (path.map fun p ↦ max p.1 p.2).toFinset.card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (path.map fun p ↦ max p.1 p.2).toFinset.card ≤ path.length :=
      (List.toFinset_card_le _).trans (by simp)
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hk0 : k ≠ ⟨0, by omega⟩ := fun h ↦ hk_not (by simp [losers, h])
  have hk_max : ∀ p ∈ path, max p.1 p.2 ≠ k := fun p hp hmax ↦
    hk_not (Finset.mem_insert.mpr (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, hmax⟩))))
  let score : Fin n → ℕ := fun z ↦ if z = k then 0 else (z : ℕ) + 1
  have hscore_inj : Function.Injective score := fun a b hab ↦ by
    by_cases ha : a = k <;> by_cases hb : b = k <;> simp only [score, ha, hb, ↓reduceIte] at hab
    exacts [ha.trans hb.symm, by omega, by omega, Fin.ext (by omega)]
  have hscore_iff : ∀ p ∈ path, score p.1 < score p.2 ↔ p.1 < p.2 := fun ⟨x, y⟩ hp ↦ by
    have hne_max := hk_max (x, y) hp
    by_cases hxk : x = k
    · subst hxk; have hyk : y ≠ x := fun h ↦ hne_max (by simp [h])
      simp [score, hyk, lt_of_not_ge fun hyx ↦ hne_max (max_eq_left hyx)]
    · by_cases hyk : y = k
      · subst hyk; have hyx := lt_of_not_ge fun hxy ↦ hne_max (max_eq_right hxy)
        simp [score, hxk, not_lt_of_gt hyx]
      · simp only [score, hxk, hyk, ↓reduceIte]; rw [Fin.lt_def]; omega
  let L₁ : LinearOrder (Fin n) := LinearOrder.lift' score hscore_inj
  let lt₁ : Fin n → Fin n → Bool := fun a b ↦ @decide (L₁.lt a b) (L₁.toDecidableLT a b)
  have hev₁ : T.eval lt₁ = ⟨0, by omega⟩ := (ComparisonTree.eval_eq_of_eq_on_pathComparisons T
    fun p hp ↦ @decide_eq_decide _ _ (L₁.toDecidableLT p.1 p.2) _ |>.mpr (hscore_iff p hp)).trans
      hev₀
  have hcard₁ := @((ComparisonTree.selectsRank_iff_forall_linearOrder
    (discretePartialOrder (Fin n)) 1 T).mp hsel).2 L₁ fun x _ hxy ↦ by subst hxy; exact L₁.le_refl x
  change (@Finset.filter (Fin n) (L₁.lt · (T.eval lt₁)) (L₁.toDecidableLT · _)
    Finset.univ).card = 0 at hcard₁
  rw [hev₁, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard₁
  exact hcard₁ (Finset.mem_univ k) (by change score k < score _; simp [score, hk0.symm])

/-- **Exact maximum selection complexity**: for every $n \ge 1$, $V_n(n) = n - 1$. -/
theorem selectionComplexity_self {n : ℕ} (hn : 1 ≤ n) : selectionComplexity n n = n - 1 := by
  rw [selectionComplexity_symm hn le_rfl, Nat.add_sub_cancel_left, selectionComplexity_one hn]

private lemma winner_lt_of_card_leaves {n m k i : ℕ} (hm : m = n) (hk : k = n + 2 - i)
    (hi2 : i ≤ n) (f : Fin n ≃ Fin m) {t : Tour (Fin n)} (hv : t.Valid f)
    (hnodup : t.leaves.Nodup) (hlen : t.leaves.length = k) : (f t.winner : ℕ) < i - 1 := by
  obtain ⟨_, hle⟩ := t.winner_mem_and_le hv
  have hsub : t.leaves.toFinset ⊆ Finset.univ.filter (fun x ↦ f t.winner ≤ f x) :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle x (List.mem_toFinset.mp hx)⟩
  have h1 : t.leaves.toFinset.card = k := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  have h2 := (Finset.card_le_card hsub).trans_eq (card_filter_ge_equiv_fin f (f t.winner)); omega

private lemma streamReplace_spec {n m k i L : ℕ} (hm : m = n) (hk : k = n + 2 - i) (hi2 : i ≤ n)
    (f : Fin n ≃ Fin m) :
    ∀ (zs : List (Fin n)) (t : Tour (Fin n)) (cont : Tour (Fin n) → ComparisonTree (Fin n))
      {ans : Fin n} {B : ℕ},
      t.Valid f → t.height ≤ L → t.leaves.length = k → (t.leaves ++ zs).Nodup →
      (∀ x : Fin n, i - 1 ≤ (f x : ℕ) → x ∈ t.leaves ++ zs) →
      (∀ t_f, t_f.Valid f → t_f.height ≤ L → t_f.leaves.length = k → t_f.leaves.Nodup →
        (∀ x : Fin n, i - 1 ≤ (f x : ℕ) → x ∈ t_f.leaves) → RunsTo f ans B (cont t_f)) →
      RunsTo f ans (zs.length * L + B) (streamReplace zs t cont)
  | [], t, cont, _, _, hv, hh, hlen, hnd, hmem, hcont => by
    simpa [streamReplace] using hcont t hv hh hlen (by simpa using hnd) (by simpa using hmem)
  | z :: zs, t, cont, _, _, hv, hh, hlen, hnd, hmem, hcont => by
    have hw_lt := winner_lt_of_card_leaves hm hk hi2 f hv (List.nodup_append.mp hnd).1 hlen
    exact (replaceWinner_spec f z t _ hv fun t' hv' hh' hperm ↦ by
      have hlen' : t'.leaves.length = k := by
        have := hperm.length_eq; simp only [List.length_cons, hlen] at this; omega
      have hp : List.Perm (t.winner :: (t'.leaves ++ zs)) (t.leaves ++ z :: zs) :=
        (hperm.append_right zs).trans List.perm_middle.symm
      exact streamReplace_spec hm hk hi2 f zs t' cont hv' (hh'.trans hh) hlen'
        (List.nodup_cons.mp (hp.nodup_iff.mpr hnd)).2
        (fun x hx ↦ (List.mem_cons.mp (hp.mem_iff.mpr (hmem x hx))).resolve_left
          fun heq ↦ by rw [heq] at hx; omega) hcont).mono (by simp [Nat.succ_mul]; omega)

/-- **Hadian--Sobel upper bound** (A. Hadian and M. Sobel, 1969): for all $1 \le i \le n$,
$V_i(n) \le n - i + (i - 1)\lceil \log_2(n + 2 - i) \rceil$. -/
theorem selectionComplexity_le_hadianSobel {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    selectionComplexity n i ≤ n - i + (i - 1) * Nat.clog 2 (n + 2 - i) := by
  by_cases hi_one : i = 1
  · subst hi_one; simp [selectionComplexity_one (hi1.trans hi2)]
  have hm : Fintype.card (Fin n) = n := Fintype.card_fin n
  let k : ℕ := n + 2 - i; have hk2 : 2 ≤ k := by omega
  let L : ℕ := Nat.clog 2 k; have hL1 : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
  have hk_pow : k ≤ 2 ^ L := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
  let allFin := List.finRange n; let fb : Fin n := ⟨0, by omega⟩
  let extract (t_f : Tour (Fin n)) : ComparisonTree (Fin n) :=
    initTour fb (Nat.clog 2 t_f.spineLosers.length) t_f.spineLosers fun t ↦ .leaf t.winner
  let hsTree := initTour fb L (allFin.take k) fun t₀ ↦ streamReplace (allFin.drop k) t₀ extract
  rw [selectionComplexity_def, posetSelectionComplexity_le_iff_hasWorstCostLe hi1 (by omega)]
  suffices hmain : ∀ e : Fin (Fintype.card (Fin n)) ≃ Fin n,
      RunsTo e.symm (e ⟨i - 1, by omega⟩) (n - i + (i - 1) * L) hsTree from
    ⟨hsTree, ⟨⟨hi1, by omega⟩, fun e _ ↦ (hmain e).1⟩, fun e _ ↦ (hmain e).2⟩
  intro e; let f := e.symm; set ans : Fin n := e ⟨i - 1, by omega⟩
  have hans_f : (f ans : ℕ) = i - 1 := by simp [f, ans]
  have hinit_len : (allFin.take k).length = k := by simp [allFin]; omega
  have hstream_len : (allFin.drop k).length = i - 2 := by simp [allFin]; omega
  refine (initTour_spec f fb L (allFin.take k) _ (ans := ans)
    (B := (allFin.drop k).length * L + (L - 1)) (by omega) (by omega) fun t₀ hv₀ hh₀ hl₀ ↦ ?_).mono
    (by rw [hinit_len, hstream_len, show i - 1 = (i - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega)
  have hperm₀ : List.Perm (t₀.leaves ++ allFin.drop k) allFin :=
    (hl₀.append_right _).trans (by rw [List.take_append_drop])
  exact streamReplace_spec hm rfl hi2 f (allFin.drop k) t₀ extract hv₀ hh₀
    (hl₀.length_eq.trans hinit_len) (hperm₀.nodup_iff.mpr (List.nodup_finRange n))
    (fun x _ ↦ hperm₀.mem_iff.mpr (List.mem_finRange x)) fun t_f hv_f hh_f hlen_f hnd_f hmem_f ↦ by
      let S : Finset (Fin n) := Finset.univ.filter fun x ↦ f ans ≤ f x
      have hw_lt := winner_lt_of_card_leaves hm rfl hi2 f hv_f hnd_f hlen_f
      obtain ⟨hw_mem, _⟩ := t_f.winner_mem_and_le hv_f
      have hw_not : t_f.winner ∉ S := fun h ↦ by
        have : (f ans : ℕ) ≤ (f t_f.winner : ℕ) := (Finset.mem_filter.mp h).2; omega
      have hsub : insert t_f.winner S ⊆ t_f.leaves.toFinset := fun x hx ↦ List.mem_toFinset.mpr <|
        (Finset.mem_insert.mp hx).elim (· ▸ hw_mem) fun hS ↦
          hmem_f x (by have : (f ans : ℕ) ≤ (f x : ℕ) := (Finset.mem_filter.mp hS).2; omega)
      have hS_eq : insert t_f.winner S = t_f.leaves.toFinset :=
        Finset.eq_of_subset_of_card_le hsub <| by
          rw [List.toFinset_card_of_nodup hnd_f, hlen_f, Finset.card_insert_of_notMem hw_not,
            card_filter_ge_equiv_fin f (f ans)]; omega
      obtain ⟨hsp_sub, hsp_ex⟩ := t_f.spineLosers_spec hv_f hnd_f
      obtain ⟨u₀, hu₀_mem, hfu₀⟩ :=
        hsp_ex ans (hmem_f ans (by omega)) fun h ↦ by rw [h] at hans_f; omega
      have hsp_pos : 1 ≤ t_f.spineLosers.length := by
        cases h : t_f.spineLosers with | nil => simp [h] at hu₀_mem | cons _ _ => simp
      refine (initTour_spec f fb _ t_f.spineLosers _ (B := 0) hsp_pos
        ((Nat.clog_le_iff_le_pow (by omega)).mp le_rfl) fun tm hvm _ hpm ↦ ⟨?_, le_rfl⟩).mono
        (by have := t_f.length_spineLosers_le; omega)
      obtain ⟨hmw_m, hlew_m⟩ := tm.winner_mem_and_le hvm; have hm_sp := hpm.subset hmw_m
      have hm_ins : _ ∈ insert t_f.winner S := hS_eq ▸ List.mem_toFinset.mpr (hsp_sub _ hm_sp).1
      exact f.injective (le_antisymm ((hlew_m u₀ (hpm.symm.subset hu₀_mem)).trans hfu₀)
        (Finset.mem_filter.mp ((Finset.mem_insert.mp hm_ins).resolve_left (hsp_sub _ hm_sp).2)).2)
end Order
