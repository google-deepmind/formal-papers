module

public import PaperLib.Combinatorics.RecursiveTree.Grafting
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

/-!
# Tubes, Canonical Tube Roots, and Induced Ordered Subtrees

Extends distinct-label rooted ordered trees `OrderedTree α` with induced directed-edge finsets
(`OrderedTree.inducedEdgeFinset`), connected vertex subsets (`OrderedTree.IsTube`), canonical tube
roots (`OrderedTree.tubeRoot`), and induced rooted ordered subtrees (`OrderedTree.inducedSubtree`).

Proves the equivalence between the induced-edge-count definition of a tube (`|E(t|_U)| = |U| - 1`)
and the unique-root reachability characterization (`OrderedTree.isTube_iff_exists_unique_root`),
uniqueness and parent-closure properties of `OrderedTree.tubeRoot`, and the structural properties
of `t.inducedSubtree U` (distinct labels, vertex set `U`, edge set `t.inducedEdgeFinset U`, root
label `t.tubeRoot U`, compatibility of `tubeRoot`, and equivalence of subtubes). All results are
proved under standard Lean axioms.

## Main declarations

- `OrderedTree.inducedEdgeFinset`, `OrderedTree.IsTube`, `OrderedTree.isTube_def`,
  `OrderedTree.instDecidableIsTube`: induced directed edges and connected vertex subsets (tubes).
- `OrderedTree.isTube_iff_exists_unique_root`, `OrderedTree.tubeRoot`, `OrderedTree.tubeRoot_def`,
  `OrderedTree.tubeRoot_mem`, `OrderedTree.tubeRoot_notMem_parent`,
  `OrderedTree.eq_tubeRoot_of_notMem_parent`, `OrderedTree.reflTransGen_tubeRoot`,
  `OrderedTree.parent_mem_of_isTube_of_ne_tubeRoot`: unique-root reachability characterization and
  canonical tube-root API.
- `OrderedTree.inducedSubtree`, `OrderedTree.isDistinctLabels_inducedSubtree`,
  `OrderedTree.vertexFinset_inducedSubtree`, `OrderedTree.edgeFinset_inducedSubtree`,
  `OrderedTree.label_inducedSubtree`, `OrderedTree.tubeRoot_inducedSubtree`,
  `OrderedTree.isTube_inducedSubtree_iff`: induced ordered subtree `T|_U` and subtube transfer.

## References

* Michael Borinsky, Gerald V. Dunne, Karen Yeats, *Tree-tubings and the combinatorics of
  resurgent Dyson-Schwinger equations*, arXiv:2408.15883 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace OrderedTree

section Tubes

variable {α : Type*} [DecidableEq α]

/-- Directed child-to-parent edges of `t` with both endpoints in `U`. -/
def inducedEdgeFinset (t : OrderedTree α) (U : Finset α) : Finset (α × α) :=
  t.edgeFinset.filter fun e ↦ e.1 ∈ U ∧ e.2 ∈ U

/-- Definitional characterization of `OrderedTree.inducedEdgeFinset`. -/
theorem inducedEdgeFinset_def (t : OrderedTree α) (U : Finset α) :
    t.inducedEdgeFinset U = t.edgeFinset.filter fun e ↦ e.1 ∈ U ∧ e.2 ∈ U := by rfl

@[simp, grind =]
theorem mem_inducedEdgeFinset_iff {t : OrderedTree α} {U : Finset α} {e : α × α} :
    e ∈ t.inducedEdgeFinset U ↔ e ∈ t.edgeFinset ∧ e.1 ∈ U ∧ e.2 ∈ U :=
  Finset.mem_filter

/-- A subset `U : Finset α` is a **tube** of `t` if it is nonempty, contained in `t.vertexFinset`,
and its induced directed-edge finset has cardinality `U.card - 1`. -/
def IsTube (t : OrderedTree α) (U : Finset α) : Prop :=
  U.Nonempty ∧ U ⊆ t.vertexFinset ∧ (t.inducedEdgeFinset U).card = U.card - 1

/-- Definitional characterization of `OrderedTree.IsTube`. -/
theorem isTube_def (t : OrderedTree α) (U : Finset α) :
    t.IsTube U ↔ U.Nonempty ∧ U ⊆ t.vertexFinset ∧ (t.inducedEdgeFinset U).card = U.card - 1 := by
  rfl

/-- Every tube of `t` is nonempty. -/
theorem IsTube.nonempty {t : OrderedTree α} {U : Finset α} (h : t.IsTube U) : U.Nonempty := h.1

/-- Every tube of `t` is contained in `t.vertexFinset`. -/
theorem IsTube.subset_vertexFinset {t : OrderedTree α} {U : Finset α} (h : t.IsTube U) :
    U ⊆ t.vertexFinset := h.2.1

/-- Every tube `U` of `t` induces `U.card - 1` directed edges. -/
theorem IsTube.card_inducedEdgeFinset {t : OrderedTree α} {U : Finset α} (h : t.IsTube U) :
    (t.inducedEdgeFinset U).card = U.card - 1 := h.2.2

/-- Computable decidability of `OrderedTree.IsTube`. -/
instance instDecidableIsTube (t : OrderedTree α) (U : Finset α) : Decidable (t.IsTube U) :=
  inferInstanceAs (Decidable
    (U.Nonempty ∧ U ⊆ t.vertexFinset ∧ (t.inducedEdgeFinset U).card = U.card - 1))

/-- The child endpoint of any directed edge in `t.edgeFinset` belongs to `t.vertexFinset`. -/
theorem fst_mem_vertexFinset_of_mem_edgeFinset {t : OrderedTree α} {e : α × α}
    (he : e ∈ t.edgeFinset) : e.1 ∈ t.vertexFinset := by
  induction t with
  | node r cs ih =>
    rw [edgeFinset_node, Finset.mem_biUnion] at he
    rcases he with ⟨c, hc, hce⟩
    have hc_mem := List.mem_toFinset.mp hc
    rcases Finset.mem_insert.mp hce with rfl | hec
    · exact mem_vertexFinset_iff.mpr (label_mem_preOrderLabels_of_mem_children hc_mem)
    · exact mem_vertexFinset_iff.mpr
        (mem_preOrderLabels_of_mem_children hc_mem (mem_vertexFinset_iff.mp (ih c hc_mem hec)))

/-- The parent endpoint of any directed edge in `t.edgeFinset` belongs to `t.vertexFinset`. -/
theorem snd_mem_vertexFinset_of_mem_edgeFinset {t : OrderedTree α} {e : α × α}
    (he : e ∈ t.edgeFinset) : e.2 ∈ t.vertexFinset := by
  induction t with
  | node r cs ih =>
    rw [edgeFinset_node, Finset.mem_biUnion] at he
    rcases he with ⟨c, hc, hce⟩
    have hc_mem := List.mem_toFinset.mp hc
    rcases Finset.mem_insert.mp hce with rfl | hec
    · exact label_mem_vertexFinset _
    · exact mem_vertexFinset_iff.mpr
        (mem_preOrderLabels_of_mem_children hc_mem (mem_vertexFinset_iff.mp (ih c hc_mem hec)))

/-- In a distinct-label tree `t`, the root `t.label` has no outgoing child-to-parent edge. -/
theorem fst_not_label_of_mem_edgeFinset {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {v : α} (he : (t.label, v) ∈ t.edgeFinset) : False := by
  induction t with
  | node r cs _ =>
    rw [label_node, edgeFinset_node, Finset.mem_biUnion] at he
    rcases he with ⟨c, hc, hce⟩
    have hc_mem := List.mem_toFinset.mp hc
    have hr := (isDistinctLabels_node_iff.mp ht).1 c hc_mem
    rcases Finset.mem_insert.mp hce with hEq | hec
    · exact hr ((Prod.mk.inj hEq).1 ▸ c.label_mem_preOrderLabels)
    · exact hr (mem_vertexFinset_iff.mp (fst_mem_vertexFinset_of_mem_edgeFinset hec))

/-- In a distinct-label tree `t`, first projection is injective on `t.edgeFinset` (every vertex has
at most one parent). -/
theorem fst_injOn_edgeFinset {t : OrderedTree α} (ht : t.IsDistinctLabels) :
    Set.InjOn Prod.fst (t.edgeFinset : Set (α × α)) := by
  induction t with
  | node r cs ih =>
    intro e₁ he₁ e₂ he₂ hfst
    rw [Finset.mem_coe, edgeFinset_node, Finset.mem_biUnion] at he₁ he₂
    rcases he₁ with ⟨c₁, hc₁, hce₁⟩
    rcases he₂ with ⟨c₂, hc₂, hce₂⟩
    have hc₁m := List.mem_toFinset.mp hc₁
    have hc₂m := List.mem_toFinset.mp hc₂
    have hdisj : c₁ ≠ c₂ → List.Disjoint c₁.preOrderLabels c₂.preOrderLabels := fun hne ↦
      (isDistinctLabels_node_iff.mp ht).2.2.forall hc₁m hc₂m hne
    have hf₁ : e₁.1 ∈ c₁.preOrderLabels := by
      rcases Finset.mem_insert.mp hce₁ with rfl | he₁'
      · exact c₁.label_mem_preOrderLabels
      · exact mem_vertexFinset_iff.mp (fst_mem_vertexFinset_of_mem_edgeFinset he₁')
    have hf₂ : e₂.1 ∈ c₂.preOrderLabels := by
      rcases Finset.mem_insert.mp hce₂ with rfl | he₂'
      · exact c₂.label_mem_preOrderLabels
      · exact mem_vertexFinset_iff.mp (fst_mem_vertexFinset_of_mem_edgeFinset he₂')
    have hc_eq : c₁ = c₂ := by
      by_contra hne
      exact hdisj hne hf₁ (hfst ▸ hf₂)
    subst hc_eq
    rcases Finset.mem_insert.mp hce₁ with rfl | he₁' <;>
      rcases Finset.mem_insert.mp hce₂ with rfl | he₂'
    · rfl
    · rcases e₂ with ⟨u₂, v₂⟩
      dsimp only at hfst
      subst hfst
      exact absurd he₂' (fun h ↦ fst_not_label_of_mem_edgeFinset (ht.of_mem_children hc₁m) h)
    · rcases e₁ with ⟨u₁, v₁⟩
      dsimp only at hfst
      subst hfst
      exact absurd he₁' (fun h ↦ fst_not_label_of_mem_edgeFinset (ht.of_mem_children hc₁m) h)
    · exact ih c₁ hc₁m (ht.of_mem_children hc₁m) he₁' he₂' hfst

private theorem transGen_ne_of_isDistinctLabels {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {x y : α} (hxy : Relation.TransGen (fun a b ↦ (a, b) ∈ t.edgeFinset) x y) : x ≠ y := by
  induction t generalizing x y with
  | node r cs ih =>
    have hnd := isDistinctLabels_node_iff.mp ht
    have hsplit : ∀ {u v : α},
        Relation.TransGen (fun a b ↦ (a, b) ∈ (node r cs).edgeFinset) u v →
        (∃ c ∈ cs, u ∈ c.vertexFinset ∧
          ((v ∈ c.vertexFinset ∧
              Relation.TransGen (fun a b ↦ (a, b) ∈ c.edgeFinset) u v) ∨ v = r)) := by
      intro u v huv
      induction huv with
      | @single v h =>
        rw [edgeFinset_node, Finset.mem_biUnion] at h
        rcases h with ⟨c, hc, hce⟩
        have hcm := List.mem_toFinset.mp hc
        rcases Finset.mem_insert.mp hce with hEq | hec
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨c, hcm, label_mem_vertexFinset c, Or.inr rfl⟩
        · exact ⟨c, hcm, fst_mem_vertexFinset_of_mem_edgeFinset hec,
            Or.inl ⟨snd_mem_vertexFinset_of_mem_edgeFinset hec, Relation.TransGen.single hec⟩⟩
      | @tail b d _ hbd ihbd =>
        rcases ihbd with ⟨c, hcm, hu, ⟨hb, htr⟩ | rfl⟩
        · rw [edgeFinset_node, Finset.mem_biUnion] at hbd
          rcases hbd with ⟨c', hc', hce'⟩
          have hc'm := List.mem_toFinset.mp hc'
          have hb_c' : b ∈ c'.preOrderLabels := by
            rcases Finset.mem_insert.mp hce' with hEq | hec'
            · exact (Prod.mk.inj hEq).1 ▸ c'.label_mem_preOrderLabels
            · exact mem_vertexFinset_iff.mp (fst_mem_vertexFinset_of_mem_edgeFinset hec')
          have hc_eq : c = c' := by
            by_contra hne
            exact hnd.2.2.forall hcm hc'm hne (mem_vertexFinset_iff.mp hb) hb_c'
          subst hc_eq
          rcases Finset.mem_insert.mp hce' with hEq | hec'
          · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
            exact ⟨c, hcm, hu, Or.inr rfl⟩
          · exact ⟨c, hcm, hu, Or.inl ⟨snd_mem_vertexFinset_of_mem_edgeFinset hec',
              htr.tail hec'⟩⟩
        · exfalso
          exact fst_not_label_of_mem_edgeFinset ht hbd
    rcases hsplit hxy with ⟨c, hcm, hu, ⟨_, htr⟩ | rfl⟩
    · exact ih c hcm (ht.of_mem_children hcm) htr
    · exact fun hEq ↦ hnd.1 c hcm (hEq ▸ mem_vertexFinset_iff.mp hu)

/-- No directed edge in a distinct-label tree is a self-loop. -/
theorem ne_of_mem_edgeFinset {t : OrderedTree α} (ht : t.IsDistinctLabels) {u v : α}
    (he : (u, v) ∈ t.edgeFinset) : u ≠ v :=
  transGen_ne_of_isDistinctLabels ht (.single he)

private theorem transGen_sub_root_uniq {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} :
    ∀ {u r₁ r₂ : α},
      (∀ p ∈ U, (r₁, p) ∉ t.edgeFinset) →
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ t.inducedEdgeFinset U) u r₁ →
      (∀ p ∈ U, (r₂, p) ∉ t.edgeFinset) →
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ t.inducedEdgeFinset U) u r₂ →
      r₁ = r₂ := by
  intro u r₁ r₂ hno₁ hreach₁ hno₂ hreach₂
  have hfunc : ∀ {x y₁ y₂ : α},
      (x, y₁) ∈ t.inducedEdgeFinset U → (x, y₂) ∈ t.inducedEdgeFinset U → y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂
    have he₁ := (mem_inducedEdgeFinset_iff.mp h₁).1
    have he₂ := (mem_inducedEdgeFinset_iff.mp h₂).1
    exact (Prod.mk.inj (fst_injOn_edgeFinset ht he₁ he₂ rfl)).2
  have hdet : ∀ {x z₁ z₂ : α},
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ t.inducedEdgeFinset U) x z₁ →
      (∀ p, (z₁, p) ∉ t.inducedEdgeFinset U) →
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ t.inducedEdgeFinset U) x z₂ →
      (∀ p, (z₂, p) ∉ t.inducedEdgeFinset U) →
      z₁ = z₂ := by
    intro x z₁ z₂ hx₁ hz₁ hx₂ hz₂
    induction hx₁ using Relation.ReflTransGen.head_induction_on with
    | refl =>
      cases hx₂ using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head _ c h _ => exact absurd h (hz₁ c)
    | @head a b hab _ ih =>
      cases hx₂ using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd hab (hz₂ b)
      | @head _ d hcd hdc =>
        have hbd : b = d := hfunc hab hcd
        subst hbd
        exact ih hdc
  refine hdet hreach₁ (fun p hp ↦ hno₁ p (mem_inducedEdgeFinset_iff.mp hp).2.2
    (mem_inducedEdgeFinset_iff.mp hp).1)
    hreach₂ (fun p hp ↦ hno₂ p (mem_inducedEdgeFinset_iff.mp hp).2.2
    (mem_inducedEdgeFinset_iff.mp hp).1)

private theorem card_inducedEdgeFinset_eq {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (U : Finset α) :
    (t.inducedEdgeFinset U).card =
      (U.filter fun u ↦ ∃ p ∈ U, (u, p) ∈ t.edgeFinset).card := by
  refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_)
    (fun u hu ↦ ?_)
  · rw [mem_inducedEdgeFinset_iff] at he
    exact Finset.mem_filter.mpr ⟨he.2.1, e.2, he.2.2, he.1⟩
  · exact fst_injOn_edgeFinset ht (Finset.mem_coe.mpr (mem_inducedEdgeFinset_iff.mp he₁).1)
      (Finset.mem_coe.mpr (mem_inducedEdgeFinset_iff.mp he₂).1) h
  · obtain ⟨huU, p, hpU, hup⟩ := Finset.mem_filter.mp hu
    exact ⟨(u, p), mem_inducedEdgeFinset_iff.mpr ⟨hup, huU, hpU⟩, rfl⟩

/-- Decomposition of `U.card` into induced directed edges and vertices with no parent in `U`. -/
theorem card_inducedEdgeFinset_add_card_roots {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (U : Finset α) :
    (t.inducedEdgeFinset U).card + (U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset).card =
      U.card := by
  rw [card_inducedEdgeFinset_eq ht U]
  have hpart := Finset.card_filter_add_card_filter_not (s := U)
    (p := fun u ↦ ∃ p ∈ U, (u, p) ∈ t.edgeFinset)
  simpa only [not_exists, not_and] using hpart

/-- Every nonempty vertex subset `U` in a distinct-label tree contains at least one vertex whose
parent does not lie in `U`. -/
theorem exists_no_parent_in_of_nonempty {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} (hUne : U.Nonempty) :
    ∃ r ∈ U, ∀ p ∈ U, (r, p) ∉ t.edgeFinset := by
  by_contra hno
  push Not at hno
  choose f hfU hfe using hno
  let seq : ℕ → α := fun k ↦ Nat.recOn k hUne.choose (fun _ x ↦ if hx : x ∈ U then f x hx else x)
  have hseqU : ∀ k, seq k ∈ U := by
    intro k
    induction k with
    | zero => exact hUne.choose_spec
    | succ k ih => simpa [seq, ih] using hfU (seq k) ih
  have hstep : ∀ k, (seq k, seq (k + 1)) ∈ t.edgeFinset := by
    intro k
    simpa [seq, hseqU k] using hfe (seq k) (hseqU k)
  have hreach : ∀ a b, a < b →
      Relation.TransGen (fun x y ↦ (x, y) ∈ t.edgeFinset) (seq a) (seq b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction d with
    | zero => exact Relation.TransGen.single (hstep a)
    | succ d ih =>
      have := hstep (a + d + 1)
      rw [show a + (d + 1) + 1 = a + d + 1 + 1 by omega]
      exact ih.tail this
  have hinj :
      ¬ Function.Injective (fun i : Fin (U.card + 1) ↦ (⟨seq i.val, hseqU i.val⟩ : U)) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  rw [Function.Injective] at hinj
  push Not at hinj
  obtain ⟨i, j, hij, hne⟩ := hinj
  have hval_eq : seq i.val = seq j.val := congrArg Subtype.val hij
  have hne' : i.val ≠ j.val := Fin.val_ne_of_ne hne
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact transGen_ne_of_isDistinctLabels ht (hreach i.val j.val hlt) hval_eq
  · exact transGen_ne_of_isDistinctLabels ht (hreach j.val i.val hlt) hval_eq.symm

private theorem reach_root_of_unique_no_parent {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} {r : α} (hrU : r ∈ U)
    (hrno : ∀ p ∈ U, (r, p) ∉ t.edgeFinset)
    (huniq : ∀ u ∈ U, (∀ p ∈ U, (u, p) ∉ t.edgeFinset) → u = r) :
    ∀ u ∈ U, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ t.inducedEdgeFinset U) u r := by
  intro u hu
  let next : {x : α // x ∈ U} → {x : α // x ∈ U} := fun x ↦
    if hx : ∃ p ∈ U, (x.val, p) ∈ t.edgeFinset then ⟨hx.choose, hx.choose_spec.1⟩ else x
  have hnext_r : next ⟨r, hrU⟩ = ⟨r, hrU⟩ := by
    have hnot : ¬ ∃ p ∈ U, (r, p) ∈ t.edgeFinset := by
      push Not; exact hrno
    simp only [next, hnot, ↓reduceDIte]
  have hnext_edge : ∀ x : {x : α // x ∈ U}, x.val ≠ r →
      (x.val, (next x).val) ∈ t.inducedEdgeFinset U := by
    intro x hne
    have hex : ∃ p ∈ U, (x.val, p) ∈ t.edgeFinset := by
      by_contra hno
      push Not at hno
      exact hne (huniq x.val x.property hno)
    simp only [next, hex, ↓reduceDIte]
    exact mem_inducedEdgeFinset_iff.mpr ⟨hex.choose_spec.2, x.property, hex.choose_spec.1⟩
  have hreach_iter : ∀ (k : ℕ) (x : {x : α // x ∈ U}),
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ t.inducedEdgeFinset U)
        x.val (next^[k] x).val := by
    intro k
    induction k with
    | zero => intro x; exact .refl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      by_cases heq : (next^[k] x).val = r
      · have hsub : next^[k] x = ⟨r, hrU⟩ := Subtype.ext heq
        rw [hsub, hnext_r]
        simpa [hsub] using ih x
      · exact (ih x).tail (hnext_edge _ heq)
  by_cases hreach : (next^[U.card] ⟨u, hu⟩).val = r
  · exact hreach ▸ hreach_iter U.card ⟨u, hu⟩
  · have hne_lt : ∀ k ≤ U.card, (next^[k] ⟨u, hu⟩).val ≠ r := by
      intro k hk heq
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      have hfix : ∀ m, (next^[k + m] ⟨u, hu⟩).val = r := by
        intro m
        induction m with
        | zero => simpa using heq
        | succ m ihm =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
          have hsub : next^[k + m] ⟨u, hu⟩ = ⟨r, hrU⟩ := Subtype.ext ihm
          rw [hsub, hnext_r]
      exact hreach (hd ▸ hfix d)
    have htrans : ∀ a b, a < b → b ≤ U.card →
        Relation.TransGen (fun x y ↦ (x, y) ∈ t.edgeFinset)
          (next^[a] ⟨u, hu⟩).val (next^[b] ⟨u, hu⟩).val := by
      intro a b hab hb
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
      clear hab
      induction d with
      | zero =>
        rw [Function.iterate_succ_apply']
        exact Relation.TransGen.single
          (mem_inducedEdgeFinset_iff.mp (hnext_edge _ (hne_lt a (by omega)))).1
      | succ d ih =>
        have h1 := ih (by omega)
        have hstep := (mem_inducedEdgeFinset_iff.mp
          (hnext_edge (next^[a + d + 1] ⟨u, hu⟩) (hne_lt (a + d + 1) (by omega)))).1
        rw [show a + (d + 1) + 1 = a + d + 1 + 1 by omega, Function.iterate_succ_apply']
        exact h1.tail hstep
    have hinj : ¬ Function.Injective (fun i : Fin (U.card + 1) ↦ next^[i.val] ⟨u, hu⟩) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard
      omega
    rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    have hval_eq : (next^[i.val] ⟨u, hu⟩).val = (next^[j.val] ⟨u, hu⟩).val :=
      congrArg Subtype.val hij
    have hne' : i.val ≠ j.val := Fin.val_ne_of_ne hne
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact absurd hval_eq
        (transGen_ne_of_isDistinctLabels ht (htrans i.val j.val hlt (Nat.lt_succ_iff.mp j.isLt)))
    · exact absurd hval_eq.symm
        (transGen_ne_of_isDistinctLabels ht (htrans j.val i.val hlt (Nat.lt_succ_iff.mp i.isLt)))

/-- **Unique-root / ancestor-reachability characterization of tubes**: on a distinct-label tree
`t`, `t.IsTube U` holds iff `U ⊆ t.vertexFinset` and there exists a unique vertex `r ∈ U` whose
parent in `t` does not lie in `U` and which is reachable from every `u ∈ U` via edges of
`t.inducedEdgeFinset U`. -/
theorem isTube_iff_exists_unique_root {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (U : Finset α) :
    t.IsTube U ↔
      U ⊆ t.vertexFinset ∧
        ∃! r : α, r ∈ U ∧ (∀ p ∈ U, (r, p) ∉ t.edgeFinset) ∧
          ∀ u ∈ U, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ t.inducedEdgeFinset U) u r := by
  constructor
  · rintro ⟨hUne, hUsub, hcard⟩
    refine ⟨hUsub, ?_⟩
    have hsum := card_inducedEdgeFinset_add_card_roots ht U
    have hpos : 1 ≤ U.card := Finset.Nonempty.card_pos hUne
    have hroots_card : (U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset).card = 1 := by
      omega
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hroots_card
    have hr_mem : r ∈ U.filter (fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset) := by
      rw [hr_eq]; exact Finset.mem_singleton_self r
    obtain ⟨hrU, hrno⟩ := Finset.mem_filter.mp hr_mem
    have huniq : ∀ u ∈ U, (∀ p ∈ U, (u, p) ∉ t.edgeFinset) → u = r := by
      intro u huU huno
      have hu_mem : u ∈ U.filter (fun v ↦ ∀ p ∈ U, (v, p) ∉ t.edgeFinset) :=
        Finset.mem_filter.mpr ⟨huU, huno⟩
      rw [hr_eq, Finset.mem_singleton] at hu_mem
      exact hu_mem
    refine ⟨r, ⟨hrU, hrno, reach_root_of_unique_no_parent ht hrU hrno huniq⟩, ?_⟩
    intro r' ⟨hr'U, hr'no, _⟩
    exact huniq r' hr'U hr'no
  · rintro ⟨hUsub, r, ⟨hrU, hrno, hreach⟩, _⟩
    have hUne : U.Nonempty := ⟨r, hrU⟩
    have hroots_eq : (U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset) = {r} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨huU, huno⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨hrU, hrno⟩⟩
      exact transGen_sub_root_uniq ht (u := u) huno .refl hrno (hreach u huU)
    have hsum := card_inducedEdgeFinset_add_card_roots ht U
    rw [hroots_eq, Finset.card_singleton] at hsum
    have hpos : 1 ≤ U.card := Finset.Nonempty.card_pos hUne
    exact ⟨hUne, hUsub, by omega⟩

/-- Canonical root of a subset `U` relative to `t`: the unique vertex of `U` with no parent in
`U` when such a unique vertex exists (in particular whenever `t.IsTube U` on a distinct-label
tree), defaulting to `t.label` otherwise. -/
noncomputable def tubeRoot (t : OrderedTree α) (U : Finset α) : α :=
  let roots := U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset
  if h : roots.card = 1 then (Finset.card_eq_one.mp h).choose else t.label

/-- Definitional characterization of `OrderedTree.tubeRoot`. -/
theorem tubeRoot_def (t : OrderedTree α) (U : Finset α) :
    t.tubeRoot U =
      let roots := U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset
      if h : roots.card = 1 then (Finset.card_eq_one.mp h).choose else t.label := by rfl

private theorem tubeRoot_eq_of_filter_eq_singleton {t : OrderedTree α} {U : Finset α} {r : α}
    (h : (U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset) = {r}) :
    t.tubeRoot U = r := by
  have hc : (U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset).card = 1 := by
    rw [h, Finset.card_singleton]
  have hr : t.tubeRoot U = (Finset.card_eq_one.mp hc).choose := by
    dsimp only [tubeRoot]
    split_ifs
    rfl
  rw [hr]
  have hspec : (U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset) =
      {(Finset.card_eq_one.mp hc).choose} := (Finset.card_eq_one.mp hc).choose_spec
  exact (Finset.singleton_injective (h.symm.trans hspec)).symm

/-- For any tube `U` of a distinct-label tree `t`, `t.tubeRoot U` belongs to `U`. -/
theorem tubeRoot_mem {t : OrderedTree α} (ht : t.IsDistinctLabels) {U : Finset α}
    (hU : t.IsTube U) : t.tubeRoot U ∈ U := by
  have hsum := card_inducedEdgeFinset_add_card_roots ht U
  have hpos := Finset.Nonempty.card_pos hU.1
  have hcard : (U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset).card = 1 := by
    have := hU.2.2; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  rw [tubeRoot_eq_of_filter_eq_singleton hr]
  have hmem : r ∈ U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset := by
    rw [hr]; exact Finset.mem_singleton_self r
  exact (Finset.mem_filter.mp hmem).1

/-- For any tube `U` of a distinct-label tree `t`, `t.tubeRoot U` has no parent inside `U`. -/
theorem tubeRoot_notMem_parent {t : OrderedTree α} (ht : t.IsDistinctLabels) {U : Finset α}
    (hU : t.IsTube U) : ∀ p ∈ U, (t.tubeRoot U, p) ∉ t.edgeFinset := by
  have hsum := card_inducedEdgeFinset_add_card_roots ht U
  have hpos := Finset.Nonempty.card_pos hU.1
  have hcard : (U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset).card = 1 := by
    have := hU.2.2; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  rw [tubeRoot_eq_of_filter_eq_singleton hr]
  have hmem : r ∈ U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset := by
    rw [hr]; exact Finset.mem_singleton_self r
  exact (Finset.mem_filter.mp hmem).2

/-- Characterization of `t.tubeRoot U`: any vertex `r ∈ U` with no parent in `U` equals
`t.tubeRoot U` when `t.IsTube U`. -/
theorem eq_tubeRoot_of_notMem_parent {t : OrderedTree α} (ht : t.IsDistinctLabels) {U : Finset α}
    (hU : t.IsTube U) {r : α} (hrU : r ∈ U) (hrno : ∀ p ∈ U, (r, p) ∉ t.edgeFinset) :
    r = t.tubeRoot U := by
  have hsum := card_inducedEdgeFinset_add_card_roots ht U
  have hpos := Finset.Nonempty.card_pos hU.1
  have hcard : (U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset).card = 1 := by
    have := hU.2.2; omega
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hcard
  rw [tubeRoot_eq_of_filter_eq_singleton hr₀]
  have hmem : r ∈ U.filter fun u ↦ ∀ p ∈ U, (u, p) ∉ t.edgeFinset :=
    Finset.mem_filter.mpr ⟨hrU, hrno⟩
  rw [hr₀, Finset.mem_singleton] at hmem
  exact hmem

/-- Every vertex `u ∈ U` reaches `t.tubeRoot U` along edges of `t.inducedEdgeFinset U`. -/
theorem reflTransGen_tubeRoot {t : OrderedTree α} (ht : t.IsDistinctLabels) {U : Finset α}
    (hU : t.IsTube U) {u : α} (hu : u ∈ U) :
    Relation.ReflTransGen (fun a b ↦ (a, b) ∈ t.inducedEdgeFinset U) u (t.tubeRoot U) := by
  obtain ⟨_, r, ⟨hrU, hrno, hreach⟩, _⟩ := (isTube_iff_exists_unique_root ht U).mp hU
  rw [← eq_tubeRoot_of_notMem_parent ht hU hrU hrno]
  exact hreach u hu

/-- The entire vertex set `t.vertexFinset` of a distinct-label tree is a tube. -/
theorem isTube_vertexFinset {t : OrderedTree α} (ht : t.IsDistinctLabels) :
    t.IsTube t.vertexFinset := by
  refine ⟨t.vertexFinset_nonempty, Finset.Subset.refl _, ?_⟩
  have hfilt : t.inducedEdgeFinset t.vertexFinset = t.edgeFinset := by
    ext e
    simp only [mem_inducedEdgeFinset_iff, and_iff_left_iff_imp]
    intro he
    exact ⟨fst_mem_vertexFinset_of_mem_edgeFinset he,
      snd_mem_vertexFinset_of_mem_edgeFinset he⟩
  rw [hfilt, card_edgeFinset_of_isDistinctLabels ht, card_vertexFinset_of_isDistinctLabels ht]

/-- For the full vertex set `t.vertexFinset`, `t.tubeRoot t.vertexFinset = t.label`. -/
@[simp, grind =]
theorem tubeRoot_vertexFinset {t : OrderedTree α} (ht : t.IsDistinctLabels) :
    t.tubeRoot t.vertexFinset = t.label := by
  symm
  exact eq_tubeRoot_of_notMem_parent ht (isTube_vertexFinset ht) t.label_mem_vertexFinset
    fun p _ hp ↦ fst_not_label_of_mem_edgeFinset ht hp

/-- Every singleton `{v}` with `v ∈ t.vertexFinset` is a tube of `t`. -/
theorem isTube_singleton {t : OrderedTree α} (ht : t.IsDistinctLabels) {v : α}
    (hv : v ∈ t.vertexFinset) : t.IsTube {v} := by
  refine ⟨Finset.singleton_nonempty v, Finset.singleton_subset_iff.mpr hv, ?_⟩
  have hfilt : t.inducedEdgeFinset {v} = ∅ := by
    ext ⟨a, b⟩
    simp only [mem_inducedEdgeFinset_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]
    rintro hab rfl rfl
    exact transGen_ne_of_isDistinctLabels ht (.single hab) rfl
  rw [hfilt, Finset.card_empty, Finset.card_singleton]

/-- For any vertex `v` in a distinct-label tree `t`, `t.tubeRoot {v} = v`. -/
@[simp, grind =]
theorem tubeRoot_singleton {t : OrderedTree α} (ht : t.IsDistinctLabels) (v : α) :
    t.tubeRoot {v} = v := by
  refine tubeRoot_eq_of_filter_eq_singleton ?_
  ext u
  simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
  rintro rfl p rfl h
  exact transGen_ne_of_isDistinctLabels ht (.single h) rfl

/-- If `U` is a tube of `t` and `(u, v) ∈ t.edgeFinset` with `u ∈ U` and `u ≠ t.tubeRoot U`,
then the parent `v` also belongs to `U`. -/
theorem parent_mem_of_isTube_of_ne_tubeRoot {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} (hU : t.IsTube U) {u v : α} (huU : u ∈ U) (hne : u ≠ t.tubeRoot U)
    (he : (u, v) ∈ t.edgeFinset) : v ∈ U := by
  have hex : ∃ p ∈ U, (u, p) ∈ t.edgeFinset := by
    by_contra hno
    push Not at hno
    exact hne (eq_tubeRoot_of_notMem_parent ht hU huU hno)
  obtain ⟨p, hpU, hup⟩ := hex
  have hpv : p = v := (Prod.mk.inj (fst_injOn_edgeFinset ht hup he rfl)).2
  exact hpv ▸ hpU

/-- If `U` is a tube of `t` and `t.label ∈ U`, then `t.tubeRoot U = t.label`. -/
theorem tubeRoot_eq_label_of_label_mem {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} (hU : t.IsTube U) (hlab : t.label ∈ U) :
    t.tubeRoot U = t.label :=
  (eq_tubeRoot_of_notMem_parent ht hU hlab fun _ _ h ↦ fst_not_label_of_mem_edgeFinset ht h).symm

/-- Every vertex `v ∈ t.vertexFinset` distinct from `t.label` has a parent in `t.edgeFinset`. -/
theorem exists_parent_of_mem_vertexFinset_ne {t : OrderedTree α} {v : α}
    (hv : v ∈ t.vertexFinset) (hne : v ≠ t.label) : ∃ p : α, (v, p) ∈ t.edgeFinset := by
  induction t with
  | node r cs ih =>
    rw [label_node] at hne
    rw [vertexFinset_node, Finset.mem_insert, Finset.mem_biUnion] at hv
    rcases hv with rfl | ⟨c, hc, hvc⟩
    · exact absurd rfl hne
    · by_cases hvc_lab : v = c.label
      · exact ⟨r, by
          rw [edgeFinset_node, Finset.mem_biUnion]
          exact ⟨c, hc, hvc_lab ▸ Finset.mem_insert_self _ _⟩⟩
      · obtain ⟨p, hp⟩ := ih c (List.mem_toFinset.mp hc) hvc hvc_lab
        exact ⟨p, by
          rw [edgeFinset_node, Finset.mem_biUnion]
          exact ⟨c, hc, Finset.mem_insert_of_mem hp⟩⟩

private def restrictToFinset (U : Finset α) : OrderedTree α → List (OrderedTree α)
  | .node r cs =>
    let rest := cs.flatMap (restrictToFinset U)
    if r ∈ U then [.node r rest] else rest

private theorem restrictToFinset_node (U : Finset α) (r : α) (cs : List (OrderedTree α)) :
    restrictToFinset U (node r cs) =
      if r ∈ U then [node r (cs.flatMap (restrictToFinset U))]
      else cs.flatMap (restrictToFinset U) := by
  rw [restrictToFinset]

private theorem restrictToFinset_sub_vertexFinset {U : Finset α} (s : OrderedTree α) :
    ∀ d ∈ restrictToFinset U s, d.vertexFinset ⊆ U ∧ d.vertexFinset ⊆ s.vertexFinset := by
  induction s with
  | node r cs ih =>
    intro d hd
    rw [restrictToFinset_node] at hd
    have hrest : ∀ c ∈ cs, ∀ e ∈ restrictToFinset U c,
        e.vertexFinset ⊆ U ∧ e.vertexFinset ⊆ (node r cs).vertexFinset := by
      intro c hc e he
      have hsub := ih c hc e he
      exact ⟨hsub.1, fun x hx ↦ mem_vertexFinset_iff.mpr
        (mem_preOrderLabels_of_mem_children hc (mem_vertexFinset_iff.mp (hsub.2 hx)))⟩
    by_cases hr : r ∈ U
    · simp only [hr, ↓reduceIte, List.mem_singleton] at hd
      subst hd
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [vertexFinset_node, Finset.mem_insert, Finset.mem_biUnion] at hx
        rcases hx with rfl | ⟨e, he, hxe⟩
        · exact hr
        · obtain ⟨c, hc, hce⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
          exact (hrest c hc e hce).1 hxe
      · rw [vertexFinset_node, Finset.mem_insert, Finset.mem_biUnion] at hx
        rcases hx with rfl | ⟨e, he, hxe⟩
        · exact label_mem_vertexFinset _
        · obtain ⟨c, hc, hce⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
          exact (hrest c hc e hce).2 hxe
    · simp only [hr, ↓reduceIte, List.mem_flatMap] at hd
      obtain ⟨c, hc, he⟩ := hd
      exact hrest c hc d he

private theorem preOrderLabels_restrictToFinset (U : Finset α) (s : OrderedTree α) :
    ((restrictToFinset U s).map preOrderLabels).flatten =
      s.preOrderLabels.filter (· ∈ U) := by
  induction s with
  | node r cs ih =>
    have hflat : (((cs.flatMap (restrictToFinset U)).map preOrderLabels).flatten) =
        ((cs.map preOrderLabels).flatten).filter (· ∈ U) := by
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        simp only [List.flatMap_cons, List.map_append, List.flatten_append, List.map_cons,
          List.flatten_cons, List.filter_append]
        rw [ih c List.mem_cons_self, ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]
    rw [restrictToFinset_node, preOrderLabels_node, List.filter_cons]
    by_cases hr : r ∈ U
    · simp only [hr, ↓reduceIte, decide_true, List.map_singleton, List.flatten_singleton,
        preOrderLabels_node, hflat]
    · simp only [hr, ↓reduceIte, decide_false, Bool.false_eq_true, hflat]

/-- Given a tree `t` and a subset `U : Finset α`, `t.inducedSubtree U` is the rooted ordered tree
induced by `t` on `U` (retaining relative planar order and descending from `t.tubeRoot U` when
`t.IsTube U`). -/
noncomputable def inducedSubtree (t : OrderedTree α) (U : Finset α) : OrderedTree α :=
  (restrictToFinset U t).head?.getD (node (t.tubeRoot U) [])

private theorem reflTransGen_edgeFinset_subtrees_root {s : OrderedTree α} (hs : s.IsDistinctLabels)
    {y : α} (hreach : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ s.edgeFinset) s.label y) :
    y = s.label := by
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a b hab _ => exact absurd hab (fst_not_label_of_mem_edgeFinset hs)

private theorem vertexFinset_subset_of_mem_subtrees {s x : OrderedTree α} (hx : x ∈ s.subtrees) :
    x.vertexFinset ⊆ s.vertexFinset := by
  induction s with
  | node l cs ih =>
    rw [mem_subtrees_node] at hx
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · exact Finset.Subset.refl _
    · intro z hz
      exact mem_vertexFinset_iff.mpr
        (mem_preOrderLabels_of_mem_children hc (mem_vertexFinset_iff.mp (ih c hc hxc hz)))

private theorem not_reflTransGen_sub_to_child {s : OrderedTree α} (hs : s.IsDistinctLabels)
    {x : OrderedTree α} (hx : x ∈ s.subtrees) :
    ∀ {y : α}, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ s.edgeFinset) x.label y →
      y ∈ x.vertexFinset → y = x.label := by
  induction s with
  | node l cs ih =>
    rw [mem_subtrees_node] at hx
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · intro y hreach _; exact reflTransGen_edgeFinset_subtrees_root hs hreach
    · intro y hreach hyx
      have hsub : ∀ {a b : α},
          Relation.ReflTransGen (fun u v ↦ (u, v) ∈ (node l cs).edgeFinset) a b →
          a ∈ c.vertexFinset → b ∈ c.vertexFinset →
          Relation.ReflTransGen (fun u v ↦ (u, v) ∈ c.edgeFinset) a b := by
        intro a b hab ha hb
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => exact .refl
        | @head u v huv hvb ihv =>
          rw [edgeFinset_node, Finset.mem_biUnion] at huv
          rcases huv with ⟨c', hc', hce'⟩
          have hc'm := List.mem_toFinset.mp hc'
          have hu_c' : u ∈ c'.preOrderLabels := by
            rcases Finset.mem_insert.mp hce' with hEq | hec'
            · exact (Prod.mk.inj hEq).1 ▸ c'.label_mem_preOrderLabels
            · exact mem_vertexFinset_iff.mp (fst_mem_vertexFinset_of_mem_edgeFinset hec')
          have hc_eq : c = c' := by
            by_contra hne
            exact (isDistinctLabels_node_iff.mp hs).2.2.forall hc hc'm hne
              (mem_vertexFinset_iff.mp ha) hu_c'
          subst hc_eq
          rcases Finset.mem_insert.mp hce' with hEq | hec'
          · have hv_eq : v = l := (Prod.mk.inj hEq).2
            have hl_not : l ∉ c.vertexFinset := fun hlc ↦
              (isDistinctLabels_node_iff.mp hs).1 c hc (mem_vertexFinset_iff.mp hlc)
            exfalso
            have hb_eq : b = l := reflTransGen_edgeFinset_subtrees_root hs (hv_eq ▸ hvb)
            exact hl_not (hb_eq ▸ hb)
          · exact .head hec' (ihv (snd_mem_vertexFinset_of_mem_edgeFinset hec'))
      have hx_sub_c := vertexFinset_subset_of_mem_subtrees hxc
      exact ih c hc (hs.of_mem_children hc) hxc
        (hsub hreach (hx_sub_c (label_mem_vertexFinset _)) (hx_sub_c hyx)) hyx

private theorem sublist_flatten_restrictToFinset (U : Finset α) (cs : List (OrderedTree α)) :
    ((cs.flatMap (restrictToFinset U)).map preOrderLabels).flatten.Sublist
      (cs.map preOrderLabels).flatten := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.map_append, List.flatten_append, List.map_cons,
      List.flatten_cons]
    have hc_sub : ((restrictToFinset U c).map preOrderLabels).flatten.Sublist
        c.preOrderLabels := by
      rw [preOrderLabels_restrictToFinset]
      exact List.filter_sublist
    exact hc_sub.append ih

private theorem nodup_flatten_restrictToFinset_of_pairwise {cs : List (OrderedTree α)}
    (hnd : ∀ c ∈ cs, c.IsDistinctLabels)
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels)
    (U : Finset α) :
    ((cs.flatMap (restrictToFinset U)).map preOrderLabels).flatten.Nodup := by
  have hflat_nd : ((cs.map preOrderLabels).flatten).Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, List.pairwise_map.mpr hpw⟩
    intro l hl
    obtain ⟨c, hc, hmap⟩ := List.mem_map.mp hl
    subst hmap
    exact hnd c hc
  exact hflat_nd.sublist (sublist_flatten_restrictToFinset U cs)

private theorem restrictToFinset_of_isTube_aux {U : Finset α} (r₀ : α)
    (s : OrderedTree α) (hs : s.IsDistinctLabels)
    (hclosed : ∀ u ∈ s.vertexFinset ∩ U, u ≠ r₀ → ∀ p, (u, p) ∈ s.edgeFinset → p ∈ U)
    (hroot : ∀ x ∈ s.subtrees, x.label ∈ U → r₀ ∈ x.vertexFinset → r₀ = x.label) :
    (∀ d ∈ restrictToFinset U s, d.IsDistinctLabels) ∧
    ((restrictToFinset U s).map label).Perm
      ((s.preOrderLabels.filter (· ∈ U)).filter fun v ↦
        decide (∀ p ∈ U, (v, p) ∉ s.edgeFinset)) ∧
    ((restrictToFinset U s).toFinset.biUnion edgeFinset) = s.inducedEdgeFinset U := by
  induction s with
  | node l cs ih =>
    have hnd := isDistinctLabels_node_iff.mp hs
    have hcs_closed : ∀ c ∈ cs, ∀ u ∈ c.vertexFinset ∩ U, u ≠ r₀ →
        ∀ p, (u, p) ∈ c.edgeFinset → p ∈ U := by
      intro c hc u hu hur p hup
      have hu' : u ∈ (node l cs).vertexFinset ∩ U := by
        rw [Finset.mem_inter] at hu ⊢
        exact ⟨mem_vertexFinset_iff.mpr
          (mem_preOrderLabels_of_mem_children hc (mem_vertexFinset_iff.mp hu.1)), hu.2⟩
      have hup' : (u, p) ∈ (node l cs).edgeFinset := by
        rw [edgeFinset_node, Finset.mem_biUnion]
        exact ⟨c, List.mem_toFinset.mpr hc, Finset.mem_insert_of_mem hup⟩
      exact hclosed u hu' hur p hup'
    have hcs_root : ∀ c ∈ cs, ∀ x ∈ c.subtrees, x.label ∈ U → r₀ ∈ x.vertexFinset →
        r₀ = x.label :=
      fun c hc x hx ↦ hroot x (mem_subtrees_node.mpr (Or.inr ⟨c, hc, hx⟩))
    have hcs : ∀ c ∈ cs,
        (∀ d ∈ restrictToFinset U c, d.IsDistinctLabels) ∧
        ((restrictToFinset U c).map label).Perm
          ((c.preOrderLabels.filter (· ∈ U)).filter fun v ↦
            decide (∀ p ∈ U, (v, p) ∉ c.edgeFinset)) ∧
        ((restrictToFinset U c).toFinset.biUnion edgeFinset) = c.inducedEdgeFinset U :=
      fun c hc ↦ ih c hc (hnd.2.1 c hc) (hcs_closed c hc) (hcs_root c hc)
    let rest := cs.flatMap (restrictToFinset U)
    have hrest_nd : ∀ d ∈ rest, d.IsDistinctLabels := by
      intro d hd; obtain ⟨c, hc, hdc⟩ := List.mem_flatMap.mp hd; exact (hcs c hc).1 d hdc
    have hrest_flat_nd : (rest.map preOrderLabels).flatten.Nodup :=
      nodup_flatten_restrictToFinset_of_pairwise hnd.2.1 hnd.2.2 U
    have hrest_l_notMem : ∀ d ∈ rest, l ∉ d.preOrderLabels := by
      intro d hd hld
      obtain ⟨c, hc, hdc⟩ := List.mem_flatMap.mp hd
      have hsub := (restrictToFinset_sub_vertexFinset c d hdc).2
      exact hnd.1 c hc (mem_vertexFinset_iff.mp (hsub (mem_vertexFinset_iff.mpr hld)))
    have hrest_pw : rest.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels :=
      List.pairwise_map.mp (List.nodup_flatten.mp hrest_flat_nd).2
    have hrest_lab_perm :
        (rest.map label).Perm
          (((cs.map preOrderLabels).flatten.filter (· ∈ U)).filter fun v ↦
            decide (∀ c ∈ cs, ∀ p ∈ U, (v, p) ∉ c.edgeFinset)) := by
      have hperm_aux : ∀ (l₁ : List (OrderedTree α)),
          (l₁.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels) →
          (∀ c ∈ l₁, ((restrictToFinset U c).map label).Perm
            ((c.preOrderLabels.filter (· ∈ U)).filter fun v ↦
              decide (∀ p ∈ U, (v, p) ∉ c.edgeFinset))) →
          ((l₁.flatMap (restrictToFinset U)).map label).Perm
            (((l₁.map preOrderLabels).flatten.filter (· ∈ U)).filter fun v ↦
              decide (∀ c ∈ l₁, ∀ p ∈ U, (v, p) ∉ c.edgeFinset)) := by
        intro l₁ hl₁_pw hl₁_perm
        induction l₁ with
        | nil => simp
        | cons c cs' ihcs =>
          have hpw' := List.pairwise_cons.mp hl₁_pw
          have hc_perm := hl₁_perm c List.mem_cons_self
          have hcs'_perm := ihcs hpw'.2 fun d hd ↦ hl₁_perm d (List.mem_cons_of_mem c hd)
          simp only [List.flatMap_cons, List.map_append, List.map_cons, List.flatten_cons,
            List.filter_append]
          have hf1 : ((c.preOrderLabels.filter (· ∈ U)).filter fun v ↦
              decide (∀ d ∈ c :: cs', ∀ p ∈ U, (v, p) ∉ d.edgeFinset)) =
              ((c.preOrderLabels.filter (· ∈ U)).filter fun v ↦
                decide (∀ p ∈ U, (v, p) ∉ c.edgeFinset)) := by
            refine List.filter_congr fun v hv ↦ ?_
            have hvc : v ∈ c.preOrderLabels := (List.mem_filter.mp hv).1
            simp only [decide_eq_decide, List.mem_cons, forall_eq_or_imp, and_iff_left_iff_imp]
            intro _ d hd p _ hdp
            have hvd := mem_vertexFinset_iff.mp (fst_mem_vertexFinset_of_mem_edgeFinset hdp)
            exact hpw'.1 d hd hvc hvd
          have hf2 : (((cs'.map preOrderLabels).flatten.filter (· ∈ U)).filter fun v ↦
              decide (∀ d ∈ c :: cs', ∀ p ∈ U, (v, p) ∉ d.edgeFinset)) =
              (((cs'.map preOrderLabels).flatten.filter (· ∈ U)).filter fun v ↦
                decide (∀ d ∈ cs', ∀ p ∈ U, (v, p) ∉ d.edgeFinset)) := by
            refine List.filter_congr fun v hv ↦ ?_
            obtain ⟨_, hd, hvd⟩ := List.mem_flatten.mp (List.mem_filter.mp hv).1
            obtain ⟨e, he, hmap⟩ := List.mem_map.mp hd
            subst hmap
            simp only [decide_eq_decide, List.mem_cons, forall_eq_or_imp, and_iff_right_iff_imp]
            intro _ p _ hvp
            have hvc := mem_vertexFinset_iff.mp (fst_mem_vertexFinset_of_mem_edgeFinset hvp)
            exact hpw'.1 e he hvc hvd
          rw [hf1, hf2]
          exact hc_perm.append hcs'_perm
      exact hperm_aux cs hnd.2.2 (fun c hc ↦ (hcs c hc).2.1)
    have hrest_edges : rest.toFinset.biUnion edgeFinset =
        cs.toFinset.biUnion fun c ↦ c.inducedEdgeFinset U := by
      ext e
      simp only [rest, List.mem_toFinset, Finset.mem_biUnion, List.mem_flatMap]
      constructor
      · rintro ⟨d, ⟨c, hc, hdc⟩, hed⟩
        refine ⟨c, hc, ?_⟩
        rw [← (hcs c hc).2.2, Finset.mem_biUnion]
        exact ⟨d, List.mem_toFinset.mpr hdc, hed⟩
      · rintro ⟨c, hc, hec⟩
        rw [← (hcs c hc).2.2, Finset.mem_biUnion] at hec
        rcases hec with ⟨d, hd, hed⟩
        exact ⟨d, ⟨c, hc, List.mem_toFinset.mp hd⟩, hed⟩
    have hchild_no_parent : l ∈ U → ∀ c ∈ cs, ∀ v ∈ c.preOrderLabels, v ∈ U →
        (∀ p ∈ U, (v, p) ∉ c.edgeFinset) → v = c.label := by
      intro hlU c hc v hvc hvU hno
      have hv_ne_r0 : v ≠ r₀ := by
        rintro rfl
        have hr0_eq := hroot (node l cs) (self_mem_subtrees _) hlU
          (mem_vertexFinset_iff.mpr (mem_preOrderLabels_of_mem_children hc hvc))
        rw [label_node] at hr0_eq
        subst hr0_eq
        exact hnd.1 c hc hvc
      by_contra hne
      obtain ⟨p, hp⟩ := exists_parent_of_mem_vertexFinset_ne (mem_vertexFinset_iff.mpr hvc) hne
      have hpU := hcs_closed c hc v (Finset.mem_inter.mpr ⟨mem_vertexFinset_iff.mpr hvc, hvU⟩)
        hv_ne_r0 p hp
      exact hno p hpU hp
    rw [restrictToFinset_node]
    by_cases hlU : l ∈ U
    · simp only [hlU, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro d hd
        rw [List.mem_singleton] at hd; subst hd
        exact isDistinctLabels_node_iff.mpr ⟨hrest_l_notMem, hrest_nd, hrest_pw⟩
      · simp only [List.map_singleton, label_node, preOrderLabels_node, List.filter_cons,
          decide_eq_true hlU, ↓reduceIte]
        have hl_no : ∀ p ∈ U, (l, p) ∉ (node l cs).edgeFinset :=
          fun p _ hp ↦ fst_not_label_of_mem_edgeFinset hs hp
        rw [decide_eq_true hl_no]
        simp only [↓reduceIte]
        have hnone : ((cs.map preOrderLabels).flatten.filter (· ∈ U)).filter
            (fun v ↦ decide (∀ p ∈ U, (v, p) ∉ (node l cs).edgeFinset)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro v hv
          rw [decide_eq_true_eq]
          push Not
          obtain ⟨hv_flat, hvU_b⟩ := List.mem_filter.mp hv
          have hvU : v ∈ U := of_decide_eq_true hvU_b
          obtain ⟨_, hd_map, hvc⟩ := List.mem_flatten.mp hv_flat
          obtain ⟨c, hc, hmap⟩ := List.mem_map.mp hd_map
          subst hmap
          by_cases hvp : ∃ p ∈ U, (v, p) ∈ c.edgeFinset
          · obtain ⟨p, hpU, hvp⟩ := hvp
            exact ⟨p, hpU, by
              rw [edgeFinset_node, Finset.mem_biUnion]
              exact ⟨c, List.mem_toFinset.mpr hc, Finset.mem_insert_of_mem hvp⟩⟩
          · push Not at hvp
            have hvc_eq : v = c.label := hchild_no_parent hlU c hc v hvc hvU hvp
            subst hvc_eq
            exact ⟨l, hlU, by
              rw [edgeFinset_node, Finset.mem_biUnion]
              exact ⟨c, List.mem_toFinset.mpr hc, Finset.mem_insert_self _ _⟩⟩
        rw [hnone]
      · simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
          Finset.biUnion_empty, Finset.union_empty, edgeFinset_node]
        have hbi : rest.toFinset.biUnion (fun d ↦ insert (d.label, l) d.edgeFinset) =
            (rest.toFinset.image fun d ↦ (d.label, l)) ∪ rest.toFinset.biUnion edgeFinset := by
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          exact ⟨fun ⟨d, hd, h⟩ ↦ h.elim (fun h' ↦ Or.inl ⟨d, hd, h'.symm⟩)
              (fun h' ↦ Or.inr ⟨d, hd, h'⟩),
            fun h ↦ h.elim (fun ⟨d, hd, h'⟩ ↦ ⟨d, hd, Or.inl h'.symm⟩)
              (fun ⟨d, hd, h'⟩ ↦ ⟨d, hd, Or.inr h'⟩)⟩
        rw [hbi, hrest_edges]
        ext ⟨u, v⟩
        simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, Finset.mem_biUnion,
          mem_inducedEdgeFinset_iff, edgeFinset_node, Finset.mem_insert]
        constructor
        · rintro (⟨d, hd, hEq⟩ | ⟨c, hc, hec, huU, hvU⟩)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            have hd_mem : d.label ∈ rest.map label := List.mem_map.mpr ⟨d, hd, rfl⟩
            rw [hrest_lab_perm.mem_iff] at hd_mem
            obtain ⟨hf, hno⟩ := List.mem_filter.mp hd_mem
            obtain ⟨hf_flat, hdU_b⟩ := List.mem_filter.mp hf
            have hdU : d.label ∈ U := of_decide_eq_true hdU_b
            obtain ⟨_, hd_map, hdc⟩ := List.mem_flatten.mp hf_flat
            obtain ⟨c, hc, hmap⟩ := List.mem_map.mp hd_map
            subst hmap
            rw [decide_eq_true_eq] at hno
            have hlab_eq : d.label = c.label :=
              hchild_no_parent hlU c hc d.label hdc hdU (hno c hc)
            exact ⟨⟨c, hc, Or.inl (congrArg (·, l) hlab_eq)⟩, hdU, hlU⟩
          · exact ⟨⟨c, hc, Or.inr hec⟩, huU, hvU⟩
        · rintro ⟨⟨c, hc, hEq | hec⟩, huU, hvU⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            have hc_in : c.label ∈ rest.map label := by
              rw [hrest_lab_perm.mem_iff, List.mem_filter, List.mem_filter, decide_eq_true_eq,
                decide_eq_true_eq]
              refine ⟨⟨List.mem_flatten.mpr ⟨c.preOrderLabels, List.mem_map.mpr ⟨c, hc, rfl⟩,
                c.label_mem_preOrderLabels⟩, huU⟩, fun c' hc' p _ hcp ↦ ?_⟩
              by_cases hcc' : c = c'
              · subst hcc'; exact fst_not_label_of_mem_edgeFinset (hnd.2.1 c hc) hcp
              · exact hnd.2.2.forall hc hc' hcc' c.label_mem_preOrderLabels
                  (mem_vertexFinset_iff.mp (fst_mem_vertexFinset_of_mem_edgeFinset hcp))
            obtain ⟨d, hd, hdl⟩ := List.mem_map.mp hc_in
            exact Or.inl ⟨d, hd, congrArg (·, v) hdl⟩
          · exact Or.inr ⟨c, hc, hec, huU, hvU⟩
    · simp only [hlU, ↓reduceIte]
      refine ⟨hrest_nd, ?_, ?_⟩
      · rw [preOrderLabels_node, List.filter_cons, decide_eq_false hlU]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcong : ((cs.map preOrderLabels).flatten.filter (· ∈ U)).filter
            (fun v ↦ decide (∀ p ∈ U, (v, p) ∉ (node l cs).edgeFinset)) =
            ((cs.map preOrderLabels).flatten.filter (· ∈ U)).filter
              (fun v ↦ decide (∀ c ∈ cs, ∀ p ∈ U, (v, p) ∉ c.edgeFinset)) := by
          refine List.filter_congr fun v _ ↦ ?_
          simp only [decide_eq_decide, edgeFinset_node, Finset.mem_biUnion, List.mem_toFinset,
            Finset.mem_insert, not_exists, not_and]
          constructor
          · intro h c hc p hpU hcp
            exact h p hpU c hc (Or.inr hcp)
          · rintro h p hpU c hc (hEq | hcp)
            · exact absurd (Prod.mk.inj hEq).2 (fun hvl ↦ hlU (hvl ▸ hpU))
            · exact h c hc p hpU hcp
        rw [hcong]
        exact hrest_lab_perm
      · change rest.toFinset.biUnion edgeFinset = (node l cs).inducedEdgeFinset U
        rw [hrest_edges]
        ext ⟨u, v⟩
        simp only [Finset.mem_biUnion, List.mem_toFinset, mem_inducedEdgeFinset_iff,
          edgeFinset_node, Finset.mem_insert]
        constructor
        · rintro ⟨c, hc, huc, huU, hvU⟩
          exact ⟨⟨c, hc, Or.inr huc⟩, huU, hvU⟩
        · rintro ⟨⟨c, hc, hEq | huc⟩, huU, hvU⟩
          · exact absurd (Prod.mk.inj hEq).2 (fun hvl ↦ hlU (hvl ▸ hvU))
          · exact ⟨c, hc, huc, huU, hvU⟩

private theorem restrictToFinset_of_isTube {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} (hU : t.IsTube U) :
    restrictToFinset U t = [t.inducedSubtree U] := by
  have hclosed : ∀ u ∈ t.vertexFinset ∩ U, u ≠ t.tubeRoot U →
      ∀ p, (u, p) ∈ t.edgeFinset → p ∈ U := fun _ hu hne _ hup ↦
    parent_mem_of_isTube_of_ne_tubeRoot ht hU (Finset.mem_inter.mp hu).2 hne hup
  have hroot : ∀ x ∈ t.subtrees, x.label ∈ U → t.tubeRoot U ∈ x.vertexFinset →
      t.tubeRoot U = x.label := fun x hx hxU hr_in ↦
    not_reflTransGen_sub_to_child ht hx
      (Relation.ReflTransGen.mono (fun _ _ h ↦ (mem_inducedEdgeFinset_iff.mp h).1) _ _
        (reflTransGen_tubeRoot ht hU hxU)) hr_in
  obtain ⟨_, hperm, _⟩ := restrictToFinset_of_isTube_aux (t.tubeRoot U) t ht hclosed hroot
  have hcard : (U.filter fun v ↦ ∀ p ∈ U, (v, p) ∉ t.edgeFinset).card = 1 := by
    have hsum := card_inducedEdgeFinset_add_card_roots ht U
    have hpos := Finset.Nonempty.card_pos hU.1
    have := hU.2.2; omega
  have hroots : ((t.preOrderLabels.filter (· ∈ U)).filter fun v ↦
      decide (∀ p ∈ U, (v, p) ∉ t.edgeFinset)).length = 1 := by
    have hnodup : ((t.preOrderLabels.filter (· ∈ U)).filter fun v ↦
        decide (∀ p ∈ U, (v, p) ∉ t.edgeFinset)).Nodup := (ht.filter _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    convert hcard using 2
    ext v
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
    exact ⟨fun ⟨⟨_, hvU⟩, hno⟩ ↦ ⟨hvU, hno⟩,
      fun ⟨hvU, hno⟩ ↦ ⟨⟨mem_vertexFinset_iff.mp (hU.2.1 hvU), hvU⟩, hno⟩⟩
  have hlen : (restrictToFinset U t).length = 1 := by
    rw [← List.length_map label, hperm.length_eq, hroots]
  obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hlen
  have hind : t.inducedSubtree U = d := by
    unfold inducedSubtree
    rw [hd]; rfl
  rw [hd, hind]

private theorem restrictToFinset_aux_full {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} (hU : t.IsTube U) :
    (t.inducedSubtree U).IsDistinctLabels ∧
    (t.inducedSubtree U).vertexFinset = U ∧
    (t.inducedSubtree U).edgeFinset = t.inducedEdgeFinset U := by
  have hclosed : ∀ u ∈ t.vertexFinset ∩ U, u ≠ t.tubeRoot U →
      ∀ p, (u, p) ∈ t.edgeFinset → p ∈ U := fun _ hu hne _ hup ↦
    parent_mem_of_isTube_of_ne_tubeRoot ht hU (Finset.mem_inter.mp hu).2 hne hup
  have hroot : ∀ x ∈ t.subtrees, x.label ∈ U → t.tubeRoot U ∈ x.vertexFinset →
      t.tubeRoot U = x.label := fun x hx hxU hr_in ↦
    not_reflTransGen_sub_to_child ht hx
      (Relation.ReflTransGen.mono (fun _ _ h ↦ (mem_inducedEdgeFinset_iff.mp h).1) _ _
        (reflTransGen_tubeRoot ht hU hxU)) hr_in
  obtain ⟨hnd, _, hedges⟩ := restrictToFinset_of_isTube_aux (t.tubeRoot U) t ht hclosed hroot
  have hreq := restrictToFinset_of_isTube ht hU
  refine ⟨hnd _ (hreq ▸ List.mem_singleton_self _), ?_, ?_⟩
  · have hpre := preOrderLabels_restrictToFinset U t
    rw [hreq, List.map_singleton, List.flatten_singleton] at hpre
    ext v
    rw [mem_vertexFinset_iff, hpre, List.mem_filter, decide_eq_true_eq, ← mem_vertexFinset_iff]
    exact ⟨fun ⟨_, hvU⟩ ↦ hvU, fun hvU ↦ ⟨hU.2.1 hvU, hvU⟩⟩
  · rw [hreq] at hedges
    simpa only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
      Finset.biUnion_empty, Finset.union_empty] using hedges

/-- For any tube `U` of a distinct-label tree `t`, `t.inducedSubtree U` has distinct labels. -/
theorem isDistinctLabels_inducedSubtree {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} (hU : t.IsTube U) : (t.inducedSubtree U).IsDistinctLabels :=
  (restrictToFinset_aux_full ht hU).1

/-- For any tube `U` of a distinct-label tree `t`, `(t.inducedSubtree U).vertexFinset = U`. -/
@[simp, grind =]
theorem vertexFinset_inducedSubtree {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} (hU : t.IsTube U) : (t.inducedSubtree U).vertexFinset = U :=
  (restrictToFinset_aux_full ht hU).2.1

/-- For any tube `U` of a distinct-label tree `t`, `(t.inducedSubtree U).nodeCount = U.card`. -/
@[simp, grind =]
theorem nodeCount_inducedSubtree {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} (hU : t.IsTube U) : (t.inducedSubtree U).nodeCount = U.card := by
  rw [← card_vertexFinset_of_isDistinctLabels (isDistinctLabels_inducedSubtree ht hU),
    vertexFinset_inducedSubtree ht hU]

/-- For any tube `U` of a distinct-label tree `t`,
`(t.inducedSubtree U).edgeFinset = t.inducedEdgeFinset U`. -/
@[simp, grind =]
theorem edgeFinset_inducedSubtree {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} (hU : t.IsTube U) :
    (t.inducedSubtree U).edgeFinset = t.inducedEdgeFinset U :=
  (restrictToFinset_aux_full ht hU).2.2

/-- For any tube `U` of a distinct-label tree `t`, `(t.inducedSubtree U).label = t.tubeRoot U`. -/
@[simp, grind =]
theorem label_inducedSubtree {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U : Finset α} (hU : t.IsTube U) : (t.inducedSubtree U).label = t.tubeRoot U := by
  have hnd := isDistinctLabels_inducedSubtree ht hU
  have hv := vertexFinset_inducedSubtree ht hU
  have he := edgeFinset_inducedSubtree ht hU
  have hlabU : (t.inducedSubtree U).label ∈ U :=
    hv.subset (t.inducedSubtree U).label_mem_vertexFinset
  exact eq_tubeRoot_of_notMem_parent ht hU hlabU fun p hpU hp ↦
    fst_not_label_of_mem_edgeFinset hnd
      (by rw [he]; exact mem_inducedEdgeFinset_iff.mpr ⟨hp, hlabU, hpU⟩)

/-- A subset `C ⊆ U` is a tube of `t.inducedSubtree U` iff it is a tube of `t`. -/
theorem isTube_inducedSubtree_iff {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U C : Finset α} (hU : t.IsTube U) (hCU : C ⊆ U) :
    (t.inducedSubtree U).IsTube C ↔ t.IsTube C := by
  have hv := vertexFinset_inducedSubtree ht hU
  have he := edgeFinset_inducedSubtree ht hU
  have hfilt : (t.inducedSubtree U).inducedEdgeFinset C = t.inducedEdgeFinset C := by
    ext ⟨a, b⟩
    simp only [mem_inducedEdgeFinset_iff, he]
    exact ⟨fun ⟨⟨hab, _, _⟩, ha, hb⟩ ↦ ⟨hab, ha, hb⟩,
      fun ⟨hab, ha, hb⟩ ↦ ⟨⟨hab, hCU ha, hCU hb⟩, ha, hb⟩⟩
  simp only [isTube_def, hv, hfilt]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, hCU.trans hU.2.1, h3⟩, fun ⟨h1, _, h3⟩ ↦ ⟨h1, hCU, h3⟩⟩

/-- For any subtube `C ⊆ U` of a tube `U` in `t`, the canonical tube root of `C` inside
`t.inducedSubtree U` coincides with `t.tubeRoot C`. -/
@[simp, grind =]
theorem tubeRoot_inducedSubtree {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {U C : Finset α} (hU : t.IsTube U) (hC : t.IsTube C) (hCU : C ⊆ U) :
    (t.inducedSubtree U).tubeRoot C = t.tubeRoot C := by
  have hnd := isDistinctLabels_inducedSubtree ht hU
  have hC' := (isTube_inducedSubtree_iff ht hU hCU).mpr hC
  have he := edgeFinset_inducedSubtree ht hU
  symm
  refine eq_tubeRoot_of_notMem_parent hnd hC' (tubeRoot_mem ht hC) fun p hpC hp ↦ ?_
  rw [he, mem_inducedEdgeFinset_iff] at hp
  exact tubeRoot_notMem_parent ht hC p hpC hp.1

end Tubes

end OrderedTree
