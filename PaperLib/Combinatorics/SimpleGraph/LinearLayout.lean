module

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

/-!
# Stack and Queue Layouts of Graphs, Edge Bounds, and Maximum Average Degree

This module develops linear layouts of simple graphs (`SimpleGraph V`) in terms of stack pages
(non-crossing edge decompositions, also known as book embeddings) and queue pages (non-nesting
edge decompositions), together with exact edge-count and maximum-average-degree bounds:

1. **Page predicates (`SimpleGraph.IsStackPage`, `SimpleGraph.IsQueuePage`)**: non-crossing and
   non-nesting conditions with respect to a vertex placement `π : V → ℕ`, together with subgraph
   monotonicity, order-equivalence invariance, pullback along homomorphisms/embeddings/copies,
   induced subgraphs, isomorphism invariance, and edgeless/subsingleton cases.
2. **Stack number and queue number (`SimpleGraph.HasStackNumberLe`,
   `SimpleGraph.HasQueueNumberLe`)**: `k`-page layout predicates with monotonicity in the graph and
   in `k`, containment/embedding/induced-subgraph/isomorphism invariance, `k = 0` characterization
   on countable vertex types, exact `⨆` equality reformulation, and finite textbook
   characterizations via bijections `V ≃ Fin |V|` and edge partitions `G.edgeSet → Fin k`.
3. **1-stack and `k`-stack bounds via spine decomposition**:
   - `SimpleGraph.IsStackPage.card_edgeFinset_le`: `#H.edgeFinset + 3 ≤ 2 * |V|` (`2 ≤ |V|`).
   - Spine (`pathGraph n`) augmentation and `n - 2` bound for spine-disjoint stack pages.
   - `SimpleGraph.HasStackNumberLe.card_edgeFinset_le`: `#G.edgeFinset + 2 * k + 1 ≤ (k + 1) * |V|`.
   - `SimpleGraph.HasStackNumberLe.averageDegree_lt` and
     `SimpleGraph.HasStackNumberLe.maxAverageDegree_lt`: `< 2 * k + 2`.
4. **1-queue and `k`-queue bounds via endpoint-sum injection**:
   - `SimpleGraph.IsQueuePage.card_edgeFinset_le`: `#H.edgeFinset + 3 ≤ 2 * |V|` (`2 ≤ |V|`).
   - `SimpleGraph.HasQueueNumberLe.card_edgeFinset_le`: `#G.edgeFinset + 3 * k ≤ 2 * k * |V|`.
   - `SimpleGraph.HasQueueNumberLe.averageDegree_lt` and
     `SimpleGraph.HasQueueNumberLe.maxAverageDegree_lt`: `< 4 * k` (`1 ≤ k`).
5. **Concrete `[Nontrivial]` witnesses**: `completeGraph (Fin 4)` has stack and queue number `2`
   (failing `1`), while `cycleGraph 4` has both stack and queue number at most `1`.

## Main declarations

- `SimpleGraph.IsStackPage`, `SimpleGraph.isStackPage_def`, `SimpleGraph.isStackPage_iff`,
  `SimpleGraph.IsStackPage.mono`, `SimpleGraph.IsStackPage.induce`,
  `SimpleGraph.IsStackPage.of_embedding`, `SimpleGraph.Iso.isStackPage_iff`,
  `SimpleGraph.bot_isStackPage`
- `SimpleGraph.IsQueuePage`, `SimpleGraph.isQueuePage_def`, `SimpleGraph.isQueuePage_iff`,
  `SimpleGraph.IsQueuePage.mono`, `SimpleGraph.IsQueuePage.induce`,
  `SimpleGraph.IsQueuePage.of_embedding`, `SimpleGraph.Iso.isQueuePage_iff`,
  `SimpleGraph.bot_isQueuePage`
- `SimpleGraph.HasStackNumberLe`, `SimpleGraph.hasStackNumberLe_def`,
  `SimpleGraph.hasStackNumberLe_iff`, `SimpleGraph.HasStackNumberLe.mono`,
  `SimpleGraph.HasStackNumberLe.mono_stack`, `SimpleGraph.HasStackNumberLe.induce`,
  `SimpleGraph.HasStackNumberLe.of_embedding`, `SimpleGraph.Iso.hasStackNumberLe_iff`,
  `SimpleGraph.hasStackNumberLe_bot`, `SimpleGraph.hasStackNumberLe_zero_iff`,
  `SimpleGraph.hasStackNumberLe_iff_eq_iSup`, `SimpleGraph.hasStackNumberLe_iff_exists_equiv`,
  `SimpleGraph.hasStackNumberLe_iff_exists_equiv_edgePartition`
- `SimpleGraph.HasQueueNumberLe`, `SimpleGraph.hasQueueNumberLe_def`,
  `SimpleGraph.hasQueueNumberLe_iff`, `SimpleGraph.HasQueueNumberLe.mono`,
  `SimpleGraph.HasQueueNumberLe.mono_queue`, `SimpleGraph.HasQueueNumberLe.induce`,
  `SimpleGraph.HasQueueNumberLe.of_embedding`, `SimpleGraph.Iso.hasQueueNumberLe_iff`,
  `SimpleGraph.hasQueueNumberLe_bot`, `SimpleGraph.hasQueueNumberLe_zero_iff`,
  `SimpleGraph.hasQueueNumberLe_iff_eq_iSup`, `SimpleGraph.hasQueueNumberLe_iff_exists_equiv`,
  `SimpleGraph.hasQueueNumberLe_iff_exists_equiv_edgePartition`
- `SimpleGraph.IsStackPage.card_edgeFinset_le`, `SimpleGraph.isStackPage_sup_pathGraph`,
  `SimpleGraph.IsStackPage.card_edgeFinset_le_of_disjoint_pathGraph`,
  `SimpleGraph.HasStackNumberLe.card_edgeFinset_le`,
  `SimpleGraph.HasStackNumberLe.averageDegree_lt`,
  `SimpleGraph.HasStackNumberLe.maxAverageDegree_lt`
- `SimpleGraph.IsQueuePage.card_edgeFinset_le`,
  `SimpleGraph.HasQueueNumberLe.card_edgeFinset_le`,
  `SimpleGraph.HasQueueNumberLe.averageDegree_lt`,
  `SimpleGraph.HasQueueNumberLe.maxAverageDegree_lt`
- `SimpleGraph.hasStackNumberLe_two_completeGraph_fin_four`,
  `SimpleGraph.not_hasStackNumberLe_one_completeGraph_fin_four`,
  `SimpleGraph.hasQueueNumberLe_two_completeGraph_fin_four`,
  `SimpleGraph.not_hasQueueNumberLe_one_completeGraph_fin_four`,
  `SimpleGraph.hasStackNumberLe_one_cycleGraph_four`,
  `SimpleGraph.hasQueueNumberLe_one_cycleGraph_four`

## References

* Kevin Hendrey, David R. Wood, *Defective and Clustered Choosability of Sparse Graphs*,
  arXiv:1806.07040 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace SimpleGraph

/-! ### 1. Stack Pages and Queue Pages -/

section PagePredicates

variable {V W : Type*}

/-- A simple graph `H` is a *stack page* with respect to a vertex placement `π : V → ℕ` if no two
edges `{a, b}` and `{c, d}` alternate in `π`-order (i.e., `π a < π c < π b < π d` never occurs). -/
def IsStackPage (H : SimpleGraph V) (π : V → ℕ) : Prop :=
  ∀ ⦃a b c d : V⦄, H.Adj a b → H.Adj c d → π a < π c → π c < π b → ¬ (π b < π d)

/-- Definitional expansion of `SimpleGraph.IsStackPage`. -/
theorem isStackPage_def (H : SimpleGraph V) (π : V → ℕ) :
    H.IsStackPage π =
      ∀ ⦃a b c d : V⦄, H.Adj a b → H.Adj c d → π a < π c → π c < π b → ¬ (π b < π d) := rfl

/-- Logical characterization of `SimpleGraph.IsStackPage`. -/
@[simp, grind =]
theorem isStackPage_iff {H : SimpleGraph V} {π : V → ℕ} :
    H.IsStackPage π ↔
      ∀ ⦃a b c d : V⦄, H.Adj a b → H.Adj c d → π a < π c → π c < π b → ¬ (π b < π d) := Iff.rfl

/-- A simple graph `H` is a *queue page* with respect to a vertex placement `π : V → ℕ` if no two
edges `{a, b}` and `{c, d}` are strictly nested in `π`-order (i.e., `π a < π c < π d < π b` never
occurs). -/
def IsQueuePage (H : SimpleGraph V) (π : V → ℕ) : Prop :=
  ∀ ⦃a b c d : V⦄, H.Adj a b → H.Adj c d → π a < π c → π c < π d → ¬ (π d < π b)

/-- Definitional expansion of `SimpleGraph.IsQueuePage`. -/
theorem isQueuePage_def (H : SimpleGraph V) (π : V → ℕ) :
    H.IsQueuePage π =
      ∀ ⦃a b c d : V⦄, H.Adj a b → H.Adj c d → π a < π c → π c < π d → ¬ (π d < π b) := rfl

/-- Logical characterization of `SimpleGraph.IsQueuePage`. -/
@[simp, grind =]
theorem isQueuePage_iff {H : SimpleGraph V} {π : V → ℕ} :
    H.IsQueuePage π ↔
      ∀ ⦃a b c d : V⦄, H.Adj a b → H.Adj c d → π a < π c → π c < π d → ¬ (π d < π b) := Iff.rfl

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsStackPage`. -/
theorem IsStackPage.mono {H' H : SimpleGraph V} {π : V → ℕ} (h : H.IsStackPage π)
    (hle : H' ≤ H) : H'.IsStackPage π :=
  fun _ _ _ _ hab hcd hac hcb ↦ h (hle hab) (hle hcd) hac hcb

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsQueuePage`. -/
theorem IsQueuePage.mono {H' H : SimpleGraph V} {π : V → ℕ} (h : H.IsQueuePage π)
    (hle : H' ≤ H) : H'.IsQueuePage π :=
  fun _ _ _ _ hab hcd hac hcd' ↦ h (hle hab) (hle hcd) hac hcd'

/-- Transferring `IsStackPage` to any placement `π₂` whose strict inequalities imply those of
`π₁`. -/
theorem IsStackPage.congr_lt {H : SimpleGraph V} {π₁ π₂ : V → ℕ} (h : H.IsStackPage π₁)
    (hord : ∀ u v : V, π₂ u < π₂ v → π₁ u < π₁ v) : H.IsStackPage π₂ :=
  fun a b c d hab hcd hac hcb hbd ↦
    h hab hcd (hord a c hac) (hord c b hcb) (hord b d hbd)

/-- Transferring `IsQueuePage` to any placement `π₂` whose strict inequalities imply those of
`π₁`. -/
theorem IsQueuePage.congr_lt {H : SimpleGraph V} {π₁ π₂ : V → ℕ} (h : H.IsQueuePage π₁)
    (hord : ∀ u v : V, π₂ u < π₂ v → π₁ u < π₁ v) : H.IsQueuePage π₂ :=
  fun a b c d hab hcd hac hcd' hdb ↦
    h hab hcd (hord a c hac) (hord c d hcd') (hord d b hdb)

/-- Post-composing a stack-page placement with a strictly monotone map preserves
`SimpleGraph.IsStackPage`. -/
theorem IsStackPage.comp_strictMono {H : SimpleGraph V} {π : V → ℕ} (h : H.IsStackPage π)
    {f : ℕ → ℕ} (hf : StrictMono f) : H.IsStackPage (f ∘ π) :=
  h.congr_lt fun _ _ hlt ↦ hf.lt_iff_lt.mp hlt

/-- Post-composing a queue-page placement with a strictly monotone map preserves
`SimpleGraph.IsQueuePage`. -/
theorem IsQueuePage.comp_strictMono {H : SimpleGraph V} {π : V → ℕ} (h : H.IsQueuePage π)
    {f : ℕ → ℕ} (hf : StrictMono f) : H.IsQueuePage (f ∘ π) :=
  h.congr_lt fun _ _ hlt ↦ hf.lt_iff_lt.mp hlt

/-- Pulling back a graph along any vertex map preserves `SimpleGraph.IsStackPage` under the
composed placement. -/
theorem IsStackPage.comap {H : SimpleGraph V} {π : V → ℕ} (h : H.IsStackPage π) (f : W → V) :
    (H.comap f).IsStackPage (π ∘ f) :=
  fun _ _ _ _ hab hcd hac hcb ↦ h hab hcd hac hcb

/-- Pulling back a graph along any vertex map preserves `SimpleGraph.IsQueuePage` under the
composed placement. -/
theorem IsQueuePage.comap {H : SimpleGraph V} {π : V → ℕ} (h : H.IsQueuePage π) (f : W → V) :
    (H.comap f).IsQueuePage (π ∘ f) :=
  fun _ _ _ _ hab hcd hac hcd' ↦ h hab hcd hac hcd'

/-- Every induced subgraph of a stack page is a stack page under the restricted placement. -/
theorem IsStackPage.induce {H : SimpleGraph V} {π : V → ℕ} (h : H.IsStackPage π) (S : Set V) :
    (H.induce S).IsStackPage (π ∘ Subtype.val) :=
  h.comap Subtype.val

/-- Every induced subgraph of a queue page is a queue page under the restricted placement. -/
theorem IsQueuePage.induce {H : SimpleGraph V} {π : V → ℕ} (h : H.IsQueuePage π) (S : Set V) :
    (H.induce S).IsQueuePage (π ∘ Subtype.val) :=
  h.comap Subtype.val

/-- Pulling back along a graph homomorphism preserves `SimpleGraph.IsStackPage`. -/
theorem IsStackPage.of_hom {H : SimpleGraph W} {G : SimpleGraph V} {π : V → ℕ}
    (h : G.IsStackPage π) (f : H →g G) : H.IsStackPage (π ∘ f) :=
  (h.comap f).mono fun _ _ hadj ↦ f.map_adj hadj

/-- Pulling back along a graph homomorphism preserves `SimpleGraph.IsQueuePage`. -/
theorem IsQueuePage.of_hom {H : SimpleGraph W} {G : SimpleGraph V} {π : V → ℕ}
    (h : G.IsQueuePage π) (f : H →g G) : H.IsQueuePage (π ∘ f) :=
  (h.comap f).mono fun _ _ hadj ↦ f.map_adj hadj

/-- Pulling back along a graph embedding preserves `SimpleGraph.IsStackPage`. -/
theorem IsStackPage.of_embedding {H : SimpleGraph W} {G : SimpleGraph V} {π : V → ℕ}
    (h : G.IsStackPage π) (f : H ↪g G) : H.IsStackPage (π ∘ f) :=
  h.of_hom f.toHom

/-- Pulling back along a graph embedding preserves `SimpleGraph.IsQueuePage`. -/
theorem IsQueuePage.of_embedding {H : SimpleGraph W} {G : SimpleGraph V} {π : V → ℕ}
    (h : G.IsQueuePage π) (f : H ↪g G) : H.IsQueuePage (π ∘ f) :=
  h.of_hom f.toHom

/-- Pulling back along a graph copy preserves `SimpleGraph.IsStackPage`. -/
theorem IsStackPage.of_copy {H : SimpleGraph W} {G : SimpleGraph V} {π : V → ℕ}
    (h : G.IsStackPage π) (f : H.Copy G) : H.IsStackPage (π ∘ f) :=
  h.of_hom f.toHom

/-- Pulling back along a graph copy preserves `SimpleGraph.IsQueuePage`. -/
theorem IsQueuePage.of_copy {H : SimpleGraph W} {G : SimpleGraph V} {π : V → ℕ}
    (h : G.IsQueuePage π) (f : H.Copy G) : H.IsQueuePage (π ∘ f) :=
  h.of_hom f.toHom

/-- Graph isomorphisms preserve `SimpleGraph.IsStackPage`. -/
theorem Iso.isStackPage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {π : W → ℕ} :
    G.IsStackPage (π ∘ e) ↔ H.IsStackPage π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_hom e.toHom⟩
  have h' : H.IsStackPage ((π ∘ e) ∘ e.symm) := h.of_hom e.symm.toHom
  simpa [Function.comp_def] using h'

/-- Graph isomorphisms preserve `SimpleGraph.IsQueuePage`. -/
theorem Iso.isQueuePage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {π : W → ℕ} :
    G.IsQueuePage (π ∘ e) ↔ H.IsQueuePage π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_hom e.toHom⟩
  have h' : H.IsQueuePage ((π ∘ e) ∘ e.symm) := h.of_hom e.symm.toHom
  simpa [Function.comp_def] using h'

/-- The edgeless graph `⊥` is a stack page for every vertex placement. -/
theorem bot_isStackPage (π : V → ℕ) : (⊥ : SimpleGraph V).IsStackPage π :=
  fun _ _ _ _ hab ↦ False.elim hab

/-- The edgeless graph `⊥` is a queue page for every vertex placement. -/
theorem bot_isQueuePage (π : V → ℕ) : (⊥ : SimpleGraph V).IsQueuePage π :=
  fun _ _ _ _ hab ↦ False.elim hab

/-- Every graph on a subsingleton vertex type is a stack page for every placement. -/
theorem IsStackPage.of_subsingleton [Subsingleton V] (H : SimpleGraph V) (π : V → ℕ) :
    H.IsStackPage π :=
  fun a b _ _ hab ↦ (H.ne_of_adj hab (Subsingleton.elim a b)).elim

/-- Every graph on a subsingleton vertex type is a queue page for every placement. -/
theorem IsQueuePage.of_subsingleton [Subsingleton V] (H : SimpleGraph V) (π : V → ℕ) :
    H.IsQueuePage π :=
  fun a b _ _ hab ↦ (H.ne_of_adj hab (Subsingleton.elim a b)).elim

end PagePredicates

/-! ### 2. Stack Number and Queue Number -/

section StackQueueNumber

variable {V W : Type*}

/-- A simple graph `G` has *stack number at most `k`* (book thickness at most `k`) if there exist
an injective vertex placement `π : V → ℕ` and `k` stack pages `H 0, …, H (k - 1)` with respect to
`π` covering `G`. -/
def HasStackNumberLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ π : V → ℕ, Function.Injective π ∧ ∃ H : Fin k → SimpleGraph V,
    (∀ i, (H i).IsStackPage π) ∧ G ≤ ⨆ i, H i

/-- Definitional expansion of `SimpleGraph.HasStackNumberLe`. -/
theorem hasStackNumberLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasStackNumberLe k =
      (∃ π : V → ℕ, Function.Injective π ∧ ∃ H : Fin k → SimpleGraph V,
        (∀ i, (H i).IsStackPage π) ∧ G ≤ ⨆ i, H i) := rfl

/-- Logical characterization of `SimpleGraph.HasStackNumberLe`. -/
@[simp, grind =]
theorem hasStackNumberLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasStackNumberLe k ↔
      ∃ π : V → ℕ, Function.Injective π ∧ ∃ H : Fin k → SimpleGraph V,
        (∀ i, (H i).IsStackPage π) ∧ G ≤ ⨆ i, H i := Iff.rfl

/-- A simple graph `G` has *queue number at most `k`* if there exist an injective vertex placement
`π : V → ℕ` and `k` queue pages `H 0, …, H (k - 1)` with respect to `π` covering `G`. -/
def HasQueueNumberLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ π : V → ℕ, Function.Injective π ∧ ∃ H : Fin k → SimpleGraph V,
    (∀ i, (H i).IsQueuePage π) ∧ G ≤ ⨆ i, H i

/-- Definitional expansion of `SimpleGraph.HasQueueNumberLe`. -/
theorem hasQueueNumberLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasQueueNumberLe k =
      (∃ π : V → ℕ, Function.Injective π ∧ ∃ H : Fin k → SimpleGraph V,
        (∀ i, (H i).IsQueuePage π) ∧ G ≤ ⨆ i, H i) := rfl

/-- Logical characterization of `SimpleGraph.HasQueueNumberLe`. -/
@[simp, grind =]
theorem hasQueueNumberLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasQueueNumberLe k ↔
      ∃ π : V → ℕ, Function.Injective π ∧ ∃ H : Fin k → SimpleGraph V,
        (∀ i, (H i).IsQueuePage π) ∧ G ≤ ⨆ i, H i := Iff.rfl

/-- Spanning-subgraph monotonicity of `SimpleGraph.HasStackNumberLe`. -/
theorem HasStackNumberLe.mono {G' G : SimpleGraph V} {k : ℕ} (h : G.HasStackNumberLe k)
    (hle : G' ≤ G) : G'.HasStackNumberLe k :=
  let ⟨π, hπ, H, hH, hcov⟩ := h
  ⟨π, hπ, H, hH, hle.trans hcov⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.HasQueueNumberLe`. -/
theorem HasQueueNumberLe.mono {G' G : SimpleGraph V} {k : ℕ} (h : G.HasQueueNumberLe k)
    (hle : G' ≤ G) : G'.HasQueueNumberLe k :=
  let ⟨π, hπ, H, hH, hcov⟩ := h
  ⟨π, hπ, H, hH, hle.trans hcov⟩

private lemma sup_extend_fin {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (H : Fin k₁ → SimpleGraph V) :
    ⨆ i : Fin k₁, H i ≤
      ⨆ j : Fin k₂, if hj : j.val < k₁ then H ⟨j.val, hj⟩ else ⊥ := by
  refine iSup_le fun i ↦ ?_
  have hj : (⟨i.val, lt_of_lt_of_le i.isLt hle⟩ : Fin k₂).val < k₁ := i.isLt
  have heq :
      (if hj : (⟨i.val, lt_of_lt_of_le i.isLt hle⟩ : Fin k₂).val < k₁ then H ⟨i.val, hj⟩ else ⊥) =
        H i := dite_eq_left hj
  exact heq ▸ le_iSup (fun j : Fin k₂ ↦ if hj : j.val < k₁ then H ⟨j.val, hj⟩ else ⊥)
    ⟨i.val, lt_of_lt_of_le i.isLt hle⟩

/-- Monotonicity of `SimpleGraph.HasStackNumberLe` in the number of pages `k`. -/
theorem HasStackNumberLe.mono_stack {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : G.HasStackNumberLe k₁) (hle : k₁ ≤ k₂) : G.HasStackNumberLe k₂ := by
  obtain ⟨π, hπ, H, hH, hcov⟩ := h
  refine ⟨π, hπ, fun j ↦ if hj : j.val < k₁ then H ⟨j.val, hj⟩ else ⊥, fun j ↦ ?_,
    hcov.trans (sup_extend_fin hle H)⟩
  dsimp only
  split_ifs with hj
  · exact hH ⟨j.val, hj⟩
  · exact bot_isStackPage π

/-- Monotonicity of `SimpleGraph.HasQueueNumberLe` in the number of pages `k`. -/
theorem HasQueueNumberLe.mono_queue {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : G.HasQueueNumberLe k₁) (hle : k₁ ≤ k₂) : G.HasQueueNumberLe k₂ := by
  obtain ⟨π, hπ, H, hH, hcov⟩ := h
  refine ⟨π, hπ, fun j ↦ if hj : j.val < k₁ then H ⟨j.val, hj⟩ else ⊥, fun j ↦ ?_,
    hcov.trans (sup_extend_fin hle H)⟩
  dsimp only
  split_ifs with hj
  · exact hH ⟨j.val, hj⟩
  · exact bot_isQueuePage π

private lemma le_iSup_comap_of_copy {k : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H.Copy G) {P : Fin k → SimpleGraph V} (hcov : G ≤ ⨆ i, P i) :
    H ≤ ⨆ i, (P i).comap f := by
  intro a b hab
  have hadj : (⨆ i, P i).Adj (f a) (f b) := hcov (f.toHom.map_adj hab)
  rw [iSup_adj] at hadj ⊢
  exact hadj

/-- Pulling back along a graph copy preserves `SimpleGraph.HasStackNumberLe`. -/
theorem HasStackNumberLe.of_copy {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasStackNumberLe k) (f : H.Copy G) : H.HasStackNumberLe k := by
  obtain ⟨π, hπ, P, hP, hcov⟩ := h
  exact ⟨π ∘ f, hπ.comp f.injective, fun i ↦ (P i).comap f, fun i ↦ (hP i).comap f,
    le_iSup_comap_of_copy f hcov⟩

/-- Pulling back along a graph copy preserves `SimpleGraph.HasQueueNumberLe`. -/
theorem HasQueueNumberLe.of_copy {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasQueueNumberLe k) (f : H.Copy G) : H.HasQueueNumberLe k := by
  obtain ⟨π, hπ, P, hP, hcov⟩ := h
  exact ⟨π ∘ f, hπ.comp f.injective, fun i ↦ (P i).comap f, fun i ↦ (hP i).comap f,
    le_iSup_comap_of_copy f hcov⟩

/-- Pulling back along an induced graph embedding preserves `SimpleGraph.HasStackNumberLe`. -/
theorem HasStackNumberLe.of_embedding {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasStackNumberLe k) (f : H ↪g G) : H.HasStackNumberLe k :=
  h.of_copy f.toCopy

/-- Pulling back along an induced graph embedding preserves `SimpleGraph.HasQueueNumberLe`. -/
theorem HasQueueNumberLe.of_embedding {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasQueueNumberLe k) (f : H ↪g G) : H.HasQueueNumberLe k :=
  h.of_copy f.toCopy

/-- Graph containment `H ⊑ G` preserves `SimpleGraph.HasStackNumberLe` contravariantly. -/
theorem HasStackNumberLe.of_isContained {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasStackNumberLe k) (hHG : H ⊑ G) : H.HasStackNumberLe k :=
  let ⟨f⟩ := hHG
  h.of_copy f

/-- Graph containment `H ⊑ G` preserves `SimpleGraph.HasQueueNumberLe` contravariantly. -/
theorem HasQueueNumberLe.of_isContained {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasQueueNumberLe k) (hHG : H ⊑ G) : H.HasQueueNumberLe k :=
  let ⟨f⟩ := hHG
  h.of_copy f

/-- Every induced subgraph of a graph with stack number at most `k` has stack number at most `k`. -/
theorem HasStackNumberLe.induce {G : SimpleGraph V} {k : ℕ} (h : G.HasStackNumberLe k)
    (S : Set V) : (G.induce S).HasStackNumberLe k :=
  h.of_embedding (Embedding.induce S)

/-- Every induced subgraph of a graph with queue number at most `k` has queue number at most `k`. -/
theorem HasQueueNumberLe.induce {G : SimpleGraph V} {k : ℕ} (h : G.HasQueueNumberLe k)
    (S : Set V) : (G.induce S).HasQueueNumberLe k :=
  h.of_embedding (Embedding.induce S)

/-- Graph isomorphisms preserve `SimpleGraph.HasStackNumberLe`. -/
theorem Iso.hasStackNumberLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasStackNumberLe k ↔ H.HasStackNumberLe k :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Graph isomorphisms preserve `SimpleGraph.HasQueueNumberLe`. -/
theorem Iso.hasQueueNumberLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasQueueNumberLe k ↔ H.HasQueueNumberLe k :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- On any countable vertex type, the edgeless graph `⊥` has stack number at most `k` for every
`k : ℕ`. -/
theorem hasStackNumberLe_bot [Countable V] (k : ℕ) : (⊥ : SimpleGraph V).HasStackNumberLe k :=
  let ⟨π, hπ⟩ := exists_injective_nat V
  ⟨π, hπ, fun _ ↦ ⊥, fun _ ↦ bot_isStackPage π, bot_le⟩

/-- On any countable vertex type, the edgeless graph `⊥` has queue number at most `k` for every
`k : ℕ`. -/
theorem hasQueueNumberLe_bot [Countable V] (k : ℕ) : (⊥ : SimpleGraph V).HasQueueNumberLe k :=
  let ⟨π, hπ⟩ := exists_injective_nat V
  ⟨π, hπ, fun _ ↦ ⊥, fun _ ↦ bot_isQueuePage π, bot_le⟩

/-- On a countable vertex type, a graph has stack number `0` if and only if it is edgeless. -/
theorem hasStackNumberLe_zero_iff [Countable V] {G : SimpleGraph V} :
    G.HasStackNumberLe 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨_, _, _, _, hcov⟩ ↦ le_bot_iff.mp ?_, fun h ↦ h ▸ hasStackNumberLe_bot 0⟩
  simpa using hcov

/-- On a countable vertex type, a graph has queue number `0` if and only if it is edgeless. -/
theorem hasQueueNumberLe_zero_iff [Countable V] {G : SimpleGraph V} :
    G.HasQueueNumberLe 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨_, _, _, _, hcov⟩ ↦ le_bot_iff.mp ?_, fun h ↦ h ▸ hasQueueNumberLe_bot 0⟩
  simpa using hcov

/-- Every graph on a subsingleton vertex type has stack number at most `k` for every `k : ℕ`. -/
theorem hasStackNumberLe_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (k : ℕ) :
    G.HasStackNumberLe k := by
  rw [Subsingleton.elim G ⊥]
  exact hasStackNumberLe_bot k

/-- Every graph on a subsingleton vertex type has queue number at most `k` for every `k : ℕ`. -/
theorem hasQueueNumberLe_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (k : ℕ) :
    G.HasQueueNumberLe k := by
  rw [Subsingleton.elim G ⊥]
  exact hasQueueNumberLe_bot k

private lemma eq_iSup_inf {k : ℕ} {G : SimpleGraph V} {H : Fin k → SimpleGraph V}
    (hcov : G ≤ ⨆ i, H i) : G = ⨆ i, (G ⊓ H i) := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
  intro u v huv
  obtain ⟨i, hi⟩ := iSup_adj.mp (hcov huv)
  exact iSup_adj.mpr ⟨i, huv, hi⟩

/-- Exact decomposition characterization of `SimpleGraph.HasStackNumberLe` (with `G = ⨆ i, H i`).
-/
theorem hasStackNumberLe_iff_eq_iSup {G : SimpleGraph V} {k : ℕ} :
    G.HasStackNumberLe k ↔
      ∃ π : V → ℕ, Function.Injective π ∧ ∃ H : Fin k → SimpleGraph V,
        (∀ i, (H i).IsStackPage π) ∧ G = ⨆ i, H i := by
  refine ⟨fun ⟨π, hπ, H, hH, hcov⟩ ↦ ?_,
    fun ⟨π, hπ, H, hH, heq⟩ ↦ ⟨π, hπ, H, hH, heq.le⟩⟩
  exact ⟨π, hπ, fun i ↦ G ⊓ H i, fun i ↦ (hH i).mono inf_le_right, eq_iSup_inf hcov⟩

/-- Exact decomposition characterization of `SimpleGraph.HasQueueNumberLe` (with `G = ⨆ i, H i`).
-/
theorem hasQueueNumberLe_iff_eq_iSup {G : SimpleGraph V} {k : ℕ} :
    G.HasQueueNumberLe k ↔
      ∃ π : V → ℕ, Function.Injective π ∧ ∃ H : Fin k → SimpleGraph V,
        (∀ i, (H i).IsQueuePage π) ∧ G = ⨆ i, H i := by
  refine ⟨fun ⟨π, hπ, H, hH, hcov⟩ ↦ ?_,
    fun ⟨π, hπ, H, hH, heq⟩ ↦ ⟨π, hπ, H, hH, heq.le⟩⟩
  exact ⟨π, hπ, fun i ↦ G ⊓ H i, fun i ↦ (hH i).mono inf_le_right, eq_iSup_inf hcov⟩

private noncomputable def orderEquivFin [Fintype V] {π : V → ℕ}
    (hπ : Function.Injective π) : V ≃ Fin (Fintype.card V) :=
  let _ : DecidableEq V := Classical.decEq V
  let S : Finset ℕ := Finset.univ.image π
  have hcard : S.card = Fintype.card V :=
    (Finset.card_image_of_injective Finset.univ hπ).trans Finset.card_univ
  let φ : Fin (Fintype.card V) ≃o S := S.orderIsoOfFin hcard
  let f : V → Fin (Fintype.card V) :=
    fun v ↦ φ.symm ⟨π v, Finset.mem_image_of_mem π (Finset.mem_univ v)⟩
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    have heq : π u = π v := by
      simpa [f] using congrArg (fun x ↦ (φ x).val) huv
    exact hπ heq
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)

private lemma orderEquivFin_lt_iff [Fintype V] {π : V → ℕ} (hπ : Function.Injective π)
    (u v : V) : (orderEquivFin hπ u).val < (orderEquivFin hπ v).val ↔ π u < π v := by
  dsimp [orderEquivFin]
  change (Finset.orderIsoOfFin _ _).symm ⟨π u, _⟩ <
    (Finset.orderIsoOfFin _ _).symm ⟨π v, _⟩ ↔ π u < π v
  rw [OrderIso.lt_iff_lt]
  rfl

private lemma refine_disjoint_page_cover {k : ℕ} {G : SimpleGraph V} {P : Fin k → SimpleGraph V}
    (hcov : G ≤ ⨆ i, P i) :
    ∃ H : Fin k → SimpleGraph V,
      (∀ i, H i ≤ G) ∧ (∀ i, H i ≤ P i) ∧
      Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ G = ⨆ i, H i := by
  classical
  let idxSet : V → V → Finset (Fin k) :=
    fun u v ↦ Finset.univ.filter fun j : Fin k ↦ (P j).Adj u v
  have hidx_symm : ∀ u v : V, idxSet u v = idxSet v u := fun u v ↦ by
    ext j; simp [idxSet, adj_comm]
  let H : Fin k → SimpleGraph V := fun i ↦
    { Adj := fun u v ↦ G.Adj u v ∧ ∃ h : (idxSet u v).Nonempty, (idxSet u v).min' h = i
      symm := ⟨fun u v ⟨hadj, hne, hmin⟩ ↦ by
        have hne' : (idxSet v u).Nonempty := (hidx_symm u v) ▸ hne
        refine ⟨hadj.symm, hne', le_antisymm ?_ ?_⟩
        · rw [← hmin]
          exact Finset.min'_le _ _ ((hidx_symm u v) ▸ Finset.min'_mem _ hne)
        · rw [← hmin]
          exact Finset.min'_le _ _ ((hidx_symm u v).symm ▸ Finset.min'_mem _ hne')⟩
      loopless := ⟨fun v ⟨hadj, _⟩ ↦ G.loopless.irrefl v hadj⟩ }
  refine ⟨H, fun _ _ _ h ↦ h.1, fun i u v ⟨_, hne, hmin⟩ ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have hmem : i ∈ idxSet u v := hmin ▸ Finset.min'_mem (idxSet u v) hne
    exact (Finset.mem_filter.mp hmem).2
  · dsimp only
    rw [disjoint_left]
    rintro u v ⟨_, hne₁, hmin₁⟩ ⟨_, hne₂, hmin₂⟩
    have heq : i = j := hmin₁.symm.trans ((congrArg ((idxSet u v).min') rfl).trans hmin₂)
    exact hij heq
  · refine le_antisymm (fun u v huv ↦ ?_) (iSup_le fun _ _ _ h ↦ h.1)
    obtain ⟨j, hj⟩ := iSup_adj.mp (hcov huv)
    have hne : (idxSet u v).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    exact iSup_adj.mpr ⟨(idxSet u v).min' hne, huv, hne, rfl⟩

/-- Finite textbook equivalence for `SimpleGraph.HasStackNumberLe`: `G` has stack number at most
`k` iff some vertex bijection `e : V ≃ Fin |V|` and spanning subgraphs `H i ≤ G` cover `G` as
stack pages. -/
theorem hasStackNumberLe_iff_exists_equiv [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasStackNumberLe k ↔
      ∃ (e : V ≃ Fin (Fintype.card V)) (H : Fin k → SimpleGraph V),
        (∀ i, H i ≤ G) ∧ (∀ i, (H i).IsStackPage (Fin.val ∘ e)) ∧ G = ⨆ i, H i := by
  refine ⟨fun ⟨π, hπ, P, hP, hcov⟩ ↦ ?_,
    fun ⟨e, H, _, hH, heq⟩ ↦ ⟨Fin.val ∘ e, Fin.val_injective.comp e.injective, H, hH, heq.le⟩⟩
  obtain ⟨H, hHG, hHP, _, heq⟩ := refine_disjoint_page_cover hcov
  refine ⟨orderEquivFin hπ, H, hHG, fun i ↦ ?_, heq⟩
  exact ((hP i).mono (hHP i)).congr_lt fun u v huv ↦ (orderEquivFin_lt_iff hπ u v).mp huv

/-- Disjoint finite textbook equivalence for `SimpleGraph.HasStackNumberLe`. -/
theorem hasStackNumberLe_iff_exists_equiv_disjoint [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasStackNumberLe k ↔
      ∃ (e : V ≃ Fin (Fintype.card V)) (H : Fin k → SimpleGraph V),
        (∀ i, H i ≤ G) ∧ Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧
          (∀ i, (H i).IsStackPage (Fin.val ∘ e)) ∧ G = ⨆ i, H i := by
  refine ⟨fun ⟨π, hπ, P, hP, hcov⟩ ↦ ?_,
    fun ⟨e, H, _, _, hH, heq⟩ ↦ ⟨Fin.val ∘ e, Fin.val_injective.comp e.injective, H, hH, heq.le⟩⟩
  obtain ⟨H, hHG, hHP, hdisj, heq⟩ := refine_disjoint_page_cover hcov
  refine ⟨orderEquivFin hπ, H, hHG, hdisj, fun i ↦ ?_, heq⟩
  exact ((hP i).mono (hHP i)).congr_lt fun u v huv ↦ (orderEquivFin_lt_iff hπ u v).mp huv

/-- Finite textbook equivalence for `SimpleGraph.HasQueueNumberLe`: `G` has queue number at most
`k` iff some vertex bijection `e : V ≃ Fin |V|` and spanning subgraphs `H i ≤ G` cover `G` as
queue pages. -/
theorem hasQueueNumberLe_iff_exists_equiv [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasQueueNumberLe k ↔
      ∃ (e : V ≃ Fin (Fintype.card V)) (H : Fin k → SimpleGraph V),
        (∀ i, H i ≤ G) ∧ (∀ i, (H i).IsQueuePage (Fin.val ∘ e)) ∧ G = ⨆ i, H i := by
  refine ⟨fun ⟨π, hπ, P, hP, hcov⟩ ↦ ?_,
    fun ⟨e, H, _, hH, heq⟩ ↦ ⟨Fin.val ∘ e, Fin.val_injective.comp e.injective, H, hH, heq.le⟩⟩
  obtain ⟨H, hHG, hHP, _, heq⟩ := refine_disjoint_page_cover hcov
  refine ⟨orderEquivFin hπ, H, hHG, fun i ↦ ?_, heq⟩
  exact ((hP i).mono (hHP i)).congr_lt fun u v huv ↦ (orderEquivFin_lt_iff hπ u v).mp huv

/-- Disjoint finite textbook equivalence for `SimpleGraph.HasQueueNumberLe`. -/
theorem hasQueueNumberLe_iff_exists_equiv_disjoint [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasQueueNumberLe k ↔
      ∃ (e : V ≃ Fin (Fintype.card V)) (H : Fin k → SimpleGraph V),
        (∀ i, H i ≤ G) ∧ Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧
          (∀ i, (H i).IsQueuePage (Fin.val ∘ e)) ∧ G = ⨆ i, H i := by
  refine ⟨fun ⟨π, hπ, P, hP, hcov⟩ ↦ ?_,
    fun ⟨e, H, _, _, hH, heq⟩ ↦ ⟨Fin.val ∘ e, Fin.val_injective.comp e.injective, H, hH, heq.le⟩⟩
  obtain ⟨H, hHG, hHP, hdisj, heq⟩ := refine_disjoint_page_cover hcov
  refine ⟨orderEquivFin hπ, H, hHG, hdisj, fun i ↦ ?_, heq⟩
  exact ((hP i).mono (hHP i)).congr_lt fun u v huv ↦ (orderEquivFin_lt_iff hπ u v).mp huv

private lemma edgePartition_of_disjoint_iSup {k : ℕ} {G : SimpleGraph V}
    {H : Fin k → SimpleGraph V} (hdisj : Pairwise (fun i j ↦ Disjoint (H i) (H j)))
    (heq : G = ⨆ i, H i) :
    ∃ c : G.edgeSet → Fin k,
      ∀ i : Fin k,
        SimpleGraph.fromEdgeSet {x | ∃ hx : x ∈ G.edgeSet, c ⟨x, hx⟩ = i} = H i := by
  classical
  have hex : ∀ x : G.edgeSet, ∃ i : Fin k, x.val ∈ (H i).edgeSet := fun ⟨x, hx⟩ ↦ by
    have hx' : x ∈ (⨆ i, H i).edgeSet := heq ▸ hx
    rwa [edgeSet_iSup, Set.mem_iUnion] at hx'
  let c : G.edgeSet → Fin k := fun x ↦ Classical.choose (hex x)
  refine ⟨c, fun i ↦ ?_⟩
  ext u v
  rw [fromEdgeSet_adj]
  refine ⟨fun ⟨⟨hx, hc⟩, _⟩ ↦ ?_, fun huv ↦ ?_⟩
  · have hmem : s(u, v) ∈ (H (c ⟨s(u, v), hx⟩)).edgeSet := Classical.choose_spec (hex ⟨s(u, v), hx⟩)
    rw [hc] at hmem
    exact (H i).mem_edgeSet.mp hmem
  · have hx : s(u, v) ∈ G.edgeSet := by
      rw [heq]; exact (⨆ j, H j).mem_edgeSet.mpr (iSup_adj.mpr ⟨i, huv⟩)
    have hmem : s(u, v) ∈ (H (c ⟨s(u, v), hx⟩)).edgeSet := Classical.choose_spec (hex ⟨s(u, v), hx⟩)
    have hci : c ⟨s(u, v), hx⟩ = i := by
      by_contra hne
      exact ((disjoint_left.mp (hdisj hne)) u v ((H _).mem_edgeSet.mp hmem) huv).elim
    exact ⟨⟨hx, hci⟩, huv.ne⟩

private lemma le_iSup_fromEdgeSet {k : ℕ} {G : SimpleGraph V} (c : G.edgeSet → Fin k) :
    G ≤ ⨆ i : Fin k, SimpleGraph.fromEdgeSet {x | ∃ hx : x ∈ G.edgeSet, c ⟨x, hx⟩ = i} := by
  intro u v huv
  have hx : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr huv
  exact iSup_adj.mpr ⟨c ⟨s(u, v), hx⟩, (fromEdgeSet_adj (s := _)).mpr ⟨⟨hx, rfl⟩, huv.ne⟩⟩

/-- Finite edge-partition equivalence for `SimpleGraph.HasStackNumberLe`: `G` has stack number at
most `k` iff some vertex bijection `e : V ≃ Fin |V|` and edge coloring `c : G.edgeSet → Fin k`
induce `k` stack pages. -/
theorem hasStackNumberLe_iff_exists_equiv_edgePartition [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasStackNumberLe k ↔
      ∃ (e : V ≃ Fin (Fintype.card V)) (c : G.edgeSet → Fin k),
        ∀ i : Fin k,
          (SimpleGraph.fromEdgeSet {x | ∃ hx : x ∈ G.edgeSet, c ⟨x, hx⟩ = i}).IsStackPage
            (Fin.val ∘ e) := by
  refine ⟨fun h ↦ ?_, fun ⟨e, c, hc⟩ ↦ ?_⟩
  · obtain ⟨e, H, _, hdisj, hH, heq⟩ := hasStackNumberLe_iff_exists_equiv_disjoint.mp h
    obtain ⟨c, hc⟩ := edgePartition_of_disjoint_iSup hdisj heq
    exact ⟨e, c, fun i ↦ (hc i).symm ▸ hH i⟩
  · exact ⟨Fin.val ∘ e, Fin.val_injective.comp e.injective,
      fun i ↦ SimpleGraph.fromEdgeSet {x | ∃ hx : x ∈ G.edgeSet, c ⟨x, hx⟩ = i},
      hc, le_iSup_fromEdgeSet c⟩

/-- Finite edge-partition equivalence for `SimpleGraph.HasQueueNumberLe`: `G` has queue number at
most `k` iff some vertex bijection `e : V ≃ Fin |V|` and edge coloring `c : G.edgeSet → Fin k`
induce `k` queue pages. -/
theorem hasQueueNumberLe_iff_exists_equiv_edgePartition [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasQueueNumberLe k ↔
      ∃ (e : V ≃ Fin (Fintype.card V)) (c : G.edgeSet → Fin k),
        ∀ i : Fin k,
          (SimpleGraph.fromEdgeSet {x | ∃ hx : x ∈ G.edgeSet, c ⟨x, hx⟩ = i}).IsQueuePage
            (Fin.val ∘ e) := by
  refine ⟨fun h ↦ ?_, fun ⟨e, c, hc⟩ ↦ ?_⟩
  · obtain ⟨e, H, _, hdisj, hH, heq⟩ := hasQueueNumberLe_iff_exists_equiv_disjoint.mp h
    obtain ⟨c, hc⟩ := edgePartition_of_disjoint_iSup hdisj heq
    exact ⟨e, c, fun i ↦ (hc i).symm ▸ hH i⟩
  · exact ⟨Fin.val ∘ e, Fin.val_injective.comp e.injective,
      fun i ↦ SimpleGraph.fromEdgeSet {x | ∃ hx : x ∈ G.edgeSet, c ⟨x, hx⟩ = i},
      hc, le_iSup_fromEdgeSet c⟩

end StackQueueNumber

/-! ### 3. 1-Stack and `k`-Stack Edge and Maximum Average Degree Bounds -/

section StackBounds

variable {V : Type*}

private lemma card_edgeFinset_stackPage_fin_boundary {n : ℕ} (hn3 : 3 ≤ n)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hbd : ∀ a b : Fin n, H.Adj a b → a.val < b.val →
        b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = n - 1)) :
    #H.edgeFinset ≤ n := by
  let f : Sym2 (Fin n) → ℕ := Sym2.lift
    ⟨fun a b : Fin n ↦
      if a.val < b.val then (if b.val = a.val + 1 then a.val else n - 1)
      else if b.val < a.val then (if a.val = b.val + 1 then b.val else n - 1)
      else 0,
    fun a b ↦ by
      by_cases hab : a.val < b.val
      · have hba : ¬ (b.val < a.val) := not_lt_of_gt hab
        simp [hab, hba]
      · by_cases hba : b.val < a.val
        · simp [hab, hba]
        · have heq : a = b := Fin.ext (by omega)
          subst heq; simp⟩
  have hf_mem : ∀ e ∈ H.edgeFinset, f e ∈ Finset.range n := fun e he ↦ by
    induction e with
    | mk a b =>
      have hadj : H.Adj a b := mem_edgeFinset.mp he
      have hne : a ≠ b := hadj.ne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · simp only [f, Sym2.lift_mk, hlt, ↓reduceIte, Finset.mem_range]
        split_ifs with h1
        · omega
        · omega
      · have hnot : ¬ a.val < b.val := not_lt_of_gt hlt
        simp only [f, Sym2.lift_mk, hnot, hlt, ↓reduceIte, Finset.mem_range]
        split_ifs with h1
        · omega
        · omega
  have hf_inj : Set.InjOn f (H.edgeFinset : Set (Sym2 (Fin n))) := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ with
    | mk a₁ b₁ =>
      induction e₂ with
      | mk a₂ b₂ =>
        have hadj₁ : H.Adj a₁ b₁ := mem_edgeFinset.mp (Finset.mem_coe.mp he₁)
        have hadj₂ : H.Adj a₂ b₂ := mem_edgeFinset.mp (Finset.mem_coe.mp he₂)
        wlog hlt₁ : a₁.val < b₁.val generalizing a₁ b₁
        · have hlt₁' : b₁.val < a₁.val := by
            have := Fin.val_ne_of_ne hadj₁.ne; omega
          simpa [Sym2.eq_swap] using this b₁ a₁ (by simpa [Sym2.eq_swap] using he₁)
            (by simpa [Sym2.eq_swap] using heq) hadj₁.symm hlt₁'
        wlog hlt₂ : a₂.val < b₂.val generalizing a₂ b₂
        · have hlt₂' : b₂.val < a₂.val := by
            have := Fin.val_ne_of_ne hadj₂.ne; omega
          simpa [Sym2.eq_swap] using this b₂ a₂ (by simpa [Sym2.eq_swap] using he₂)
            hadj₂.symm (by simpa [Sym2.eq_swap] using heq) hlt₂'
        have h1 := hbd a₁ b₁ hadj₁ hlt₁
        have h2 := hbd a₂ b₂ hadj₂ hlt₂
        simp only [f, Sym2.lift_mk, hlt₁, hlt₂, ↓reduceIte] at heq
        rcases h1 with h1 | ⟨ha1, hb1⟩ <;> rcases h2 with h2 | ⟨ha2, hb2⟩
        · simp only [h1, h2, ↓reduceIte] at heq
          have ha : a₁ = a₂ := Fin.ext heq
          have hb : b₁ = b₂ := Fin.ext (by omega)
          rw [ha, hb]
        · have hne2 : b₂.val ≠ a₂.val + 1 := by omega
          simp only [h1, hne2, ↓reduceIte] at heq
          omega
        · have hne1 : b₁.val ≠ a₁.val + 1 := by omega
          simp only [hne1, h2, ↓reduceIte] at heq
          omega
        · have ha : a₁ = a₂ := Fin.ext (by omega)
          have hb : b₁ = b₂ := Fin.ext (by omega)
          rw [ha, hb]
  simpa using Finset.card_le_card_of_injOn f hf_mem hf_inj

private lemma card_edgeFinset_inter_sym2_le_of_stackPage {n : ℕ}
    (IH : ∀ m < n, ∀ (K : SimpleGraph (Fin m)) [DecidableRel K.Adj],
      K.IsStackPage Fin.val → 2 ≤ m → #K.edgeFinset + 3 ≤ 2 * m)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hH : H.IsStackPage Fin.val)
    {S : Finset (Fin n)} (hS_lt : #S < n) (hS_ge : 2 ≤ #S) :
    #(H.edgeFinset ∩ S.sym2) + 3 ≤ 2 * #S := by
  classical
  let φ : Fin #S ≃o S := S.orderIsoOfFin rfl
  let K : SimpleGraph (Fin #S) := (H.induce (S : Set (Fin n))).comap φ
  have hK_iso : K ≃g H.induce (S : Set (Fin n)) := Iso.comap φ.toEquiv _
  have hK_page : K.IsStackPage Fin.val := by
    have h1 : (H.induce (S : Set (Fin n))).IsStackPage (Fin.val ∘ Subtype.val) := hH.induce _
    have h2 : K.IsStackPage ((Fin.val ∘ Subtype.val) ∘ φ) := h1.comap φ
    exact h2.congr_lt fun i j hij ↦ by
      have hφ : φ i < φ j := φ.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hij)
      exact hφ
  have hK_bound := IH #S hS_lt K hK_page hS_ge
  have hcardK : #K.edgeFinset = #(H.edgeFinset ∩ S.sym2) := by
    rw [hK_iso.card_edgeFinset_eq]
    have hmap := map_edgeFinset_induce (s := (S : Set (Fin n))) (G := H)
    rw [Finset.toFinset_coe] at hmap
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map] at hc
    convert hc using 1
    congr!
  rwa [hcardK] at hK_bound

private lemma card_edgeFinset_stackPage_fin :
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.IsStackPage Fin.val → 2 ≤ n → #H.edgeFinset + 3 ≤ 2 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ hH hn
    classical
    by_cases hn2 : n = 2
    · subst hn2
      have hle := H.card_edgeFinset_le_card_choose_two
      simp only [Fintype.card_fin] at hle
      have hch : (2 : ℕ).choose 2 = 1 := by decide
      omega
    · have hn3 : 3 ≤ n := by omega
      by_cases hbd : ∀ a b : Fin n, H.Adj a b → a.val < b.val →
          b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = n - 1)
      · have hle := card_edgeFinset_stackPage_fin_boundary hn3 hbd
        omega
      · push Not at hbd
        obtain ⟨a, b, hab, hlt_ab, hne_succ, hne_ext⟩ := hbd
        have hgap : a.val + 2 ≤ b.val := by omega
        let S₁ : Finset (Fin n) := Finset.univ.filter fun x ↦ a.val ≤ x.val ∧ x.val ≤ b.val
        let S₂ : Finset (Fin n) := Finset.univ.filter fun x ↦ x.val ≤ a.val ∨ b.val ≤ x.val
        have hle_ab : a ≤ b := le_of_lt (Fin.mk_lt_mk.mpr hlt_ab)
        have hS₁_ge : 2 ≤ #S₁ := by
          have hsub : ({a, b} : Finset (Fin n)) ⊆ S₁ := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [S₁, hle_ab]
          have hpair : #({a, b} : Finset (Fin n)) = 2 :=
            Finset.card_pair (Fin.ne_of_val_ne (by omega))
          exact hpair ▸ Finset.card_le_card hsub
        have hS₂_ge : 2 ≤ #S₂ := by
          have hsub : ({a, b} : Finset (Fin n)) ⊆ S₂ := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [S₂]
          have hpair : #({a, b} : Finset (Fin n)) = 2 :=
            Finset.card_pair (Fin.ne_of_val_ne (by omega))
          exact hpair ▸ Finset.card_le_card hsub
        have hS₁_lt : #S₁ < n := by
          have hlt : #S₁ < #(Finset.univ : Finset (Fin n)) := by
            refine Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
            intro heq
            have h0 : (⟨0, by omega⟩ : Fin n) ∈ S₁ := heq.symm ▸ Finset.mem_univ _
            have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ S₁ := heq.symm ▸ Finset.mem_univ _
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hlast
            exact hne_ext (by omega) (by omega)
          simpa using hlt
        have hS₂_lt : #S₂ < n := by
          have hlt : #S₂ < #(Finset.univ : Finset (Fin n)) := by
            refine Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
            intro heq
            have hmid : (⟨a.val + 1, by omega⟩ : Fin n) ∈ S₂ := heq.symm ▸ Finset.mem_univ _
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hmid
            omega
          simpa using hlt
        have hsum_card : #S₁ + #S₂ = n + 2 := by
          have hunion : S₁ ∪ S₂ = Finset.univ := by
            ext x
            simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            omega
          have hinter : S₁ ∩ S₂ = {a, b} := by
            ext x
            simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [← Finset.card_union_add_card_inter, hunion, hinter, Finset.card_univ,
            Fintype.card_fin, Finset.card_pair (Fin.ne_of_val_ne (by omega))]
        have hE_cov : H.edgeFinset ⊆ (H.edgeFinset ∩ S₁.sym2) ∪ (H.edgeFinset ∩ S₂.sym2) := by
          intro e he
          induction e with
          | mk u v =>
            have huv : H.Adj u v := mem_edgeFinset.mp he
            wlog hlt_uv : u.val < v.val generalizing u v
            · have hlt_uv' : v.val < u.val := by
                have := Fin.val_ne_of_ne huv.ne; omega
              simpa [Sym2.eq_swap] using
                this v u (by simpa [Sym2.eq_swap] using he) huv.symm hlt_uv'
            simp only [Finset.mem_union, Finset.mem_inter, he, true_and, Finset.mk_mem_sym2_iff,
              S₁, S₂, Finset.mem_filter, Finset.mem_univ]
            by_contra hneither
            push Not at hneither
            rcases hneither with ⟨hnot1, hnot2⟩
            by_cases hu1 : a.val < u.val ∧ u.val < b.val
            · have hv_gt : b.val < v.val := by omega
              exact hH hab huv hu1.1 hu1.2 hv_gt
            · have hu_lt : u.val < a.val := by omega
              have hv_in : a.val < v.val ∧ v.val < b.val := by omega
              exact hH huv hab hu_lt hv_in.1 hv_in.2
        have hE_inter : s(a, b) ∈ (H.edgeFinset ∩ S₁.sym2) ∩ (H.edgeFinset ∩ S₂.sym2) := by
          have heab : s(a, b) ∈ H.edgeFinset := mem_edgeFinset.mpr hab
          simp [heab, S₁, S₂, hle_ab]
        have hE_sum : #H.edgeFinset + 1 ≤
            #(H.edgeFinset ∩ S₁.sym2) + #(H.edgeFinset ∩ S₂.sym2) := by
          have h1 : 1 ≤ #((H.edgeFinset ∩ S₁.sym2) ∩ (H.edgeFinset ∩ S₂.sym2)) :=
            Finset.card_pos.mpr ⟨s(a, b), hE_inter⟩
          have h2 := Finset.card_le_card hE_cov
          rw [← Finset.card_union_add_card_inter]
          omega
        have hb1 := card_edgeFinset_inter_sym2_le_of_stackPage ih hH hS₁_lt hS₁_ge
        have hb2 := card_edgeFinset_inter_sym2_le_of_stackPage ih hH hS₂_lt hS₂_ge
        omega

/-- **1-Stack Edge Bound**: Every stack page `H` on a finite vertex type `V` with `2 ≤ |V|`
satisfies `#H.edgeFinset + 3 ≤ 2 * Fintype.card V` (equivalently `#H.edgeFinset ≤ 2 * |V| - 3`). -/
theorem IsStackPage.card_edgeFinset_le [Fintype V] {H : SimpleGraph V} [Fintype H.edgeSet]
    {π : V → ℕ} (hH : H.IsStackPage π) (hπ : Function.Injective π) (hn : 2 ≤ Fintype.card V) :
    #H.edgeFinset + 3 ≤ 2 * Fintype.card V := by
  classical
  let e : V ≃ Fin (Fintype.card V) := orderEquivFin hπ
  let H' : SimpleGraph (Fin (Fintype.card V)) := H.comap e.symm
  have hiso : H' ≃g H := Iso.comap e.symm H
  have hH' : H'.IsStackPage Fin.val := by
    have hpage : H'.IsStackPage (π ∘ e.symm) := hH.comap e.symm
    exact hpage.congr_lt fun i j hij ↦ by
      have hij' : (orderEquivFin hπ (e.symm i)).val < (orderEquivFin hπ (e.symm j)).val := by
        simpa [e] using hij
      exact (orderEquivFin_lt_iff hπ (e.symm i) (e.symm j)).mp hij'
  have hbound := card_edgeFinset_stackPage_fin (Fintype.card V) H' hH' hn
  have hcard : #H'.edgeFinset = #H.edgeFinset := by
    simpa [edgeFinset_card] using Fintype.card_congr hiso.mapEdgeSet
  rwa [hcard] at hbound

/-- Augmenting any stack page on `Fin n` (with the standard order `Fin.val`) by the consecutive
spine edges `pathGraph n` preserves `SimpleGraph.IsStackPage`. -/
theorem isStackPage_sup_pathGraph {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.IsStackPage Fin.val) :
    (H ⊔ pathGraph n).IsStackPage Fin.val := by
  intro a b c d hab hcd hac hcb hbd
  rcases hab with hab | hab
  · rcases hcd with hcd | hcd
    · exact hH hab hcd hac hcb hbd
    · rw [pathGraph_adj] at hcd
      omega
  · rw [pathGraph_adj] at hab
    omega

/-- The path graph `pathGraph n` is a stack page with respect to `Fin.val`. -/
theorem isStackPage_pathGraph (n : ℕ) : (pathGraph n).IsStackPage Fin.val := by
  simpa using isStackPage_sup_pathGraph (H := (⊥ : SimpleGraph (Fin n))) (bot_isStackPage Fin.val)

/-- The path graph `pathGraph n` has exactly `n - 1` edges. -/
private lemma card_edgeFinset_pathGraph (n : ℕ) : #(pathGraph n).edgeFinset = n - 1 := by
  rw [← Finset.card_fin (n - 1)]
  symm
  refine Finset.card_bij
    (fun i _ ↦ s(⟨i.val, Nat.lt_of_lt_pred i.isLt⟩, ⟨i.val + 1, by omega⟩))
    (fun i _ ↦ mem_edgeFinset.mpr (pathGraph_adj.mpr (Or.inl rfl))) ?_ ?_
  · intro i₁ _ i₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (Fin.mk.inj h1)
    · have ha := Fin.mk.inj h1
      have hb := Fin.mk.inj h2
      omega
  · intro e he
    induction e with
    | mk u v =>
      have hadj : (pathGraph n).Adj u v := mem_edgeFinset.mp he
      rw [pathGraph_adj] at hadj
      rcases hadj with huv | hvu
      · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
        exact congrArg₂ (fun x y : Fin n ↦ s(x, y)) (Fin.ext rfl) (Fin.ext huv)
      · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [Sym2.eq_swap (a := u) (b := v)]
        exact congrArg₂ (fun x y : Fin n ↦ s(x, y)) (Fin.ext rfl) (Fin.ext hvu)

/-- **Spine-Disjoint Stack Page Bound**: If a stack page `H : SimpleGraph (Fin n)` (`2 ≤ n`) has no
consecutive spine edges (`Disjoint H (pathGraph n)`), then `#H.edgeFinset + 2 ≤ n` (equivalently
`#H.edgeFinset ≤ n - 2`). -/
theorem IsStackPage.card_edgeFinset_le_of_disjoint_pathGraph {n : ℕ} {H : SimpleGraph (Fin n)}
    [Fintype H.edgeSet] (hH : H.IsStackPage Fin.val) (hdisj : Disjoint H (pathGraph n))
    (hn : 2 ≤ n) : #H.edgeFinset + 2 ≤ n := by
  classical
  have hsup : (H ⊔ pathGraph n).IsStackPage Fin.val := isStackPage_sup_pathGraph hH
  have hbound := hsup.card_edgeFinset_le Fin.val_injective (by simpa using hn)
  have hedge : #(H ⊔ pathGraph n).edgeFinset = #H.edgeFinset + #(pathGraph n).edgeFinset := by
    have hdisj' : Disjoint H.edgeFinset (pathGraph n).edgeFinset := disjoint_edgeFinset.mpr hdisj
    have hsub : #H.edgeFinset + #(pathGraph n).edgeFinset =
        #(H.edgeFinset ∪ (pathGraph n).edgeFinset) :=
      (Finset.card_union_of_disjoint hdisj').symm
    rw [← edgeFinset_sup] at hsub
    simpa [edgeFinset_card] using hsub.symm
  rw [hedge, card_edgeFinset_pathGraph, Fintype.card_fin] at hbound
  omega

/-- **`k`-Stack Edge Bound**: Any finite graph on `V` (`2 ≤ |V|`) with stack number at most `k`
satisfies `#G.edgeFinset + 2 * k + 1 ≤ (k + 1) * Fintype.card V`. -/
theorem HasStackNumberLe.card_edgeFinset_le [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (hG : G.HasStackNumberLe k) (hn : 2 ≤ Fintype.card V) :
    #G.edgeFinset + 2 * k + 1 ≤ (k + 1) * Fintype.card V := by
  classical
  obtain ⟨e, H, _, hH, heq⟩ := hasStackNumberLe_iff_exists_equiv.mp hG
  let n : ℕ := Fintype.card V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let P : Fin k → SimpleGraph (Fin n) := fun i ↦ (H i).comap e.symm
  have hiso : G' ≃g G := Iso.comap e.symm G
  have hcardG : #G.edgeFinset = #G'.edgeFinset := by
    simpa [edgeFinset_card] using Fintype.card_congr hiso.symm.mapEdgeSet
  have hP_page : ∀ i, (P i).IsStackPage Fin.val := fun i ↦ by
    have h1 : (P i).IsStackPage ((Fin.val ∘ e) ∘ e.symm) := (hH i).comap e.symm
    simpa [Function.comp_def] using h1
  let Q : SimpleGraph (Fin n) := G' ⊓ pathGraph n
  let P' : Fin k → SimpleGraph (Fin n) := fun i ↦ P i \ pathGraph n
  have hcov' : G' ≤ Q ⊔ ⨆ i, P' i := by
    intro u v huv
    by_cases hsp : (pathGraph n).Adj u v
    · exact Or.inl ⟨huv, hsp⟩
    · have huv' : G.Adj (e.symm u) (e.symm v) := huv
      rw [heq, iSup_adj] at huv'
      obtain ⟨i, hi⟩ := huv'
      exact Or.inr (iSup_adj.mpr ⟨i, hi, hsp⟩)
  have hedge_cov :
      G'.edgeFinset ⊆ Q.edgeFinset ∪ Finset.univ.biUnion fun i ↦ (P' i).edgeFinset := by
    intro x hx
    induction x with
    | mk u v =>
      rcases hcov' (mem_edgeFinset.mp hx) with hQ | hP'
      · exact Finset.mem_union_left _ (mem_edgeFinset.mpr hQ)
      · obtain ⟨i, hi⟩ := iSup_adj.mp hP'
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_edgeFinset.mpr hi⟩)
  have hQ_le : #Q.edgeFinset ≤ n - 1 := by
    rw [← card_edgeFinset_pathGraph n]
    exact Finset.card_le_card (edgeFinset_mono inf_le_right)
  have hP'_le : ∀ i : Fin k, #(P' i).edgeFinset ≤ n - 2 := fun i ↦ by
    have hpage : (P' i).IsStackPage Fin.val := (hP_page i).mono sdiff_le
    have hdisj : Disjoint (P' i) (pathGraph n) := disjoint_left.mpr fun _ _ h ↦ h.2
    have hb := hpage.card_edgeFinset_le_of_disjoint_pathGraph hdisj hn
    omega
  have hsum : #G'.edgeFinset ≤ (n - 1) + k * (n - 2) := by
    calc #G'.edgeFinset
        ≤ #(Q.edgeFinset ∪ Finset.univ.biUnion fun i ↦ (P' i).edgeFinset) :=
          Finset.card_le_card hedge_cov
      _ ≤ #Q.edgeFinset + #(Finset.univ.biUnion fun i ↦ (P' i).edgeFinset) :=
          Finset.card_union_le _ _
      _ ≤ #Q.edgeFinset + ∑ i : Fin k, #(P' i).edgeFinset :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (n - 1) + ∑ _ : Fin k, (n - 2) :=
          Nat.add_le_add hQ_le (Finset.sum_le_sum fun i _ ↦ hP'_le i)
      _ = (n - 1) + k * (n - 2) := by simp
  have hk : k * (n - 2) + 2 * k = k * n := by
    calc k * (n - 2) + 2 * k
        = k * (n - 2) + k * 2 := by ring
      _ = k * ((n - 2) + 2) := (Nat.mul_add k (n - 2) 2).symm
      _ = k * n := by rw [Nat.sub_add_cancel hn]
  rw [hcardG]
  calc #G'.edgeFinset + 2 * k + 1
      ≤ (n - 1) + k * (n - 2) + 2 * k + 1 := by omega
    _ = (n - 1 + 1) + (k * (n - 2) + 2 * k) := by ring
    _ = n + k * n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hk]
    _ = (k + 1) * n := by ring

private lemma averageDegree_lt_of_two_mul_card_lt [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : ℝ} (hM : (2 * (#G.edgeFinset : ℝ)) < M * (Fintype.card V : ℝ)) :
    G.averageDegree < M := by
  rw [averageDegree_def, div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact hM

/-- Every nonempty finite graph with stack number at most `k` satisfies
`G.averageDegree < 2 * k + 2`. -/
theorem HasStackNumberLe.averageDegree_lt [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.HasStackNumberLe k) :
    G.averageDegree < 2 * (k : ℝ) + 2 := by
  refine averageDegree_lt_of_two_mul_card_lt ?_
  by_cases hV : 2 ≤ Fintype.card V
  · have hbound : (#G.edgeFinset : ℝ) + 2 * (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * (Fintype.card V : ℝ) := by
      exact_mod_cast hG.card_edgeFinset_le hV
    linarith
  · have hcard1 : Fintype.card V = 1 := by
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      omega
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have h0 : #G.edgeFinset = 0 := by
      rw [Finset.card_eq_zero, edgeFinset_eq_empty]
      exact Subsingleton.elim G ⊥
    rw [h0, hcard1]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast
    linarith

/-- Every finite graph with stack number at most `k` satisfies `G.maxAverageDegree < 2 * k + 2`. -/
theorem HasStackNumberLe.maxAverageDegree_lt [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasStackNumberLe k) : G.maxAverageDegree < 2 * (k : ℝ) + 2 := by
  cases isEmpty_or_nonempty V
  · rw [maxAverageDegree_eq_zero_of_isEmpty]
    positivity
  · classical
    rw [maxAverageDegree_lt_iff]
    intro S hS
    have : Nonempty (S : Set V) := hS.coe_sort
    rw [inducedAverageDegree_eq_averageDegree_induce]
    exact (hG.induce (S : Set V)).averageDegree_lt

end StackBounds

/-! ### 4. 1-Queue and `k`-Queue Edge and Maximum Average Degree Bounds -/

section QueueBounds

variable {V : Type*}

private lemma card_edgeFinset_queuePage_fin {n : ℕ} {H : SimpleGraph (Fin n)} [Fintype H.edgeSet]
    (hH : H.IsQueuePage Fin.val) (hn : 2 ≤ n) : #H.edgeFinset + 3 ≤ 2 * n := by
  let f : Sym2 (Fin n) → ℕ := Sym2.lift ⟨fun a b : Fin n ↦ a.val + b.val, fun _ _ ↦ add_comm _ _⟩
  have hf_mem : ∀ e ∈ H.edgeFinset, f e ∈ Finset.Icc 1 (2 * n - 3) := fun e he ↦ by
    induction e with
    | mk a b =>
      have hadj : H.Adj a b := mem_edgeFinset.mp he
      have hne : a.val ≠ b.val := Fin.val_ne_of_ne hadj.ne
      simp only [f, Sym2.lift_mk, Finset.mem_Icc]
      omega
  have hf_inj : Set.InjOn f (H.edgeFinset : Set (Sym2 (Fin n))) := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ with
    | mk a₁ b₁ =>
      induction e₂ with
      | mk a₂ b₂ =>
        have hadj₁ : H.Adj a₁ b₁ := mem_edgeFinset.mp (Finset.mem_coe.mp he₁)
        have hadj₂ : H.Adj a₂ b₂ := mem_edgeFinset.mp (Finset.mem_coe.mp he₂)
        wlog hlt₁ : a₁.val < b₁.val generalizing a₁ b₁
        · have hlt₁' : b₁.val < a₁.val := by
            have := Fin.val_ne_of_ne hadj₁.ne; omega
          simpa [Sym2.eq_swap] using this b₁ a₁ (by simpa [Sym2.eq_swap] using he₁)
            (by simpa [Sym2.eq_swap] using heq) hadj₁.symm hlt₁'
        wlog hlt₂ : a₂.val < b₂.val generalizing a₂ b₂
        · have hlt₂' : b₂.val < a₂.val := by
            have := Fin.val_ne_of_ne hadj₂.ne; omega
          simpa [Sym2.eq_swap] using this b₂ a₂ (by simpa [Sym2.eq_swap] using he₂)
            hadj₂.symm (by simpa [Sym2.eq_swap] using heq) hlt₂'
        simp only [f, Sym2.lift_mk] at heq
        rcases lt_trichotomy a₁.val a₂.val with ha | ha | ha
        · exact (hH hadj₁ hadj₂ ha hlt₂ (by omega)).elim
        · have h1 : a₁ = a₂ := Fin.ext ha
          have h2 : b₁ = b₂ := Fin.ext (by omega)
          rw [h1, h2]
        · exact (hH hadj₂ hadj₁ ha hlt₁ (by omega)).elim
  have hcard := Finset.card_le_card_of_injOn f hf_mem hf_inj
  rw [Nat.card_Icc] at hcard
  omega

/-- **1-Queue Edge Bound**: Every queue page `H` on a finite vertex type `V` with `2 ≤ |V|`
satisfies `#H.edgeFinset + 3 ≤ 2 * Fintype.card V` (equivalently `#H.edgeFinset ≤ 2 * |V| - 3`). -/
theorem IsQueuePage.card_edgeFinset_le [Fintype V] {H : SimpleGraph V} [Fintype H.edgeSet]
    {π : V → ℕ} (hH : H.IsQueuePage π) (hπ : Function.Injective π) (hn : 2 ≤ Fintype.card V) :
    #H.edgeFinset + 3 ≤ 2 * Fintype.card V := by
  classical
  let e : V ≃ Fin (Fintype.card V) := orderEquivFin hπ
  let H' : SimpleGraph (Fin (Fintype.card V)) := H.comap e.symm
  have hiso : H' ≃g H := Iso.comap e.symm H
  have hH' : H'.IsQueuePage Fin.val := by
    have hpage : H'.IsQueuePage (π ∘ e.symm) := hH.comap e.symm
    exact hpage.congr_lt fun i j hij ↦ by
      have hij' : (orderEquivFin hπ (e.symm i)).val < (orderEquivFin hπ (e.symm j)).val := by
        simpa [e] using hij
      exact (orderEquivFin_lt_iff hπ (e.symm i) (e.symm j)).mp hij'
  have hbound := card_edgeFinset_queuePage_fin hH' hn
  have hcard : #H'.edgeFinset = #H.edgeFinset := by
    simpa [edgeFinset_card] using Fintype.card_congr hiso.mapEdgeSet
  rwa [hcard] at hbound

/-- **`k`-Queue Edge Bound**: Any finite graph on `V` (`2 ≤ |V|`) with queue number at most `k`
satisfies `#G.edgeFinset + 3 * k ≤ 2 * k * Fintype.card V`. -/
theorem HasQueueNumberLe.card_edgeFinset_le [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (hG : G.HasQueueNumberLe k) (hn : 2 ≤ Fintype.card V) :
    #G.edgeFinset + 3 * k ≤ 2 * k * Fintype.card V := by
  classical
  obtain ⟨π, hπ, H, hH, hcov⟩ := hG
  have hsub : G.edgeFinset ⊆ Finset.univ.biUnion fun i : Fin k ↦ (H i).edgeFinset := by
    intro e he
    induction e with
    | mk u v =>
      obtain ⟨i, hi⟩ := iSup_adj.mp (hcov (mem_edgeFinset.mp he))
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_edgeFinset.mpr hi⟩
  have hcard_le : #G.edgeFinset ≤ ∑ i : Fin k, #(H i).edgeFinset :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_bound : (∑ i : Fin k, #(H i).edgeFinset) + 3 * k ≤ 2 * k * Fintype.card V := by
    have hterm : ∀ i : Fin k, #(H i).edgeFinset + 3 ≤ 2 * Fintype.card V :=
      fun i ↦ (hH i).card_edgeFinset_le hπ hn
    calc (∑ i : Fin k, #(H i).edgeFinset) + 3 * k
        = (∑ i : Fin k, #(H i).edgeFinset) + ∑ _ : Fin k, 3 := by simp [mul_comm]
      _ = ∑ i : Fin k, (#(H i).edgeFinset + 3) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _ : Fin k, 2 * Fintype.card V := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * k * Fintype.card V := by simp; ring
  omega

/-- Every nonempty finite graph with queue number at most `k` (`1 ≤ k`) satisfies
`G.averageDegree < 4 * k`. -/
theorem HasQueueNumberLe.averageDegree_lt [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hG : G.HasQueueNumberLe k) :
    G.averageDegree < 4 * (k : ℝ) := by
  refine averageDegree_lt_of_two_mul_card_lt ?_
  by_cases hV : 2 ≤ Fintype.card V
  · have hbound : (#G.edgeFinset : ℝ) + 3 * (k : ℝ) ≤
        2 * (k : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast hG.card_edgeFinset_le hV
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith
  · have hcard1 : Fintype.card V = 1 := by
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      omega
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have h0 : #G.edgeFinset = 0 := by
      rw [Finset.card_eq_zero, edgeFinset_eq_empty]
      exact Subsingleton.elim G ⊥
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [h0, hcard1]
    push_cast
    linarith

/-- Every finite graph with queue number at most `k` (`1 ≤ k`) satisfies
`G.maxAverageDegree < 4 * k`. -/
theorem HasQueueNumberLe.maxAverageDegree_lt [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hG : G.HasQueueNumberLe k) : G.maxAverageDegree < 4 * (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  cases isEmpty_or_nonempty V
  · rw [maxAverageDegree_eq_zero_of_isEmpty]
    linarith
  · classical
    rw [maxAverageDegree_lt_iff]
    intro S hS
    have : Nonempty (S : Set V) := hS.coe_sort
    rw [inducedAverageDegree_eq_averageDegree_induce]
    exact (hG.induce (S : Set V)).averageDegree_lt hk

end QueueBounds

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Complete graph `K_4` admits a `2`-stack layout. -/
theorem hasStackNumberLe_two_completeGraph_fin_four :
    (completeGraph (Fin 4)).HasStackNumberLe 2 := by
  let H₀ : SimpleGraph (Fin 4) :=
    { Adj := fun x y ↦ x ≠ y ∧ ¬ ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1))
      symm := ⟨fun x y ⟨hne, hnot⟩ ↦ ⟨hne.symm, by tauto⟩⟩ }
  let H₁ : SimpleGraph (Fin 4) :=
    { Adj := fun x y ↦ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1)
      symm := ⟨fun _ _ h ↦ by tauto⟩ }
  refine ⟨Fin.val, Fin.val_injective, ![H₀, H₁], fun i ↦ ?_, fun x y hxy ↦ ?_⟩
  · fin_cases i
    · intro a b c d _ hcd hac hcb hbd
      have hc1 : c = 1 := Fin.ext (by omega)
      have hd3 : d = 3 := Fin.ext (by omega)
      exact hcd.2 (Or.inl ⟨hc1, hd3⟩)
    · intro a b c d hab hcd hac hcb hbd
      have ha0 : a = 0 := Fin.ext (by omega)
      have hb2 : b = 2 := Fin.ext (by omega)
      subst ha0; subst hb2
      simp [H₁] at hab
  · by_cases h13 : (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1)
    · exact iSup_adj.mpr ⟨1, h13⟩
    · exact iSup_adj.mpr ⟨0, hxy, h13⟩

/-- Complete graph `K_4` has no `1`-stack layout (by the 1-stack edge bound `#E ≤ 2 * 4 - 3 = 5`,
since `#E(K_4) = 6`). -/
theorem not_hasStackNumberLe_one_completeGraph_fin_four :
    ¬ (completeGraph (Fin 4)).HasStackNumberLe 1 := by
  intro h
  have hbound := h.card_edgeFinset_le (by simp)
  have hcard : #(completeGraph (Fin 4)).edgeFinset = 6 := by
    simpa [completeGraph] using
      (card_edgeFinset_top_eq_card_choose_two (V := Fin 4)).trans (by decide)
  rw [hcard, Fintype.card_fin] at hbound
  omega

/-- Complete graph `K_4` admits a `2`-queue layout. -/
theorem hasQueueNumberLe_two_completeGraph_fin_four :
    (completeGraph (Fin 4)).HasQueueNumberLe 2 := by
  let H₀ : SimpleGraph (Fin 4) :=
    { Adj := fun x y ↦ x ≠ y ∧ ¬ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))
      symm := ⟨fun x y ⟨hne, hnot⟩ ↦ ⟨hne.symm, by tauto⟩⟩ }
  let H₁ : SimpleGraph (Fin 4) :=
    { Adj := fun x y ↦ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
      symm := ⟨fun _ _ h ↦ by tauto⟩ }
  refine ⟨Fin.val, Fin.val_injective, ![H₀, H₁], fun i ↦ ?_, fun x y hxy ↦ ?_⟩
  · fin_cases i
    · intro a b c d _ hcd hac hcd' hdb
      have hc1 : c = 1 := Fin.ext (by omega)
      have hd2 : d = 2 := Fin.ext (by omega)
      exact hcd.2 (Or.inl ⟨hc1, hd2⟩)
    · intro a b c d hab hcd hac hcd' hdb
      have ha0 : a = 0 := Fin.ext (by omega)
      have hb3 : b = 3 := Fin.ext (by omega)
      subst ha0; subst hb3
      simp [H₁] at hab
  · by_cases h12 : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    · exact iSup_adj.mpr ⟨1, h12⟩
    · exact iSup_adj.mpr ⟨0, hxy, h12⟩

/-- Complete graph `K_4` has no `1`-queue layout (by the 1-queue edge bound `#E ≤ 2 * 4 - 3 = 5`,
since `#E(K_4) = 6`). -/
theorem not_hasQueueNumberLe_one_completeGraph_fin_four :
    ¬ (completeGraph (Fin 4)).HasQueueNumberLe 1 := by
  intro h
  have hbound := h.card_edgeFinset_le (by simp)
  have hcard : #(completeGraph (Fin 4)).edgeFinset = 6 := by
    simpa [completeGraph] using
      (card_edgeFinset_top_eq_card_choose_two (V := Fin 4)).trans (by decide)
  rw [hcard, Fintype.card_fin] at hbound
  omega

/-- The `4`-cycle `cycleGraph 4` admits a `1`-stack layout. -/
theorem hasStackNumberLe_one_cycleGraph_four : (cycleGraph 4).HasStackNumberLe 1 := by
  refine ⟨Fin.val, Fin.val_injective, fun _ ↦ cycleGraph 4, fun _ a b c d hab _ hac hcb hbd ↦ ?_,
    fun _ _ h ↦ iSup_adj.mpr ⟨0, h⟩⟩
  have ha0 : a = 0 := Fin.ext (by omega)
  have hb2 : b = 2 := Fin.ext (by omega)
  subst ha0; subst hb2
  have : ¬ (cycleGraph 4).Adj 0 2 := by decide
  exact this hab

/-- The `4`-cycle `cycleGraph 4` admits a `1`-queue layout (via the vertex order `0, 1, 3, 2`). -/
theorem hasQueueNumberLe_one_cycleGraph_four : (cycleGraph 4).HasQueueNumberLe 1 := by
  let π : Fin 4 → ℕ := Fin.val ∘ Equiv.swap (2 : Fin 4) 3
  have hπ : Function.Injective π := Fin.val_injective.comp (Equiv.swap (2 : Fin 4) 3).injective
  refine ⟨π, hπ, fun _ ↦ cycleGraph 4, fun _ a b c d hab _ hac hcd' hdb ↦ ?_,
    fun _ _ h ↦ iSup_adj.mpr ⟨0, h⟩⟩
  have hlt : π b < 4 := ((Equiv.swap (2 : Fin 4) 3) b).isLt
  have hπ0 : π a = 0 := by omega
  have hπ3 : π b = 3 := by omega
  have ha0 : a = 0 := hπ (by simpa [π, Equiv.swap_apply_of_ne_of_ne] using hπ0)
  have hb2 : b = 2 := hπ (by simpa [π, Equiv.swap_apply_left] using hπ3)
  subst ha0; subst hb2
  have : ¬ (cycleGraph 4).Adj 0 2 := by decide
  exact this hab

end Witnesses

end SimpleGraph
