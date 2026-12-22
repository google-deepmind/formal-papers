module

public import PaperLib.Combinatorics.ErdosHajnal.Basic

/-!
# Cochromatic Numbers, $p$-Split Graphs, and the Chudnovsky–Seymour Theorem

Reusable Layer-3 theory of disjoint unions of cliques $n K_l$, common-neighbor and
common-non-neighbor induced subgraphs, cochromatic numbers $\zeta(G)$, $(a, b)$-split and
$p$-split graphs, and the unconditional Chudnovsky–Seymour theorem: every finite
$(n K_a, \overline{m K_b})$-free graph is $p$-split for a uniform constant $p = p(n, m, a, b)$.

## Main declarations

- `SimpleGraph.disjCliques`, `SimpleGraph.disjCliquesOneIsoTop`,
  `SimpleGraph.disjCliquesRightOneIsoBot`, `SimpleGraph.disjCliquesEmbeddingOfLe`,
  `SimpleGraph.nonNeighborsSet`, `SimpleGraph.commonNeighborsSet`.
- `SimpleGraph.IsCliqueOrIndepSet`, `SimpleGraph.HasCochromaticNumberLE`,
  `SimpleGraph.hasCochromaticNumberLE_iff_exists_disjoint`, `SimpleGraph.cochromaticNumber`,
  `SimpleGraph.cochromaticNumber_le_coe_iff`, `SimpleGraph.cochromaticNumber_le_chromaticNumber`.
- `SimpleGraph.IsABSplit`, `SimpleGraph.IsPSplit`, `SimpleGraph.isABSplit_iff_exists_cover`,
  `SimpleGraph.isPSplit_of_iUnion_eq_univ`, `SimpleGraph.HasCochromaticNumberLE.isPSplit_add_one`,
  `SimpleGraph.IsPSplit.hasCochromaticNumberLE_of_forall_induce_colorable`.
- `SimpleGraph.exists_isPSplit_of_disjCliques_free`,
  `SimpleGraph.exists_isPSplit_of_disjCliques_free_symm`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Disjoint Unions of Cliques and Common (Non-)Neighbors -/

section DisjCliques

variable {V V₁ V₂ W : Type*}

/-- The disjoint union $n K_l$ of `n` complete graphs of order `l`, on `Fin n × Fin l`. -/
def disjCliques (n l : ℕ) : SimpleGraph (Fin n × Fin l) :=
  ⟨fun a b ↦ a.1 = b.1 ∧ a.2 ≠ b.2, ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, ⟨fun _ h ↦ h.2 rfl⟩⟩

/-- Decidability of adjacency in `disjCliques n l`. -/
instance instDecidableRelDisjCliquesAdj (n l : ℕ) : DecidableRel (disjCliques n l).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a.1 = b.1 ∧ a.2 ≠ b.2))

@[simp, grind =] lemma disjCliques_adj (n l : ℕ) (a b : Fin n × Fin l) :
    (disjCliques n l).Adj a b ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := Iff.rfl

/-- One disjoint copy of $K_l$ is isomorphic to the complete graph on `Fin l`. -/
def disjCliquesOneIsoTop (l : ℕ) : disjCliques 1 l ≃g (⊤ : SimpleGraph (Fin l)) :=
  ⟨⟨Prod.snd, fun j ↦ (0, j), fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl, fun _ ↦ rfl⟩,
    fun {a b} ↦ by simp [Subsingleton.elim a.1 b.1]⟩

@[simp] lemma disjCliquesOneIsoTop_apply (l : ℕ) (p : Fin 1 × Fin l) :
    disjCliquesOneIsoTop l p = p.2 := rfl

@[simp] lemma disjCliquesOneIsoTop_symm_apply (l : ℕ) (j : Fin l) :
    (disjCliquesOneIsoTop l).symm j = (0, j) := rfl

/-- `n` disjoint copies of $K_1$ are isomorphic to the edgeless graph on `Fin n`. -/
def disjCliquesRightOneIsoBot (n : ℕ) : disjCliques n 1 ≃g (⊥ : SimpleGraph (Fin n)) :=
  ⟨⟨Prod.fst, fun i ↦ (i, 0), fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _), fun _ ↦ rfl⟩,
    fun {a b} ↦ by simp [Subsingleton.elim a.2 b.2]⟩

@[simp] lemma disjCliquesRightOneIsoBot_apply (n : ℕ) (p : Fin n × Fin 1) :
    disjCliquesRightOneIsoBot n p = p.1 := rfl

@[simp] lemma disjCliquesRightOneIsoBot_symm_apply (n : ℕ) (i : Fin n) :
    (disjCliquesRightOneIsoBot n).symm i = (i, 0) := rfl

/-- Monotonicity embedding $n_1 K_{l_1} \hookrightarrow n_2 K_{l_2}$ for $n_1 \le n_2$,
$l_1 \le l_2$. -/
def disjCliquesEmbeddingOfLe {n₁ n₂ l₁ l₂ : ℕ} (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂) :
    disjCliques n₁ l₁ ↪g disjCliques n₂ l₂ :=
  ⟨⟨fun p ↦ (Fin.castLE hn p.1, Fin.castLE hl p.2), fun _ _ h ↦
      Prod.ext (Fin.castLE_injective hn (Prod.mk.inj h).1)
        (Fin.castLE_injective hl (Prod.mk.inj h).2)⟩,
    fun {a b} ↦ by
      change (Fin.castLE hn a.1 = Fin.castLE hn b.1 ∧ Fin.castLE hl a.2 ≠ Fin.castLE hl b.2) ↔ _
      simp [Fin.ext_iff]⟩

@[simp] lemma disjCliquesEmbeddingOfLe_apply {n₁ n₂ l₁ l₂ : ℕ} (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂)
    (p : Fin n₁ × Fin l₁) :
    disjCliquesEmbeddingOfLe hn hl p = (Fin.castLE hn p.1, Fin.castLE hl p.2) := rfl

/-- Every graph contains every graph on an empty vertex type as an induced subgraph. -/
lemma not_isInducedSubgraphFree_of_isEmpty [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    ¬ G.IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff]
  exact ⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩⟩

lemma not_isInducedSubgraphFree_disjCliques_zero_left (G : SimpleGraph V) (l : ℕ) :
    ¬ G.IsInducedSubgraphFree (disjCliques 0 l) := not_isInducedSubgraphFree_of_isEmpty G _

lemma not_isInducedSubgraphFree_disjCliques_zero_right (G : SimpleGraph V) (n : ℕ) :
    ¬ G.IsInducedSubgraphFree (disjCliques n 0) := not_isInducedSubgraphFree_of_isEmpty G _

/-- A graph is induced-$K_a$-free if and only if it is `a`-clique-free. -/
lemma isInducedSubgraphFree_top_iff_cliqueFree (G : SimpleGraph V) (a : ℕ) :
    G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin a)) ↔ G.CliqueFree a := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ⟨fun f ↦ ?_⟩⟩
  · classical
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (by simp [hs.card_eq] : Fintype.card s = a)
    refine h.false ⟨⟨fun i ↦ (e.symm i).val, fun _ _ hij ↦ e.symm.injective (Subtype.ext hij)⟩,
      fun {i j} ↦ ⟨fun hadj hij ↦ G.loopless.irrefl _ (hij ▸ hadj), fun hne ↦
        hs.isClique (e.symm i).property (e.symm j).property (fun heq ↦ hne (e.symm.injective
            (Subtype.ext heq)))⟩⟩
  · classical
    let s : Finset V := Finset.univ.image f
    have hcl : G.IsClique (s : Set V) := by
      rintro _ ha _ hb hab
      simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
      exact f.map_rel_iff'.mpr (fun hij ↦ hab (congrArg f hij))
    exact h s ⟨hcl, by rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]⟩

lemma isInducedSubgraphFree_disjCliques_one_iff_cliqueFree (G : SimpleGraph V) (a : ℕ) :
    G.IsInducedSubgraphFree (disjCliques 1 a) ↔ G.CliqueFree a :=
  (Iso.isInducedSubgraphFree_iff_right G (disjCliquesOneIsoTop a)).trans
    (isInducedSubgraphFree_top_iff_cliqueFree G a)

/-- The set of vertices outside `S` that are non-adjacent in `G` to every vertex of `S`. -/
def nonNeighborsSet (G : SimpleGraph V) (S : Set V) : Set V := {v | v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u}

lemma nonNeighborsSet_def (G : SimpleGraph V) (S : Set V) :
    G.nonNeighborsSet S = {v | v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u} := rfl

@[simp, grind =] lemma mem_nonNeighborsSet {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ G.nonNeighborsSet S ↔ v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u := Iff.rfl

@[simp, grind =] lemma nonNeighborsSet_empty (G : SimpleGraph V) :
    G.nonNeighborsSet ∅ = Set.univ := by ext v; simp

lemma nonNeighborsSet_insert (G : SimpleGraph V) (c : V) (S : Set V) :
    G.nonNeighborsSet (insert c S) = G.nonNeighborsSet S ∩ G.nonNeighborsSet {c} := by
  ext v; simp only [Set.mem_inter_iff, mem_nonNeighborsSet, Set.mem_insert_iff, not_or,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]; tauto

/-- The set of vertices outside `S` that are adjacent in `G` to every vertex of `S`. -/
def commonNeighborsSet (G : SimpleGraph V) (S : Set V) : Set V := {v | v ∉ S ∧ ∀ u ∈ S, G.Adj v u}

lemma commonNeighborsSet_def (G : SimpleGraph V) (S : Set V) :
    G.commonNeighborsSet S = {v | v ∉ S ∧ ∀ u ∈ S, G.Adj v u} := rfl

@[simp, grind =] lemma mem_commonNeighborsSet {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ G.commonNeighborsSet S ↔ v ∉ S ∧ ∀ u ∈ S, G.Adj v u := Iff.rfl

@[simp, grind =] lemma commonNeighborsSet_empty (G : SimpleGraph V) :
    G.commonNeighborsSet ∅ = Set.univ := by ext v; simp

lemma commonNeighborsSet_insert (G : SimpleGraph V) (c : V) (S : Set V) :
    G.commonNeighborsSet (insert c S) = G.commonNeighborsSet S ∩ G.neighborSet c := by
  ext v; simp only [Set.mem_inter_iff, mem_commonNeighborsSet, Set.mem_insert_iff, not_or,
    forall_eq_or_imp, mem_neighborSet]
  exact ⟨fun ⟨⟨_, hvS⟩, hvc, hS⟩ ↦ ⟨⟨hvS, hS⟩, hvc.symm⟩,
    fun ⟨⟨hvS, hS⟩, hcv⟩ ↦ ⟨⟨(G.ne_of_adj hcv).symm, hvS⟩, hcv.symm, hS⟩⟩

@[simp, grind =] lemma nonNeighborsSet_compl (G : SimpleGraph V) (S : Set V) :
    Gᶜ.nonNeighborsSet S = G.commonNeighborsSet S := by
  ext v; simp only [mem_nonNeighborsSet, mem_commonNeighborsSet, compl_adj, not_and, not_not]
  exact and_congr_right fun hvS ↦ forall₂_congr fun u huS ↦
    ⟨fun h ↦ h (fun hvu ↦ hvS (hvu ▸ huS)), fun h _ ↦ h⟩

@[simp, grind =] lemma commonNeighborsSet_compl (G : SimpleGraph V) (S : Set V) :
    Gᶜ.commonNeighborsSet S = G.nonNeighborsSet S := by rw [← nonNeighborsSet_compl, compl_compl]

private def embeddingCompl {G : SimpleGraph V₁} {H : SimpleGraph V₂} (f : G ↪g H) : Gᶜ ↪g Hᶜ :=
  ⟨f.toEmbedding, fun {_ _} ↦ by simp [compl_adj, f.injective.eq_iff]⟩

private def embeddingOfComplLeft {G : SimpleGraph V₁} {H : SimpleGraph V₂} (f : Gᶜ ↪g H) :
    G ↪g Hᶜ :=
  ⟨f.toEmbedding, fun {a b} ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · have h := f.map_rel_iff' (a := a) (b := b)
      simp only [compl_adj, ne_eq, f.toEmbedding.injective.eq_iff, hab, not_false_eq_true,
        true_and] at h ⊢
      exact not_iff_comm.mp h.symm⟩

private lemma compl_free_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    Gᶜ.IsInducedSubgraphFree H ↔ G.IsInducedSubgraphFree Hᶜ := by
  simpa only [compl_compl] using isInducedSubgraphFree_compl_iff G Hᶜ

private lemma exists_embedding_disjCliques_succ_of_nonNeighbors {G : SimpleGraph V} {n a : ℕ}
    (f : disjCliques n a ↪g G) {K : Finset V} (hK : G.IsNClique a K)
    (hdisj : ∀ v ∈ K, ∀ x : Fin n × Fin a, v ≠ f x ∧ ¬ G.Adj v (f x)) :
    Nonempty (disjCliques (n + 1) a ↪g G) := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (by simp [hK.card_eq] : Fintype.card K = a)
  let g : Fin (n + 1) × Fin a → V := fun p ↦ Fin.lastCases (e.symm p.2).val (fun i ↦ f (i, p.2)) p.1
  have hginj : Function.Injective g := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    induction i₁ using Fin.lastCases <;> induction i₂ using Fin.lastCases <;>
      simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · exact Prod.ext rfl (e.symm.injective (Subtype.ext h))
    · exact absurd h (hdisj _ (e.symm j₁).property _).1
    · exact absurd h.symm (hdisj _ (e.symm j₂).property _).1
    · rcases Prod.mk.inj (f.injective h) with ⟨hi, hj⟩; exact Prod.ext (congrArg Fin.castSucc hi) hj
  refine ⟨⟨⟨g, hginj⟩, fun {p₁ p₂} ↦ ?_⟩⟩
  rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩; change G.Adj (g (i₁, j₁)) (g (i₂, j₂)) ↔ _
  induction i₁ using Fin.lastCases <;> induction i₂ using Fin.lastCases
  · simp only [g, Fin.lastCases_last, disjCliques_adj, true_and]
    exact ⟨fun hadj hij ↦ G.loopless.irrefl _ (hij ▸ hadj), fun hne ↦
      hK.isClique (e.symm j₁).property (e.symm j₂).property (fun h ↦ hne (e.symm.injective
          (Subtype.ext h)))⟩
  · simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, disjCliques_adj,
      (Fin.castSucc_lt_last _).ne', false_and, iff_false]; exact (hdisj _ (e.symm j₁).property _).2
  · simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, disjCliques_adj,
      (Fin.castSucc_lt_last _).ne, false_and, iff_false]
    exact fun hadj ↦ (hdisj _ (e.symm j₂).property _).2 hadj.symm
  · simp only [g, Fin.lastCases_castSucc, disjCliques_adj, (Fin.castSucc_injective n).eq_iff]
    exact f.map_rel_iff'

/-- If `G` is `(n + 1) K_a`-free and `S` is an `a`-clique of `G`, then the induced subgraph on the
common non-neighbors of `S` is `n K_a`-free. -/
lemma IsInducedSubgraphFree.disjCliques_nonNeighborsSet {G : SimpleGraph V} {n a : ℕ}
    (hfree : G.IsInducedSubgraphFree (disjCliques (n + 1) a)) {S : Finset V}
    (hS : G.IsNClique a S) :
    (G.induce (G.nonNeighborsSet (S : Set V))).IsInducedSubgraphFree (disjCliques n a) := by
  rw [isInducedSubgraphFree_iff] at hfree ⊢; refine ⟨fun f ↦ ?_⟩
  obtain ⟨g⟩ := exists_embedding_disjCliques_succ_of_nonNeighbors
    ((Embedding.induce (G.nonNeighborsSet (S : Set V))).comp f) hS fun v hv x ↦
      ⟨fun (heq : v =
          (f x).val) ↦ (f x).property.1 (heq ▸ hv), fun hadj ↦ (f x).property.2 v hv hadj.symm⟩
  exact hfree.false g

/-- Complement dual of `disjCliques_nonNeighborsSet`: if `G` is `\overline{(m + 1) K_b}`-free and
`I` is a `b`-independent set of `G`, then the induced subgraph on the common neighbors of `I` is
`\overline{m K_b}`-free. -/
lemma IsInducedSubgraphFree.compl_disjCliques_commonNeighborsSet {G : SimpleGraph V} {m b : ℕ}
    (hfree : G.IsInducedSubgraphFree (disjCliques (m + 1) b)ᶜ) {I : Finset V}
    (hI : G.IsNIndepSet b I) :
    (G.induce (G.commonNeighborsSet (I : Set V))).IsInducedSubgraphFree (disjCliques m b)ᶜ := by
  have hres := ((compl_free_iff G _).mpr hfree).disjCliques_nonNeighborsSet
    ⟨G.isClique_compl.mpr hI.isIndepSet, hI.card_eq⟩
  rw [nonNeighborsSet_compl, induce_compl, compl_free_iff] at hres; exact hres

end DisjCliques

/-! ### 2. Cochromatic Number -/

section CochromaticNumber

open Function

variable {V V₁ V₂ W : Type*}

/-- A vertex subset `S` of `G` is homogeneous (a clique or an independent set in `G`). -/
def IsCliqueOrIndepSet (G : SimpleGraph V) (S : Set V) : Prop := G.IsClique S ∨ G.IsIndepSet S

lemma isCliqueOrIndepSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsCliqueOrIndepSet S ↔ G.IsClique S ∨ G.IsIndepSet S := Iff.rfl

@[simp, grind =] lemma isCliqueOrIndepSet_compl_iff (G : SimpleGraph V) (S : Set V) :
    Gᶜ.IsCliqueOrIndepSet S ↔ G.IsCliqueOrIndepSet S := by
  simp only [isCliqueOrIndepSet_def, isClique_compl, isIndepSet_compl, or_comm]

lemma IsCliqueOrIndepSet.mono {G : SimpleGraph V} {S T : Set V}
    (h : G.IsCliqueOrIndepSet S) (hTS : T ⊆ S) : G.IsCliqueOrIndepSet T :=
  h.elim (fun hcl ↦ Or.inl (hcl.subset hTS)) (fun hind ↦ Or.inr (hind.mono hTS))

@[simp] lemma isCliqueOrIndepSet_empty (G : SimpleGraph V) : G.IsCliqueOrIndepSet ∅ :=
  Or.inl G.isClique_empty

@[simp] lemma isCliqueOrIndepSet_singleton (G : SimpleGraph V) (v : V) :
    G.IsCliqueOrIndepSet {v} := Or.inl (G.isClique_singleton v)

lemma IsCliqueOrIndepSet.preimage_of_embedding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {S : Set V₂} (h : G₂.IsCliqueOrIndepSet S) (f : G₁ ↪g G₂) :
    G₁.IsCliqueOrIndepSet (f ⁻¹' S) :=
  h.elim
    (fun hcl ↦ Or.inl fun _ ha _ hb hab ↦ f.map_rel_iff'.mp (hcl ha hb (f.injective.ne hab)))
    (fun hind ↦ Or.inr fun _ ha _ hb hab hadj ↦
      hind ha hb (f.injective.ne hab) (f.map_rel_iff'.mpr hadj))

lemma IsCliqueOrIndepSet.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} (h : G.IsCliqueOrIndepSet S) : H.IsCliqueOrIndepSet (e '' S) := by
  rw [show e '' S = e.symm ⁻¹' S by
    ext w; exact ⟨fun ⟨x, hx, hxw⟩ ↦ by simpa [← hxw] using hx,
      fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩]
  exact h.preimage_of_embedding e.symm.toEmbedding

/-- `G` has cochromatic number at most `z` if its vertex set can be covered by `z` subsets each of
which is a clique or an independent set. -/
def HasCochromaticNumberLE (G : SimpleGraph V) (z : ℕ) : Prop :=
  ∃ P : Fin z → Set V, (⋃ i, P i) = Set.univ ∧ ∀ i, G.IsCliqueOrIndepSet (P i)

lemma hasCochromaticNumberLE_def (G : SimpleGraph V) (z : ℕ) :
    G.HasCochromaticNumberLE z ↔
      ∃ P : Fin z → Set V, (⋃ i, P i) = Set.univ ∧ ∀ i, G.IsCliqueOrIndepSet (P i) := Iff.rfl

/-- `G.HasCochromaticNumberLE z` is equivalent to the existence of a pairwise-disjoint `z`-part
partition of `V` into cliques and independent sets. -/
theorem hasCochromaticNumberLE_iff_exists_disjoint (G : SimpleGraph V) (z : ℕ) :
    G.HasCochromaticNumberLE z ↔
      ∃ P : Fin z → Set V, (⋃ i, P i) = Set.univ ∧ Pairwise (Disjoint on P) ∧
        ∀ i, G.IsCliqueOrIndepSet (P i) := by
  refine ⟨fun ⟨P, hU, hP⟩ ↦ ?_, fun ⟨P, hU, _, hP⟩ ↦ ⟨P, hU, hP⟩⟩
  classical
  let Q : Fin z → Set V := fun i ↦ {v | v ∈ P i ∧ ∀ j : Fin z, j < i → v ∉ P j}
  refine ⟨Q, ?_, ?_, fun i ↦ (hP i).mono (fun _ hv ↦ hv.1)⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ v)
    let S : Finset (Fin z) := Finset.univ.filter (fun j ↦ v ∈ P j)
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    exact ⟨S.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj hvj ↦
      absurd (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩)) (not_le.mpr hj)⟩
  · intro i j hij; change Disjoint (Q i) (Q j); rw [Set.disjoint_left]
    exact fun _ hvi hvj ↦
      (lt_or_gt_of_ne hij).elim (fun hlt ↦ hvj.2 i hlt hvi.1) (fun hgt ↦ hvi.2 j hgt hvj.1)

lemma HasCochromaticNumberLE.mono {G : SimpleGraph V} {z₁ z₂ : ℕ}
    (h : G.HasCochromaticNumberLE z₁) (hle : z₁ ≤ z₂) : G.HasCochromaticNumberLE z₂ := by
  obtain ⟨P, hU, hP⟩ := h
  refine ⟨fun j ↦ if hj : j.val < z₁ then P ⟨j.val, hj⟩ else ∅, ?_, fun j ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ v)
    exact ⟨Fin.castLE hle i, by simpa [i.isLt] using hi⟩
  · dsimp only; split_ifs with hj
    · exact hP ⟨j.val, hj⟩
    · exact G.isCliqueOrIndepSet_empty

lemma HasCochromaticNumberLE.of_embedding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {z : ℕ}
    (h : G₂.HasCochromaticNumberLE z) (f : G₁ ↪g G₂) : G₁.HasCochromaticNumberLE z :=
  let ⟨P, hU, hP⟩ := h
  ⟨fun i ↦ f ⁻¹' (P i), by rw [← Set.preimage_iUnion, hU, Set.preimage_univ],
    fun i ↦ (hP i).preimage_of_embedding f⟩

lemma HasCochromaticNumberLE.induce {G : SimpleGraph V} {z : ℕ}
    (h : G.HasCochromaticNumberLE z) (S : Set V) : (G.induce S).HasCochromaticNumberLE z :=
  h.of_embedding (Embedding.induce S)

lemma Iso.hasCochromaticNumberLE_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (z : ℕ) : G₁.HasCochromaticNumberLE z ↔ G₂.HasCochromaticNumberLE z :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

@[simp, grind =] lemma hasCochromaticNumberLE_compl_iff (G : SimpleGraph V) (z : ℕ) :
    Gᶜ.HasCochromaticNumberLE z ↔ G.HasCochromaticNumberLE z := by
  simp only [hasCochromaticNumberLE_def, isCliqueOrIndepSet_compl_iff]

private lemma isCliqueOrIndepSet_image_val {G : SimpleGraph V} {S : Set V} {U : Set S}
    (hU : (G.induce S).IsCliqueOrIndepSet U) : G.IsCliqueOrIndepSet (Subtype.val '' U) :=
  hU.elim (fun hcl ↦ Or.inl (isClique_induce_iff.mp hcl)) fun hind ↦ Or.inr <| by
    rw [← isClique_compl]; exact isClique_induce_iff.mp (by rwa [induce_compl, isClique_compl])

lemma HasCochromaticNumberLE.add_of_union_eq_univ {G : SimpleGraph V} {S T : Set V} {z₁ z₂ : ℕ}
    (hST : S ∪ T = Set.univ) (hS : (G.induce S).HasCochromaticNumberLE z₁)
    (hT : (G.induce T).HasCochromaticNumberLE z₂) : G.HasCochromaticNumberLE (z₁ + z₂) := by
  obtain ⟨P₁, hU₁, hP₁⟩ := hS; obtain ⟨P₂, hU₂, hP₂⟩ := hT
  refine ⟨Fin.addCases (fun i ↦ Subtype.val '' (P₁ i)) (fun j ↦ Subtype.val '' (P₂ j)), ?_, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases (hST.symm ▸ Set.mem_univ v : v ∈ S ∪ T) with hvS | hvT
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU₁.symm ▸ Set.mem_univ (⟨v, hvS⟩ : S))
      exact ⟨Fin.castAdd z₂ i, by
        simpa [Fin.addCases_left] using Set.mem_image_of_mem Subtype.val hi⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU₂.symm ▸ Set.mem_univ (⟨v, hvT⟩ : T))
      exact ⟨Fin.natAdd z₁ j, by
        simpa [Fin.addCases_right] using Set.mem_image_of_mem Subtype.val hj⟩
  · refine Fin.addCases
      (fun i ↦ by simpa [Fin.addCases_left] using isCliqueOrIndepSet_image_val (hP₁ i))
      (fun j ↦ by simpa [Fin.addCases_right] using isCliqueOrIndepSet_image_val (hP₂ j))

lemma Colorable.hasCochromaticNumberLE {G : SimpleGraph V} {z : ℕ} (h : G.Colorable z) :
    G.HasCochromaticNumberLE z :=
  let ⟨C⟩ := h
  ⟨fun i ↦ C.colorClass i,
    by ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨C v, C.mem_colorClass v⟩,
    fun i ↦ Or.inr (C.isIndepSet_colorClass i)⟩

lemma Colorable.hasCochromaticNumberLE_of_compl {G : SimpleGraph V} {z : ℕ} (h : Gᶜ.Colorable z) :
    G.HasCochromaticNumberLE z := (hasCochromaticNumberLE_compl_iff G z).mp h.hasCochromaticNumberLE

/-- The **cochromatic number** $\zeta(G) \in \mathbb{N}\cup\{\infty\}$ of a simple graph `G`:
the minimum number of cliques and independent sets required to partition `V(G)`, or `⊤` if no
finite partition exists. -/
noncomputable def cochromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (z : ℕ) (_ : G.HasCochromaticNumberLE z), (z : ℕ∞)

lemma cochromaticNumber_def (G : SimpleGraph V) :
    G.cochromaticNumber = ⨅ (z : ℕ) (_ : G.HasCochromaticNumberLE z), (z : ℕ∞) := rfl

/-- `G.cochromaticNumber ≤ z` if and only if `G` admits a partition into at most `z` cliques and
independent sets. -/
lemma cochromaticNumber_le_coe_iff (G : SimpleGraph V) (z : ℕ) :
    G.cochromaticNumber ≤ (z : ℕ∞) ↔ G.HasCochromaticNumberLE z := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le z h⟩
  have hne : G.cochromaticNumber ≠ ⊤ := (lt_of_le_of_lt h (ENat.natCast_lt_top z)).ne
  have hex : {m : ℕ | G.HasCochromaticNumberLE m}.Nonempty := by
    by_contra hno
    simp only [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem,
      Set.mem_ofPred_eq] at hno
    exact hne (by simp [cochromaticNumber_def, hno])
  have hsInf : G.cochromaticNumber = ((sInf {m : ℕ | G.HasCochromaticNumberLE m} : ℕ) : ℕ∞) := by
    rw [ENat.natCast_sInf hex, cochromaticNumber_def]; rfl
  rw [hsInf, Nat.cast_le] at h; exact (Nat.sInf_mem hex).mono h

@[simp, grind =] lemma cochromaticNumber_compl (G : SimpleGraph V) :
    Gᶜ.cochromaticNumber = G.cochromaticNumber := by
  simp only [cochromaticNumber_def, hasCochromaticNumberLE_compl_iff]

lemma cochromaticNumber_le_of_embedding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ↪g G₂) : G₁.cochromaticNumber ≤ G₂.cochromaticNumber := by
  rw [cochromaticNumber_def, cochromaticNumber_def]; simp only [le_iInf_iff]
  exact fun z hz ↦ iInf₂_le z (hz.of_embedding f)

lemma Iso.cochromaticNumber_eq {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.cochromaticNumber = G₂.cochromaticNumber :=
  le_antisymm (cochromaticNumber_le_of_embedding e.toEmbedding)
    (cochromaticNumber_le_of_embedding e.symm.toEmbedding)

lemma cochromaticNumber_induce_le (G : SimpleGraph V) (S : Set V) :
    (G.induce S).cochromaticNumber ≤ G.cochromaticNumber :=
  cochromaticNumber_le_of_embedding (Embedding.induce S)

/-- The cochromatic number never exceeds the chromatic number. -/
lemma cochromaticNumber_le_chromaticNumber (G : SimpleGraph V) :
    G.cochromaticNumber ≤ G.chromaticNumber := by
  rw [chromaticNumber_eq_biInf]; simp only [Set.mem_ofPred_eq, le_iInf_iff]
  exact fun z hz ↦ (cochromaticNumber_le_coe_iff G z).mpr hz.hasCochromaticNumberLE

/-- The cochromatic number never exceeds the chromatic number of the complement. -/
lemma cochromaticNumber_le_chromaticNumber_compl (G : SimpleGraph V) :
    G.cochromaticNumber ≤ Gᶜ.chromaticNumber := by
  rw [← cochromaticNumber_compl]; exact cochromaticNumber_le_chromaticNumber Gᶜ

end CochromaticNumber

/-! ### 3. $(a, b)$-Split and $p$-Split Graphs -/

section SplitGraphs

variable {V V₁ V₂ W : Type*}

/-- A graph `G` is **$(a, b)$-split** if its vertex set can be partitioned into disjoint subsets
`A` and `B` such that `G[A]` is `a`-clique-free and `G[B]ᶜ` is `b`-clique-free. -/
def IsABSplit (a b : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, A ∪ B = Set.univ ∧ Disjoint A B ∧
    (G.induce A).CliqueFree a ∧ (G.induce B)ᶜ.CliqueFree b

/-- A graph `G` is **$p$-split** if it is $(p, p)$-split. -/
def IsPSplit (p : ℕ) (G : SimpleGraph V) : Prop := G.IsABSplit p p

lemma isABSplit_def (a b : ℕ) (G : SimpleGraph V) :
    G.IsABSplit a b ↔
      ∃ A B : Set V, A ∪ B = Set.univ ∧ Disjoint A B ∧
        (G.induce A).CliqueFree a ∧ (G.induce B)ᶜ.CliqueFree b := Iff.rfl

lemma isPSplit_def (p : ℕ) (G : SimpleGraph V) : G.IsPSplit p ↔ G.IsABSplit p p := Iff.rfl

private lemma cliqueFree_induce_mono {G : SimpleGraph V} {S T : Set V} {a : ℕ}
    (hT : (G.induce T).CliqueFree a) (hST : S ⊆ T) : (G.induce S).CliqueFree a := by
  let f : G.induce S ↪g G.induce T :=
    ⟨⟨fun x ↦ ⟨x.val, hST x.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
  exact hT.comap f.toCopy.isContained

/-- $(a, b)$-splittability is equivalent to a (not necessarily disjoint) cover `A ∪ B = Set.univ`
with `G[A]` `a`-clique-free and `G[B]ᶜ` `b`-clique-free. -/
lemma isABSplit_iff_exists_cover (a b : ℕ) (G : SimpleGraph V) :
    G.IsABSplit a b ↔
      ∃ A B : Set V, A ∪ B = Set.univ ∧
        (G.induce A).CliqueFree a ∧ (G.induce B)ᶜ.CliqueFree b := by
  refine ⟨fun ⟨A, B, hU, _, hA, hB⟩ ↦ ⟨A, B, hU, hA, hB⟩, fun ⟨A, B, hU, hA, hB⟩ ↦ ?_⟩
  refine ⟨A, B \ A, by rwa [Set.union_sdiff_self], disjoint_sdiff_self_right, hA, ?_⟩
  rw [← induce_compl] at hB ⊢; exact cliqueFree_induce_mono hB Set.sdiff_subset

lemma IsABSplit.mono {a₁ a₂ b₁ b₂ : ℕ} {G : SimpleGraph V}
    (h : G.IsABSplit a₁ b₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : G.IsABSplit a₂ b₂ := by
  obtain ⟨A, B, hU, hdisj, hA, hB⟩ := h; exact ⟨A, B, hU, hdisj, hA.mono ha, hB.mono hb⟩

lemma IsPSplit.mono {p₁ p₂ : ℕ} {G : SimpleGraph V} (h : G.IsPSplit p₁) (hp : p₁ ≤ p₂) :
    G.IsPSplit p₂ := IsABSplit.mono h hp hp

@[simp, grind =] lemma isABSplit_compl_iff (a b : ℕ) (G : SimpleGraph V) :
    Gᶜ.IsABSplit a b ↔ G.IsABSplit b a := by
  rw [isABSplit_def, isABSplit_def]
  refine ⟨fun ⟨A, B, hU, hdisj, hA, hB⟩ ↦ ⟨B, A, by rwa [Set.union_comm], hdisj.symm,
      by rwa [induce_compl, compl_compl] at hB, by rwa [← induce_compl]⟩,
    fun ⟨A, B, hU, hdisj, hA, hB⟩ ↦ ⟨B, A, by rwa [Set.union_comm], hdisj.symm,
      by rwa [induce_compl], by rwa [induce_compl, compl_compl]⟩⟩

@[simp, grind =] lemma isPSplit_compl_iff (p : ℕ) (G : SimpleGraph V) :
    Gᶜ.IsPSplit p ↔ G.IsPSplit p := isABSplit_compl_iff p p G

lemma IsABSplit.of_embedding {a b : ℕ} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h : G₂.IsABSplit a b) (f : G₁ ↪g G₂) : G₁.IsABSplit a b := by
  obtain ⟨A, B, hU, hdisj, hA, hB⟩ := h
  let lift : ∀ S : Set V₂, G₁.induce (f ⁻¹' S) ↪g G₂.induce S := fun _ ↦
    ⟨⟨fun x ↦ ⟨f x.val, x.property⟩, fun _ _ hxy ↦ Subtype.ext (f.injective (Subtype.mk.inj hxy))⟩,
      fun {_ _} ↦ f.map_rel_iff'⟩
  exact ⟨f ⁻¹' A, f ⁻¹' B, by rw [← Set.preimage_union, hU, Set.preimage_univ], hdisj.preimage f,
    hA.comap (lift A).toCopy.isContained, hB.comap (embeddingCompl (lift B)).toCopy.isContained⟩

lemma IsABSplit.induce {a b : ℕ} {G : SimpleGraph V} (h : G.IsABSplit a b) (S : Set V) :
    (G.induce S).IsABSplit a b := h.of_embedding (Embedding.induce S)

lemma IsPSplit.of_embedding {p : ℕ} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h : G₂.IsPSplit p) (f : G₁ ↪g G₂) : G₁.IsPSplit p := IsABSplit.of_embedding h f

lemma IsPSplit.induce {p : ℕ} {G : SimpleGraph V} (h : G.IsPSplit p) (S : Set V) :
    (G.induce S).IsPSplit p := IsABSplit.induce h S

lemma Iso.isABSplit_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (a b : ℕ) :
    G₁.IsABSplit a b ↔ G₂.IsABSplit a b :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

lemma Iso.isPSplit_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (p : ℕ) :
    G₁.IsPSplit p ↔ G₂.IsPSplit p := e.isABSplit_iff p p

private lemma cliqueFree_one_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.CliqueFree 1 :=
  fun _ hs ↦ let ⟨v, _⟩ := Finset.card_pos.mp (hs.card_eq.symm ▸ Nat.zero_lt_one); isEmptyElim v

lemma isABSplit_one_right_of_cliqueFree {a : ℕ} {G : SimpleGraph V} (h : G.CliqueFree a) :
    G.IsABSplit a 1 :=
  ⟨Set.univ, ∅, Set.union_empty _, disjoint_bot_right,
    h.comap (Embedding.induce Set.univ).toCopy.isContained, cliqueFree_one_of_isEmpty _⟩

lemma isABSplit_one_left_of_compl_cliqueFree {b : ℕ} {G : SimpleGraph V} (h : Gᶜ.CliqueFree b) :
    G.IsABSplit 1 b := (isABSplit_compl_iff b 1 G).mp (isABSplit_one_right_of_cliqueFree h)

lemma isPSplit_one_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.IsPSplit 1 :=
  isABSplit_one_right_of_cliqueFree (cliqueFree_one_of_isEmpty G)

/-- A graph is `1`-split if and only if its vertex type is empty. -/
lemma isPSplit_one_iff_isEmpty (G : SimpleGraph V) : G.IsPSplit 1 ↔ IsEmpty V := by
  refine ⟨fun ⟨A, B, hU, _, hA, hB⟩ ↦ ⟨fun v ↦ ?_⟩, fun _ ↦ isPSplit_one_of_isEmpty G⟩
  rcases (hU.symm ▸ Set.mem_univ v : v ∈ A ∪ B) with hvA | hvB
  · exact hA {⟨v, hvA⟩} ⟨by simp, by simp⟩
  · exact hB {⟨v, hvB⟩} ⟨by simp, by simp⟩

private lemma one_le_of_isPSplit {p : ℕ} {G : SimpleGraph V} (h : G.IsPSplit p) : 1 ≤ p := by
  obtain ⟨_, _, _, _, hA, _⟩ := h; by_contra hlt; have hp0 : p = 0 := by omega
  subst hp0; exact not_cliqueFree_zero hA

private lemma cliqueFree_induce_not_le {G : SimpleGraph V} {A : Set V} {a : ℕ}
    (hA : (G.induce A).CliqueFree a) {K : Finset V} (hK : G.IsClique (K : Set V))
    (hKA : ∀ v ∈ K, v ∈ A) (hle : a ≤ K.card) : False := by
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hle
  let L' : Finset A := L.attach.map
    ⟨fun x ↦ ⟨x.val, hKA x.val (hLsub x.property)⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  refine hA L' ⟨isClique_induce_iff.mpr ?_, by rw [Finset.card_map, Finset.card_attach, hLcard]⟩
  rw [show Subtype.val '' (L' : Set A) = (L : Set V) by
    ext v; refine ⟨?_, fun hv ↦ ⟨⟨v, hKA v (hLsub hv)⟩,
      Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩⟩
    rintro ⟨_, hx, rfl⟩; obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx
    exact (congrArg Subtype.val hy) ▸ y.property]
  exact hK.subset hLsub

private lemma cliqueFree_induce_union {G : SimpleGraph V} {A₁ A₂ : Set V} {a₁ a₂ : ℕ}
    (h₁ : (G.induce A₁).CliqueFree a₁) (h₂ : (G.induce A₂).CliqueFree a₂) :
    (G.induce (A₁ ∪ A₂)).CliqueFree (a₁ + a₂) := by
  classical
  intro K hK
  let Kv : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
  have hKv : G.IsClique (Kv : Set V) := by
    rw [show (Kv : Set V) = Subtype.val '' (K : Set (A₁ ∪ A₂ : Set V)) by simp [Kv]]
    exact isClique_induce_iff.mp hK.isClique
  let K₁ : Finset V := Kv.filter (· ∈ A₁); let K₂ : Finset V := Kv.filter (· ∈ A₂)
  have hsub : Kv ⊆ K₁ ∪ K₂ := fun v hv ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
    exact u.property.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h⟩))
      (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h⟩))
  have hcard : a₁ + a₂ ≤ K₁.card + K₂.card :=
    (by rw [Finset.card_map, hK.card_eq] : Kv.card = a₁ + a₂) ▸
      (Finset.card_le_card hsub).trans (Finset.card_union_le K₁ K₂)
  rcases (by omega : a₁ ≤ K₁.card ∨ a₂ ≤ K₂.card) with hle₁ | hle₂
  · exact cliqueFree_induce_not_le h₁ (hKv.subset (Finset.filter_subset _ _))
      (fun _ hv ↦ (Finset.mem_filter.mp hv).2) hle₁
  · exact cliqueFree_induce_not_le h₂ (hKv.subset (Finset.filter_subset _ _))
      (fun _ hv ↦ (Finset.mem_filter.mp hv).2) hle₂

private noncomputable def induceSubsetSymm (G : SimpleGraph V) (S : Set V) (A : Set S) :
    G.induce (Subtype.val '' A) ↪g (G.induce S).induce A :=
  ⟨⟨fun y ↦ ⟨y.property.choose, y.property.choose_spec.1⟩, fun y₁ y₂ h ↦ Subtype.ext <|
    y₁.property.choose_spec.2.symm.trans ((congrArg
        (fun z : A ↦ z.val.val) h).trans y₂.property.choose_spec.2)⟩,
    fun {y₁ y₂} ↦ by
      change G.Adj y₁.property.choose.val y₂.property.choose.val ↔ G.Adj y₁.val y₂.val
      rw [y₁.property.choose_spec.2, y₂.property.choose_spec.2]⟩

/-- If `S ∪ T = Set.univ`, `G[S]` is $(a_1, b_1)$-split, and `G[T]` is $(a_2, b_2)$-split, then
`G` is $(a_1 + a_2, b_1 + b_2)$-split. -/
lemma IsABSplit.add_of_union_eq_univ {G : SimpleGraph V} {S T : Set V} {a₁ a₂ b₁ b₂ : ℕ}
    (hST : S ∪ T = Set.univ) (hS : (G.induce S).IsABSplit a₁ b₁)
    (hT : (G.induce T).IsABSplit a₂ b₂) : G.IsABSplit (a₁ + a₂) (b₁ + b₂) := by
  rw [isABSplit_iff_exists_cover]
  obtain ⟨A₁, B₁, hU₁, _, hA₁, hB₁⟩ := hS; obtain ⟨A₂, B₂, hU₂, _, hA₂, hB₂⟩ := hT
  refine ⟨Subtype.val '' A₁ ∪ Subtype.val '' A₂, Subtype.val '' B₁ ∪ Subtype.val '' B₂, ?_,
    cliqueFree_induce_union (hA₁.comap (induceSubsetSymm G S A₁).toCopy.isContained)
      (hA₂.comap (induceSubsetSymm G T A₂).toCopy.isContained), ?_⟩
  · ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases (hST.symm ▸ Set.mem_univ v : v ∈ S ∪ T) with hvS | hvT
    · exact (hU₁.symm ▸ Set.mem_univ (⟨v, hvS⟩ : S) : ⟨v, hvS⟩ ∈ A₁ ∪ B₁).elim
        (fun h ↦ Or.inl (Or.inl ⟨⟨v, hvS⟩, h, rfl⟩)) (fun h ↦ Or.inr (Or.inl ⟨⟨v, hvS⟩, h, rfl⟩))
    · exact (hU₂.symm ▸ Set.mem_univ (⟨v, hvT⟩ : T) : ⟨v, hvT⟩ ∈ A₂ ∪ B₂).elim
        (fun h ↦ Or.inl (Or.inr ⟨⟨v, hvT⟩, h, rfl⟩)) (fun h ↦ Or.inr (Or.inr ⟨⟨v, hvT⟩, h, rfl⟩))
  · rw [← induce_compl]
    refine cliqueFree_induce_union ?_ ?_ <;> rw [induce_compl]
    · exact hB₁.comap (embeddingCompl (induceSubsetSymm G S B₁)).toCopy.isContained
    · exact hB₂.comap (embeddingCompl (induceSubsetSymm G T B₂)).toCopy.isContained

lemma IsPSplit.add_of_union_eq_univ {G : SimpleGraph V} {S T : Set V} {p₁ p₂ : ℕ}
    (hST : S ∪ T = Set.univ) (hS : (G.induce S).IsPSplit p₁) (hT : (G.induce T).IsPSplit p₂) :
    G.IsPSplit (p₁ + p₂) := IsABSplit.add_of_union_eq_univ hST hS hT

private lemma isPSplit_induce_union {G : SimpleGraph V} {S T : Set V} {p₁ p₂ : ℕ}
    (hS : (G.induce S).IsPSplit p₁) (hT : (G.induce T).IsPSplit p₂) :
    (G.induce (S ∪ T)).IsPSplit (p₁ + p₂) := by
  let lift : ∀ U : Set V, (G.induce (S ∪ T)).induce {x | x.val ∈ U} ↪g G.induce U := fun _ ↦
    ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.ext
        (Subtype.mk.inj h))⟩, Iff.rfl⟩
  exact IsPSplit.add_of_union_eq_univ (S := {x | x.val ∈ S}) (T := {x | x.val ∈ T})
    (by ext ⟨x, hx⟩; simpa using hx) (hS.of_embedding (lift S)) (hT.of_embedding (lift T))

private lemma isPSplit_induce_biUnion {ι : Type*} (t : Finset ι) {G : SimpleGraph V}
    {S : ι → Set V} {p : ℕ} (hS : ∀ i ∈ t, (G.induce (S i)).IsPSplit p) :
    (G.induce (⋃ i ∈ t, S i)).IsPSplit (max (t.card * p) 1) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have : IsEmpty (⋃ i ∈ (∅ : Finset ι), S i : Set V) := ⟨fun ⟨_, hx⟩ ↦ by simp at hx⟩
    simpa using isPSplit_one_of_isEmpty (G.induce (⋃ i ∈ (∅ : Finset ι), S i))
  | @insert a t hat ih =>
    have ha : (G.induce (S a)).IsPSplit p := hS a (Finset.mem_insert_self a t)
    have hp1 : 1 ≤ p := one_le_of_isPSplit ha
    rw [show (⋃ i ∈ insert a t, S i) = S a ∪ (⋃ i ∈ t, S i) by ext v; simp,
      Finset.card_insert_of_notMem hat]
    by_cases ht : t = ∅
    · subst ht; rw [show S a ∪ (⋃ i ∈ (∅ : Finset ι), S i) = S a by ext v; simp,
        Finset.card_empty, zero_add, one_mul, max_eq_left hp1]; exact ha
    · have hih := ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
      rw [max_eq_left (Nat.mul_pos (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp ht)) hp1)]
        at hih
      rw [show max ((t.card + 1) * p) 1 = p + t.card * p by
        rw [Nat.add_mul, one_mul, Nat.add_comm, max_eq_left (by omega)]]
      exact isPSplit_induce_union ha hih

/-- If `V` is covered by a finite family `(S i)_{i : ι}` whose induced subgraphs are `p`-split,
then `G` is `max (Fintype.card ι * p) 1`-split. -/
lemma isPSplit_of_iUnion_eq_univ {ι : Type*} [Fintype ι] {G : SimpleGraph V}
    {S : ι → Set V} {p : ℕ} (hU : (⋃ i, S i) = Set.univ)
    (hS : ∀ i, (G.induce (S i)).IsPSplit p) : G.IsPSplit (max (Fintype.card ι * p) 1) := by
  have hbi := isPSplit_induce_biUnion Finset.univ (G := G) (S := S) (p := p) (fun i _ ↦ hS i)
  rw [Finset.card_univ, show (⋃ i ∈ (Finset.univ : Finset ι), S i) = Set.univ by simpa using hU]
    at hbi
  exact (G.induceUnivIso.isPSplit_iff _).mp hbi

/-- Nonempty-index specialization of `isPSplit_of_iUnion_eq_univ`. -/
lemma isPSplit_of_iUnion_eq_univ_of_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : SimpleGraph V} {S : ι → Set V} {p : ℕ} (hU : (⋃ i, S i) = Set.univ)
    (hS : ∀ i, (G.induce (S i)).IsPSplit p) : G.IsPSplit (Fintype.card ι * p) := by
  have h1 : 1 ≤ Fintype.card ι * p :=
    Nat.mul_pos Fintype.card_pos (one_le_of_isPSplit (hS (Classical.arbitrary ι)))
  simpa [max_eq_left h1] using isPSplit_of_iUnion_eq_univ hU hS

/-- Every finite graph of order at most `k` is `(k + 1)`-split. -/
lemma isPSplit_of_natCard_le [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : Nat.card V ≤ k) :
    G.IsPSplit (k + 1) := by
  have : Fintype V := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card] at hk
  exact (isABSplit_one_right_of_cliqueFree
    (cliqueFree_of_card_lt (by omega : Fintype.card V < k + 1))).mono le_rfl (Nat.succ_pos k)

private lemma cliqueFree_iUnion_indep {G : SimpleGraph V} {z : ℕ} {P : Fin z → Set V}
    {Q : Fin z → Prop} (hQ : ∀ i, Q i → G.IsIndepSet (P i)) :
    (G.induce (⋃ (i : Fin z) (_ : Q i), P i)).CliqueFree (z + 1) := by
  classical
  intro K hK
  have hchoose : ∀ x : K, ∃ i : Fin z, Q i ∧ x.val.val ∈ P i := fun x ↦ by
    obtain ⟨i, hQi, hxP⟩ := by simpa only [Set.mem_iUnion, exists_prop] using x.val.property
    exact ⟨i, hQi, hxP⟩
  have hinj : Function.Injective (fun x : K ↦ (hchoose x).choose) := fun x y hxy ↦ by
    by_contra hne
    have hadj : G.Adj x.val.val y.val.val :=
        hK.isClique x.property y.property (fun h' ↦ hne (Subtype.ext h'))
    have heq : (hchoose x).choose = (hchoose y).choose := hxy
    exact hQ _ (hchoose x).choose_spec.1 (hchoose x).choose_spec.2
      (heq ▸ (hchoose y).choose_spec.2) (G.ne_of_adj hadj) hadj
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe, hK.card_eq, Fintype.card_fin] at hcard; omega

/-- Every graph of cochromatic number at most `z` is `(z + 1)`-split. -/
lemma HasCochromaticNumberLE.isPSplit_add_one {G : SimpleGraph V} {z : ℕ}
    (h : G.HasCochromaticNumberLE z) : G.IsPSplit (z + 1) := by
  classical
  obtain ⟨P, hU, hP⟩ := h; rw [isPSplit_def, isABSplit_iff_exists_cover]
  refine ⟨⋃ (i : Fin z) (_ : G.IsIndepSet (P i)), P i,
    ⋃ (i : Fin z) (_ : ¬ G.IsIndepSet (P i)), P i, ?_,
    cliqueFree_iUnion_indep (fun _ h ↦ h), ?_⟩
  · ext v; simp only [Set.mem_union, Set.mem_univ, iff_true, Set.mem_iUnion, exists_prop]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ v)
    exact (em (G.IsIndepSet (P i))).elim (fun h ↦ Or.inl ⟨i, h, hi⟩) (fun h ↦ Or.inr ⟨i, h, hi⟩)
  · rw [← induce_compl]
    exact cliqueFree_iUnion_indep (G := Gᶜ) fun i hni ↦
      G.isIndepSet_compl.mpr ((hP i).resolve_right hni)

/-- Bridge from $p$-splittability and $\chi$-boundedness to bounded cochromatic number:
if `G` is `p`-split, every `p`-clique-free induced subgraph of `G` is `c₁`-colorable, and every
`p`-clique-free induced subgraph of `Gᶜ` is `c₂`-colorable, then `G` has cochromatic number at
most `c₁ + c₂`. -/
theorem IsPSplit.hasCochromaticNumberLE_of_forall_induce_colorable
    {G : SimpleGraph V} {p c₁ c₂ : ℕ} (hsplit : G.IsPSplit p)
    (h₁ : ∀ S : Set V, (G.induce S).CliqueFree p → (G.induce S).Colorable c₁)
    (h₂ : ∀ S : Set V, (Gᶜ.induce S).CliqueFree p → (Gᶜ.induce S).Colorable c₂) :
    G.HasCochromaticNumberLE (c₁ + c₂) := by
  obtain ⟨A, B, hAB, _, hA, hB⟩ := hsplit
  have hB' : (Gᶜ.induce B).CliqueFree p := by rwa [induce_compl]
  exact HasCochromaticNumberLE.add_of_union_eq_univ hAB (h₁ A hA).hasCochromaticNumberLE
    (Colorable.hasCochromaticNumberLE_of_compl (by rw [← induce_compl]; exact h₂ B hB'))

end SplitGraphs

/-! ### 4. The Chudnovsky–Seymour $p$-Split Theorem -/

section ChudnovskySeymour

private lemma isPSplit_cover_of_nonNeighbors {V : Type*} [Finite V] {G : SimpleGraph V}
    {Y : Set V} {m b r : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hY_free : (G.induce Y).IsInducedSubgraphFree (disjCliques m b)ᶜ)
    (hY_nn : ∀ c ∈ Y, (G.induce (Y ∩ G.nonNeighborsSet {c})).IsPSplit r) :
    (G.induce Y).IsPSplit (b + m * b + m * b * r) := by
  classical
  let T : Finset ℕ := (Finset.range m).filter
    (fun t ↦ ¬ (G.induce Y).IsInducedSubgraphFree (disjCliques t b)ᶜ)
  have h0T : 0 ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), not_isInducedSubgraphFree_of_isEmpty _ _⟩
  let t : ℕ := T.max' ⟨0, h0T⟩
  have ht_mem : t ∈ T := Finset.max'_mem T ⟨0, h0T⟩
  have ht_lt : t < m := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
  have ht_notfree := (Finset.mem_filter.mp ht_mem).2
  have ht_succ_free : (G.induce Y).IsInducedSubgraphFree (disjCliques (t + 1) b)ᶜ := by
    by_cases htm : t + 1 = m
    · rwa [htm]
    · by_contra hc
      have := Finset.le_max' T (t + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩)
      omega
  by_cases ht0 : t = 0
  · rw [ht0] at ht_succ_free
    have hcl : (G.induce Y)ᶜ.CliqueFree b := (isInducedSubgraphFree_disjCliques_one_iff_cliqueFree
      _ b).mp ((compl_free_iff _ _).mpr ht_succ_free)
    exact IsPSplit.mono ((isABSplit_one_left_of_compl_cliqueFree hcl).mono hb le_rfl) (by omega)
  · rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at ht_notfree; obtain ⟨f⟩ := ht_notfree
    let D : Finset V := Finset.univ.image (fun x ↦ (f x).val)
    have hD_sub : (D : Set V) ⊆ Y := fun _ hv ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact (f x).property
    have hD_card : D.card = t * b := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ f.injective (Subtype.ext h)),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (hD_card.symm ▸ Nat.mul_pos (by omega) hb)
    have hr1 : 1 ≤ r := one_le_of_isPSplit (hY_nn c₀ (hD_sub hc₀))
    let U : Set V := ⋃ c ∈ D, Y ∩ G.nonNeighborsSet {c}; let R : Set V := Y \ ((D : Set V) ∪ U)
    have hR_split : (G.induce R).IsPSplit b := by
      refine (isABSplit_one_left_of_compl_cliqueFree fun I hI ↦ ?_).mono hb le_rfl
      let f' : disjCliques t b ↪g (G.induce Y)ᶜ := embeddingOfComplLeft f
      let K : Finset Y :=
          I.map ⟨fun x ↦ ⟨x.val, x.property.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have hK : (G.induce Y)ᶜ.IsNClique b K := ⟨fun u hu v hv huv ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
        have hadj := hI.isClique hx hy (fun h ↦ huv (congrArg _ h))
        rw [compl_adj] at hadj ⊢; exact ⟨huv, hadj.2⟩, by rw [Finset.card_map, hI.card_eq]⟩
      obtain ⟨g⟩ := exists_embedding_disjCliques_succ_of_nonNeighbors f' hK fun v hv x ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
        have hfxD : (f x).val ∈ D := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
        have hne : u.val ≠ (f x).val := fun h ↦ u.property.2 (Or.inl (h ▸ hfxD))
        have hadj : G.Adj u.val (f x).val := by
          by_contra hna
          exact u.property.2 (Or.inr
              (Set.mem_iUnion₂.mpr ⟨(f x).val, hfxD, u.property.1, by simp [hne, hna]⟩))
        exact ⟨fun h ↦ hne (Subtype.mk.inj h), fun hc ↦ by rw [compl_adj] at hc; exact hc.2 hadj⟩
      exact ((isInducedSubgraphFree_iff _ _).mp ((compl_free_iff _ _).mpr ht_succ_free)).false g
    have hD_split : (G.induce (D : Set V)).IsPSplit (m * b) := by
      have hmul : (t + 1) * b ≤ m * b := Nat.mul_le_mul_right b ht_lt
      rw [Nat.add_mul, one_mul] at hmul
      exact (isPSplit_of_natCard_le (by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hD_card] :
        Nat.card (D : Set V) ≤ t * b)).mono (by omega)
    have hU_split : (G.induce U).IsPSplit (m * b * r) :=
      (isPSplit_induce_biUnion D (G := G) (S := fun c ↦ Y ∩ G.nonNeighborsSet {c}) (p := r)
        (fun c hc ↦ hY_nn c (hD_sub hc))).mono (by
          rw [hD_card, max_le_iff]
          exact ⟨Nat.mul_le_mul_right r (Nat.mul_le_mul_right b ht_lt.le),
            Nat.mul_pos (Nat.mul_pos hm hb) hr1⟩)
    have hcomb := isPSplit_induce_union hR_split (isPSplit_induce_union hD_split hU_split)
    rwa [Set.sdiff_union_of_subset
      (Set.union_subset hD_sub (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)),
      ← Nat.add_assoc] at hcomb

private lemma exists_isPSplit_nonNeighbors_or_commonNeighbors.{u}
    {n' m' a b p₁ : ℕ} (hn' : 1 ≤ n') (ha : 1 ≤ a) (hb : 1 ≤ b) (hp₁ : 1 ≤ p₁)
    (ihL : ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (disjCliques n' a) →
      G.IsInducedSubgraphFree (disjCliques (m' + 1) b)ᶜ → G.IsPSplit p₁)
    (ihR : ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (disjCliques (n' + 1) a) →
      G.IsInducedSubgraphFree (disjCliques m' b)ᶜ → G.IsPSplit p₁) :
    ∀ k ≤ b, ∃ r q : ℕ, 1 ≤ r ∧ 1 ≤ q ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree (disjCliques (n' + 1) a) →
        G.IsInducedSubgraphFree (disjCliques (m' + 1) b)ᶜ →
        ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card = b - k →
          (G.induce (G.nonNeighborsSet (I : Set V))).IsPSplit r ∨
            (G.induce (G.commonNeighborsSet (I : Set V))).IsPSplit q := by
  intro k; induction k with
  | zero =>
    exact fun _ ↦ ⟨1, p₁, le_rfl, hp₁, fun G h₁ h₂ I hI hIcard ↦ Or.inr (ihR _ (h₁.induce _)
      (h₂.compl_disjCliques_commonNeighborsSet ⟨hI, by simpa using hIcard⟩))⟩
  | succ k ih =>
    intro hk; obtain ⟨r_k, q_k, _, hq_k, hk_spec⟩ := ih (by omega)
    let r_Y : ℕ := b + (m' + 1) * b + (m' + 1) * b * r_k
    refine ⟨p₁ + r_Y, n' * a + 1 + (n' * a * q_k + a), by omega, by omega,
      fun {V} _ G h₁ h₂ I hI hIcard ↦ ?_⟩
    classical
    let M : Set V := G.nonNeighborsSet (I : Set V)
    let N : Set V := G.commonNeighborsSet (I : Set V)
    have hstep : ∀ c ∈ M, (G.induce (M ∩ G.nonNeighborsSet {c})).IsPSplit r_k ∨
        (G.induce (N ∩ G.neighborSet c)).IsPSplit q_k := fun c hc ↦ by
      have hIc : G.IsIndepSet ((insert c I : Finset V) : Set V) := by
        rintro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · exact hxy rfl
        · exact hc.2 y hyI hadj
        · exact hc.2 x hxI hadj.symm
        · exact hI hxI hyI hxy hadj
      have hres := hk_spec G h₁ h₂ (insert c I) hIc
        (by rw [Finset.card_insert_of_notMem hc.1, hIcard]; omega)
      rwa [Finset.coe_insert, nonNeighborsSet_insert, commonNeighborsSet_insert] at hres
    let Y : Set V := {c ∈ M | (G.induce (M ∩ G.nonNeighborsSet {c})).IsPSplit r_k}
    let X : Set V := M \ Y; have hYM : Y ⊆ M := fun _ hc ↦ hc.1
    have hY_split : (G.induce Y).IsPSplit r_Y :=
      isPSplit_cover_of_nonNeighbors (Nat.succ_pos m') hb (h₂.induce Y) fun c hc ↦
        hc.2.of_embedding ⟨⟨fun x ↦ ⟨x.val, hYM x.property.1, x.property.2⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
    by_cases hX_free : (G.induce X).IsInducedSubgraphFree (disjCliques n' a)
    · left; change (G.induce M).IsPSplit (p₁ + r_Y); rw [← Set.sdiff_union_of_subset hYM]
      exact isPSplit_induce_union (ihL (G.induce X) hX_free (h₂.induce X)) hY_split
    · right; rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hX_free; obtain ⟨f⟩ := hX_free
      let fG : disjCliques n' a ↪g G := (Embedding.induce X).comp f
      let C : Finset V := Finset.univ.image (fun x ↦ fG x)
      have hC_card : C.card = n' * a := by
        rw [Finset.card_image_of_injective _ fG.injective, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
      let W : Set V := ⋃ c ∈ C, N ∩ G.neighborSet c; let R : Set V := N \ ((C : Set V) ∪ W)
      have hN_eq : (N ∩ (C : Set V)) ∪ (W ∪ R) = N := by
        have hWsub : W ⊆ N := Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left
        rw [← Set.union_assoc, show (N ∩ (C : Set V)) ∪ W = N ∩ ((C : Set V) ∪ W) by
          rw [Set.inter_union_distrib_left, Set.inter_eq_right.mpr hWsub], Set.inter_union_sdiff]
      have hNC_split : (G.induce (N ∩ (C : Set V))).IsPSplit (n' * a + 1) :=
        isPSplit_of_natCard_le (by
          rw [Nat.card_coe_set_eq, ← hC_card, ← Set.ncard_coe_finset C]
          exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _))
      have hW_split : (G.induce W).IsPSplit (n' * a * q_k) := by
        have hbi := isPSplit_induce_biUnion C (G := G) (S := fun c ↦ N ∩ G.neighborSet c) (p := q_k)
          fun c hc ↦ by
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc; have hcX : fG x ∈ X := (f x).property
            exact (hstep _ hcX.1).resolve_left fun hsp ↦ hcX.2 ⟨hcX.1, hsp⟩
        rwa [hC_card, max_eq_left (Nat.mul_pos (Nat.mul_pos hn' ha) hq_k)] at hbi
      have hR_split : (G.induce R).IsPSplit a := by
        refine (isABSplit_one_right_of_cliqueFree fun K hK ↦ ?_).mono le_rfl ha
        let Kv : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
        have hKv : G.IsNClique a Kv :=
          ⟨by rw [show (Kv : Set V) = Subtype.val '' (K : Set R) by simp [Kv]]
              exact isClique_induce_iff.mp hK.isClique, by rw [Finset.card_map, hK.card_eq]⟩
        obtain ⟨g⟩ := exists_embedding_disjCliques_succ_of_nonNeighbors fG hKv fun v hv x ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
          have hfxC : fG x ∈ C := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
          exact ⟨fun (h : u.val = fG x) ↦ u.property.2 (Or.inl (h ▸ hfxC)),
            fun hadj ↦ u.property.2 (Or.inr
                (Set.mem_iUnion₂.mpr ⟨fG x, hfxC, u.property.1, hadj.symm⟩))⟩
        exact (isInducedSubgraphFree_iff _ _).mp h₁ |>.false g
      change (G.induce N).IsPSplit (n' * a + 1 + (n' * a * q_k + a)); rw [← hN_eq]
      exact isPSplit_induce_union hNC_split (isPSplit_induce_union hW_split hR_split)

private lemma exists_isPSplit_of_disjCliques_free_aux.{u} (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ s n m : ℕ, n + m = s → 1 ≤ n → 1 ≤ m →
      ∃ p : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree (disjCliques n a) →
        G.IsInducedSubgraphFree (disjCliques m b)ᶜ → G.IsPSplit p := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro n m hnm hn hm
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨a, fun G h₁ _ ↦ (isABSplit_one_right_of_cliqueFree
        ((isInducedSubgraphFree_disjCliques_one_iff_cliqueFree G a).mp h₁)).mono le_rfl ha⟩
    · by_cases hm1 : m = 1
      · subst hm1; exact ⟨b, fun G _ h₂ ↦ (isABSplit_one_left_of_compl_cliqueFree
          ((isInducedSubgraphFree_disjCliques_one_iff_cliqueFree Gᶜ b).mp
            ((compl_free_iff G _).mpr h₂))).mono hb le_rfl⟩
      · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        obtain ⟨pL, hpL⟩ := ih (n' + (m' + 1)) (by omega) n' (m' + 1) rfl (by omega) (by omega)
        obtain ⟨pR, hpR⟩ := ih ((n' + 1) + m') (by omega) (n' + 1) m' rfl (by omega) (by omega)
        obtain ⟨r, q, _, _, hspec⟩ := exists_isPSplit_nonNeighbors_or_commonNeighbors
          (by omega : 1 ≤ n') ha hb (le_max_right (max pL pR) 1)
          (fun G h₁ h₂ ↦ (hpL G h₁ h₂).mono ((le_max_left pL pR).trans (le_max_left _ 1)))
          (fun G h₁ h₂ ↦ (hpR G h₁ h₂).mono ((le_max_right pL pR).trans (le_max_left _ 1))) b le_rfl
        refine ⟨max r q, fun G h₁ h₂ ↦ ?_⟩
        have hres := hspec G h₁ h₂ ∅ (by simp) (by simp)
        rw [Finset.coe_empty, nonNeighborsSet_empty, commonNeighborsSet_empty] at hres
        exact (G.induceUnivIso.isPSplit_iff _).mp
          (hres.elim (fun hr ↦ hr.mono (le_max_left r q)) (fun hq ↦ hq.mono (le_max_right r q)))

/-- **Chudnovsky–Seymour $p$-split theorem.** For all $n, m, a, b \in \mathbb{N}$, there exists
$p \in \mathbb{N}$ such that every finite $(n K_a, \overline{m K_b})$-free graph is $p$-split. -/
theorem exists_isPSplit_of_disjCliques_free (n m a b : ℕ) :
    ∃ p : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (disjCliques n a) →
      G.IsInducedSubgraphFree (disjCliques m b)ᶜ → G.IsPSplit p := by
  by_cases hdeg : n = 0 ∨ m = 0 ∨ a = 0 ∨ b = 0
  · refine ⟨0, fun G h₁ h₂ ↦ ?_⟩
    rcases hdeg with rfl | rfl | rfl | rfl
    · exact absurd h₁ (not_isInducedSubgraphFree_disjCliques_zero_left G a)
    · exact absurd h₂ (not_isInducedSubgraphFree_of_isEmpty G (disjCliques 0 b)ᶜ)
    · exact absurd h₁ (not_isInducedSubgraphFree_disjCliques_zero_right G n)
    · exact absurd h₂ (not_isInducedSubgraphFree_of_isEmpty G (disjCliques m 0)ᶜ)
  · push Not at hdeg; rcases hdeg with ⟨hn, hm, ha, hb⟩
    exact exists_isPSplit_of_disjCliques_free_aux a b (Nat.pos_of_ne_zero ha)
      (Nat.pos_of_ne_zero hb) (n + m) n m rfl (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm)

/-- Symmetric specialization of the Chudnovsky–Seymour $p$-split theorem: for all
$n, l \in \mathbb{N}$, there exists $p \in \mathbb{N}$ such that every finite
$(n K_l, \overline{n K_l})$-free graph is $p$-split. -/
theorem exists_isPSplit_of_disjCliques_free_symm (n l : ℕ) :
    ∃ p : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (disjCliques n l) →
      G.IsInducedSubgraphFree (disjCliques n l)ᶜ → G.IsPSplit p :=
  exists_isPSplit_of_disjCliques_free n n l l

end ChudnovskySeymour

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private lemma not_hasCochromaticNumberLE_one_of_adj_of_not_adj {V : Type*} {G : SimpleGraph V}
    {u v x y : V} (hadj : G.Adj u v) (hxy : x ≠ y) (hna : ¬ G.Adj x y) :
    ¬ G.HasCochromaticNumberLE 1 := by
  rintro ⟨P, hU, hP⟩
  have hP0 : P 0 = Set.univ := by
    ext w; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ w)
    simpa [Subsingleton.elim i 0] using hi
  exact (hP 0).elim
    (fun hcl ↦ hna (hcl (hP0.symm ▸ Set.mem_univ x) (hP0.symm ▸ Set.mem_univ y) hxy))
    (fun hind ↦ hind (hP0.symm ▸ Set.mem_univ u) (hP0.symm ▸ Set.mem_univ v)
      (G.ne_of_adj hadj) hadj)

private lemma isIndepSet_pathGraph_three_pair :
    (pathGraph 3).IsIndepSet ({0, 2} : Set (Fin 3)) := fun _ ha _ hb hab hadj ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact hab rfl | exact absurd hadj (by decide)

/-- Positive witness: `pathGraph 3` has cochromatic number at most `2`. -/
theorem hasCochromaticNumberLE_pathGraph_three : (pathGraph 3).HasCochromaticNumberLE 2 := by
  refine ⟨fun i ↦ if i = 0 then ({0, 2} : Set (Fin 3)) else {1}, ?_, fun i ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases v <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  · fin_cases i
    · change (pathGraph 3).IsCliqueOrIndepSet ({0, 2} : Set (Fin 3))
      exact Or.inr isIndepSet_pathGraph_three_pair
    · simp

/-- Negative witness: `pathGraph 3` does not have cochromatic number at most `1`. -/
theorem not_hasCochromaticNumberLE_one_pathGraph_three :
    ¬ (pathGraph 3).HasCochromaticNumberLE 1 :=
  not_hasCochromaticNumberLE_one_of_adj_of_not_adj (u := 0) (v := 1) (x := 0) (y := 2)
    (by decide) (by decide) (by decide)

/-- Exact cochromatic number of `pathGraph 3`: $\zeta(P_3) = 2$. -/
theorem cochromaticNumber_pathGraph_three : (pathGraph 3).cochromaticNumber = 2 := by
  refine le_antisymm
    ((cochromaticNumber_le_coe_iff (pathGraph 3) 2).mpr hasCochromaticNumberLE_pathGraph_three) ?_
  by_contra hlt; push Not at hlt; rw [show (2 : ℕ∞) = (1 : ℕ) + 1 by norm_num] at hlt
  exact not_hasCochromaticNumberLE_one_pathGraph_three
    ((cochromaticNumber_le_coe_iff (pathGraph 3) 1).mp (Order.le_of_lt_add_one hlt))

/-- Positive witness: `pathGraph 3` is `2`-split. -/
theorem isPSplit_two_pathGraph_three : (pathGraph 3).IsPSplit 2 := by
  refine ⟨({0, 2} : Set (Fin 3)), {1}, by ext v; fin_cases v <;> simp, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro v hv; rcases hv with rfl | rfl <;> simp
  · intro K hK; obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl⟩ := Finset.card_eq_two.mp hK.card_eq
    exact isIndepSet_pathGraph_three_pair ha hb (fun h ↦ hab (Subtype.ext h))
      (hK.isClique (by simp) (by simp) hab)
  · intro K hK; obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hK.card_eq
    exact hab (Subtype.ext (a.property.trans b.property.symm))

/-- Negative witness: `pathGraph 3` is not `1`-split. -/
theorem not_isPSplit_one_pathGraph_three : ¬ (pathGraph 3).IsPSplit 1 := by
  rw [isPSplit_one_iff_isEmpty]; exact not_isEmpty_of_nonempty (Fin 3)

private lemma isIndepSet_of_induce_cliqueFree_two {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hA : (G.induce A).CliqueFree 2) : G.IsIndepSet A := fun u hu v hv huv hadj ↦ by
  classical
  refine hA {⟨u, hu⟩, ⟨v, hv⟩} ⟨fun x hx y hy hxy ↦ ?_,
    Finset.card_pair (fun h ↦ huv (congrArg Subtype.val h))⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact absurd rfl hxy | exact hadj | exact hadj.symm

/-- Negative witness: `cycleGraph 5` is not `2`-split. -/
theorem not_isPSplit_two_cycleGraph_five : ¬ (cycleGraph 5).IsPSplit 2 := by
  rintro ⟨A, B, hU, _, hA, hB⟩
  classical
  have hA_card : A.toFinset.card ≤ 2 :=
    (by simpa using isIndepSet_of_induce_cliqueFree_two hA :
      (cycleGraph 5).IsIndepSet (A.toFinset : Set (Fin 5))).card_le_indepNum.trans
      ((cycleGraph 5).indepNum_le_homogNum.trans (by rw [homogNum_cycleGraph_five]))
  have hB_cl : (cycleGraph 5).IsClique (B.toFinset : Set (Fin 5)) := by
    rw [← isIndepSet_compl]
    simpa using isIndepSet_of_induce_cliqueFree_two (G := (cycleGraph 5)ᶜ) (by rwa [induce_compl])
  have hB_card : B.toFinset.card ≤ 2 := hB_cl.card_le_cliqueNum.trans
    ((cycleGraph 5).cliqueNum_le_homogNum.trans (by rw [homogNum_cycleGraph_five]))
  have h5 := (Finset.card_le_card (fun v _ ↦ by
    simpa using (hU.symm ▸ Set.mem_univ v : v ∈ A ∪ B) :
      (Finset.univ : Finset (Fin 5)) ⊆ A.toFinset ∪ B.toFinset)).trans
    (Finset.card_union_le A.toFinset B.toFinset)
  simp only [Finset.card_univ, Fintype.card_fin] at h5; omega

/-- Positive witness for `disjCliques`: $2 K_2$ is induced-$3 K_2$-free. -/
theorem isInducedSubgraphFree_disjCliques_three_two_of_two_two :
    (disjCliques 2 2).IsInducedSubgraphFree (disjCliques 3 2) := by
  rw [isInducedSubgraphFree_iff]; refine ⟨fun f ↦ ?_⟩
  have h := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_prod, Fintype.card_fin] at h; omega

/-- Negative witness for `disjCliques`: $2 K_2$ is not induced-$2 K_2$-free. -/
theorem not_isInducedSubgraphFree_disjCliques_two_two_self :
    ¬ (disjCliques 2 2).IsInducedSubgraphFree (disjCliques 2 2) :=
  (isInducedSubgraphFree_iff _ _).not.mpr (not_isEmpty_iff.mpr ⟨Embedding.refl⟩)

/-- Positive witness for `disjCliques`: $2 K_2$ has cochromatic number at most `2`. -/
theorem hasCochromaticNumberLE_two_disjCliques_two_two :
    (disjCliques 2 2).HasCochromaticNumberLE 2 :=
  ⟨fun i ↦ {p | p.1 = i}, by ext p; simp,
    fun _ ↦ Or.inl fun _ ha _ hb hab ↦ ⟨ha.trans hb.symm, fun h2 ↦
      hab (Prod.ext (ha.trans hb.symm) h2)⟩⟩

/-- Negative witness for `disjCliques`: $2 K_2$ does not have cochromatic number at most `1`. -/
theorem not_hasCochromaticNumberLE_one_disjCliques_two_two :
    ¬ (disjCliques 2 2).HasCochromaticNumberLE 1 :=
  not_hasCochromaticNumberLE_one_of_adj_of_not_adj (u := (0, 0)) (v := (0, 1))
    (x := (0, 0)) (y := (1, 0)) (by decide) (by decide) (by decide)
end Witnesses

end SimpleGraph
