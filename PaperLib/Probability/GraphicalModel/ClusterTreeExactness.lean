module

public import PaperLib.Probability.GraphicalModel.FactorGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Pi

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Junction-Tree Sum-Product Stabilization and Exact Cluster Marginals

Exact subtree factor-to-variable messages, finite-step stabilization in
$\lfloor(\mathrm{diam} + 1) / 2\rfloor$ synchronous rounds, exact unnormalized and normalized
cluster marginal recovery on finite factor-graph trees satisfying the running intersection property,
and concrete overlapping-scope and running-intersection-failure benchmark witnesses, following
F. R. Kschischang, B. J. Frey, and H.-A. Loeliger, *IEEE Trans. Inf. Theory* 47(2):498–519 (2001),
and S. M. Aji and R. J. McEliece, *IEEE Trans. Inf. Theory* 46(2):325–343 (2000), under standard
Lean axioms.

## Main declarations
- `ProbabilityTheory.subtreeFactorMessage`: exact subtree factor-to-variable message summing the
  product of factor potentials over internal subtree coordinates.
- `ProbabilityTheory.rawSumProductFactorStep_subtreeFactorMessage_of_adj`,
  `ProbabilityTheory.iterate_rawSumProductFactorStep_eq_of_diam_le`,
  `ProbabilityTheory.iterate_rawSumProductFactorStep_eq_of_diam`,
  `ProbabilityTheory.iterate_rawSumProductFactorStep_eq_of_card_le`: fixed-point identity and
  finite-step stabilization of unnormalized sum-product updates on factor-graph trees.
- `ProbabilityTheory.rawClusterBelief_subtreeFactorMessage_eq_subtype_sum`,
  `ProbabilityTheory.rawClusterBelief_subtreeFactorMessage_eq_sum_ite`,
  `ProbabilityTheory.exists_pos_smul_iterate_sumProductFactorStep`,
  `ProbabilityTheory.sum_rawSumProductFactorStep_iterate_pos`,
  `ProbabilityTheory.iterate_sumProductFactorStep_eq_normalizeTable_subtreeFactorMessage`,
  `ProbabilityTheory.clusterBelief_iterate_sumProductFactorStep_eq`,
  `ProbabilityTheory.clusterBelief_iterate_sumProductFactorStep_eq_of_diam`,
  `ProbabilityTheory.isProbDist_clusterBelief_iterate_sumProductFactorStep`: exact unnormalized
  and normalized cluster marginal recovery and probability distribution validity.
- `ProbabilityTheory.overlapTreeGraph`, `ProbabilityTheory.brokenRipTreeGraph`: concrete benchmark
  witnesses for exactness with overlapping neighbor scopes and failure without running intersection.

## References

* Nouman Khan, Kangle Mu, Mehrdad Moharrami, Vijay Subramanian, *Backward and Forward Inference
  in Interacting Independent-Cascade Processes: A Scalable and Convergent Message-Passing
  Approach*, arXiv:2310.19138 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Junction-Tree / Acyclic Cluster Factor-Graph Sum-Product Exactness -/

section JunctionTreeExactness

section TreeSubtreeHelpers
variable {I V F : Type*}

private lemma mem_nodeSubtree_self_of_ne {G : ClusterFactorGraph I V F} {x y : V ⊕ F}
    (hxy : x ≠ y) : x ∈ G.nodeSubtree x y := by
  rw [G.mem_nodeSubtree_iff]; exact ⟨.nil, by simp [hxy.symm]⟩

private lemma notMem_nodeSubtree_right (G : ClusterFactorGraph I V F) (x y : V ⊕ F) :
    y ∉ G.nodeSubtree x y := by
  rw [G.mem_nodeSubtree_iff]; exact fun ⟨p, hp⟩ ↦ hp p.end_mem_support

private lemma mem_nodeSubtree_of_adj {G : ClusterFactorGraph I V F} {x y u w : V ⊕ F}
    (hu : u ∈ G.nodeSubtree x y) (hadj : G.toSimpleGraph.Adj u w) (hwy : w ≠ y) :
    w ∈ G.nodeSubtree x y := by
  rw [G.mem_nodeSubtree_iff] at hu ⊢; obtain ⟨p, hp⟩ := hu
  exact ⟨p.concat hadj, by simp [SimpleGraph.Walk.support_concat, hp, hwy.symm]⟩

private lemma nodeSubtree_child_eq_of_mem {G : ClusterFactorGraph I V F}
    (hAcyc : G.toSimpleGraph.IsAcyclic) {r w₁ w₂ z : V ⊕ F}
    (hw₁ : G.toSimpleGraph.Adj r w₁) (hw₂ : G.toSimpleGraph.Adj r w₂)
    (hz₁ : z ∈ G.nodeSubtree w₁ r) (hz₂ : z ∈ G.nodeSubtree w₂ r) : w₁ = w₂ := by
  rw [G.mem_nodeSubtree_iff] at hz₁ hz₂
  obtain ⟨q₁, hq₁, hr₁⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr hz₁
  obtain ⟨q₂, hq₂, hr₂⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr hz₂
  simpa using congrArg SimpleGraph.Walk.snd (Subtype.ext_iff.mp
    ((hAcyc.subsingleton_path r z).elim
      ⟨_, (SimpleGraph.Walk.cons_isPath_iff hw₁ q₁).mpr ⟨hq₁, hr₁⟩⟩
      ⟨_, (SimpleGraph.Walk.cons_isPath_iff hw₂ q₂).mpr ⟨hq₂, hr₂⟩⟩))

private lemma mem_support_of_notMem_nodeSubtree {G : ClusterFactorGraph I V F}
    {x y u w : V ⊕ F} (hu : u ∈ G.nodeSubtree x y) (hw : w ∉ G.nodeSubtree x y)
    (p : G.toSimpleGraph.Walk u w) : y ∈ p.support := by
  by_contra hny; rw [G.mem_nodeSubtree_iff] at hu hw; obtain ⟨q, hqy⟩ := hu
  exact hw ⟨q.append p, fun hy ↦ by
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append q p ▸ hy) with h₁ | h₂
    · exact hqy h₁
    · exact hny (List.tail_subset _ h₂)⟩

private lemma mem_nodeScope_sep_of_notMem_nodeSubtree {G : ClusterFactorGraph I V F}
    (hTree : G.toSimpleGraph.IsTree) (hRIP : G.HasRunningIntersection) {i : I}
    {x y u w : V ⊕ F} (hu_sub : u ∈ G.nodeSubtree x y) (hw_out : w ∉ G.nodeSubtree x y)
    (hu : i ∈ G.nodeScope u) (hw : i ∈ G.nodeScope w) : i ∈ G.nodeScope y := by
  classical
  obtain ⟨p, hp⟩ := hTree.connected.exists_isPath u w
  obtain ⟨q, hq⟩ := G.hasRunningIntersection_iff.mp hRIP i u w hu hw
  have heq : p = q.toPath.val :=
    congrArg Subtype.val ((hTree.isAcyclic.subsingleton_path u w).elim ⟨p, hp⟩ q.toPath)
  exact hq y (q.support_toPath_subset_support
    (heq ▸ mem_support_of_notMem_nodeSubtree hu_sub hw_out p))

private lemma subtree_decompose_factor {G : ClusterFactorGraph I V F}
    (hAcyc : G.toSimpleGraph.IsAcyclic) {f : F} {v : V} (hadj : G.adj f v) (u : V ⊕ F) :
    u ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v) ↔
      u = Sum.inr f ∨ ∃ v' : V, (G.adj f v' ∧ v' ≠ v) ∧
        (u = Sum.inl v' ∨ ∃ g : F, (G.adj g v' ∧ g ≠ f) ∧
          u ∈ G.nodeSubtree (Sum.inr g) (Sum.inl v')) := by
  refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
  · by_cases huf : u = Sum.inr f; · exact Or.inl huf
    rw [G.mem_nodeSubtree_iff] at hu
    obtain ⟨p, hp, hvp⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr hu
    have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm huf)
    obtain ⟨v', hsnd, hfv'⟩ := G.toSimpleGraph_adj_inr_iff.mp (p.adj_snd hnil)
    have hv'v : v' ≠ v := fun heq ↦ hvp (heq ▸ hsnd ▸
      List.mem_of_mem_tail (p.snd_mem_tail_support hnil))
    refine Or.inr ⟨v', ⟨hfv', hv'v⟩, ?_⟩
    by_cases huv' : u = Sum.inl v'; · exact Or.inl huv'
    let q : G.toSimpleGraph.Walk (Sum.inl v') u := p.tail.copy hsnd rfl
    have hq_path : q.IsPath := (p.tail.isPath_copy hsnd rfl).mpr hp.tail
    have hfq : Sum.inr f ∉ q.support := by
      rw [SimpleGraph.Walk.support_copy, p.support_tail_of_not_nil hnil]
      exact hp.start_notMem_tail_support
    have hqnil : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm huv')
    obtain ⟨g, hqsnd, hgv'⟩ := G.toSimpleGraph_adj_inl_iff.mp (q.adj_snd hqnil)
    have hgf : g ≠ f := fun heq ↦ hfq (heq ▸ hqsnd ▸
      List.mem_of_mem_tail (q.snd_mem_tail_support hqnil))
    refine Or.inr ⟨g, ⟨hgv', hgf⟩, ?_⟩; rw [G.mem_nodeSubtree_iff]
    refine ⟨q.tail.copy hqsnd rfl, ?_⟩
    rw [SimpleGraph.Walk.support_copy, q.support_tail_of_not_nil hqnil]
    exact hq_path.start_notMem_tail_support
  · rcases h with rfl | ⟨v', ⟨hfv', hv'v⟩, rfl | ⟨g, ⟨hgv', hgf⟩, hug⟩⟩
    · exact mem_nodeSubtree_self_of_ne (by simp)
    · exact mem_nodeSubtree_of_adj (mem_nodeSubtree_self_of_ne (by simp))
        ((G.toSimpleGraph_adj_inr_inl f v').mpr hfv') (by simp [hv'v])
    · rw [G.mem_nodeSubtree_iff] at hug ⊢
      obtain ⟨r, hr, hv'r⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr hug
      have hgv'_adj := (G.toSimpleGraph_adj_inl_inr v' g).mpr hgv'
      have hfv'_adj := (G.toSimpleGraph_adj_inr_inl f v').mpr hfv'
      have hadj_fv := (G.toSimpleGraph_adj_inr_inl f v).mpr hadj
      have hr1 : (SimpleGraph.Walk.cons hgv'_adj r).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff hgv'_adj r).mpr ⟨hr, hv'r⟩
      have hfr : Sum.inr f ∉ (SimpleGraph.Walk.cons hgv'_adj r).support := fun hmem ↦ by
        have hfg : (Sum.inr f : V ⊕ F) = Sum.inr g := by
          simpa using hAcyc.eq_snd_of_adj_start hr1 hfv'_adj.symm hmem
        exact hgf (Sum.inr.inj hfg).symm
      have hr2 : (SimpleGraph.Walk.cons hfv'_adj (SimpleGraph.Walk.cons hgv'_adj r)).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff hfv'_adj _).mpr ⟨hr1, hfr⟩
      refine ⟨SimpleGraph.Walk.cons hfv'_adj (SimpleGraph.Walk.cons hgv'_adj r), fun hmem ↦ ?_⟩
      have hvv' : (Sum.inl v : V ⊕ F) = Sum.inl v' := by
        simpa using hAcyc.eq_snd_of_adj_start hr2 hadj_fv hmem
      exact hv'v (Sum.inl.inj hvv').symm

private lemma subtree_decompose_var {G : ClusterFactorGraph I V F}
    (hTree : G.toSimpleGraph.IsTree) (v : V) (u : V ⊕ F) :
    u = Sum.inl v ∨ ∃ f : F, G.adj f v ∧ u ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v) := by
  by_cases huv : u = Sum.inl v; · exact Or.inl huv
  obtain ⟨p, hp⟩ := hTree.connected.exists_isPath (Sum.inl v) u
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm huv)
  obtain ⟨f, hsnd, hfv⟩ := G.toSimpleGraph_adj_inl_iff.mp (p.adj_snd hnil)
  refine Or.inr ⟨f, hfv, ?_⟩; rw [G.mem_nodeSubtree_iff]
  refine ⟨p.tail.copy hsnd rfl, ?_⟩
  rw [SimpleGraph.Walk.support_copy, p.support_tail_of_not_nil hnil]
  exact hp.start_notMem_tail_support

end TreeSubtreeHelpers

section ExactnessProofs
variable {I V F : Type*} {α : I → Type*}

/-- Exact subtree factor-to-variable message on `G`, summing the product of all factor potentials
in `G.nodeSubtree (Sum.inr f) (Sum.inl v)` over internal subtree coordinates. -/
noncomputable def subtreeFactorMessage [Fintype I] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (f : F) (v : V)
    (zv : ScopedCfg α (G.varScope v)) : ℝ := by
  classical
  exact ∑ zRest : ScopedCfg α (G.subtreeScope f v \ G.varScope v),
    ∏ h : {h : F // Sum.inr h ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v)},
      φ h.val (subRestrictCfg (G.factorScope_subset_subtreeScope h.property) (glueCfg zv zRest))

lemma subtreeFactorMessage_def [Fintype I] [Fintype F] [∀ i, Fintype (α i)]
    (G : ClusterFactorGraph I V F) (φ : FactorPotential G α) (f : F) (v : V)
    [iZ : Fintype (ScopedCfg α (G.subtreeScope f v \ G.varScope v))]
    [iH : Fintype {h : F // Sum.inr h ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v)}]
    (zv : ScopedCfg α (G.varScope v)) :
    subtreeFactorMessage G φ f v zv =
      ∑ zRest : ScopedCfg α (G.subtreeScope f v \ G.varScope v),
        ∏ h : {h : F // Sum.inr h ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v)},
          φ h.val (subRestrictCfg (G.factorScope_subset_subtreeScope h.property)
              (glueCfg zv zRest)) := by
  dsimp only [subtreeFactorMessage]
  refine (congrArg (fun inst ↦ @Finset.sum _ ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ iZ)).trans (Finset.sum_congr rfl fun _ _ ↦ ?_)
  exact congrArg (fun inst ↦ @Finset.prod _ ℝ _ (@Finset.univ _ inst) _) (Subsingleton.elim _ iH)

section BranchDecomposition

private lemma branch_scope_subset {β : Type*} {G : ClusterFactorGraph I V F} {S₀ T : Set I}
    {B : Finset β} {Sb Tb : β → Set I} (hsb : ∀ b ∈ B, Sb b ⊆ S₀) {b : β} (hbB : b ∈ B) {h : F}
    (hh : G.factorScope h ⊆ Tb b) (hT : T = S₀ ∪ ⋃ b ∈ B, (Tb b \ Sb b)) :
    G.factorScope h ⊆ T := by
  intro i hi; rw [hT]
  by_cases hiSb : i ∈ Sb b
  · exact Or.inl (hsb b hbB hiSb)
  · exact Or.inr (Set.mem_biUnion hbB ⟨hh hi, hiSb⟩)

private def castScopedCfg {S₁ S₂ : Set I} (h : S₁ = S₂) :
    ScopedCfg α S₁ ≃ ScopedCfg α S₂ where
  toFun w i := w ⟨i.val, h.symm ▸ i.property⟩
  invFun w i := w ⟨i.val, h ▸ i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] private lemma castScopedCfg_apply {S₁ S₂ : Set I} (h : S₁ = S₂)
    (w : ScopedCfg α S₁) (i : S₂) :
    castScopedCfg h w i = w ⟨i.val, h.symm ▸ i.property⟩ := rfl

private lemma sum_prod_disjoint_branches [Finite I] [Finite F] [∀ i, Finite (α i)]
    {β : Type*} (G : ClusterFactorGraph I V F) (φ : FactorPotential G α)
    {S₀ : Set I} (z₀ : ScopedCfg α S₀) (B : Finset β)
    (Sb : β → Set I) (hsb : ∀ b ∈ B, Sb b ⊆ S₀) (Tb : β → Set I)
    (hdisj₀ : ∀ b ∈ B, Disjoint S₀ (Tb b \ Sb b))
    (hpair : (↑B : Set β).PairwiseDisjoint (fun b ↦ Tb b \ Sb b))
    (Fb : β → Set F) (hFpair : (↑B : Set β).PairwiseDisjoint Fb)
    (hFscope : ∀ b ∈ B, ∀ h ∈ Fb b, G.factorScope h ⊆ Tb b)
    [∀ b : β, Fintype (ScopedCfg α (Tb b \ Sb b))]
    [∀ b : β, Fintype {h : F // h ∈ Fb b}]
    {T : Set I} (hT : T = S₀ ∪ ⋃ b ∈ B, (Tb b \ Sb b))
    [Fintype (ScopedCfg α (T \ S₀))]
    [iH : Fintype {h : F // ∃ b ∈ B, h ∈ Fb b}] :
    (∑ zRest : ScopedCfg α (T \ S₀),
      ∏ h : {h : F // ∃ b ∈ B, h ∈ Fb b},
        φ h.val (subRestrictCfg (by
          obtain ⟨b, hbB, hh⟩ := h.property
          exact branch_scope_subset hsb hbB (hFscope b hbB h.val hh) hT) (glueCfg z₀ zRest))) =
      ∏ b ∈ B.attach,
        (∑ w : ScopedCfg α (Tb b.val \ Sb b.val),
          ∏ h : {h : F // h ∈ Fb b.val},
            φ h.val (subRestrictCfg (hFscope b.val b.property h.val h.property)
              (glueCfg (subRestrictCfg (hsb b.val b.property) z₀) w))) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype F := Fintype.ofFinite F
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  induction B using Finset.induction_on generalizing T iH with
  | empty =>
    have hdiff : T \ S₀ = ∅ := by simp [hT]
    let uEmpty : Unique (ScopedCfg α (T \ S₀)) :=
      { default := fun i ↦ (Set.eq_empty_iff_forall_notMem.mp hdiff i.val i.property).elim
        uniq := fun _ ↦ funext fun i ↦
            (Set.eq_empty_iff_forall_notMem.mp hdiff i.val i.property).elim }
    have hEmpty : IsEmpty {h : F // ∃ b ∈ (∅ : Finset β), h ∈ Fb b} :=
      ⟨fun ⟨_, _, hb, _⟩ ↦ Finset.notMem_empty _ hb⟩
    rw [@Fintype.sum_unique _ _ _ _ uEmpty, @Fintype.prod_empty _ _ _ _ hEmpty,
      Finset.attach_empty, Finset.prod_empty]
  | @insert b₀ B' hb₀ ih =>
    have hsb₀ : Sb b₀ ⊆ S₀ := hsb b₀ (Finset.mem_insert_self b₀ B')
    have hsb' : ∀ b ∈ B', Sb b ⊆ S₀ := fun b hb ↦ hsb b (Finset.mem_insert_of_mem hb)
    have hdisj₀₀ : Disjoint S₀ (Tb b₀ \ Sb b₀) := hdisj₀ b₀ (Finset.mem_insert_self b₀ B')
    have hdisj₀' : ∀ b ∈ B', Disjoint S₀ (Tb b \ Sb b) :=
      fun b hb ↦ hdisj₀ b (Finset.mem_insert_of_mem hb)
    have hpair' := hpair.subset (Finset.subset_insert b₀ B')
    have hFpair' := hFpair.subset (Finset.subset_insert b₀ B')
    have hFscope₀ : ∀ h ∈ Fb b₀, G.factorScope h ⊆ Tb b₀ :=
      hFscope b₀ (Finset.mem_insert_self b₀ B')
    have hFscope' : ∀ b ∈ B', ∀ h ∈ Fb b, G.factorScope h ⊆ Tb b :=
      fun b hb ↦ hFscope b (Finset.mem_insert_of_mem hb)
    let T' : Set I := S₀ ∪ ⋃ b ∈ B', (Tb b \ Sb b)
    have hdisj_b₀_B' : ∀ b ∈ B', Disjoint (Tb b₀ \ Sb b₀) (Tb b \ Sb b) := fun b hb ↦
      hpair (Finset.mem_insert_self b₀ B') (Finset.mem_insert_of_mem hb)
        (fun heq ↦ hb₀ (heq ▸ hb))
    have hsub_diff : T' \ S₀ ⊆ T \ S₀ := fun i ⟨hiT', hiS₀⟩ ↦ ⟨by
      rw [hT]; rcases hiT' with h₁ | ⟨_, ⟨b, rfl⟩, _, ⟨hb, rfl⟩, hib⟩
      · exact Or.inl h₁
      · exact Or.inr (Set.mem_biUnion (Finset.mem_insert_of_mem hb) hib), hiS₀⟩
    have hdiff_eq : (T \ S₀) \ (T' \ S₀) = Tb b₀ \ Sb b₀ := by
      ext i; simp only [Set.mem_sdiff, hT, T', Set.mem_union, Set.mem_iUnion, Finset.mem_insert]
      refine ⟨?_, fun hib₀ ↦ ?_⟩
      · rintro ⟨⟨hiS₀ | ⟨b, rfl | hb, hib⟩, hniS₀⟩, hnot⟩
        · exact absurd hiS₀ hniS₀
        · exact hib
        · exact absurd ⟨Or.inr ⟨b, hb, hib⟩, hniS₀⟩ hnot
      · have hniS₀ : i ∉ S₀ := Set.disjoint_right.mp hdisj₀₀ hib₀
        refine ⟨⟨Or.inr ⟨b₀, Or.inl rfl, hib₀⟩, hniS₀⟩, fun ⟨hiu, _⟩ ↦ ?_⟩
        rcases hiu with h₁ | ⟨b, hb, hib⟩
        · exact hniS₀ h₁
        · exact Set.disjoint_left.mp (hdisj_b₀_B' b hb) hib₀ hib
    let eW := castScopedCfg (α := α) hdiff_eq
    have hFdisj : ∀ b ∈ B', Disjoint (Fb b₀) (Fb b) := fun b hb ↦
      hFpair (Finset.mem_insert_self b₀ B') (Finset.mem_insert_of_mem hb)
        (fun heq ↦ hb₀ (heq ▸ hb))
    let eF : {h : F // h ∈ Fb b₀} ⊕ {h : F // ∃ b ∈ B', h ∈ Fb b} ≃
        {h : F // ∃ b ∈ insert b₀ B', h ∈ Fb b} :=
      { toFun := fun s ↦ match s with
          | Sum.inl h => ⟨h.val, b₀, Finset.mem_insert_self b₀ B', h.property⟩
          | Sum.inr h => ⟨h.val, let ⟨b, hb, hh⟩ :=
              h.property; ⟨b, Finset.mem_insert_of_mem hb, hh⟩⟩
        invFun := fun h ↦ if hh₀ : h.val ∈ Fb b₀ then Sum.inl ⟨h.val, hh₀⟩
          else Sum.inr ⟨h.val, by
            obtain ⟨b, hb, hh⟩ := h.property
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact absurd hh hh₀
            · exact ⟨b, hb', hh⟩⟩
        left_inv := fun s ↦ by
          cases s with
          | inl h => simp [h.property]
          | inr h =>
            obtain ⟨b, hb, hh⟩ := h.property
            simp [show h.val ∉ Fb b₀ from fun hh₀ ↦ Set.disjoint_left.mp (hFdisj b hb) hh₀ hh]
        right_inv := fun h ↦ by by_cases hh₀ : h.val ∈ Fb b₀ <;> simp [hh₀] }
    rw [sum_scopedCfg_eq_sum_glueCfg hsub_diff]
    have hinner (z' : ScopedCfg α (T' \ S₀)) (w₀ : ScopedCfg α ((T \ S₀) \ (T' \ S₀))) :
        (∏ h : {h : F // ∃ b ∈ insert b₀ B', h ∈ Fb b},
          φ h.val (subRestrictCfg (by
            obtain ⟨b, hbB, hh⟩ := h.property
            exact branch_scope_subset hsb hbB (hFscope b hbB h.val hh) hT)
            (glueCfg z₀ (glueCfg z' w₀)))) =
        (∏ h : {h : F // h ∈ Fb b₀},
          φ h.val (subRestrictCfg (hFscope₀ h.val h.property)
            (glueCfg (subRestrictCfg hsb₀ z₀) (eW w₀)))) *
        (∏ h : {h : F // ∃ b ∈ B', h ∈ Fb b},
          φ h.val (subRestrictCfg (by
            obtain ⟨b, hbB, hh⟩ := h.property
            exact branch_scope_subset hsb' hbB (hFscope' b hbB h.val hh) rfl)
            (glueCfg z₀ z'))) := by
      rw [← eF.prod_comp, Fintype.prod_sum_type]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun h _ ↦ ?_)
        (Finset.prod_congr rfl fun h _ ↦ ?_)
      · change φ h.val (subRestrictCfg (branch_scope_subset hsb
            (Finset.mem_insert_self b₀ B') (hFscope₀ h.val h.property) hT)
            (glueCfg z₀ (glueCfg z' w₀))) =
          φ h.val (subRestrictCfg (hFscope₀ h.val h.property)
            (glueCfg (subRestrictCfg hsb₀ z₀) (castScopedCfg hdiff_eq w₀)))
        congr 1; ext i
        by_cases hiSb₀ : i.val ∈ Sb b₀
        · simp [hiSb₀, hsb₀ hiSb₀]
        · have hib₀ : i.val ∈ Tb b₀ \ Sb b₀ := ⟨hFscope₀ h.val h.property i.property, hiSb₀⟩
          have hniS₀ : i.val ∉ S₀ := Set.disjoint_right.mp hdisj₀₀ hib₀
          have hniT' : i.val ∉ T' \ S₀ := ((Set.ext_iff.mp hdiff_eq i.val).mpr hib₀).2
          simp [hiSb₀, hniS₀, hniT']
      · obtain ⟨b, hbB', hh⟩ := h.property
        change φ h.val (subRestrictCfg (branch_scope_subset hsb
            (Finset.mem_insert_of_mem hbB') (hFscope' b hbB' h.val hh) hT)
            (glueCfg z₀ (glueCfg z' w₀))) =
          φ h.val (subRestrictCfg (branch_scope_subset hsb' hbB' (hFscope' b hbB' h.val hh) rfl)
            (glueCfg z₀ z'))
        congr 1; ext i
        by_cases hiS₀ : i.val ∈ S₀
        · simp [hiS₀]
        · have hiSb : i.val ∉ Sb b := fun hs ↦ hiS₀ (hsb' b hbB' hs)
          have hiT' : i.val ∈ T' \ S₀ :=
            ⟨Or.inr (Set.mem_biUnion hbB' ⟨hFscope' b hbB' h.val hh i.property, hiSb⟩), hiS₀⟩
          simp [hiS₀, hiT']
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    have heW : (∑ w₀ : ScopedCfg α ((T \ S₀) \ (T' \ S₀)),
        ∏ h : {h : F // h ∈ Fb b₀},
          φ h.val (subRestrictCfg (hFscope₀ h.val h.property)
            (glueCfg (subRestrictCfg hsb₀ z₀) (eW w₀)))) =
      ∑ w : ScopedCfg α (Tb b₀ \ Sb b₀),
        ∏ h : {h : F // h ∈ Fb b₀},
          φ h.val (subRestrictCfg (hFscope₀ h.val h.property)
            (glueCfg (subRestrictCfg hsb₀ z₀) w)) := Fintype.sum_equiv eW _ _ fun _ ↦ rfl
    have h_ih := ih (T := T') hsb' hdisj₀' hpair' hFpair' hFscope' rfl
    rw [heW, h_ih, Finset.attach_insert, Finset.prod_insert (by simp [hb₀]), Finset.prod_image]
    intro x _ y _ h
    exact Subtype.ext (congrArg (Subtype.val : {z // z ∈ insert b₀ B'} → β) h)

/-- On a factor-graph tree with running intersection, `subtreeFactorMessage G φ` is a fixed point
of `rawSumProductFactorStep G φ` along every incident pair `G.adj f v`. -/
theorem rawSumProductFactorStep_subtreeFactorMessage_of_adj
    [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)]
    {G : ClusterFactorGraph I V F} (hTree : G.toSimpleGraph.IsTree)
    (hRIP : G.HasRunningIntersection) (φ : FactorPotential G α)
    {f : F} {v : V} (hadj : G.adj f v) (zv : ScopedCfg α (G.varScope v)) :
    rawSumProductFactorStep G φ (subtreeFactorMessage G φ) f v zv =
      subtreeFactorMessage G φ f v zv := by
  classical
  let B : Finset (V × F) := Finset.univ.filter fun p ↦
    (G.adj f p.1 ∧ p.1 ≠ v) ∧ (G.adj p.2 p.1 ∧ p.2 ≠ f)
  let Sb (p : V × F) : Set I := G.varScope p.1
  let Tb (p : V × F) : Set I := G.subtreeScope p.2 p.1
  let Fb (p : V × F) : Set F :=
    {h : F | Sum.inr h ∈ G.nodeSubtree (Sum.inr p.2) (Sum.inl p.1)}
  have h_in_sub (v' : V) (g : F) (hfv' : G.adj f v') (hgv' : G.adj g v') (hgf : g ≠ f)
      {w : V ⊕ F} (hw : w ∈ G.nodeSubtree (Sum.inr g) (Sum.inl v')) :
      w ∈ G.nodeSubtree (Sum.inl v') (Sum.inr f) := by
    rw [G.mem_nodeSubtree_iff] at hw ⊢
    obtain ⟨r, hr, hv'r⟩ := SimpleGraph.exists_isPath_notMem_support_iff.mpr hw
    have hgv'_adj := (G.toSimpleGraph_adj_inl_inr v' g).mpr hgv'
    have hfv'_adj := (G.toSimpleGraph_adj_inl_inr v' f).mpr hfv'
    have hr1 : (SimpleGraph.Walk.cons hgv'_adj r).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hgv'_adj r).mpr ⟨hr, hv'r⟩
    refine ⟨SimpleGraph.Walk.cons hgv'_adj r, fun hmem ↦ ?_⟩
    have hfg : (Sum.inr f : V ⊕ F) = Sum.inr g := by
      simpa using hTree.isAcyclic.eq_snd_of_adj_start hr1 hfv'_adj hmem
    exact hgf (Sum.inr.inj hfg).symm
  have hsub_disj : ∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ p₂ →
      Disjoint (G.nodeSubtree (Sum.inr p₁.2) (Sum.inl p₁.1))
        (G.nodeSubtree (Sum.inr p₂.2) (Sum.inl p₂.1)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨⟨hfv₁, _⟩, hgv₁, hgf₁⟩ := (Finset.mem_filter.mp hp₁).2
    obtain ⟨⟨hfv₂, _⟩, hgv₂, hgf₂⟩ := (Finset.mem_filter.mp hp₂).2
    refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    by_cases hv12 : p₁.1 = p₂.1
    · refine Prod.ext hv12 (Sum.inr.inj (nodeSubtree_child_eq_of_mem hTree.isAcyclic
        ((G.toSimpleGraph_adj_inl_inr p₁.1 p₁.2).mpr hgv₁)
        ((G.toSimpleGraph_adj_inl_inr p₁.1 p₂.2).mpr (hv12 ▸ hgv₂)) hu₁ (hv12 ▸ hu₂)))
    · exact absurd (Sum.inl.inj (nodeSubtree_child_eq_of_mem hTree.isAcyclic
        ((G.toSimpleGraph_adj_inr_inl f p₁.1).mpr hfv₁)
        ((G.toSimpleGraph_adj_inr_inl f p₂.1).mpr hfv₂)
        (h_in_sub p₁.1 p₁.2 hfv₁ hgv₁ hgf₁ hu₁)
        (h_in_sub p₂.1 p₂.2 hfv₂ hgv₂ hgf₂ hu₂))) hv12
  have hf_notMem : ∀ p ∈ B, Sum.inr f ∉ G.nodeSubtree (Sum.inr p.2) (Sum.inl p.1) := by
    intro p hp hmem; obtain ⟨⟨hfv', _⟩, hgv', hgf⟩ := (Finset.mem_filter.mp hp).2
    exact notMem_nodeSubtree_right G (Sum.inl p.1) (Sum.inr f)
      (h_in_sub p.1 p.2 hfv' hgv' hgf hmem)
  have hsb : ∀ p ∈ B, Sb p ⊆ G.factorScope f :=
    fun p hp ↦ G.varScope_subset_factorScope (Finset.mem_filter.mp hp).2.1.1
  have hdisj₀ : ∀ p ∈ B, Disjoint (G.factorScope f) (Tb p \ Sb p) := by
    intro p hp; refine Set.disjoint_right.mpr fun i ⟨hiTb, hniSb⟩ hif ↦ hniSb ?_
    dsimp only [Tb] at hiTb; rw [G.subtreeScope_def] at hiTb
    rcases hiTb with hiSb | ⟨_, ⟨u, rfl⟩, _, ⟨hu, rfl⟩, hiu⟩
    · exact hiSb
    · dsimp only [Sb]; rw [← G.nodeScope_inl p.1]
      exact mem_nodeScope_sep_of_notMem_nodeSubtree hTree hRIP hu (hf_notMem p hp) hiu
        ((G.nodeScope_inr f).symm ▸ hif)
  have hpair : (↑B : Set (V × F)).PairwiseDisjoint (fun p ↦ Tb p \ Sb p) := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Set.disjoint_left.mpr fun i ⟨hi₁, hni₁⟩ ⟨hi₂, hni₂⟩ ↦ hni₁ ?_
    dsimp only [Tb] at hi₁ hi₂; rw [G.subtreeScope_def] at hi₁ hi₂
    rcases hi₁ with h₁ | ⟨_, ⟨u₁, rfl⟩, _, ⟨hu₁, rfl⟩, hiu₁⟩
    · exact h₁
    · rcases hi₂ with h₂ | ⟨_, ⟨u₂, rfl⟩, _, ⟨hu₂, rfl⟩, hiu₂⟩
      · exact absurd h₂ hni₂
      · dsimp only [Sb]; rw [← G.nodeScope_inl p₁.1]
        exact mem_nodeScope_sep_of_notMem_nodeSubtree hTree hRIP hu₁
          (Set.disjoint_right.mp (hsub_disj p₁ hp₁ p₂ hp₂ hne) hu₂) hiu₁ hiu₂
  have hFpair : (↑B : Set (V × F)).PairwiseDisjoint Fb := fun p₁ hp₁ p₂ hp₂ hne ↦
    Set.disjoint_left.mpr fun _ hh₁ hh₂ ↦ Set.disjoint_left.mp (hsub_disj p₁ hp₁ p₂ hp₂ hne) hh₁ hh₂
  have hFscope : ∀ p ∈ B, ∀ h ∈ Fb p, G.factorScope h ⊆ Tb p :=
    fun _ _ _ hh ↦ G.factorScope_subset_subtreeScope hh
  have hT : G.subtreeScope f v = G.factorScope f ∪ ⋃ p ∈ B, (Tb p \ Sb p) := by
    ext i; simp only [ClusterFactorGraph.subtreeScope_def, Set.mem_union, Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro (hiv | ⟨u, hu, hiu⟩)
      · exact Or.inl (G.varScope_subset_factorScope hadj hiv)
      · rcases (subtree_decompose_factor hTree.isAcyclic hadj u).mp hu with
          rfl | ⟨v', hfv', rfl | ⟨g, hgv', hug⟩⟩
        · exact Or.inl (G.nodeScope_inr f ▸ hiu)
        · exact Or.inl (G.varScope_subset_factorScope hfv'.1 (G.nodeScope_inl v' ▸ hiu))
        · by_cases hiv' : i ∈ G.varScope v'
          · exact Or.inl (G.varScope_subset_factorScope hfv'.1 hiv')
          · refine Or.inr ⟨(v', g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv', hgv'⟩,
              ⟨?_, hiv'⟩⟩
            dsimp only [Tb]; rw [G.subtreeScope_def]
            exact Or.inr (Set.mem_biUnion hug hiu)
    · rintro (hif | ⟨p, hp, ⟨hiTb, _⟩⟩)
      · exact Or.inr ⟨Sum.inr f, mem_nodeSubtree_self_of_ne (by simp),
          (G.nodeScope_inr f).symm ▸ hif⟩
      · obtain ⟨hfv', hgv'⟩ := (Finset.mem_filter.mp hp).2
        dsimp only [Tb] at hiTb; rw [G.subtreeScope_def] at hiTb
        rcases hiTb with hiv' | ⟨_, ⟨u, rfl⟩, _, ⟨hu, rfl⟩, hiu⟩
        · exact Or.inr ⟨Sum.inr f, mem_nodeSubtree_self_of_ne (by simp),
            (G.nodeScope_inr f).symm ▸ G.varScope_subset_factorScope hfv'.1 hiv'⟩
        · exact Or.inr ⟨u, (subtree_decompose_factor hTree.isAcyclic hadj u).mpr
            (Or.inr ⟨p.1, hfv', Or.inr ⟨p.2, hgv', hu⟩⟩), hiu⟩
  have hsub_f : G.factorScope f \ G.varScope v ⊆ G.subtreeScope f v \ G.varScope v :=
    fun _ ⟨hif, hniv⟩ ↦ ⟨by rw [hT]; exact Or.inl hif, hniv⟩
  have hdiff_f : (G.subtreeScope f v \ G.varScope v) \ (G.factorScope f \ G.varScope v) =
      G.subtreeScope f v \ G.factorScope f := by
    ext i; simp only [Set.mem_sdiff]
    have hi_sub : i ∈ G.varScope v → i ∈ G.factorScope f :=
      fun hi ↦ G.varScope_subset_factorScope hadj hi
    tauto
  let eRest := castScopedCfg (α := α) hdiff_f
  let eH : Unit ⊕ {h : F // ∃ p ∈ B, h ∈ Fb p} ≃
      {h : F // Sum.inr h ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v)} :=
    { toFun := fun s ↦ match s with
        | Sum.inl () => ⟨f, mem_nodeSubtree_self_of_ne (by simp)⟩
        | Sum.inr h => ⟨h.val, by
          obtain ⟨p, hp, hh⟩ := h.property; obtain ⟨hfv', hgv'⟩ := (Finset.mem_filter.mp hp).2
          exact (subtree_decompose_factor hTree.isAcyclic hadj (Sum.inr h.val)).mpr
            (Or.inr ⟨p.1, hfv', Or.inr ⟨p.2, hgv', hh⟩⟩)⟩
      invFun := fun h ↦ if hhf : h.val = f then Sum.inl () else Sum.inr ⟨h.val, by
        rcases (subtree_decompose_factor hTree.isAcyclic hadj (Sum.inr h.val)).mp h.property with
          heq | ⟨v', hfv', heq | ⟨g, hgv', hh⟩⟩
        · exact absurd (Sum.inr.inj heq) hhf
        · exact nomatch heq
        · exact ⟨(v', g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv', hgv'⟩, hh⟩⟩
      left_inv := fun s ↦ by
        cases s with
        | inl u => cases u; simp
        | inr h =>
          obtain ⟨p, hp, hh⟩ := h.property
          simp [show h.val ≠ f from fun heq ↦ hf_notMem p hp (heq ▸ hh)]
      right_inv := fun h ↦ by by_cases hhf : h.val = f <;> simp [hhf, Subtype.ext_iff] }
  rw [subtreeFactorMessage_def, sum_scopedCfg_eq_sum_glueCfg hsub_f, rawSumProductFactorStep_def]
  refine Finset.sum_congr rfl fun zRest _ ↦ ?_
  have hsplit (zExt : ScopedCfg α ((G.subtreeScope f v \ G.varScope v) \
      (G.factorScope f \ G.varScope v))) :
      (∏ h : {h : F // Sum.inr h ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v)},
        φ h.val (subRestrictCfg (G.factorScope_subset_subtreeScope h.property)
          (glueCfg zv (glueCfg zRest zExt)))) =
      φ f (glueCfg zv zRest) *
        ∏ h : {h : F // ∃ p ∈ B, h ∈ Fb p},
          φ h.val (subRestrictCfg (by
            obtain ⟨p, hpB, hh⟩ := h.property
            exact branch_scope_subset hsb hpB (hFscope p hpB h.val hh) hT)
            (glueCfg (glueCfg zv zRest) (eRest zExt))) := by
    rw [← eH.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun h _ ↦ ?_)
    · change φ f (subRestrictCfg
          (G.factorScope_subset_subtreeScope (mem_nodeSubtree_self_of_ne (by simp)))
          (glueCfg zv (glueCfg zRest zExt))) =
        φ f (glueCfg zv zRest)
      congr 1; ext i; by_cases hiv : i.val ∈ G.varScope v
      · simp [hiv]
      · simp [hiv, show i.val ∈ G.factorScope f \ G.varScope v from ⟨i.property, hiv⟩]
    · obtain ⟨p, hpB, hh⟩ := h.property
      change φ h.val (subRestrictCfg (G.factorScope_subset_subtreeScope (eH (Sum.inr h)).property)
          (glueCfg zv (glueCfg zRest zExt))) =
        φ h.val (subRestrictCfg (branch_scope_subset hsb hpB (hFscope p hpB h.val hh) hT)
          (glueCfg (glueCfg zv zRest) (castScopedCfg hdiff_f zExt)))
      congr 1; ext i; by_cases hif : i.val ∈ G.factorScope f
      · by_cases hiv : i.val ∈ G.varScope v
        · simp [hif, hiv]
        · simp [hif, hiv, show i.val ∈ G.factorScope f \ G.varScope v from ⟨hif, hiv⟩]
      · have hniv : i.val ∉ G.varScope v := fun hiv ↦ hif (G.varScope_subset_factorScope hadj hiv)
        simp [hif, hniv,
          show i.val ∉ G.factorScope f \ G.varScope v from fun hm ↦ hif hm.1]
  simp_rw [hsplit, ← Finset.mul_sum]; congr 1
  have heRest : (∑ zExt : ScopedCfg α ((G.subtreeScope f v \ G.varScope v) \
      (G.factorScope f \ G.varScope v)),
      ∏ h : {h : F // ∃ p ∈ B, h ∈ Fb p},
        φ h.val (subRestrictCfg (by
          obtain ⟨p, hpB, hh⟩ := h.property
          exact branch_scope_subset hsb hpB (hFscope p hpB h.val hh) hT)
          (glueCfg (glueCfg zv zRest) (eRest zExt)))) =
    ∑ w : ScopedCfg α (G.subtreeScope f v \ G.factorScope f),
      ∏ h : {h : F // ∃ p ∈ B, h ∈ Fb p},
        φ h.val (subRestrictCfg (by
          obtain ⟨p, hpB, hh⟩ := h.property
          exact branch_scope_subset hsb hpB (hFscope p hpB h.val hh) hT)
          (glueCfg (glueCfg zv zRest) w)) := Fintype.sum_equiv eRest _ _ fun _ ↦ rfl
  rw [heRest, sum_prod_disjoint_branches G φ (glueCfg zv zRest) B Sb hsb Tb hdisj₀
    hpair Fb hFpair hFscope hT]
  let S_vg := Σ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
    {g : F // g ∈ Finset.univ.filter (fun g : F ↦ G.adj g v'.val ∧ g ≠ f)}
  have hprod_sigma :
      (∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
        ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f,
          subtreeFactorMessage G φ g v'.val
            (subRestrictCfg (G.varScope_subset_factorScope v'.property.1) (glueCfg zv zRest))) =
      ∏ s : S_vg, subtreeFactorMessage G φ s.2.val s.1.val
        (subRestrictCfg (G.varScope_subset_factorScope s.1.property.1) (glueCfg zv zRest)) := by
    rw [Fintype.prod_sigma]; exact Finset.prod_congr rfl fun _ _ ↦ (Finset.prod_attach _ _).symm
  let eB : S_vg ≃ {p // p ∈ B} :=
    ⟨fun s ↦ ⟨(s.1.val, s.2.val), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, s.1.property, (Finset.mem_filter.mp s.2.property).2⟩⟩,
     fun p ↦ ⟨⟨p.val.1, (Finset.mem_filter.mp p.property).2.1⟩,
      ⟨p.val.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.property).2.2⟩⟩⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hB_att : B.attach = Finset.univ := by ext; simp
  rw [hprod_sigma, hB_att, ← eB.prod_comp]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [subtreeFactorMessage_def]; rfl

section Stabilization
variable [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)]

private lemma rawSumProductFactorStep_congr_on {G : ClusterFactorGraph I V F}
    {φ : FactorPotential G α} {m₀ m₁ : FactorMessage G α} {f : F} {v : V}
    (h : ∀ (v' : V) (g : F), (G.adj f v' ∧ v' ≠ v) → (G.adj g v' ∧ g ≠ f) →
      m₀ g v' = m₁ g v') :
    rawSumProductFactorStep G φ m₀ f v = rawSumProductFactorStep G φ m₁ f v := by
  ext zv; classical
  rw [rawSumProductFactorStep_def, rawSumProductFactorStep_def]
  refine Finset.sum_congr rfl fun _ _ ↦ congrArg (_ * ·)
    (Finset.prod_congr rfl fun v' _ ↦ Finset.prod_congr rfl fun g hg ↦ ?_)
  exact congrFun (h v'.val g v'.property (Finset.mem_filter.mp hg).2) _

private lemma exists_nonbacktracking_walk_of_iterate_ne {G : ClusterFactorGraph I V F}
    {φ : FactorPotential G α} {m₀ m₁ : FactorMessage G α} :
    ∀ (k : ℕ) {f : F} {v : V} (hadj : G.adj f v),
      ((rawSumProductFactorStep G φ)^[k] m₀) f v ≠
        ((rawSumProductFactorStep G φ)^[k] m₁) f v →
      ∃ (u : V ⊕ F) (q : G.toSimpleGraph.Walk (Sum.inr f) u),
        let p := SimpleGraph.Walk.cons ((G.toSimpleGraph_adj_inl_inr v f).mpr hadj) q
        List.IsChain (· ≠ ·) p.edges ∧ p.length = 2 * k + 1 := by
  intro k
  induction k with
  | zero => intro f v _ _; exact ⟨Sum.inr f, .nil, by simp, rfl⟩
  | succ k ih =>
    intro f v hadj hne
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hne
    obtain ⟨v', g, ⟨hfv', hv'v⟩, ⟨hgv', hgf⟩, hne'⟩ :
        ∃ (v' : V) (g : F), (G.adj f v' ∧ v' ≠ v) ∧ (G.adj g v' ∧ g ≠ f) ∧
          ((rawSumProductFactorStep G φ)^[k] m₀) g v' ≠
            ((rawSumProductFactorStep G φ)^[k] m₁) g v' := by
      by_contra! h; exact hne (rawSumProductFactorStep_congr_on h)
    obtain ⟨u, q', hchain', hlen'⟩ := ih hgv' hne'
    have hfv'_adj := (G.toSimpleGraph_adj_inr_inl f v').mpr hfv'
    have hgv'_adj := (G.toSimpleGraph_adj_inl_inr v' g).mpr hgv'
    refine ⟨u, .cons hfv'_adj (.cons hgv'_adj q'), ?_, ?_⟩
    · simp only [SimpleGraph.Walk.edges_cons, List.isChain_cons_cons]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, hchain'⟩
      · rcases Sym2.eq_iff.mp heq with ⟨h₁, _⟩ | ⟨h₁, _⟩
        · exact nomatch h₁
        · exact hv'v (Sum.inl.inj h₁).symm
      · rcases Sym2.eq_iff.mp heq with ⟨h₁, _⟩ | ⟨h₁, _⟩
        · exact nomatch h₁
        · exact hgf (Sum.inr.inj h₁).symm
    · simp only [SimpleGraph.Walk.length_cons] at hlen' ⊢; omega

private lemma iterate_subtreeFactorMessage_of_adj {G : ClusterFactorGraph I V F}
    (hTree : G.toSimpleGraph.IsTree) (hRIP : G.HasRunningIntersection)
    (φ : FactorPotential G α) :
    ∀ (k : ℕ) {f : F} {v : V}, G.adj f v →
      ((rawSumProductFactorStep G φ)^[k] (subtreeFactorMessage G φ)) f v =
        subtreeFactorMessage G φ f v := by
  intro k; induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro f v hadj
    rw [Function.iterate_succ_apply',
      rawSumProductFactorStep_congr_on fun _ _ _ hg ↦ ih hg.1]
    ext zv; exact rawSumProductFactorStep_subtreeFactorMessage_of_adj hTree hRIP φ hadj zv

/-- On a factor-graph tree with running intersection, `rawSumProductFactorStep G φ` stabilizes from
`unitFactorMessage` to `subtreeFactorMessage G φ` on every edge `G.adj f v` in at most
`(G.toSimpleGraph.diam + 1) / 2` steps. -/
theorem iterate_rawSumProductFactorStep_eq_of_diam_le
    {G : ClusterFactorGraph I V F} (hTree : G.toSimpleGraph.IsTree)
    (hRIP : G.HasRunningIntersection) (φ : FactorPotential G α)
    {k : ℕ} (hk : (G.toSimpleGraph.diam + 1) / 2 ≤ k)
    {f : F} {v : V} (hadj : G.adj f v) :
    ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) f v =
      subtreeFactorMessage G φ f v := by
  rw [← iterate_subtreeFactorMessage_of_adj hTree hRIP φ k hadj]
  by_contra hne
  obtain ⟨u, q, hchain, hlen⟩ := exists_nonbacktracking_walk_of_iterate_ne k hadj hne
  set p := SimpleGraph.Walk.cons ((G.toSimpleGraph_adj_inl_inr v f).mpr hadj) q
  have hp : p.IsPath := (hTree.isAcyclic.isPath_iff_isChain p).mpr hchain
  obtain ⟨r, hr, hdist⟩ := hTree.connected.exists_path_of_dist (Sum.inl v) u
  have hp_eq : p = r :=
    congrArg Subtype.val ((hTree.isAcyclic.subsingleton_path (Sum.inl v) u).elim ⟨p, hp⟩ ⟨r, hr⟩)
  have _ : Nonempty (V ⊕ F) := ⟨Sum.inl v⟩
  have hediam : G.toSimpleGraph.ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp hTree.connected
  have hle : G.toSimpleGraph.dist (Sum.inl v) u ≤ G.toSimpleGraph.diam :=
    SimpleGraph.dist_le_diam hediam
  have hlen_dist : p.length = G.toSimpleGraph.dist (Sum.inl v) u := hp_eq ▸ hdist
  omega

/-- Diameter-bound specialization: when `G.adj f v` holds, `1 ≤ G.toSimpleGraph.diam`, so
`rawSumProductFactorStep G φ` stabilizes for all `k ≥ G.toSimpleGraph.diam`. -/
theorem iterate_rawSumProductFactorStep_eq_of_diam
    {G : ClusterFactorGraph I V F} (hTree : G.toSimpleGraph.IsTree)
    (hRIP : G.HasRunningIntersection) (φ : FactorPotential G α)
    {k : ℕ} (hk : G.toSimpleGraph.diam ≤ k) {f : F} {v : V} (hadj : G.adj f v) :
    ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) f v =
      subtreeFactorMessage G φ f v := by
  have _ : Nontrivial (V ⊕ F) := ⟨Sum.inl v, Sum.inr f, by simp⟩
  have hdiam_ne : G.toSimpleGraph.diam ≠ 0 := SimpleGraph.diam_ne_zero_of_ediam_ne_top
    (SimpleGraph.connected_iff_ediam_ne_top.mp hTree.connected)
  exact iterate_rawSumProductFactorStep_eq_of_diam_le hTree hRIP φ (by omega) hadj

/-- Cardinality-bound specialization: `rawSumProductFactorStep G φ` stabilizes on all edges for
`k ≥ Fintype.card (V ⊕ F)`. -/
theorem iterate_rawSumProductFactorStep_eq_of_card_le
    {G : ClusterFactorGraph I V F} (hTree : G.toSimpleGraph.IsTree)
    (hRIP : G.HasRunningIntersection) (φ : FactorPotential G α)
    {k : ℕ} (hk : Fintype.card (V ⊕ F) ≤ k) {f : F} {v : V} (hadj : G.adj f v) :
    ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) f v =
      subtreeFactorMessage G φ f v := by
  rw [← iterate_subtreeFactorMessage_of_adj hTree hRIP φ k hadj]
  by_contra hne
  obtain ⟨u, q, hchain, hlen⟩ := exists_nonbacktracking_walk_of_iterate_ne k hadj hne
  set p := SimpleGraph.Walk.cons ((G.toSimpleGraph_adj_inl_inr v f).mpr hadj) q
  have hle := ((hTree.isAcyclic.isPath_iff_isChain p).mpr hchain).support_nodup.length_le_card
  rw [p.length_support, hlen] at hle; omega

end Stabilization

section UnnormalizedMarginals

private noncomputable def globalFiberEquiv {S : Set I} (zS : ScopedCfg α S) :
    ScopedCfg α (Set.univ \ S) ≃ {z : ∀ i : I, α i // restrictCfg S z = zS} where
  toFun zRest := ⟨fun i ↦ glueCfg zS zRest ⟨i, Set.mem_univ i⟩,
    funext fun i ↦ by
      rw [restrictCfg_apply]
      exact glueCfg_mem zS zRest (i := ⟨i.val, Set.mem_univ i.val⟩) i.property⟩
  invFun z i := z.val i.val
  left_inv zRest := funext fun i ↦ glueCfg_notMem zS zRest (i :=
      ⟨i.val, Set.mem_univ i.val⟩) i.property.2
  right_inv z := Subtype.ext <| funext fun i ↦ by
    by_cases hi : i ∈ S
    · exact (glueCfg_mem zS _ (i := ⟨i, Set.mem_univ i⟩) hi).trans
        ((congrFun z.property ⟨i, hi⟩).symm.trans (restrictCfg_apply S z.val ⟨i, hi⟩))
    · exact glueCfg_notMem zS _ (i := ⟨i, Set.mem_univ i⟩) hi

@[simp] private lemma globalFiberEquiv_coe_apply {S : Set I} (zS : ScopedCfg α S)
    (zRest : ScopedCfg α (Set.univ \ S)) (i : I) :
    (globalFiberEquiv zS zRest).val i = glueCfg zS zRest ⟨i, Set.mem_univ i⟩ := rfl

variable [Fintype I] [Fintype F] [∀ i, Fintype (α i)]

/-- Exact unnormalized cluster marginal: on a factor-graph tree satisfying running intersection and
variable-scope coverage `(⋃ u, G.varScope u) = Set.univ`, `rawClusterBelief` at
`subtreeFactorMessage G φ` equals the fiber sum of `globalFactorWeight G φ`. -/
theorem rawClusterBelief_subtreeFactorMessage_eq_subtype_sum
    {G : ClusterFactorGraph I V F} (hTree : G.toSimpleGraph.IsTree)
    (hRIP : G.HasRunningIntersection) (hCover : (⋃ u : V, G.varScope u) = Set.univ)
    (φ : FactorPotential G α) (v : V) (zv : ScopedCfg α (G.varScope v))
    [Fintype {z : ∀ i : I, α i // restrictCfg (G.varScope v) z = zv}] :
    rawClusterBelief G (subtreeFactorMessage G φ) v zv =
      ∑ z : {z : ∀ i : I, α i // restrictCfg (G.varScope v) z = zv},
        globalFactorWeight G φ z.val := by
  classical
  let B : Finset F := Finset.univ.filter fun f ↦ G.adj f v
  let Sb (_ : F) : Set I := G.varScope v
  let Tb (f : F) : Set I := G.subtreeScope f v
  let Fb (f : F) : Set F := {h : F | Sum.inr h ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v)}
  have hsub_disj : ∀ f₁ ∈ B, ∀ f₂ ∈ B, f₁ ≠ f₂ →
      Disjoint (G.nodeSubtree (Sum.inr f₁) (Sum.inl v))
        (G.nodeSubtree (Sum.inr f₂) (Sum.inl v)) := by
    intro f₁ hf₁ f₂ hf₂ hne
    refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (Sum.inr.inj
      (nodeSubtree_child_eq_of_mem hTree.isAcyclic
        ((G.toSimpleGraph_adj_inl_inr v f₁).mpr (Finset.mem_filter.mp hf₁).2)
        ((G.toSimpleGraph_adj_inl_inr v f₂).mpr (Finset.mem_filter.mp hf₂).2) hu₁ hu₂))
  have hsb : ∀ f ∈ B, Sb f ⊆ G.varScope v := fun _ _ ↦ subset_rfl
  have hdisj₀ : ∀ f ∈ B, Disjoint (G.varScope v) (Tb f \ Sb f) :=
    fun _ _ ↦ Set.disjoint_sdiff_right
  have hpair : (↑B : Set F).PairwiseDisjoint (fun f ↦ Tb f \ Sb f) := by
    intro f₁ hf₁ f₂ hf₂ hne
    refine Set.disjoint_left.mpr fun i ⟨hi₁, hni₁⟩ ⟨hi₂, hni₂⟩ ↦ hni₁ ?_
    dsimp only [Tb] at hi₁ hi₂; rw [G.subtreeScope_def] at hi₁ hi₂
    rcases hi₁ with h₁ | ⟨_, ⟨u₁, rfl⟩, _, ⟨hu₁, rfl⟩, hiu₁⟩
    · exact h₁
    · rcases hi₂ with h₂ | ⟨_, ⟨u₂, rfl⟩, _, ⟨hu₂, rfl⟩, hiu₂⟩
      · exact absurd h₂ hni₂
      · dsimp only [Sb]; rw [← G.nodeScope_inl v]
        exact mem_nodeScope_sep_of_notMem_nodeSubtree hTree hRIP hu₁
          (Set.disjoint_right.mp (hsub_disj f₁ hf₁ f₂ hf₂ hne) hu₂) hiu₁ hiu₂
  have hFpair : (↑B : Set F).PairwiseDisjoint Fb := fun f₁ hf₁ f₂ hf₂ hne ↦
    Set.disjoint_left.mpr fun _ hh₁ hh₂ ↦ Set.disjoint_left.mp (hsub_disj f₁ hf₁ f₂ hf₂ hne) hh₁ hh₂
  have hFscope : ∀ f ∈ B, ∀ h ∈ Fb f, G.factorScope h ⊆ Tb f :=
    fun _ _ _ hh ↦ G.factorScope_subset_subtreeScope hh
  have hT : (Set.univ : Set I) = G.varScope v ∪ ⋃ f ∈ B, (Tb f \ Sb f) := by
    ext i; simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_iUnion]
    by_cases hiv : i ∈ G.varScope v
    · exact Or.inl hiv
    · obtain ⟨u, hiu⟩ := Set.mem_iUnion.mp (hCover.symm ▸ Set.mem_univ i)
      rcases subtree_decompose_var hTree v (Sum.inl u) with heq | ⟨f, hfv, huf⟩
      · exact absurd (Sum.inl.inj heq ▸ hiu) hiv
      · refine Or.inr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩, ⟨?_, hiv⟩⟩
        dsimp only [Tb]; rw [G.subtreeScope_def]
        exact Or.inr (Set.mem_biUnion huf ((G.nodeScope_inl u).symm ▸ hiu))
  have hbranches := sum_prod_disjoint_branches G φ zv B Sb hsb Tb hdisj₀ hpair Fb hFpair hFscope hT
  have hrhs :
      (∏ f ∈ B.attach,
        ∑ w : ScopedCfg α (Tb f.val \ Sb f.val),
          ∏ h : {h : F // h ∈ Fb f.val},
            φ h.val (subRestrictCfg (hFscope f.val f.property h.val h.property)
              (glueCfg (subRestrictCfg (hsb f.val f.property) zv) w))) =
      rawClusterBelief G (subtreeFactorMessage G φ) v zv := by
    rw [rawClusterBelief_apply, ← Finset.prod_attach B]
    refine Finset.prod_congr rfl fun f _ ↦ ?_
    rw [subtreeFactorMessage_def, subRestrictCfg_refl]
    rfl
  rw [← hrhs, ← hbranches]
  let eAllF : F ≃ {h : F // ∃ f ∈ B, h ∈ Fb f} :=
    { toFun := fun h ↦ ⟨h, by
        rcases subtree_decompose_var hTree v (Sum.inr h) with heq | ⟨f, hfv, hhf⟩
        · exact nomatch heq
        · exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩, hhf⟩⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv (globalFiberEquiv zv) _
    (fun z : {z : ∀ i : I, α i // restrictCfg (G.varScope v) z = zv} ↦
      globalFactorWeight G φ z.val) fun zRest ↦ ?_
  rw [globalFactorWeight_apply, ← eAllF.prod_comp]
  refine Finset.prod_congr rfl fun h _ ↦ congrArg (φ h) ?_
  ext i
  simp only [subRestrictCfg_apply, restrictCfg_apply, globalFiberEquiv_coe_apply]

/-- Conditional-`ite` form of `rawClusterBelief_subtreeFactorMessage_eq_subtype_sum`. -/
theorem rawClusterBelief_subtreeFactorMessage_eq_sum_ite [Fintype (∀ i : I, α i)]
    {G : ClusterFactorGraph I V F} (hTree : G.toSimpleGraph.IsTree)
    (hRIP : G.HasRunningIntersection) (hCover : (⋃ u : V, G.varScope u) = Set.univ)
    (φ : FactorPotential G α) (v : V) (zv : ScopedCfg α (G.varScope v))
    [DecidablePred fun z : ∀ i : I, α i ↦ restrictCfg (G.varScope v) z = zv] :
    rawClusterBelief G (subtreeFactorMessage G φ) v zv =
      ∑ z : ∀ i : I, α i,
        if restrictCfg (G.varScope v) z = zv then globalFactorWeight G φ z else 0 := by
  classical
  rw [rawClusterBelief_subtreeFactorMessage_eq_subtype_sum hTree hRIP hCover φ v zv,
    ← Finset.sum_filter]
  exact Finset.sum_bij (fun z _ ↦ z.val)
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

end UnnormalizedMarginals
end BranchDecomposition

section NormalizedMarginals

private lemma exists_witness_globalFactorWeight_pos [Fintype F] [Fintype (∀ i : I, α i)]
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hZ : 0 < ∑ z : ∀ i : I, α i, globalFactorWeight G φ z) :
    ∃ zStar : ∀ i : I, α i, 0 < globalFactorWeight G φ zStar := by
  by_contra! h; linarith [Finset.sum_nonpos fun z (_ : z ∈ Finset.univ) ↦ h z]

section IterPositivity
variable [Fintype I] [Fintype V] [Fintype F] [∀ i, Fintype (α i)]

private lemma rawIter_nonneg {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f zf, 0 ≤ φ f zf) :
    ∀ (k : ℕ) (f : F) (v : V) (zv : ScopedCfg α (G.varScope v)),
      0 ≤ ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) f v zv := by
  intro k; induction k with
  | zero => intro _ _ _; simp
  | succ k ih =>
    intro f v zv; classical
    rw [Function.iterate_succ_apply', rawSumProductFactorStep_def]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hφ f _)
      (Finset.prod_nonneg fun (v' : {v' : V // G.adj f v' ∧ v' ≠ v}) _ ↦
        Finset.prod_nonneg fun g _ ↦ ih g v'.val _)

private lemma rawIter_pos_at_witness {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f zf, 0 ≤ φ f zf) {zStar : ∀ i : I, α i}
    (hStar : 0 < globalFactorWeight G φ zStar) :
    ∀ (k : ℕ) {f : F} {v : V}, G.adj f v →
      0 < ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) f v
        (restrictCfg (G.varScope v) zStar) := by
  intro k; induction k with
  | zero => intro _ _ _; simp
  | succ k ih =>
    intro f v hadj; classical
    have hφ_pos : 0 < φ f (restrictCfg (G.factorScope f) zStar) := by
      by_contra hle
      have hzero := le_antisymm (not_lt.mp hle) (hφ f _)
      have hprod : globalFactorWeight G φ zStar = 0 := by
        rw [globalFactorWeight_apply]; exact Finset.prod_eq_zero (Finset.mem_univ f) hzero
      linarith
    rw [Function.iterate_succ_apply', rawSumProductFactorStep_def]
    let zRestStar : ScopedCfg α (G.factorScope f \ G.varScope v) :=
      subRestrictCfg Set.sdiff_subset (restrictCfg (G.factorScope f) zStar)
    have hglue : glueCfg (restrictCfg (G.varScope v) zStar) zRestStar =
        restrictCfg (G.factorScope f) zStar := by
      rw [← subRestrictCfg_restrictCfg (G.varScope_subset_factorScope hadj) zStar]
      exact glueCfg_subRestrictCfg (G.varScope_subset_factorScope hadj) _
    refine Finset.sum_pos' (fun _ _ ↦ mul_nonneg (hφ f _)
      (Finset.prod_nonneg fun (v' : {v' : V // G.adj f v' ∧ v' ≠ v}) _ ↦
        Finset.prod_nonneg fun g _ ↦ rawIter_nonneg hφ k g v'.val _))
      ⟨zRestStar, Finset.mem_univ _, ?_⟩
    rw [hglue]
    refine mul_pos hφ_pos (Finset.prod_pos fun (v' : {v' : V // G.adj f v' ∧ v' ≠ v}) _ ↦
      Finset.prod_pos fun g hg ↦ ?_)
    rw [subRestrictCfg_restrictCfg]; exact ih (Finset.mem_filter.mp hg).2.1

private lemma rawSumProductFactorStep_smul_edges {G : ClusterFactorGraph I V F}
    (φ : FactorPotential G α) {m₁ m₀ : FactorMessage G α} {c : F → V → ℝ} {f : F} {v : V}
    (hc : ∀ g v', G.adj g v' → m₁ g v' = c g v' • m₀ g v') :
    ∃ C : ℝ, ((∀ g v', G.adj g v' → 0 < c g v') → 0 < C) ∧
      rawSumProductFactorStep G φ m₁ f v = C • rawSumProductFactorStep G φ m₀ f v := by
  classical
  let C : ℝ := ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
    ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f, c g v'.val
  refine ⟨C, fun hpos ↦ Finset.prod_pos fun v' _ ↦
    Finset.prod_pos fun g hg ↦ hpos g v'.val (Finset.mem_filter.mp hg).2.1, ?_⟩
  ext zv; rw [rawSumProductFactorStep_def, Pi.smul_apply, smul_eq_mul,
    rawSumProductFactorStep_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun zRest _ ↦ ?_
  have hp :
      (∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
        ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f,
          m₁ g v'.val (subRestrictCfg (G.varScope_subset_factorScope v'.property.1)
              (glueCfg zv zRest))) =
      C * ∏ v' : {v' : V // G.adj f v' ∧ v' ≠ v},
        ∏ g ∈ Finset.univ with G.adj g v'.val ∧ g ≠ f,
          m₀ g v'.val (subRestrictCfg (G.varScope_subset_factorScope v'.property.1)
              (glueCfg zv zRest)) := by
    dsimp only [C]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v' _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g hg ↦ ?_
    rw [hc g v'.val (Finset.mem_filter.mp hg).2.1, Pi.smul_apply, smul_eq_mul]
  rw [hp]; ring

/-- Under nonnegative potentials and strictly positive partition function, at every iteration
`k : ℕ` and edge `G.adj f v`, `((sumProductFactorStep G φ)^[k] unitFactorMessage) f v` is a
strictly positive scalar multiple of `((rawSumProductFactorStep G φ)^[k] unitFactorMessage) f v`. -/
theorem exists_pos_smul_iterate_sumProductFactorStep [Fintype (∀ i : I, α i)]
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f zf, 0 ≤ φ f zf)
    (hZ : 0 < ∑ z : ∀ i : I, α i, globalFactorWeight G φ z) :
    ∀ (k : ℕ) {f : F} {v : V}, G.adj f v →
      ∃ c : ℝ, 0 < c ∧
        ((sumProductFactorStep G φ)^[k] unitFactorMessage) f v =
          c • ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) f v := by
  intro k; induction k with
  | zero => intro _ _ _; exact ⟨1, one_pos, by ext; simp⟩
  | succ k ih =>
    intro f v hadj; classical
    obtain ⟨zStar, hStar⟩ := exists_witness_globalFactorWeight_pos hZ
    let cFun (g : F) (v' : V) : ℝ :=
      if h : G.adj g v' then Classical.choose (ih h) else 1
    have hc_pos : ∀ g v', G.adj g v' → 0 < cFun g v' := fun g v' h ↦ by
      dsimp only [cFun]; split_ifs; exact (Classical.choose_spec (ih h)).1
    have hc_eq : ∀ g v', G.adj g v' →
        ((sumProductFactorStep G φ)^[k] unitFactorMessage) g v' =
          cFun g v' • ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) g v' := fun g v' h ↦ by
      dsimp only [cFun]; split_ifs; exact (Classical.choose_spec (ih h)).2
    obtain ⟨C, hC_pos_fn, hraw_scale⟩ := rawSumProductFactorStep_smul_edges φ hc_eq (f := f)
      (v := v)
    have hC_pos : 0 < C := hC_pos_fn hc_pos
    rw [← Function.iterate_succ_apply' (rawSumProductFactorStep G φ) k unitFactorMessage]
      at hraw_scale
    have hsum_raw_pos :
        0 < ∑ zv : ScopedCfg α (G.varScope v),
          ((rawSumProductFactorStep G φ)^[k + 1] unitFactorMessage) f v zv :=
      lt_of_lt_of_le (rawIter_pos_at_witness hφ hStar (k + 1) hadj)
        (Finset.single_le_sum (fun zv _ ↦ rawIter_nonneg hφ (k + 1) f v zv)
          (Finset.mem_univ (restrictCfg (G.varScope v) zStar)))
    refine ⟨(∑ zv : ScopedCfg α (G.varScope v),
      ((rawSumProductFactorStep G φ)^[k + 1] unitFactorMessage) f v zv)⁻¹,
      inv_pos.mpr hsum_raw_pos, ?_⟩
    rw [Function.iterate_succ_apply', sumProductFactorStep_def, hraw_scale,
      normalizeTable_smul_of_ne_zero hC_pos.ne']
    ext zv; rw [normalizeTable_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- At every iteration `k : ℕ` and edge `G.adj f v`, the normalizing denominator of
`sumProductFactorStep G φ` at `(sumProductFactorStep G φ)^[k] unitFactorMessage` is strictly
positive. -/
theorem sum_rawSumProductFactorStep_iterate_pos [Fintype (∀ i : I, α i)]
    {G : ClusterFactorGraph I V F} {φ : FactorPotential G α}
    (hφ : ∀ f zf, 0 ≤ φ f zf) (hZ : 0 < ∑ z : ∀ i : I, α i, globalFactorWeight G φ z)
    (k : ℕ) {f : F} {v : V} (hadj : G.adj f v)
    [Fintype (ScopedCfg α (G.varScope v))] :
    0 < ∑ zv : ScopedCfg α (G.varScope v),
      rawSumProductFactorStep G φ ((sumProductFactorStep G φ)^[k] unitFactorMessage) f v zv := by
  classical
  obtain ⟨zStar, hStar⟩ := exists_witness_globalFactorWeight_pos hZ
  have ih := fun {g : F} {v' : V} (h : G.adj g v') ↦
    exists_pos_smul_iterate_sumProductFactorStep hφ hZ k h
  let cFun (g : F) (v' : V) : ℝ := if h : G.adj g v' then Classical.choose (ih h) else 1
  have hc_pos : ∀ g v', G.adj g v' → 0 < cFun g v' := fun g v' h ↦ by
    dsimp only [cFun]; split_ifs; exact (Classical.choose_spec (ih h)).1
  have hc_eq : ∀ g v', G.adj g v' →
      ((sumProductFactorStep G φ)^[k] unitFactorMessage) g v' =
        cFun g v' • ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) g v' := fun g v' h ↦ by
    dsimp only [cFun]; split_ifs; exact (Classical.choose_spec (ih h)).2
  obtain ⟨C, hC_pos_fn, hraw_scale⟩ := rawSumProductFactorStep_smul_edges φ hc_eq (f := f) (v := v)
  rw [hraw_scale]
  simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    ← Function.iterate_succ_apply' (rawSumProductFactorStep G φ) k unitFactorMessage]
  exact mul_pos (hC_pos_fn hc_pos) (lt_of_lt_of_le (rawIter_pos_at_witness hφ hStar (k + 1) hadj)
    (Finset.single_le_sum (fun zv _ ↦ rawIter_nonneg hφ (k + 1) f v zv)
      (Finset.mem_univ (restrictCfg (G.varScope v) zStar))))

/-- Normalized finite-step stabilization: on a factor-graph tree with running intersection,
`(sumProductFactorStep G φ)^[k] unitFactorMessage` stabilizes to
`normalizeTable (subtreeFactorMessage G φ f v)` along every edge `G.adj f v` for all
`k ≥ (G.toSimpleGraph.diam + 1) / 2`. -/
theorem iterate_sumProductFactorStep_eq_normalizeTable_subtreeFactorMessage
    [Fintype (∀ i : I, α i)] {G : ClusterFactorGraph I V F}
    (hTree : G.toSimpleGraph.IsTree) (hRIP : G.HasRunningIntersection)
    {φ : FactorPotential G α} (hφ : ∀ f zf, 0 ≤ φ f zf)
    (hZ : 0 < ∑ z : ∀ i : I, α i, globalFactorWeight G φ z)
    {k : ℕ} (hk : (G.toSimpleGraph.diam + 1) / 2 ≤ k)
    {f : F} {v : V} (hadj : G.adj f v) [Fintype (ScopedCfg α (G.varScope v))] :
    ((sumProductFactorStep G φ)^[k] unitFactorMessage) f v =
      normalizeTable (subtreeFactorMessage G φ f v) := by
  have _ : Nontrivial (V ⊕ F) := ⟨Sum.inl v, Sum.inr f, by simp⟩
  have hdiam_ne : G.toSimpleGraph.diam ≠ 0 := SimpleGraph.diam_ne_zero_of_ediam_ne_top
    (SimpleGraph.connected_iff_ediam_ne_top.mp hTree.connected)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hden := sum_rawSumProductFactorStep_iterate_pos hφ hZ k' hadj
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_smul_iterate_sumProductFactorStep hφ hZ (k' + 1) hadj
  have hsum_one : ∑ zv : ScopedCfg α (G.varScope v),
      ((sumProductFactorStep G φ)^[k' + 1] unitFactorMessage) f v zv = 1 := by
    rw [Function.iterate_succ_apply', sumProductFactorStep_def]
    simp_rw [normalizeTable_apply, ← Finset.sum_div]
    exact div_self hden.ne'
  have hnorm_self : normalizeTable (((sumProductFactorStep G φ)^[k' + 1] unitFactorMessage) f v) =
      ((sumProductFactorStep G φ)^[k' + 1] unitFactorMessage) f v := by
    ext zv; rw [normalizeTable_apply, hsum_one, div_one]
  rw [← hnorm_self, hc_eq, normalizeTable_smul_of_ne_zero hc_pos.ne',
    iterate_rawSumProductFactorStep_eq_of_diam_le hTree hRIP φ hk hadj]

/-- Exact normalized cluster marginal recovery on a factor-graph tree with running intersection
under nonnegative potentials and strictly positive partition function, for all
`k ≥ (G.toSimpleGraph.diam + 1) / 2`. -/
theorem clusterBelief_iterate_sumProductFactorStep_eq [Fintype (∀ i : I, α i)]
    {G : ClusterFactorGraph I V F} (hTree : G.toSimpleGraph.IsTree)
    (hRIP : G.HasRunningIntersection) (hCover : (⋃ u : V, G.varScope u) = Set.univ)
    {φ : FactorPotential G α} (hφ : ∀ f zf, 0 ≤ φ f zf)
    (hZ : 0 < ∑ z : ∀ i : I, α i, globalFactorWeight G φ z)
    {k : ℕ} (hk : (G.toSimpleGraph.diam + 1) / 2 ≤ k)
    (v : V) (zv : ScopedCfg α (G.varScope v))
    [DecidablePred fun z : ∀ i : I, α i ↦ restrictCfg (G.varScope v) z = zv] :
    clusterBelief G ((sumProductFactorStep G φ)^[k] unitFactorMessage) v zv =
      (∑ z : ∀ i : I, α i,
        if restrictCfg (G.varScope v) z = zv then globalFactorWeight G φ z else 0) /
      (∑ z : ∀ i : I, α i, globalFactorWeight G φ z) := by
  classical
  have ih := fun {f : F} (h : G.adj f v) ↦
    exists_pos_smul_iterate_sumProductFactorStep hφ hZ k h
  let cFun (f : F) : ℝ := if h : G.adj f v then Classical.choose (ih h) else 1
  let C : ℝ := ∏ f ∈ Finset.univ with G.adj f v, cFun f
  have hC_ne : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f hf ↦ by
    have hf' := (Finset.mem_filter.mp hf).2
    dsimp only [cFun]; split_ifs; exact (Classical.choose_spec (ih hf')).1.ne'
  have hbelief_scale :
      rawClusterBelief G ((sumProductFactorStep G φ)^[k] unitFactorMessage) v =
        C • rawClusterBelief G (subtreeFactorMessage G φ) v := by
    ext z'
    rw [rawClusterBelief_apply, Pi.smul_apply, smul_eq_mul, rawClusterBelief_apply]
    dsimp only [C]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun f hf ↦ ?_
    have hf' := (Finset.mem_filter.mp hf).2
    have hcf : ((sumProductFactorStep G φ)^[k] unitFactorMessage) f v =
        cFun f • ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) f v := by
      dsimp only [cFun]; split_ifs; exact (Classical.choose_spec (ih hf')).2
    rw [hcf, iterate_rawSumProductFactorStep_eq_of_diam_le hTree hRIP φ hk hf',
      Pi.smul_apply, smul_eq_mul]
  rw [clusterBelief_apply, hbelief_scale, normalizeTable_smul_of_ne_zero hC_ne,
    normalizeTable_apply, rawClusterBelief_subtreeFactorMessage_eq_sum_ite hTree hRIP hCover]
  congr 1
  simp_rw [rawClusterBelief_subtreeFactorMessage_eq_sum_ite hTree hRIP hCover]
  rw [Finset.sum_comm]; simp

/-- Diameter-bound specialization of `clusterBelief_iterate_sumProductFactorStep_eq` when `F` is
nonempty (`diam ≥ 1`, so `k ≥ diam` implies `k ≥ (diam + 1) / 2`). -/
theorem clusterBelief_iterate_sumProductFactorStep_eq_of_diam [Nonempty F]
    [Fintype (∀ i : I, α i)] {G : ClusterFactorGraph I V F}
    (hTree : G.toSimpleGraph.IsTree) (hRIP : G.HasRunningIntersection)
    (hCover : (⋃ u : V, G.varScope u) = Set.univ)
    {φ : FactorPotential G α} (hφ : ∀ f zf, 0 ≤ φ f zf)
    (hZ : 0 < ∑ z : ∀ i : I, α i, globalFactorWeight G φ z)
    {k : ℕ} (hk : G.toSimpleGraph.diam ≤ k) (v : V) (zv : ScopedCfg α (G.varScope v))
    [DecidablePred fun z : ∀ i : I, α i ↦ restrictCfg (G.varScope v) z = zv] :
    clusterBelief G ((sumProductFactorStep G φ)^[k] unitFactorMessage) v zv =
      (∑ z : ∀ i : I, α i,
        if restrictCfg (G.varScope v) z = zv then globalFactorWeight G φ z else 0) /
      (∑ z : ∀ i : I, α i, globalFactorWeight G φ z) := by
  obtain ⟨f₀⟩ := ‹Nonempty F›
  have _ : Nontrivial (V ⊕ F) := ⟨Sum.inl v, Sum.inr f₀, by simp⟩
  have hdiam_ne : G.toSimpleGraph.diam ≠ 0 := SimpleGraph.diam_ne_zero_of_ediam_ne_top
    (SimpleGraph.connected_iff_ediam_ne_top.mp hTree.connected)
  exact clusterBelief_iterate_sumProductFactorStep_eq hTree hRIP hCover hφ hZ (by omega) v zv

/-- Under the hypotheses of `clusterBelief_iterate_sumProductFactorStep_eq`, every stabilized
cluster belief `clusterBelief G ((sumProductFactorStep G φ)^[k] unitFactorMessage) v` is a valid
probability distribution on `ScopedCfg α (G.varScope v)`. -/
theorem isProbDist_clusterBelief_iterate_sumProductFactorStep [Fintype (∀ i : I, α i)]
    {G : ClusterFactorGraph I V F} (hTree : G.toSimpleGraph.IsTree)
    (hRIP : G.HasRunningIntersection) (hCover : (⋃ u : V, G.varScope u) = Set.univ)
    {φ : FactorPotential G α} (hφ : ∀ f zf, 0 ≤ φ f zf)
    (hZ : 0 < ∑ z : ∀ i : I, α i, globalFactorWeight G φ z)
    {k : ℕ} (hk : (G.toSimpleGraph.diam + 1) / 2 ≤ k) (v : V)
    [Fintype (ScopedCfg α (G.varScope v))] :
    IsProbDist (clusterBelief G ((sumProductFactorStep G φ)^[k] unitFactorMessage) v) := by
  classical
  rw [isProbDist_iff]
  simp_rw [clusterBelief_iterate_sumProductFactorStep_eq hTree hRIP hCover hφ hZ hk v]
  refine ⟨fun zv ↦ div_nonneg (Finset.sum_nonneg fun z _ ↦ ?_) hZ.le, ?_⟩
  · split_ifs
    · exact globalFactorWeight_nonneg hφ z
    · exact le_rfl
  · rw [← Finset.sum_div, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact div_self hZ.ne'

end IterPositivity
end NormalizedMarginals
end ExactnessProofs
end JunctionTreeExactness

/-! ### 2. Concrete Benchmark Witnesses & Running-Intersection Counterexample -/

section BenchmarkWitnesses

/-- Two-variable, two-factor clustered factor-graph tree on `I = Fin 2` with overlapping scopes
`varScope 0 = Set.univ` and `varScope 1 = {1}`. -/
def overlapTreeGraph : ClusterFactorGraph (Fin 2) (Fin 2) (Fin 2) where
  edges := {p | p.1 = 0 ∨ p.2 = 0}
  varScope v := if v = 0 then Set.univ else {1}

@[simp] private lemma overlapTreeGraph_adj {f v : Fin 2} :
    overlapTreeGraph.adj f v ↔ f = 0 ∨ v = 0 := Iff.rfl

@[simp] private lemma overlapTreeGraph_varScope (v : Fin 2) :
    overlapTreeGraph.varScope v = if v = 0 then Set.univ else {1} := rfl

/-- Strictly positive concrete factor potential on `overlapTreeGraph`. -/
noncomputable def overlapTreePotential :
    FactorPotential overlapTreeGraph (fun _ : Fin 2 ↦ Bool) :=
  fun f zf ↦
    if f = 0 then (if zf ⟨1, by simp⟩ then 2 else 1)
    else (if zf ⟨0, by simp⟩ then 3 else 1)

/-- `overlapTreeGraph` has overlapping neighbor scopes around factor `0`, so
`HasDisjointFactorNeighbors` does not hold. -/
theorem not_hasDisjointFactorNeighbors_overlapTreeGraph :
    ¬ overlapTreeGraph.HasDisjointFactorNeighbors := by
  intro h
  have hd := (ClusterFactorGraph.hasDisjointFactorNeighbors_iff.mp h) 0 0 1
    (Or.inl rfl) (Or.inl rfl) (by decide)
  exact Set.disjoint_left.mp hd (Set.mem_univ (1 : Fin 2)) (by simp)

/-- `overlapTreeGraph.toSimpleGraph` is a 4-vertex path tree (`inl 1 — inr 0 — inl 0 — inr 1`). -/
theorem isTree_overlapTreeGraph : overlapTreeGraph.toSimpleGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : overlapTreeGraph.toSimpleGraph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, fun w ↦ ?_⟩
    have h00 : overlapTreeGraph.toSimpleGraph.Adj (Sum.inl 0) (Sum.inr 0) :=
      (overlapTreeGraph.toSimpleGraph_adj_inl_inr 0 0).mpr (Or.inl rfl)
    have h01 : overlapTreeGraph.toSimpleGraph.Adj (Sum.inl 0) (Sum.inr 1) :=
      (overlapTreeGraph.toSimpleGraph_adj_inl_inr 0 1).mpr (Or.inr rfl)
    have h10 : overlapTreeGraph.toSimpleGraph.Adj (Sum.inr 0) (Sum.inl 1) :=
      (overlapTreeGraph.toSimpleGraph_adj_inr_inl 0 1).mpr (Or.inl rfl)
    rcases w with ⟨v, hv⟩ | ⟨f, hf⟩
    · obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
      · exact SimpleGraph.Reachable.refl _
      · exact h00.reachable.trans h10.reachable
    · obtain rfl | rfl : f = 0 ∨ f = 1 := by omega
      · exact h00.reachable
      · exact h01.reachable
  refine ⟨hconn, ?_⟩
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hedges : overlapTreeGraph.toSimpleGraph.edgeSet.toFinset =
      {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 0, Sum.inr 1), s(Sum.inl 1, Sum.inr 0)} := by
    ext e; refine Sym2.ind (fun x y ↦ ?_) e
    rcases x with ⟨u, hu⟩ | ⟨f, hf⟩ <;> rcases y with ⟨v, hv⟩ | ⟨g, hg⟩
    · simp
    · (obtain rfl | rfl : u = 0 ∨ u = 1 := by omega) <;>
        (obtain rfl | rfl : g = 0 ∨ g = 1 := by omega) <;> simp
    · (obtain rfl | rfl : f = 0 ∨ f = 1 := by omega) <;>
        (obtain rfl | rfl : v = 0 ∨ v = 1 := by omega) <;> simp
    · simp
  rw [hedges]; decide

/-- `overlapTreeGraph` satisfies `HasRunningIntersection`. -/
theorem hasRunningIntersection_overlapTreeGraph : overlapTreeGraph.HasRunningIntersection := by
  rw [ClusterFactorGraph.hasRunningIntersection_iff]
  rintro ⟨i, hi⟩ u w hu hw
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have hnot1 : ∀ x : Fin 2 ⊕ Fin 2, (0 : Fin 2) ∈ overlapTreeGraph.nodeScope x →
        x ≠ Sum.inl 1 := by rintro x hx rfl; simp at hx
    have hstar : ∀ x : Fin 2 ⊕ Fin 2, x ≠ Sum.inl 1 →
        ∃ p : overlapTreeGraph.toSimpleGraph.Walk (Sum.inl 0) x,
          ∀ y ∈ p.support, (0 : Fin 2) ∈ overlapTreeGraph.nodeScope y := by
      intro x hx
      rcases x with ⟨v, hv⟩ | ⟨f, hf⟩
      · obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
        · exact ⟨.nil, by simp⟩
        · exact absurd rfl hx
      · obtain rfl | rfl : f = 0 ∨ f = 1 := by omega
        · exact ⟨.cons ((overlapTreeGraph.toSimpleGraph_adj_inl_inr 0 0).mpr (Or.inl rfl)) .nil,
            by simp⟩
        · exact ⟨.cons ((overlapTreeGraph.toSimpleGraph_adj_inl_inr 0 1).mpr (Or.inr rfl)) .nil,
            by simp⟩
    obtain ⟨pu, hpu⟩ := hstar u (hnot1 u hu)
    obtain ⟨pw, hpw⟩ := hstar w (hnot1 w hw)
    refine ⟨pu.reverse.append pw, fun y hy ↦ ?_⟩
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append _ _ ▸ hy) with h₁ | h₂
    · exact hpu y (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse pu ▸ h₁))
    · exact hpw y (List.tail_subset _ h₂)
  · have hall : ∀ x : Fin 2 ⊕ Fin 2, (1 : Fin 2) ∈ overlapTreeGraph.nodeScope x := by
      rintro (⟨v, hv⟩ | ⟨f, hf⟩)
      · (obtain rfl | rfl : v = 0 ∨ v = 1 := by omega) <;> simp
      · (obtain rfl | rfl : f = 0 ∨ f = 1 := by omega) <;> simp
    obtain ⟨p⟩ := isTree_overlapTreeGraph.connected u w
    exact ⟨p, fun y _ ↦ hall y⟩

/-- Exact normalized marginal recovery on `overlapTreeGraph` for any `k` above the half-diameter
bound. -/
theorem clusterBelief_overlapTreeGraph_eq {k : ℕ}
    (hk : (overlapTreeGraph.toSimpleGraph.diam + 1) / 2 ≤ k) (v : Fin 2)
    (zv : ScopedCfg (fun _ : Fin 2 ↦ Bool) (overlapTreeGraph.varScope v))
    [DecidablePred fun z : Fin 2 → Bool ↦
      restrictCfg (overlapTreeGraph.varScope v) z = zv] :
    clusterBelief overlapTreeGraph
      ((sumProductFactorStep overlapTreeGraph overlapTreePotential)^[k] unitFactorMessage) v zv =
      (∑ z : Fin 2 → Bool,
        if restrictCfg (overlapTreeGraph.varScope v) z = zv then
          globalFactorWeight overlapTreeGraph overlapTreePotential z else 0) /
      (∑ z : Fin 2 → Bool, globalFactorWeight overlapTreeGraph overlapTreePotential z) := by
  have hCover : (⋃ u : Fin 2, overlapTreeGraph.varScope u) = Set.univ := by
    ext i; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨0, by simp⟩
  have hφ : ∀ f zf, 0 ≤ overlapTreePotential f zf := by
    intro f zf; dsimp only [overlapTreePotential]; split_ifs <;> norm_num
  have hZ : 0 < ∑ z : Fin 2 → Bool, globalFactorWeight overlapTreeGraph overlapTreePotential z := by
    have hpos : 0 < globalFactorWeight overlapTreeGraph overlapTreePotential (fun _ ↦ true) := by
      rw [globalFactorWeight_apply, Fin.prod_univ_two]
      dsimp only [overlapTreePotential]; split_ifs <;> norm_num
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun z _ ↦ globalFactorWeight_nonneg hφ z) (Finset.mem_univ _))
  exact clusterBelief_iterate_sumProductFactorStep_eq isTree_overlapTreeGraph
    hasRunningIntersection_overlapTreeGraph hCover hφ hZ hk v zv

/-- Five-node factor-graph tree (`inl 0 — inr 0 — inl 1 — inr 1 — inl 2`) over `I = Unit` whose
middle cluster `v = 1` has empty scope, violating running intersection. -/
def brokenRipTreeGraph : ClusterFactorGraph Unit (Fin 3) (Fin 2) where
  edges := {p | (p.1 = 0 ∧ (p.2 = 0 ∨ p.2 = 1)) ∨ (p.1 = 1 ∧ (p.2 = 1 ∨ p.2 = 2))}
  varScope v := if v = 1 then ∅ else Set.univ

@[simp] private lemma brokenRipTreeGraph_adj {f : Fin 2} {v : Fin 3} :
    brokenRipTreeGraph.adj f v ↔ (f = 0 ∧ (v = 0 ∨ v = 1)) ∨ (f = 1 ∧ (v = 1 ∨ v = 2)) := Iff.rfl

private lemma brokenRipTreeGraph_varScope (v : Fin 3) :
    brokenRipTreeGraph.varScope v = if v = 1 then ∅ else Set.univ := rfl

/-- Potential on `brokenRipTreeGraph` assigning weight `2` to `true` and `1` to `false` at each
factor. -/
noncomputable def brokenRipPotential :
    FactorPotential brokenRipTreeGraph (fun _ : Unit ↦ Bool) :=
  fun f zf ↦
    if zf ⟨(), by
      rcases f with ⟨f, hf⟩
      (obtain rfl | rfl : f = 0 ∨ f = 1 := by omega) <;>
        simp [brokenRipTreeGraph_varScope]⟩ then 2 else 1

/-- `brokenRipTreeGraph.toSimpleGraph` is a 5-vertex path tree. -/
theorem isTree_brokenRipTreeGraph : brokenRipTreeGraph.toSimpleGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : brokenRipTreeGraph.toSimpleGraph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 1, fun w ↦ ?_⟩
    have e00 : brokenRipTreeGraph.toSimpleGraph.Adj (Sum.inr 0) (Sum.inl 0) :=
      (brokenRipTreeGraph.toSimpleGraph_adj_inr_inl 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    have e10 : brokenRipTreeGraph.toSimpleGraph.Adj (Sum.inl 1) (Sum.inr 0) :=
      (brokenRipTreeGraph.toSimpleGraph_adj_inl_inr 1 0).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
    have e11 : brokenRipTreeGraph.toSimpleGraph.Adj (Sum.inl 1) (Sum.inr 1) :=
      (brokenRipTreeGraph.toSimpleGraph_adj_inl_inr 1 1).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
    have e12 : brokenRipTreeGraph.toSimpleGraph.Adj (Sum.inr 1) (Sum.inl 2) :=
      (brokenRipTreeGraph.toSimpleGraph_adj_inr_inl 1 2).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)
    rcases w with ⟨v, hv⟩ | ⟨f, hf⟩
    · obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      · exact e10.reachable.trans e00.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact e11.reachable.trans e12.reachable
    · obtain rfl | rfl : f = 0 ∨ f = 1 := by omega
      · exact e10.reachable
      · exact e11.reachable
  refine ⟨hconn, ?_⟩
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hedges : brokenRipTreeGraph.toSimpleGraph.edgeSet.toFinset =
      {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 1, Sum.inr 0),
       s(Sum.inl 1, Sum.inr 1), s(Sum.inl 2, Sum.inr 1)} := by
    ext e; refine Sym2.ind (fun x y ↦ ?_) e
    rcases x with ⟨u, hu⟩ | ⟨f, hf⟩ <;> rcases y with ⟨v, hv⟩ | ⟨g, hg⟩
    · simp
    · (obtain rfl | rfl | rfl : u = 0 ∨ u = 1 ∨ u = 2 := by omega) <;>
        (obtain rfl | rfl : g = 0 ∨ g = 1 := by omega) <;> simp
    · (obtain rfl | rfl : f = 0 ∨ f = 1 := by omega) <;>
        (obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega) <;> simp
    · simp
  rw [hedges]; decide

/-- `brokenRipTreeGraph` violates `HasRunningIntersection` because `Sum.inl 1` separates `Sum.inl 0`
from `Sum.inl 2` while omitting `()` from its scope. -/
theorem not_hasRunningIntersection_brokenRipTreeGraph :
    ¬ brokenRipTreeGraph.HasRunningIntersection := by
  rw [ClusterFactorGraph.hasRunningIntersection_iff]
  intro hRIP
  obtain ⟨p, hp⟩ := hRIP () (Sum.inl 0) (Sum.inl 2)
    (by simp [brokenRipTreeGraph_varScope]) (by simp [brokenRipTreeGraph_varScope])
  have htrap : ∀ {u w : Fin 3 ⊕ Fin 2} (q : brokenRipTreeGraph.toSimpleGraph.Walk u w),
      (∀ x ∈ q.support, () ∈ brokenRipTreeGraph.nodeScope x) →
      (u = Sum.inl 0 ∨ u = Sum.inr 0) → (w = Sum.inl 0 ∨ w = Sum.inr 0) := by
    intro u w q; induction q with
    | nil => exact fun _ hu ↦ hu
    | @cons a b c hadj q' ih =>
      intro hq ha
      have hb_scope : () ∈ brokenRipTreeGraph.nodeScope b :=
        hq b (SimpleGraph.Walk.support_cons _ _ ▸ List.mem_cons_of_mem a q'.start_mem_support)
      have hb : b = Sum.inl 0 ∨ b = Sum.inr 0 := by
        rcases ha with rfl | rfl
        · rcases b with v | ⟨f, hf⟩
          · exact absurd hadj (by simp)
          · obtain rfl | rfl : f = 0 ∨ f = 1 := by omega
            · exact Or.inr rfl
            · simp at hadj
        · rcases b with ⟨v, hv⟩ | f
          · obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
            · exact Or.inl rfl
            · simp [brokenRipTreeGraph_varScope] at hb_scope
            · simp at hadj
          · exact absurd hadj (by simp)
      exact ih (fun x hx ↦ hq x (List.mem_cons_of_mem a hx)) hb
  rcases htrap p hp (Or.inl rfl) with h | h <;> simp at h

/-- Without running intersection, normalized tree sum-product on `brokenRipTreeGraph` converges at
`v = 0` to `2 / 3` on `true`, disagreeing with the exact marginal `4 / 5`. -/
theorem clusterBelief_brokenRipTreeGraph_ne_marginal :
    let zvTrue : ScopedCfg (fun _ : Unit ↦ Bool) (brokenRipTreeGraph.varScope 0) := fun _ ↦ true
    clusterBelief brokenRipTreeGraph
      ((sumProductFactorStep brokenRipTreeGraph brokenRipPotential)^[2] unitFactorMessage)
        0 zvTrue ≠
      (∑ z : Unit → Bool,
        if z () = true then globalFactorWeight brokenRipTreeGraph brokenRipPotential z else 0) /
      (∑ z : Unit → Bool, globalFactorWeight brokenRipTreeGraph brokenRipPotential z) := by
  classical
  intro zvTrue
  let m1 := sumProductFactorStep brokenRipTreeGraph brokenRipPotential unitFactorMessage
  have hm1_1_1 (z1 : ScopedCfg (fun _ : Unit ↦ Bool) (brokenRipTreeGraph.varScope 1)) :
      m1 1 1 z1 = 1 := by
    let u1 : Unique (ScopedCfg (fun _ : Unit ↦ Bool) (brokenRipTreeGraph.varScope 1)) :=
      { default := z1
        uniq := fun _ ↦ funext fun i ↦
          False.elim (by have hi := i.property; simp [brokenRipTreeGraph_varScope] at hi) }
    have hraw_pos : 0 < rawSumProductFactorStep brokenRipTreeGraph brokenRipPotential
        unitFactorMessage 1 1 z1 := by
      rw [rawSumProductFactorStep_def]
      refine Finset.sum_pos' (fun _ _ ↦ ?_) ⟨fun _ ↦ true, Finset.mem_univ _, ?_⟩
      · simp only [unitFactorMessage_apply, Finset.prod_const_one, mul_one]
        dsimp only [brokenRipPotential]; split_ifs <;> norm_num
      · simp only [unitFactorMessage_apply, Finset.prod_const_one, mul_one]
        dsimp only [brokenRipPotential]; split_ifs <;> norm_num
    dsimp only [m1]
    rw [sumProductFactorStep_apply, normalizeTable_apply, @Fintype.sum_unique _ _ _ _ u1]
    exact div_self hraw_pos.ne'
  let m2 := (sumProductFactorStep brokenRipTreeGraph brokenRipPotential)^[2] unitFactorMessage
  have hmem0 : () ∈ brokenRipTreeGraph.varScope 0 := by simp [brokenRipTreeGraph_varScope]
  have hraw2 (zv : ScopedCfg (fun _ : Unit ↦ Bool) (brokenRipTreeGraph.varScope 0)) :
      rawSumProductFactorStep brokenRipTreeGraph brokenRipPotential m1 0 0 zv =
        if zv ⟨(), hmem0⟩ = true then 2 else 1 := by
    rw [rawSumProductFactorStep_def]
    have hdiff0 : brokenRipTreeGraph.factorScope 0 \ brokenRipTreeGraph.varScope 0 = ∅ := by
      ext i; simp [brokenRipTreeGraph_varScope]
    let u0 : Unique (ScopedCfg (fun _ : Unit ↦ Bool)
        (brokenRipTreeGraph.factorScope 0 \ brokenRipTreeGraph.varScope 0)) :=
      { default := fun i ↦ False.elim (Set.notMem_empty i.val (hdiff0 ▸ i.property))
        uniq := fun _ ↦ funext fun i ↦ False.elim (Set.notMem_empty i.val (hdiff0 ▸ i.property)) }
    rw [@Fintype.sum_unique _ _ _ _ u0]
    have hprod1 (zRest : ScopedCfg (fun _ : Unit ↦ Bool)
        (brokenRipTreeGraph.factorScope 0 \ brokenRipTreeGraph.varScope 0)) :
        (∏ v' : {v' : Fin 3 // brokenRipTreeGraph.adj 0 v' ∧ v' ≠ 0},
          ∏ g ∈ Finset.univ with brokenRipTreeGraph.adj g v'.val ∧ g ≠ 0,
            m1 g v'.val (subRestrictCfg
                (brokenRipTreeGraph.varScope_subset_factorScope v'.property.1)
              (glueCfg zv zRest))) = 1 := by
      refine Finset.prod_eq_one fun ⟨v', hv'adj, hv'ne⟩ _ ↦ Finset.prod_eq_one fun g hg ↦ ?_
      have hv' : v' = 1 := by
        rcases v' with ⟨v', hv'3⟩
        obtain rfl | rfl | rfl : v' = 0 ∨ v' = 1 ∨ v' = 2 := by omega
        · exact absurd rfl hv'ne
        · rfl
        · simp at hv'adj
      have hg1 : g = 1 := by
        have hne := (Finset.mem_filter.mp hg).2.2
        rcases g with ⟨g, hg2⟩
        (obtain rfl | rfl : g = 0 ∨ g = 1 := by omega)
        · exact absurd rfl hne
        · rfl
      subst hv' hg1; exact hm1_1_1 _
    rw [hprod1, mul_one]; dsimp only [brokenRipPotential]; simp only [glueCfg_mem, hmem0]
  let e0 : ScopedCfg (fun _ : Unit ↦ Bool) (brokenRipTreeGraph.varScope 0) ≃ Bool :=
    ⟨fun zv ↦ zv ⟨(), hmem0⟩, fun b _ ↦ b,
      fun zv ↦ by ext ⟨u, _⟩; cases u; rfl, fun _ ↦ rfl⟩
  have hsum_raw2 :
      ∑ zv : ScopedCfg (fun _ : Unit ↦ Bool) (brokenRipTreeGraph.varScope 0),
        rawSumProductFactorStep brokenRipTreeGraph brokenRipPotential m1 0 0 zv = 3 := by
    rw [← e0.symm.sum_comp, Fintype.sum_bool, hraw2, hraw2]
    change (if true = true then (2 : ℝ) else 1) + (if false = true then 2 else 1) = 3; norm_num
  have hm2_0_0 (zv : ScopedCfg (fun _ : Unit ↦ Bool) (brokenRipTreeGraph.varScope 0)) :
      m2 0 0 zv = (if zv ⟨(), hmem0⟩ = true then 2 else 1) / 3 := by
    change sumProductFactorStep brokenRipTreeGraph brokenRipPotential m1 0 0 zv = _
    rw [sumProductFactorStep_apply, normalizeTable_apply, hsum_raw2, hraw2]
  have hraw_belief (zv : ScopedCfg (fun _ : Unit ↦ Bool) (brokenRipTreeGraph.varScope 0)) :
      rawClusterBelief brokenRipTreeGraph m2 0 zv =
        (if zv ⟨(), hmem0⟩ = true then 2 else 1) / 3 := by
    rw [rawClusterBelief_apply]
    have hfilt : (Finset.univ.filter fun f : Fin 2 ↦ brokenRipTreeGraph.adj f 0) = {0} := by
      ext ⟨f, hf2⟩; (obtain rfl | rfl : f = 0 ∨ f = 1 := by omega) <;> simp
    rw [hfilt, Finset.prod_singleton, hm2_0_0]
  have hsum_belief :
      ∑ zv : ScopedCfg (fun _ : Unit ↦ Bool) (brokenRipTreeGraph.varScope 0),
        rawClusterBelief brokenRipTreeGraph m2 0 zv = 1 := by
    rw [← e0.symm.sum_comp, Fintype.sum_bool, hraw_belief, hraw_belief]
    change (if true = true then (2 : ℝ) else 1) / 3 + (if false = true then 2 else 1) / 3 = 1
    norm_num
  have hlhs : clusterBelief brokenRipTreeGraph m2 0 zvTrue = 2 / 3 := by
    rw [clusterBelief_apply, normalizeTable_apply, hsum_belief, hraw_belief]
    change ((if true = true then (2 : ℝ) else 1) / 3) / 1 = 2 / 3; norm_num
  let eU : (Unit → Bool) ≃ Bool :=
    ⟨fun z ↦ z (), fun b _ ↦ b, fun z ↦ by ext u; cases u; rfl, fun _ ↦ rfl⟩
  have hw_eval (b : Bool) :
      globalFactorWeight brokenRipTreeGraph brokenRipPotential (eU.symm b) =
        if b = true then 4 else 1 := by
    rw [globalFactorWeight_apply, Fin.prod_univ_two]
    dsimp only [brokenRipPotential]; simp only [restrictCfg_apply]
    change (if b = true then (2 : ℝ) else 1) * (if b = true then 2 else 1) = _
    cases b <;> norm_num
  have hrhs :
      (∑ z : Unit → Bool,
        if z () = true then globalFactorWeight brokenRipTreeGraph brokenRipPotential z else 0) /
      (∑ z : Unit → Bool, globalFactorWeight brokenRipTreeGraph brokenRipPotential z) = 4 / 5 := by
    rw [← eU.symm.sum_comp, ← eU.symm.sum_comp, Fintype.sum_bool, Fintype.sum_bool]
    simp only [hw_eval]
    change ((if true = true then (if true = true then (4 : ℝ) else 1) else 0) +
      (if false = true then (if false = true then 4 else 1) else 0)) /
      ((if true = true then 4 else 1) + (if false = true then 4 else 1)) = 4 / 5
    norm_num
  rw [hlhs, hrhs]; norm_num

end BenchmarkWitnesses

end ProbabilityTheory
