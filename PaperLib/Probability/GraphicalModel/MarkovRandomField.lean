module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Probability.GraphicalModel.Graphoid

/-!
# Undirected Markov Properties, Pearl–Paz Equivalence, and Tree-Decomposition Separators

Undirected Markov theory of ternary independence relations, measure-theoretic block conditional
independence, and discrete probability distributions with respect to `G : SimpleGraph V`, together
with tree-decomposition separator lifting and non-positivity sharpness witnesses.

## Main declarations

- `SimpleGraph.SetSeparates.anti`, `SimpleGraph.Iso.separates_preimage_iff`,
  `SimpleGraph.SetSeparates.union_singleton_left_or_right`
- `SimpleGraph.IsTreeDecomposition.separates_biUnion`,
  `SimpleGraph.IsTreeDecomposition.separates_bag`
- `ProbabilityTheory.IsGlobalMarkov`, `ProbabilityTheory.IsLocalMarkov`,
  `ProbabilityTheory.IsPairwiseMarkov`
- `ProbabilityTheory.IsGlobalMarkov.isLocalMarkov`,
  `ProbabilityTheory.IsLocalMarkov.isPairwiseMarkov`,
  `ProbabilityTheory.IsGlobalMarkov.isPairwiseMarkov`
- `ProbabilityTheory.isGlobalMarkov_blockCondIndep_iff_forall_separates`,
  `ProbabilityTheory.isGlobalMarkov_configCondIndep_iff_forall_separates`
- `ProbabilityTheory.IsPairwiseMarkov.isGlobalMarkov_of_isGraphoid`,
  `ProbabilityTheory.isGlobalMarkov_iff_isLocalMarkov_of_isGraphoid`,
  `ProbabilityTheory.isLocalMarkov_iff_isPairwiseMarkov_of_isGraphoid`,
  `ProbabilityTheory.isGlobalMarkov_iff_isPairwiseMarkov_of_isGraphoid`,
  `ProbabilityTheory.tfae_markov_of_isGraphoid`,
  `ProbabilityTheory.isGlobalMarkov_configCondIndep_iff_isPairwiseMarkov_of_pos`,
  `ProbabilityTheory.tfae_markov_configCondIndep_of_pos`
- `ProbabilityTheory.IsGlobalMarkov.of_treeDecomposition_separates`,
  `ProbabilityTheory.IsGlobalMarkov.sdiff_of_treeDecomposition_separates`,
  `ProbabilityTheory.IsGlobalMarkov.blockCondIndep_of_treeDecomposition_separates`,
  `ProbabilityTheory.IsGlobalMarkov.configCondIndep_of_treeDecomposition_separates`
- `ProbabilityTheory.diagTripleGraph`, `ProbabilityTheory.isPairwiseMarkov_diagTripleDist`,
  `ProbabilityTheory.not_isLocalMarkov_diagTripleDist`,
  `ProbabilityTheory.not_isGlobalMarkov_diagTripleDist`,
  `ProbabilityTheory.exists_nontrivial_markov_witnesses`

## References

* Sagnik Bhattacharya, Prakash Narayan, *Shared Information for a Markov Chain on a Tree*,
  arXiv:2307.15844 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

/-! ### 1. Combinatorial Separator Lemmas and Tree-Decomposition Separator Transfer -/

namespace SimpleGraph

section SeparatorProperties

variable {V W I : Type*}

private lemma exists_walk_same_support_of_le {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {a b : V}
    (p : G₁.Walk a b) : ∃ q : G₂.Walk a b, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons hadj _ ih => obtain ⟨q, hq⟩ := ih; exact ⟨.cons (hle hadj) q, by simp [hq]⟩

/-- Spanning-supergraph antitonicity of vertex separation: adding edges preserves walks, so
separation in `G₂` implies separation in any spanning subgraph `G₁ ≤ G₂`. -/
theorem SetSeparates.anti {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {A B C : Set V}
    (h : G₂.SetSeparates A B C) : G₁.SetSeparates A B C := by
  rw [setSeparates_iff] at h ⊢; intro a ha b hb p
  obtain ⟨q, hq⟩ := exists_walk_same_support_of_le hle p
  obtain ⟨v, hv, hvC⟩ := h ha hb q
  exact ⟨v, hq ▸ hv, hvC⟩

/-- Graph isomorphism invariance of `SimpleGraph.SetSeparates` under preimages along
`e : G₁ ≃g G₂`. -/
theorem Iso.separates_preimage_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {A B C : Set W} :
    G₁.SetSeparates (e ⁻¹' A) (e ⁻¹' B) (e ⁻¹' C) ↔ G₂.SetSeparates A B C := by
  simp only [setSeparates_iff, Set.mem_preimage]
  refine ⟨fun h a ha b hb p ↦ ?_, fun h a ha b hb p ↦ ?_⟩
  · obtain ⟨v, hv, hvC⟩ := h (a := e.symm a) (by simpa using ha) (b := e.symm b)
      (by simpa using hb) (p.map e.symm.toHom)
    rw [Walk.support_map] at hv; rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact ⟨w, hw, by simpa using hvC⟩
  · obtain ⟨w, hw, hwC⟩ := h ha hb (p.map e.toHom)
    rw [Walk.support_map] at hw; rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact ⟨v, hv, hwC⟩

/-- Graph isomorphism invariance of `SimpleGraph.SetSeparates` under inverse preimages. -/
theorem Iso.separates_symm_preimage_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {A B C : Set V} :
    G₂.SetSeparates (e.symm ⁻¹' A) (e.symm ⁻¹' B) (e.symm ⁻¹' C) ↔ G₁.SetSeparates A B C :=
  e.symm.separates_preimage_iff

/-- In the complete graph `⊤`, pairwise disjoint vertex sets `A, B, C` have `C` separating `A` from
`B` if and only if `A = ∅` or `B = ∅`. -/
theorem separates_top_iff_of_disjoint {A B C : Set V} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    (⊤ : SimpleGraph V).SetSeparates A B C ↔ A = ∅ ∨ B = ∅ := by
  refine ⟨fun hsep ↦ ?_, ?_⟩
  · by_contra! hne; obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hne
    have hab : a ≠ b := fun h ↦ Set.disjoint_left.mp hAB ha (h ▸ hb)
    have hsing : (⊤ : SimpleGraph V).SetSeparates {a} {b} C :=
      (hsep.mono_left (Set.singleton_subset_iff.mpr ha)).mono_right
        (Set.singleton_subset_iff.mpr hb)
    exact not_adj_of_separates_singleton (Set.disjoint_left.mp hAC ha)
      (Set.disjoint_left.mp hBC hb) hsing hab
  · rintro (rfl | rfl); exacts [separates_empty_left B C, separates_empty_right A C]

/-- The open neighborhood `G.neighborSet v` separates `{v}` from all non-neighbors
`Set.univ \ ({v} ∪ G.neighborSet v)` in `G`. -/
theorem separates_singleton_neighborSet (G : SimpleGraph V) (v : V) :
    G.SetSeparates {v} (Set.univ \ ({v} ∪ G.neighborSet v)) (G.neighborSet v) := by
  rw [setSeparates_iff]; rintro a rfl b ⟨-, hb⟩ p
  cases p with
  | nil => exact (hb (Or.inl rfl)).elim
  | @cons _ w _ hadj q => exact ⟨w, List.mem_cons_of_mem _ q.start_mem_support, hadj⟩

/-- If `C` separates `A` from `B` in `G`, then for any vertex `w : V`, either `C` separates
`A ∪ {w}` from `B` or `C` separates `A` from `B ∪ {w}`. -/
theorem SetSeparates.union_singleton_left_or_right {G : SimpleGraph V} {A B C : Set V}
    (h : G.SetSeparates A B C) (w : V) :
    G.SetSeparates (A ∪ {w}) B C ∨ G.SetSeparates A (B ∪ {w}) C := by
  by_contra! hnot; rcases hnot with ⟨h₁, h₂⟩
  simp only [setSeparates_iff] at h h₁ h₂; push Not at h₁ h₂
  obtain ⟨a₁, ha₁, b, hb, p₁, hp₁⟩ := h₁; obtain ⟨a, ha, b₂, hb₂, p₂, hp₂⟩ := h₂
  have ha₁w : a₁ = w := ha₁.elim (fun haA ↦ False.elim <|
    let ⟨v, hv, hvC⟩ := h haA hb p₁; hp₁ v hv hvC) Set.mem_singleton_iff.mp
  have hb₂w : b₂ = w := hb₂.elim (fun hbB ↦ False.elim <|
    let ⟨v, hv, hvC⟩ := h ha hbB p₂; hp₂ v hv hvC) Set.mem_singleton_iff.mp
  subst ha₁w
  obtain ⟨v, hv, hvC⟩ := h ha hb ((p₂.copy rfl hb₂w).append p₁)
  rcases (Walk.mem_support_append_iff _ _).mp hv with hv₂ | hv₁
  · rw [Walk.support_copy] at hv₂; exact hp₂ v hv₂ hvC
  · exact hp₁ v hv₁ hvC

private lemma exists_fiberWalk_of_mem {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {v : V} {i j : I} (hi : v ∈ X i) (hj : v ∈ X j) :
    ∃ γ : T.Walk i j, ∀ t ∈ γ.support, v ∈ X t := by
  obtain ⟨q⟩ := hTD.preconnected_fiber v ⟨i, hi⟩ ⟨j, hj⟩
  let ι_hom : T.induce {t : I | v ∈ X t} →g T := { toFun := Subtype.val, map_rel' := id }
  refine ⟨q.map ι_hom, fun t ht ↦ ?_⟩
  rw [Walk.support_map] at ht; rcases List.mem_map.mp ht with ⟨z, _, rfl⟩; exact z.property

private lemma exists_treeWalk_of_walk {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {a b : V} (p : G.Walk a b) {i₀ j₀ : I}
    (hi₀ : a ∈ X i₀) (hj₀ : b ∈ X j₀) :
    ∃ γ : T.Walk i₀ j₀, ∀ t ∈ γ.support, ∃ v ∈ p.support, v ∈ X t := by
  induction p generalizing i₀ with
  | @nil u =>
    obtain ⟨γ, hγ⟩ := exists_fiberWalk_of_mem hTD hi₀ hj₀
    exact ⟨γ, fun t ht ↦ ⟨u, Walk.start_mem_support _, hγ t ht⟩⟩
  | @cons u w b hadj p' ih =>
    obtain ⟨c, huc, hwc⟩ := hTD.exists_bag_of_adj hadj
    obtain ⟨γ₀, hγ₀⟩ := exists_fiberWalk_of_mem hTD hi₀ huc
    obtain ⟨γ', hγ'⟩ := ih hwc hj₀
    refine ⟨γ₀.append γ', fun t ht ↦ ?_⟩
    rcases (Walk.mem_support_append_iff _ _).mp ht with ht₀ | ht'
    · exact ⟨u, Walk.start_mem_support _, hγ₀ t ht₀⟩
    · obtain ⟨v, hv, hvX⟩ := hγ' t ht'; exact ⟨v, List.mem_cons_of_mem u hv, hvX⟩

/-- **Running-intersection separator transfer on tree decompositions**: if `(T, X)` is a tree
decomposition of `G` and `K` separates `J₁` from `J₂` in `T`, then `⋃ k ∈ K, X k` separates
`⋃ i ∈ J₁, X i` from `⋃ j ∈ J₂, X j` in `G`. -/
theorem IsTreeDecomposition.separates_biUnion {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {J₁ J₂ K : Set I}
    (hsep : T.SetSeparates J₁ J₂ K) :
    G.SetSeparates (⋃ i ∈ J₁, X i) (⋃ j ∈ J₂, X j) (⋃ k ∈ K, X k) := by
  rw [setSeparates_iff] at hsep ⊢; intro a ha b hb p
  rcases Set.mem_iUnion₂.mp ha with ⟨i₀, hi₀J, haX⟩
  rcases Set.mem_iUnion₂.mp hb with ⟨j₀, hj₀J, hbX⟩
  obtain ⟨γ, hγ⟩ := exists_treeWalk_of_walk hTD p haX hbX
  obtain ⟨k, hkγ, hkK⟩ := hsep hi₀J hj₀J γ
  obtain ⟨v, hvp, hvX⟩ := hγ k hkγ
  exact ⟨v, hvp, Set.mem_iUnion₂.mpr ⟨k, hkK, hvX⟩⟩

/-- Singleton-bag specialization: if node `t` separates `J₁` from `J₂` in the decomposition tree
`T`, then the bag `X t` separates `⋃ i ∈ J₁, X i` from `⋃ j ∈ J₂, X j` in `G`. -/
theorem IsTreeDecomposition.separates_bag {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {J₁ J₂ : Set I} {t : I}
    (hsep : T.SetSeparates J₁ J₂ {t}) :
    G.SetSeparates (⋃ i ∈ J₁, X i) (⋃ j ∈ J₂, X j) (X t) := by
  simpa using hTD.separates_biUnion hsep

end SeparatorProperties

end SimpleGraph

/-! ### 2. Global, Local, and Pairwise Undirected Markov Properties -/

namespace ProbabilityTheory

section MarkovDefinitions

variable {V W ι : Type*}

/-- A ternary independence relation `I` satisfies the *global Markov property* with respect to an
undirected graph `G` if `I A B C` holds for all pairwise disjoint subsets `A, B, C ⊆ V` such that
`C` separates `A` from `B` in `G`. -/
def IsGlobalMarkov (G : SimpleGraph V) (I : Set V → Set V → Set V → Prop) : Prop :=
  ∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C → G.SetSeparates A B C → I A B C

/-- Definitional equality for `ProbabilityTheory.IsGlobalMarkov`. -/
lemma isGlobalMarkov_def (G : SimpleGraph V) (I : Set V → Set V → Set V → Prop) :
    IsGlobalMarkov G I = (∀ ⦃A B C : Set V⦄,
      Disjoint A B → Disjoint A C → Disjoint B C → G.SetSeparates A B C → I A B C) := rfl

/-- Separation characterization of `ProbabilityTheory.IsGlobalMarkov`. -/
@[simp, grind =]
lemma isGlobalMarkov_iff {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop} :
    IsGlobalMarkov G I ↔ ∀ ⦃A B C : Set V⦄,
      Disjoint A B → Disjoint A C → Disjoint B C → G.SetSeparates A B C → I A B C := Iff.rfl

/-- A ternary independence relation `I` satisfies the *local Markov property* with respect to an
undirected graph `G` if every vertex `v` is conditionally independent of its non-neighbors
`Set.univ \ ({v} ∪ G.neighborSet v)` given its open neighborhood `G.neighborSet v`. -/
def IsLocalMarkov (G : SimpleGraph V) (I : Set V → Set V → Set V → Prop) : Prop :=
  ∀ v : V, I {v} (Set.univ \ ({v} ∪ G.neighborSet v)) (G.neighborSet v)

/-- Definitional equality for `ProbabilityTheory.IsLocalMarkov`. -/
lemma isLocalMarkov_def (G : SimpleGraph V) (I : Set V → Set V → Set V → Prop) :
    IsLocalMarkov G I =
      ∀ v : V, I {v} (Set.univ \ ({v} ∪ G.neighborSet v)) (G.neighborSet v) := rfl

/-- Neighborhood characterization of `ProbabilityTheory.IsLocalMarkov`. -/
@[simp, grind =]
lemma isLocalMarkov_iff {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop} :
    IsLocalMarkov G I ↔
      ∀ v : V, I {v} (Set.univ \ ({v} ∪ G.neighborSet v)) (G.neighborSet v) := Iff.rfl

/-- Complement characterization of `ProbabilityTheory.IsLocalMarkov` using
`({v} ∪ G.neighborSet v)ᶜ`. -/
lemma isLocalMarkov_iff_compl {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop} :
    IsLocalMarkov G I ↔ ∀ v : V, I {v} ({v} ∪ G.neighborSet v)ᶜ (G.neighborSet v) := by
  simp_rw [isLocalMarkov_iff, Set.compl_eq_univ_sdiff]

/-- Evaluates `IsLocalMarkov G I` at a vertex `v` in complement form `({v} ∪ G.neighborSet v)ᶜ`. -/
lemma IsLocalMarkov.apply_compl {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop}
    (h : IsLocalMarkov G I) (v : V) :
    I {v} ({v} ∪ G.neighborSet v)ᶜ (G.neighborSet v) :=
  isLocalMarkov_iff_compl.mp h v

/-- A ternary independence relation `I` satisfies the *pairwise Markov property* with respect to an
undirected graph `G` if `I {u} {v} (Set.univ \ {u, v})` holds for all distinct non-adjacent
vertices `u, v : V`. -/
def IsPairwiseMarkov (G : SimpleGraph V) (I : Set V → Set V → Set V → Prop) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → I {u} {v} (Set.univ \ {u, v})

/-- Definitional equality for `ProbabilityTheory.IsPairwiseMarkov`. -/
lemma isPairwiseMarkov_def (G : SimpleGraph V) (I : Set V → Set V → Set V → Prop) :
    IsPairwiseMarkov G I =
      ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → I {u} {v} (Set.univ \ {u, v}) := rfl

/-- Non-adjacency characterization of `ProbabilityTheory.IsPairwiseMarkov`. -/
@[simp, grind =]
lemma isPairwiseMarkov_iff {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop} :
    IsPairwiseMarkov G I ↔
      ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → I {u} {v} (Set.univ \ {u, v}) := Iff.rfl

/-- Complement characterization of `ProbabilityTheory.IsPairwiseMarkov` using `({u, v} : Set V)ᶜ`.
-/
lemma isPairwiseMarkov_iff_compl {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop} :
    IsPairwiseMarkov G I ↔ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → I {u} {v} ({u, v} : Set V)ᶜ := by
  simp_rw [isPairwiseMarkov_iff, Set.compl_eq_univ_sdiff]

/-- Evaluates `IsPairwiseMarkov G I` on distinct non-adjacent `u, v` in complement form. -/
lemma IsPairwiseMarkov.apply_compl {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop}
    (h : IsPairwiseMarkov G I) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    I {u} {v} ({u, v} : Set V)ᶜ :=
  isPairwiseMarkov_iff_compl.mp h hne hnadj

/-- Spanning-supergraph monotonicity of `IsGlobalMarkov`: adding edges weakens separation
constraints, so `G₁ ≤ G₂` and `IsGlobalMarkov G₁ I` imply `IsGlobalMarkov G₂ I`. -/
theorem IsGlobalMarkov.mono {G₁ G₂ : SimpleGraph V} {I : Set V → Set V → Set V → Prop}
    (hle : G₁ ≤ G₂) (h : IsGlobalMarkov G₁ I) : IsGlobalMarkov G₂ I :=
  fun _ _ _ hAB hAC hBC hsep ↦ h hAB hAC hBC (hsep.anti hle)

/-- Spanning-supergraph monotonicity of `IsLocalMarkov` for any semi-graphoid `I`. -/
theorem IsLocalMarkov.mono {G₁ G₂ : SimpleGraph V} {I : Set V → Set V → Set V → Prop}
    (hI : IsSemiGraphoid I) (hle : G₁ ≤ G₂) (h : IsLocalMarkov G₁ I) : IsLocalMarkov G₂ I := by
  intro v
  have hsub : G₁.neighborSet v ⊆ G₂.neighborSet v := SimpleGraph.neighborSet_mono hle v
  have hv₂ : v ∉ G₂.neighborSet v := G₂.loopless.irrefl v
  have hsplit : Set.univ \ ({v} ∪ G₁.neighborSet v) =
      (Set.univ \ ({v} ∪ G₂.neighborSet v)) ∪ (G₂.neighborSet v \ G₁.neighborSet v) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, true_and, not_or]
    refine ⟨fun ⟨hxv, hx₁⟩ ↦ ?_, ?_⟩
    · by_cases hx₂ : x ∈ G₂.neighborSet v; exacts [Or.inr ⟨hx₂, hx₁⟩, Or.inl ⟨hxv, hx₂⟩]
    · rintro (⟨hxv, hx₂⟩ | ⟨hx₂, hx₁⟩)
      exacts [⟨hxv, fun hx₁ ↦ hx₂ (hsub hx₁)⟩, ⟨fun hxv ↦ hv₂ (hxv ▸ hx₂), hx₁⟩]
  have hunion : G₁.neighborSet v ∪ (G₂.neighborSet v \ G₁.neighborSet v) = G₂.neighborSet v :=
    Set.union_sdiff_cancel hsub
  have hw := h v; rw [hsplit] at hw
  simpa only [hunion] using hI.weak_union hw

/-- Spanning-supergraph monotonicity of `IsPairwiseMarkov`: if `G₁ ≤ G₂`, every non-edge of `G₂`
is a non-edge of `G₁`. -/
theorem IsPairwiseMarkov.mono {G₁ G₂ : SimpleGraph V} {I : Set V → Set V → Set V → Prop}
    (hle : G₁ ≤ G₂) (h : IsPairwiseMarkov G₁ I) : IsPairwiseMarkov G₂ I :=
  fun _ _ hne hnadj ↦ h hne (mt (@hle _ _) hnadj)

/-- Exact characterization of `IsGlobalMarkov` over the complete graph `⊤`. -/
theorem isGlobalMarkov_top_iff {I : Set V → Set V → Set V → Prop} :
    IsGlobalMarkov (⊤ : SimpleGraph V) I ↔
      (∀ A C : Set V, Disjoint A C → I A ∅ C) ∧ (∀ B C : Set V, Disjoint B C → I ∅ B C) := by
  refine ⟨fun h ↦ ⟨fun A C hAC ↦ h (Set.disjoint_empty A) hAC (Set.empty_disjoint C)
      (SimpleGraph.separates_empty_right A C),
    fun B C hBC ↦ h (Set.empty_disjoint B) (Set.empty_disjoint C) hBC
      (SimpleGraph.separates_empty_left B C)⟩, fun ⟨hR, hL⟩ A B C hAB hAC hBC hsep ↦ ?_⟩
  rcases (SimpleGraph.separates_top_iff_of_disjoint hAB hAC hBC).mp hsep with rfl | rfl
  exacts [hL B C hBC, hR A C hAC]

/-- Every semi-graphoid satisfies the global Markov property over the complete graph `⊤`. -/
theorem isGlobalMarkov_top {I : Set V → Set V → Set V → Prop} (hI : IsSemiGraphoid I) :
    IsGlobalMarkov (⊤ : SimpleGraph V) I :=
  isGlobalMarkov_top_iff.mpr ⟨fun A C _ ↦ hI.trivial_right A C, fun B C _ ↦ hI.trivial_left B C⟩

/-- Exact characterization of `IsLocalMarkov` over the complete graph `⊤`. -/
theorem isLocalMarkov_top_iff {I : Set V → Set V → Set V → Prop} :
    IsLocalMarkov (⊤ : SimpleGraph V) I ↔ ∀ v : V, I {v} ∅ ({v}ᶜ) := by
  refine forall_congr' fun v ↦ ?_
  have hnb : (⊤ : SimpleGraph V).neighborSet v = {v}ᶜ := by ext x; simp [eq_comm]
  have hrem : Set.univ \ ({v} ∪ ({v} : Set V)ᶜ) = ∅ := by rw [Set.union_compl_self, Set.sdiff_self]
  rw [hnb, hrem]

/-- Every semi-graphoid satisfies the local Markov property over the complete graph `⊤`. -/
theorem isLocalMarkov_top {I : Set V → Set V → Set V → Prop} (hI : IsSemiGraphoid I) :
    IsLocalMarkov (⊤ : SimpleGraph V) I :=
  isLocalMarkov_top_iff.mpr fun v ↦ hI.trivial_right {v} ({v}ᶜ)

/-- Every ternary relation unconditionally satisfies the pairwise Markov property over `⊤`. -/
theorem isPairwiseMarkov_top (I : Set V → Set V → Set V → Prop) :
    IsPairwiseMarkov (⊤ : SimpleGraph V) I :=
  fun _ _ hne hnadj ↦ (hnadj hne).elim

/-- Graph isomorphism invariance of `IsGlobalMarkov`. -/
theorem isGlobalMarkov_comap_iso_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {I : Set W → Set W → Set W → Prop} :
    IsGlobalMarkov G₁ (fun A B C ↦ I (e.symm ⁻¹' A) (e.symm ⁻¹' B) (e.symm ⁻¹' C)) ↔
      IsGlobalMarkov G₂ I := by
  refine ⟨fun h A B C hAB hAC hBC hsep ↦ ?_, fun h A B C hAB hAC hBC hsep ↦
    h (hAB.preimage _) (hAC.preimage _) (hBC.preimage _) (e.separates_symm_preimage_iff.mpr hsep)⟩
  have hpre : ∀ S : Set W, e.symm ⁻¹' (e ⁻¹' S) = S := fun S ↦ by ext w; simp
  simpa only [hpre] using h (hAB.preimage _) (hAC.preimage _) (hBC.preimage _)
    (e.separates_preimage_iff.mpr hsep)

/-- Graph isomorphism invariance of `IsLocalMarkov`. -/
theorem isLocalMarkov_comap_iso_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {I : Set W → Set W → Set W → Prop} :
    IsLocalMarkov G₁ (fun A B C ↦ I (e.symm ⁻¹' A) (e.symm ⁻¹' B) (e.symm ⁻¹' C)) ↔
      IsLocalMarkov G₂ I := by
  have hsing : ∀ v : V, e.symm ⁻¹' ({v} : Set V) = {e v} := fun v ↦ by
    ext w; exact e.toEquiv.symm_apply_eq
  have hnb : ∀ v : V, e.symm ⁻¹' G₁.neighborSet v = G₂.neighborSet (e v) := fun v ↦ by
    ext w; simp only [Set.mem_preimage, SimpleGraph.mem_neighborSet]
    rw [← e.map_adj_iff, e.apply_symm_apply]
  have hrem : ∀ v : V, e.symm ⁻¹' (Set.univ \ ({v} ∪ G₁.neighborSet v)) =
      Set.univ \ ({e v} ∪ G₂.neighborSet (e v)) := fun v ↦ by
    rw [Set.preimage_sdiff, Set.preimage_univ, Set.preimage_union, hsing, hnb]
  simp only [isLocalMarkov_iff, hsing, hnb, hrem]
  exact ⟨fun h w ↦ by simpa using h (e.symm w), fun h v ↦ h (e v)⟩

/-- Graph isomorphism invariance of `IsPairwiseMarkov`. -/
theorem isPairwiseMarkov_comap_iso_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {I : Set W → Set W → Set W → Prop} :
    IsPairwiseMarkov G₁ (fun A B C ↦ I (e.symm ⁻¹' A) (e.symm ⁻¹' B) (e.symm ⁻¹' C)) ↔
      IsPairwiseMarkov G₂ I := by
  have hsing : ∀ v : V, e.symm ⁻¹' ({v} : Set V) = {e v} := fun v ↦ by
    ext w; exact e.toEquiv.symm_apply_eq
  have hpair : ∀ u v : V, e.symm ⁻¹' (Set.univ \ ({u, v} : Set V)) =
      Set.univ \ ({e u, e v} : Set W) := fun u v ↦ by
    rw [Set.preimage_sdiff, Set.preimage_univ, Set.insert_eq, Set.preimage_union, hsing, hsing,
      ← Set.insert_eq]
  simp only [isPairwiseMarkov_iff, hsing, hpair]
  refine ⟨fun h u v hne hnadj ↦ ?_, fun h u v hne hnadj ↦
    h (e.injective.ne hne) (mt e.map_adj_iff.mp hnadj)⟩
  simpa using h (u := e.symm u) (v := e.symm v) (e.symm.injective.ne hne)
    (mt e.symm.map_adj_iff.mp hnadj)

/-- Combinatorial vertex separation `G.SetSeparates` tautologically satisfies `IsGlobalMarkov G`. -/
theorem isGlobalMarkov_separates (G : SimpleGraph V) : IsGlobalMarkov G G.SetSeparates :=
  fun _ _ _ _ _ _ h ↦ h

/-- Pointwise conjunction of two globally Markov relations is globally Markov. -/
lemma IsGlobalMarkov.and {G : SimpleGraph V} {I J : Set V → Set V → Set V → Prop}
    (hI : IsGlobalMarkov G I) (hJ : IsGlobalMarkov G J) :
    IsGlobalMarkov G (fun A B C ↦ I A B C ∧ J A B C) :=
  fun _ _ _ hAB hAC hBC hsep ↦ ⟨hI hAB hAC hBC hsep, hJ hAB hAC hBC hsep⟩

/-- Arbitrary indexed intersection of globally Markov relations is globally Markov. -/
lemma IsGlobalMarkov.forall {G : SimpleGraph V} {I : ι → Set V → Set V → Set V → Prop}
    (hI : ∀ i, IsGlobalMarkov G (I i)) :
    IsGlobalMarkov G (fun A B C ↦ ∀ i, I i A B C) :=
  fun _ _ _ hAB hAC hBC hsep i ↦ hI i hAB hAC hBC hsep

/-- Pointwise conjunction of two locally Markov relations is locally Markov. -/
lemma IsLocalMarkov.and {G : SimpleGraph V} {I J : Set V → Set V → Set V → Prop}
    (hI : IsLocalMarkov G I) (hJ : IsLocalMarkov G J) :
    IsLocalMarkov G (fun A B C ↦ I A B C ∧ J A B C) :=
  fun v ↦ ⟨hI v, hJ v⟩

/-- Arbitrary indexed intersection of locally Markov relations is locally Markov. -/
lemma IsLocalMarkov.forall {G : SimpleGraph V} {I : ι → Set V → Set V → Set V → Prop}
    (hI : ∀ i, IsLocalMarkov G (I i)) :
    IsLocalMarkov G (fun A B C ↦ ∀ i, I i A B C) :=
  fun v i ↦ hI i v

/-- Pointwise conjunction of two pairwise Markov relations is pairwise Markov. -/
lemma IsPairwiseMarkov.and {G : SimpleGraph V} {I J : Set V → Set V → Set V → Prop}
    (hI : IsPairwiseMarkov G I) (hJ : IsPairwiseMarkov G J) :
    IsPairwiseMarkov G (fun A B C ↦ I A B C ∧ J A B C) :=
  fun _ _ hne hnadj ↦ ⟨hI hne hnadj, hJ hne hnadj⟩

/-- Arbitrary indexed intersection of pairwise Markov relations is pairwise Markov. -/
lemma IsPairwiseMarkov.forall {G : SimpleGraph V} {I : ι → Set V → Set V → Set V → Prop}
    (hI : ∀ i, IsPairwiseMarkov G (I i)) :
    IsPairwiseMarkov G (fun A B C ↦ ∀ i, I i A B C) :=
  fun _ _ hne hnadj i ↦ hI i hne hnadj

end MarkovDefinitions

/-! ### 3. Universal Semi-Graphoid Hierarchy and Non-Disjoint Block Bridge -/

section SemiGraphoidHierarchy

variable {V : Type*}

/-- Every globally Markov relation with respect to `G` satisfies the local Markov property with
respect to `G` (over arbitrary, possibly infinite `V`, without any graphoid assumptions). -/
theorem IsGlobalMarkov.isLocalMarkov {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop}
    (h : IsGlobalMarkov G I) : IsLocalMarkov G I := by
  intro v
  have hAB : Disjoint ({v} : Set V) (Set.univ \ ({v} ∪ G.neighborSet v)) :=
    Set.disjoint_left.mpr fun _ hxv hx ↦ hx.2 (Or.inl hxv)
  have hAC : Disjoint ({v} : Set V) (G.neighborSet v) :=
    Set.disjoint_singleton_left.mpr (G.loopless.irrefl v)
  have hBC : Disjoint (Set.univ \ ({v} ∪ G.neighborSet v)) (G.neighborSet v) :=
    Set.disjoint_left.mpr fun _ hx hxn ↦ hx.2 (Or.inr hxn)
  exact h hAB hAC hBC (G.separates_singleton_neighborSet v)

/-- Combinatorial vertex separation `G.SetSeparates` satisfies `IsLocalMarkov G`. -/
theorem isLocalMarkov_separates (G : SimpleGraph V) : IsLocalMarkov G G.SetSeparates :=
  (isGlobalMarkov_separates G).isLocalMarkov

/-- For any semi-graphoid `I` on an arbitrary (possibly infinite) vertex set `V`, the local Markov
property with respect to `G` implies the pairwise Markov property with respect to `G`. -/
theorem IsLocalMarkov.isPairwiseMarkov {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop}
    (hI : IsSemiGraphoid I) (h : IsLocalMarkov G I) : IsPairwiseMarkov G I := by
  intro u v huv hnadj
  have hvR : v ∈ Set.univ \ ({u} ∪ G.neighborSet u) := ⟨trivial, not_or.mpr ⟨huv.symm, hnadj⟩⟩
  have hsplit : Set.univ \ ({u} ∪ G.neighborSet u) =
      {v} ∪ ((Set.univ \ ({u} ∪ G.neighborSet u)) \ {v}) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, true_and]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hxv : x = v; exacts [Or.inl hxv, Or.inr ⟨hx, hxv⟩]
    · rintro (rfl | ⟨hx, -⟩); exacts [hvR.2, hx]
  have hunion : G.neighborSet u ∪ ((Set.univ \ ({u} ∪ G.neighborSet u)) \ {v}) =
      Set.univ \ {u, v} := by
    ext x
    simp only [Set.mem_union, SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, Set.mem_insert_iff, true_and, not_or]
    refine ⟨?_, fun ⟨hxu, hxv⟩ ↦ ?_⟩
    · rintro (hadj | ⟨⟨hxu, -⟩, hxv⟩)
      exacts [⟨fun h ↦ G.loopless.irrefl u (h ▸ hadj), fun h ↦ hnadj (h ▸ hadj)⟩, ⟨hxu, hxv⟩]
    · by_cases hadj : G.Adj u x; exacts [Or.inl hadj, Or.inr ⟨⟨hxu, hadj⟩, hxv⟩]
  have hloc := h u; rw [hsplit] at hloc
  simpa only [hunion] using hI.weak_union hloc

/-- For any semi-graphoid `I` on an arbitrary vertex set `V`, the global Markov property with
respect to `G` implies the pairwise Markov property with respect to `G`. -/
theorem IsGlobalMarkov.isPairwiseMarkov {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop}
    (hI : IsSemiGraphoid I) (h : IsGlobalMarkov G I) : IsPairwiseMarkov G I :=
  h.isLocalMarkov.isPairwiseMarkov hI

/-- Combinatorial vertex separation `G.SetSeparates` satisfies `IsPairwiseMarkov G`. -/
theorem isPairwiseMarkov_separates (G : SimpleGraph V) : IsPairwiseMarkov G G.SetSeparates :=
  (isLocalMarkov_separates G).isPairwiseMarkov G.isSemiGraphoid_separates

end SemiGraphoidHierarchy

section BlockNonDisjointBridge

/-- For measure-theoretic block conditional independence `blockCondIndep X μ` on a finite measure
space, `IsGlobalMarkov` over pairwise disjoint triples is equivalent to separation soundness
`G.SetSeparates A B C → blockCondIndep X μ A B C` across arbitrary (not necessarily disjoint)
subsets `A, B, C ⊆ V`. -/
theorem isGlobalMarkov_blockCondIndep_iff_forall_separates
    {Ω V : Type*} [MeasurableSpace Ω] {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsFiniteMeasure μ] (hX : ∀ v, Measurable (X v))
    (G : SimpleGraph V) :
    IsGlobalMarkov G (blockCondIndep X μ) ↔
      ∀ ⦃A B C : Set V⦄, G.SetSeparates A B C → blockCondIndep X μ A B C := by
  refine ⟨fun hGM A B C hsep ↦ ?_, fun h _ _ _ _ _ _ hsep ↦ h hsep⟩
  have hdisj := hGM hsep.disjoint_sdiff Set.disjoint_sdiff_left Set.disjoint_sdiff_left
    (SimpleGraph.separates_sdiff_iff.mpr hsep)
  exact (blockCondIndep_sdiff_right_iff hX A B C).mp
    ((blockCondIndep_sdiff_left_iff hX A (B \ C) C).mp hdisj)

/-- Discrete configuration specialization: `IsGlobalMarkov G (configCondIndep hp)` holds if and
only if `G.SetSeparates A B C → configCondIndep hp A B C` holds for all subsets `A, B, C ⊆ V`. -/
theorem isGlobalMarkov_configCondIndep_iff_forall_separates
    {V : Type*} {α : V → Type*} [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (G : SimpleGraph V) :
    IsGlobalMarkov G (configCondIndep hp) ↔
      ∀ ⦃A B C : Set V⦄, G.SetSeparates A B C → configCondIndep hp A B C := by
  let _ : MeasurableSpace (∀ v, α v) := ⊤
  let _ : ∀ v, MeasurableSpace (α v) := fun _ ↦ ⊤
  have _ : IsProbabilityMeasure (configMeasure hp) := by
    rw [configMeasure_def]; exact PMF.toMeasure.isProbabilityMeasure _
  have hcoord : ∀ v : V, Measurable (fun x : ∀ w, α w ↦ x v) := fun _ _ _ ↦ trivial
  have hcfg : configCondIndep hp = blockCondIndep (fun v (x : ∀ w, α w) ↦ x v) (configMeasure hp) :=
    funext fun A ↦ funext fun B ↦ funext fun C ↦ configCondIndep_def hp A B C
  rw [hcfg]
  exact isGlobalMarkov_blockCondIndep_iff_forall_separates (μ := configMeasure hp) hcoord G

end BlockNonDisjointBridge

/-! ### 4. The Pearl–Paz Equivalence Theorem over Finite Graphoids -/

section PearlPaz

private lemma pearlPaz_split_step {V : Type*} {G : SimpleGraph V}
    {I : Set V → Set V → Set V → Prop} {A_card_sum : ℕ} (hI : IsGraphoid I)
    (ih : ∀ m < A_card_sum, ∀ ⦃A' B' C' : Set V⦄,
      Disjoint A' B' → Disjoint A' C' → Disjoint B' C' →
      A' ∪ B' ∪ C' = Set.univ → G.SetSeparates A' B' C' → A'.ncard + B'.ncard = m → I A' B' C')
    {A B C : Set V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : A ∪ B ∪ C = Set.univ) (hsep : G.SetSeparates A B C)
    (hsum : A.ncard + B.ncard = A_card_sum) (hA2 : 2 ≤ A.ncard) :
    I A B C := by
  obtain ⟨a, ha⟩ : A.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let A₁ : Set V := A \ {a}
  have haA₁ : Disjoint A₁ {a} := Set.disjoint_sdiff_left
  have hunionA : A₁ ∪ {a} = A := by ext x; by_cases hx : x = a <;> simp [A₁, hx, ha]
  have hcardA₁ : A₁.ncard = A.ncard - 1 := Set.ncard_sdiff_singleton_of_mem ha
  have hcard_a : ({a} : Set V).ncard = 1 := Set.ncard_singleton a
  have haB : Disjoint ({a} : Set V) B := hAB.mono_left (Set.singleton_subset_iff.mpr ha)
  have haC : Disjoint ({a} : Set V) C := hAC.mono_left (Set.singleton_subset_iff.mpr ha)
  have hA₁B : Disjoint A₁ B := hAB.mono_left Set.sdiff_subset
  have hA₁C : Disjoint A₁ C := hAC.mono_left Set.sdiff_subset
  have hcov₁ : A₁ ∪ B ∪ (C ∪ {a}) = Set.univ := by
    calc A₁ ∪ B ∪ (C ∪ {a}) = (A₁ ∪ {a}) ∪ B ∪ C := by ac_rfl
      _ = Set.univ := by rw [hunionA, hcov]
  have hcov₂ : {a} ∪ B ∪ (C ∪ A₁) = Set.univ := by
    calc {a} ∪ B ∪ (C ∪ A₁) = (A₁ ∪ {a}) ∪ B ∪ C := by ac_rfl
      _ = Set.univ := by rw [hunionA, hcov]
  have hI₁ : I A₁ B (C ∪ {a}) :=
    ih (A₁.ncard + B.ncard) (by omega) hA₁B (hA₁C.union_right haA₁) (hBC.union_right haB.symm)
      hcov₁ ((hsep.mono_left Set.sdiff_subset).mono_sep Set.subset_union_left) rfl
  have hI₂ : I {a} B (C ∪ A₁) :=
    ih (({a} : Set V).ncard + B.ncard) (by omega) haB (haC.union_right haA₁.symm)
      (hBC.union_right hA₁B.symm) hcov₂
      ((hsep.mono_left (Set.singleton_subset_iff.mpr ha)).mono_sep Set.subset_union_left) rfl
  have hint := hI.intersection haA₁ (hI.isSemiGraphoid.symm hI₁) (hI.isSemiGraphoid.symm hI₂)
  rw [hunionA] at hint; exact hI.isSemiGraphoid.symm hint

variable {V : Type*} [Finite V]

private lemma pearlPaz_partition_aux {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop}
    (hI : IsGraphoid I) (hPM : IsPairwiseMarkov G I) :
    ∀ n : ℕ, ∀ ⦃A B C : Set V⦄,
      Disjoint A B → Disjoint A C → Disjoint B C →
      A ∪ B ∪ C = Set.univ → G.SetSeparates A B C → A.ncard + B.ncard = n → I A B C := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A B C hAB hAC hBC hcov hsep hsum
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact hI.isSemiGraphoid.trivial_left B C
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact hI.isSemiGraphoid.trivial_right A C
    by_cases hA2 : 2 ≤ A.ncard
    · exact pearlPaz_split_step hI ih hAB hAC hBC hcov hsep hsum hA2
    by_cases hB2 : 2 ≤ B.ncard
    · have hcov' : B ∪ A ∪ C = Set.univ := by rw [Set.union_comm B A, hcov]
      exact hI.isSemiGraphoid.symm
        (pearlPaz_split_step hI ih hAB.symm hBC hAC hcov' hsep.symm (by omega) hB2)
    have hA_ne0 : A.ncard ≠ 0 := fun h0 ↦ hAne.ne_empty ((Set.ncard_eq_zero (s := A)).mp h0)
    have hB_ne0 : B.ncard ≠ 0 := fun h0 ↦ hBne.ne_empty ((Set.ncard_eq_zero (s := B)).mp h0)
    obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp (by omega : A.ncard = 1)
    obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (by omega : B.ncard = 1)
    have hab : a ≠ b := Set.disjoint_singleton.mp hAB
    have haC : a ∉ C := Set.disjoint_singleton_left.mp hAC
    have hbC : b ∉ C := Set.disjoint_singleton_left.mp hBC
    have hnadj : ¬ G.Adj a b := SimpleGraph.not_adj_of_separates_singleton haC hbC hsep
    have hC_eq : C = Set.univ \ {a, b} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_and,
        not_or]
      refine ⟨fun hxC ↦ ⟨fun h ↦ haC (h ▸ hxC), fun h ↦ hbC (h ▸ hxC)⟩, fun ⟨hxa, hxb⟩ ↦ ?_⟩
      rcases (hcov.symm ▸ Set.mem_univ x : x ∈ ({a} : Set V) ∪ {b} ∪ C) with (rfl | rfl) | hxC
      exacts [(hxa rfl).elim, (hxb rfl).elim, hxC]
    rw [hC_eq]; exact hPM hab hnadj

private lemma pearlPaz_outer_aux {G : SimpleGraph V} {I : Set V → Set V → Set V → Prop}
    (hI : IsGraphoid I) (hPM : IsPairwiseMarkov G I) :
    ∀ m : ℕ, ∀ ⦃A B C : Set V⦄,
      Disjoint A B → Disjoint A C → Disjoint B C → G.SetSeparates A B C →
      (Set.univ \ (A ∪ B ∪ C)).ncard = m → I A B C := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A B C hAB hAC hBC hsep hm
    by_cases hm0 : m = 0
    · subst hm0
      have hempty : Set.univ \ (A ∪ B ∪ C) = ∅ :=
        (Set.ncard_eq_zero (s := Set.univ \ (A ∪ B ∪ C))).mp hm
      have hcov : A ∪ B ∪ C = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]; by_contra hx
        exact Set.notMem_empty x (hempty ▸ ⟨trivial, hx⟩)
      exact pearlPaz_partition_aux hI hPM (A.ncard + B.ncard) hAB hAC hBC hcov hsep rfl
    · obtain ⟨w, hw⟩ : (Set.univ \ (A ∪ B ∪ C)).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (hm ▸ hm0)
      have hwA : Disjoint ({w} : Set V) A :=
        Set.disjoint_singleton_left.mpr fun h ↦ hw.2 (Or.inl (Or.inl h))
      have hwB : Disjoint ({w} : Set V) B :=
        Set.disjoint_singleton_left.mpr fun h ↦ hw.2 (Or.inl (Or.inr h))
      have hwC : Disjoint ({w} : Set V) C :=
        Set.disjoint_singleton_left.mpr fun h ↦ hw.2 (Or.inr h)
      have hcard_sub : ((Set.univ \ (A ∪ B ∪ C)) \ {w}).ncard < m := by
        rw [Set.ncard_sdiff_singleton_of_mem hw, hm]; omega
      rcases hsep.union_singleton_left_or_right w with hsepL | hsepR
      · have hremL : Set.univ \ ((A ∪ {w}) ∪ B ∪ C) = (Set.univ \ (A ∪ B ∪ C)) \ {w} := by
          ext x; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_singleton_iff,
            true_and]; tauto
        exact hI.isSemiGraphoid.decomp_left <|
          ih _ (hremL ▸ hcard_sub) (hAB.union_left hwB) (hAC.union_left hwC) hBC hsepL rfl
      · have hremR : Set.univ \ (A ∪ (B ∪ {w}) ∪ C) = (Set.univ \ (A ∪ B ∪ C)) \ {w} := by
          ext x; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_singleton_iff,
            true_and]; tauto
        exact hI.isSemiGraphoid.decomp <|
          ih _ (hremR ▸ hcard_sub) (hAB.union_right hwA.symm) hAC (hBC.union_left hwC) hsepR rfl

/-- **Pearl–Paz theorem (pairwise to global)**: for any graphoid `I` on a finite vertex type `V`,
the pairwise Markov property with respect to `G` implies the global Markov property with respect
to `G`. -/
theorem IsPairwiseMarkov.isGlobalMarkov_of_isGraphoid {G : SimpleGraph V}
    {I : Set V → Set V → Set V → Prop} (hI : IsGraphoid I) (h : IsPairwiseMarkov G I) :
    IsGlobalMarkov G I :=
  fun A B C hAB hAC hBC hsep ↦
    pearlPaz_outer_aux hI h (Set.univ \ (A ∪ B ∪ C)).ncard hAB hAC hBC hsep rfl

/-- For any graphoid `I` on a finite vertex type `V`, the pairwise Markov property implies the
local Markov property. -/
theorem IsPairwiseMarkov.isLocalMarkov_of_isGraphoid {G : SimpleGraph V}
    {I : Set V → Set V → Set V → Prop} (hI : IsGraphoid I) (h : IsPairwiseMarkov G I) :
    IsLocalMarkov G I :=
  (h.isGlobalMarkov_of_isGraphoid hI).isLocalMarkov

/-- **Pearl–Paz equivalence (global and local)**: for any graphoid `I` on `[Finite V]`, the global
and local Markov properties with respect to `G` are equivalent. -/
theorem isGlobalMarkov_iff_isLocalMarkov_of_isGraphoid {G : SimpleGraph V}
    {I : Set V → Set V → Set V → Prop} (hI : IsGraphoid I) :
    IsGlobalMarkov G I ↔ IsLocalMarkov G I :=
  ⟨IsGlobalMarkov.isLocalMarkov, fun h ↦
    (h.isPairwiseMarkov hI.isSemiGraphoid).isGlobalMarkov_of_isGraphoid hI⟩

/-- **Pearl–Paz equivalence (local and pairwise)**: for any graphoid `I` on `[Finite V]`, the local
and pairwise Markov properties with respect to `G` are equivalent. -/
theorem isLocalMarkov_iff_isPairwiseMarkov_of_isGraphoid {G : SimpleGraph V}
    {I : Set V → Set V → Set V → Prop} (hI : IsGraphoid I) :
    IsLocalMarkov G I ↔ IsPairwiseMarkov G I :=
  ⟨fun h ↦ h.isPairwiseMarkov hI.isSemiGraphoid, fun h ↦ h.isLocalMarkov_of_isGraphoid hI⟩

/-- **Pearl–Paz equivalence (global and pairwise)**: for any graphoid `I` on `[Finite V]`, the
global and pairwise Markov properties with respect to `G` are equivalent. -/
theorem isGlobalMarkov_iff_isPairwiseMarkov_of_isGraphoid {G : SimpleGraph V}
    {I : Set V → Set V → Set V → Prop} (hI : IsGraphoid I) :
    IsGlobalMarkov G I ↔ IsPairwiseMarkov G I :=
  ⟨fun h ↦ h.isPairwiseMarkov hI.isSemiGraphoid, fun h ↦ h.isGlobalMarkov_of_isGraphoid hI⟩

/-- **Pearl–Paz equivalence theorem (`List.TFAE` form)**: on a finite vertex type `V`, the global,
local, and pairwise undirected Markov properties with respect to `G` are equivalent for every
graphoid `I`. -/
theorem tfae_markov_of_isGraphoid (G : SimpleGraph V) {I : Set V → Set V → Set V → Prop}
    (hI : IsGraphoid I) :
    List.TFAE [IsGlobalMarkov G I, IsLocalMarkov G I, IsPairwiseMarkov G I] := by
  tfae_have 1 → 2 := IsGlobalMarkov.isLocalMarkov
  tfae_have 2 → 3 := fun h ↦ h.isPairwiseMarkov hI.isSemiGraphoid
  tfae_have 3 → 1 := fun h ↦ h.isGlobalMarkov_of_isGraphoid hI
  tfae_finish

section DiscretePosMarkov

variable {α : V → Type*} [∀ v, Finite (α v)] [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ}

/-- Under a strictly positive discrete probability distribution `p`, the global and local Markov
properties with respect to `G` coincide. -/
theorem isGlobalMarkov_configCondIndep_iff_isLocalMarkov_of_pos (G : SimpleGraph V)
    (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    IsGlobalMarkov G (configCondIndep hp) ↔ IsLocalMarkov G (configCondIndep hp) :=
  isGlobalMarkov_iff_isLocalMarkov_of_isGraphoid (isGraphoid_configCondIndep_of_pos hp hpos)

/-- Under a strictly positive discrete probability distribution `p`, the local and pairwise Markov
properties with respect to `G` coincide. -/
theorem isLocalMarkov_configCondIndep_iff_isPairwiseMarkov_of_pos (G : SimpleGraph V)
    (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    IsLocalMarkov G (configCondIndep hp) ↔ IsPairwiseMarkov G (configCondIndep hp) :=
  isLocalMarkov_iff_isPairwiseMarkov_of_isGraphoid (isGraphoid_configCondIndep_of_pos hp hpos)

/-- Under a strictly positive discrete probability distribution `p`, the global and pairwise Markov
properties with respect to `G` coincide. -/
theorem isGlobalMarkov_configCondIndep_iff_isPairwiseMarkov_of_pos (G : SimpleGraph V)
    (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    IsGlobalMarkov G (configCondIndep hp) ↔ IsPairwiseMarkov G (configCondIndep hp) :=
  isGlobalMarkov_iff_isPairwiseMarkov_of_isGraphoid (isGraphoid_configCondIndep_of_pos hp hpos)

/-- **Discrete strictly positive Pearl–Paz theorem (`List.TFAE` form)**: for any strictly positive
probability distribution `p` on `∏ v, α v`, the global, local, and pairwise Markov properties with
respect to `G` are equivalent. -/
theorem tfae_markov_configCondIndep_of_pos (G : SimpleGraph V) (hp : IsProbDist p)
    (hpos : ∀ x, 0 < p x) :
    List.TFAE [IsGlobalMarkov G (configCondIndep hp), IsLocalMarkov G (configCondIndep hp),
      IsPairwiseMarkov G (configCondIndep hp)] :=
  tfae_markov_of_isGraphoid G (isGraphoid_configCondIndep_of_pos hp hpos)

end DiscretePosMarkov

end PearlPaz

/-! ### 5. Tree-Decomposition Conditional Independence Transfer -/

section TreeDecompositionMarkov

/-- General `IsGlobalMarkov` transfer across a tree decomposition `(T, B)` when the induced bag
unions `(⋃ i ∈ J₁, B i)`, `(⋃ j ∈ J₂, B j)`, and `(⋃ k ∈ K, B k)` are pairwise disjoint. -/
theorem IsGlobalMarkov.of_treeDecomposition_separates {V ι : Type*} {G : SimpleGraph V}
    {I : Set V → Set V → Set V → Prop} {T : SimpleGraph ι} {B : ι → Set V}
    (hGM : IsGlobalMarkov G I) (hTD : G.IsTreeDecomposition T B) {J₁ J₂ K : Set ι}
    (hsep : T.SetSeparates J₁ J₂ K) (h₁₂ : Disjoint (⋃ i ∈ J₁, B i) (⋃ j ∈ J₂, B j))
    (h₁K : Disjoint (⋃ i ∈ J₁, B i) (⋃ k ∈ K, B k))
    (h₂K : Disjoint (⋃ j ∈ J₂, B j) (⋃ k ∈ K, B k)) :
    I (⋃ i ∈ J₁, B i) (⋃ j ∈ J₂, B j) (⋃ k ∈ K, B k) :=
  hGM h₁₂ h₁K h₂K (hTD.separates_biUnion hsep)

/-- Unconditional general `IsGlobalMarkov` transfer across a tree decomposition `(T, B)` after
removing the separator union `⋃ k ∈ K, B k` from both side unions. -/
theorem IsGlobalMarkov.sdiff_of_treeDecomposition_separates {V ι : Type*} {G : SimpleGraph V}
    {I : Set V → Set V → Set V → Prop} {T : SimpleGraph ι} {B : ι → Set V}
    (hGM : IsGlobalMarkov G I) (hTD : G.IsTreeDecomposition T B) {J₁ J₂ K : Set ι}
    (hsep : T.SetSeparates J₁ J₂ K) :
    I ((⋃ i ∈ J₁, B i) \ (⋃ k ∈ K, B k)) ((⋃ j ∈ J₂, B j) \ (⋃ k ∈ K, B k))
      (⋃ k ∈ K, B k) := by
  have hGsep := hTD.separates_biUnion hsep
  exact hGM hGsep.disjoint_sdiff Set.disjoint_sdiff_left Set.disjoint_sdiff_left
    (SimpleGraph.separates_sdiff_iff.mpr hGsep)

/-- Measure-theoretic `blockCondIndep` transfer across a tree decomposition `(T, B)` without bag
disjointness hypotheses: if `T.SetSeparates J₁ J₂ K` and `IsGlobalMarkov G (blockCondIndep X μ)`,
then `⋃ i ∈ J₁, B i` and `⋃ j ∈ J₂, B j` are conditionally independent given `⋃ k ∈ K, B k`. -/
theorem IsGlobalMarkov.blockCondIndep_of_treeDecomposition_separates
    {Ω V ι : Type*} [MeasurableSpace Ω] {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsFiniteMeasure μ] (hX : ∀ v, Measurable (X v))
    {G : SimpleGraph V} {T : SimpleGraph ι} {B : ι → Set V}
    (hGM : IsGlobalMarkov G (blockCondIndep X μ)) (hTD : G.IsTreeDecomposition T B)
    {J₁ J₂ K : Set ι} (hsep : T.SetSeparates J₁ J₂ K) :
    blockCondIndep X μ (⋃ i ∈ J₁, B i) (⋃ j ∈ J₂, B j) (⋃ k ∈ K, B k) :=
  (isGlobalMarkov_blockCondIndep_iff_forall_separates hX G).mp hGM (hTD.separates_biUnion hsep)

/-- Singleton-bag specialization of `blockCondIndep_of_treeDecomposition_separates`. -/
theorem IsGlobalMarkov.blockCondIndep_of_treeDecomposition_separates_bag
    {Ω V ι : Type*} [MeasurableSpace Ω] {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsFiniteMeasure μ] (hX : ∀ v, Measurable (X v))
    {G : SimpleGraph V} {T : SimpleGraph ι} {B : ι → Set V}
    (hGM : IsGlobalMarkov G (blockCondIndep X μ)) (hTD : G.IsTreeDecomposition T B)
    {J₁ J₂ : Set ι} {t : ι} (hsep : T.SetSeparates J₁ J₂ {t}) :
    blockCondIndep X μ (⋃ i ∈ J₁, B i) (⋃ j ∈ J₂, B j) (B t) :=
  (isGlobalMarkov_blockCondIndep_iff_forall_separates hX G).mp hGM (hTD.separates_bag hsep)

/-- Discrete `configCondIndep` transfer across a tree decomposition `(T, B)` without bag
disjointness hypotheses. -/
theorem IsGlobalMarkov.configCondIndep_of_treeDecomposition_separates
    {V ι : Type*} {α : V → Type*} [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ}
    {G : SimpleGraph V} {T : SimpleGraph ι} {B : ι → Set V} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) (hTD : G.IsTreeDecomposition T B)
    {J₁ J₂ K : Set ι} (hsep : T.SetSeparates J₁ J₂ K) :
    configCondIndep hp (⋃ i ∈ J₁, B i) (⋃ j ∈ J₂, B j) (⋃ k ∈ K, B k) :=
  (isGlobalMarkov_configCondIndep_iff_forall_separates hp G).mp hGM (hTD.separates_biUnion hsep)

/-- Singleton-bag discrete `configCondIndep` transfer across a tree decomposition `(T, B)`. -/
theorem IsGlobalMarkov.configCondIndep_of_treeDecomposition_separates_bag
    {V ι : Type*} {α : V → Type*} [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ}
    {G : SimpleGraph V} {T : SimpleGraph ι} {B : ι → Set V} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) (hTD : G.IsTreeDecomposition T B)
    {J₁ J₂ : Set ι} {t : ι} (hsep : T.SetSeparates J₁ J₂ {t}) :
    configCondIndep hp (⋃ i ∈ J₁, B i) (⋃ j ∈ J₂, B j) (B t) :=
  (isGlobalMarkov_configCondIndep_iff_forall_separates hp G).mp hGM (hTD.separates_bag hsep)

end TreeDecompositionMarkov

/-! ### 6. Sharpness Without Strict Positivity and Nontrivial Separation Witnesses -/

section SharpnessAndWitnesses

/-- Simple undirected graph on `Fin 3` with the single edge `{1, 2}` and isolated vertex `0`. -/
def diagTripleGraph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}

/-- Definitional equality for `ProbabilityTheory.diagTripleGraph`. -/
lemma diagTripleGraph_def :
    diagTripleGraph = SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)} := rfl

/-- Adjacency characterization of `ProbabilityTheory.diagTripleGraph`. -/
@[simp, grind =]
lemma diagTripleGraph_adj {u v : Fin 3} :
    diagTripleGraph.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  rw [diagTripleGraph_def, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  fin_cases u <;> fin_cases v <;> simp

/-- Vertex `0` is isolated in `diagTripleGraph`, so its open neighborhood is empty. -/
@[simp]
lemma neighborSet_diagTripleGraph_zero : diagTripleGraph.neighborSet 0 = ∅ := by
  ext v; simp [SimpleGraph.mem_neighborSet]

/-- `diagTripleGraph` is a nontrivial simple graph on `Fin 3`: it is neither `⊥` nor `⊤`. -/
lemma diagTripleGraph_ne_bot_and_ne_top :
    diagTripleGraph ≠ ⊥ ∧ diagTripleGraph ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadj : diagTripleGraph.Adj 1 2 := by simp
    rw [h] at hadj; exact hadj
  · have hnadj : ¬ diagTripleGraph.Adj 0 1 := by simp
    rw [h] at hnadj; exact hnadj (by decide)

/-- On `diagTripleGraph` (single edge `{1, 2}`, isolated vertex `0`), the non-positive diagonal
distribution `diagTripleDist` satisfies the pairwise Markov property. -/
theorem isPairwiseMarkov_diagTripleDist :
    IsPairwiseMarkov diagTripleGraph (configCondIndep isProbDist_diagTripleDist) := by
  have hsemi := isSemiGraphoid_configCondIndep isProbDist_diagTripleDist
  have hs01 : (Set.univ : Set (Fin 3)) \ {0, 1} = {2} := by ext i; fin_cases i <;> simp
  have hs02 : (Set.univ : Set (Fin 3)) \ {0, 2} = {1} := by ext i; fin_cases i <;> simp
  have hs10 : (Set.univ : Set (Fin 3)) \ {1, 0} = {2} := by ext i; fin_cases i <;> simp
  have hs20 : (Set.univ : Set (Fin 3)) \ {2, 0} = {1} := by ext i; fin_cases i <;> simp
  intro u v hne hnadj
  fin_cases u <;> fin_cases v <;> dsimp only at hne hnadj ⊢
  · exact (hne rfl).elim
  · change configCondIndep isProbDist_diagTripleDist {0} {1} (Set.univ \ {0, 1})
    rw [hs01]; exact configCondIndep_diagTripleDist_zero_one
  · change configCondIndep isProbDist_diagTripleDist {0} {2} (Set.univ \ {0, 2})
    rw [hs02]; exact configCondIndep_diagTripleDist_zero_two
  · change configCondIndep isProbDist_diagTripleDist {1} {0} (Set.univ \ {1, 0})
    rw [hs10]; exact hsemi.symm configCondIndep_diagTripleDist_zero_one
  · exact (hne rfl).elim
  · exact (hnadj (by simp)).elim
  · change configCondIndep isProbDist_diagTripleDist {2} {0} (Set.univ \ {2, 0})
    rw [hs20]; exact hsemi.symm configCondIndep_diagTripleDist_zero_two
  · exact (hnadj (by simp)).elim
  · exact (hne rfl).elim

/-- On `diagTripleGraph`, the non-positive diagonal distribution `diagTripleDist` violates the
local Markov property at isolated vertex `0`. -/
theorem not_isLocalMarkov_diagTripleDist :
    ¬ IsLocalMarkov diagTripleGraph (configCondIndep isProbDist_diagTripleDist) := by
  intro hLM; have h0 := hLM 0
  have hrem : (Set.univ : Set (Fin 3)) \ ({0} ∪ diagTripleGraph.neighborSet 0) = {1, 2} := by
    rw [neighborSet_diagTripleGraph_zero, Set.union_empty]; ext i; fin_cases i <;> simp
  rw [hrem, neighborSet_diagTripleGraph_zero] at h0
  exact not_configCondIndep_diagTripleDist_zero_one_two h0

/-- On `diagTripleGraph`, `diagTripleDist` violates the global Markov property, demonstrating that
strict positivity (the graphoid intersection axiom) is indispensable in the Pearl–Paz theorem. -/
theorem not_isGlobalMarkov_diagTripleDist :
    ¬ IsGlobalMarkov diagTripleGraph (configCondIndep isProbDist_diagTripleDist) :=
  fun hGM ↦ not_isLocalMarkov_diagTripleDist hGM.isLocalMarkov

private lemma cylinderMarginal_uniform_fin_three (S : Set (Fin 3)) [DecidablePred (· ∈ S)]
    (x : Fin 3 → Bool) :
    cylinderMarginal (noisyXorTripleDist 0) S x =
      (if (0 : Fin 3) ∈ S then 1 else 2) * (if (1 : Fin 3) ∈ S then 1 else 2) *
        (if (2 : Fin 3) ∈ S then 1 else 2) / 8 := by
  rw [cylinderMarginal_fin_three_set]
  simp only [Fintype.sum_bool, noisyXorTripleDist_apply, zero_mul, add_zero]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;>
    cases x 0 <;> cases x 1 <;> cases x 2 <;> simp [h0, h1, h2] <;> norm_num

/-- The strictly positive uniform three-bit distribution `noisyXorTripleDist 0` satisfies the
global Markov property with respect to any simple graph `G` on `Fin 3`. -/
theorem isGlobalMarkov_noisyXorTripleDist_zero (G : SimpleGraph (Fin 3)) :
    IsGlobalMarkov G (configCondIndep (isProbDist_noisyXorTripleDist (ε := 0) (by norm_num))) := by
  set hp := isProbDist_noisyXorTripleDist (ε := 0) (by norm_num)
  rw [isGlobalMarkov_configCondIndep_iff_isPairwiseMarkov_of_pos G hp
    (noisyXorTripleDist_pos (by norm_num))]
  intro u v hne _
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint hp (Set.disjoint_singleton.mpr hne)]; intro x
  classical
  simp only [cylinderMarginal_uniform_fin_three, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, true_and]
  fin_cases u <;> fin_cases v <;> simp_all <;> norm_num

/-- For any nonzero parity perturbation `0 < |ε| < 1`, the strictly positive noisy XOR law
`noisyXorTripleDist ε` violates `IsPairwiseMarkov diagTripleGraph`. -/
theorem not_isPairwiseMarkov_noisyXorTripleDist {ε : ℝ} (hε : |ε| < 1) (hne : ε ≠ 0) :
    ¬ IsPairwiseMarkov diagTripleGraph
      (configCondIndep (isProbDist_noisyXorTripleDist hε.le)) := by
  intro hPM
  have h01 : configCondIndep (isProbDist_noisyXorTripleDist hε.le) {0} {1}
      (Set.univ \ {0, 1}) := hPM (by decide) (by simp)
  have hset : (Set.univ : Set (Fin 3)) \ {0, 1} = {2} := by ext i; fin_cases i <;> simp
  rw [hset, configCondIndep_iff_cylinderMarginal_of_disjoint _ (by simp)] at h01
  have hval := h01 (fun _ ↦ false)
  classical
  simp only [cylinderMarginal_fin_three_set, Fintype.sum_bool, Set.mem_union,
    Set.mem_singleton_iff, noisyXorTripleDist_apply, boolParitySign_apply,
    finThreeBoolEquiv_apply] at hval
  norm_num at hval; apply hne; linarith

/-- Non-vacuity and strict separation witnesses on the nontrivial carrier `Fin 3` over the
nontrivial simple graph `diagTripleGraph` (`diagTripleGraph ≠ ⊥` and `diagTripleGraph ≠ ⊤`) via
genuine probability distributions on `Fin 3 → Bool`. -/
theorem exists_nontrivial_markov_witnesses :
    ∃ G : SimpleGraph (Fin 3), G ≠ ⊥ ∧ G ≠ ⊤ ∧
      (∃ (p : (Fin 3 → Bool) → ℝ) (hp : IsProbDist p),
        (∀ x, 0 < p x) ∧ IsGlobalMarkov G (configCondIndep hp) ∧
          IsLocalMarkov G (configCondIndep hp) ∧ IsPairwiseMarkov G (configCondIndep hp)) ∧
      (∃ (p : (Fin 3 → Bool) → ℝ) (hp : IsProbDist p),
        IsPairwiseMarkov G (configCondIndep hp) ∧ ¬ IsLocalMarkov G (configCondIndep hp) ∧
          ¬ IsGlobalMarkov G (configCondIndep hp)) ∧
      (∃ (p : (Fin 3 → Bool) → ℝ) (hp : IsProbDist p),
        (∀ x, 0 < p x) ∧ ¬ IsPairwiseMarkov G (configCondIndep hp) ∧
          ¬ IsLocalMarkov G (configCondIndep hp) ∧ ¬ IsGlobalMarkov G (configCondIndep hp)) := by
  obtain ⟨hne_bot, hne_top⟩ := diagTripleGraph_ne_bot_and_ne_top
  let hp₀ := isProbDist_noisyXorTripleDist (ε := 0) (by norm_num)
  have hGM₀ := isGlobalMarkov_noisyXorTripleDist_zero diagTripleGraph
  let hp₁ := isProbDist_noisyXorTripleDist (ε := 1 / 2) (by norm_num)
  have hnPM₁ := not_isPairwiseMarkov_noisyXorTripleDist (ε := 1 / 2) (by norm_num) (by norm_num)
  have hsemi₁ := isSemiGraphoid_configCondIndep hp₁
  exact ⟨diagTripleGraph, hne_bot, hne_top,
    ⟨noisyXorTripleDist 0, hp₀, noisyXorTripleDist_pos (by norm_num), hGM₀, hGM₀.isLocalMarkov,
      hGM₀.isPairwiseMarkov (isSemiGraphoid_configCondIndep hp₀)⟩,
    ⟨diagTripleDist, isProbDist_diagTripleDist, isPairwiseMarkov_diagTripleDist,
      not_isLocalMarkov_diagTripleDist, not_isGlobalMarkov_diagTripleDist⟩,
    ⟨noisyXorTripleDist (1 / 2), hp₁, noisyXorTripleDist_pos (by norm_num), hnPM₁,
      fun hLM ↦ hnPM₁ (hLM.isPairwiseMarkov hsemi₁),
      fun hGM ↦ hnPM₁ (hGM.isPairwiseMarkov hsemi₁)⟩⟩

end SharpnessAndWitnesses

end ProbabilityTheory
