module

public import PaperLib.Combinatorics.Digraph.ForestRefinement

/-!
# Equality-Convexity Coincidence of Minimal Entering Forest Algebras

This module establishes the coincidence of generated subset algebras, atoms, labeled and unlabeled
atoms, and atom-induced subdigraphs across adjacent component counts when a weighted digraph
satisfies the discrete equality-convexity condition `WeightedDigraph.IsEqConvexAt W k`
(`φ^{k-1} - φ^k = φ^k - φ^{k+1}`):

1. **Subset-algebra and atom coincidence**:
   - `WeightedDigraph.forestAlgebra_eq_succ_of_isEqConvexAt`:
     `Digraph.forestAlgebra (W.minKInForests k) = Digraph.forestAlgebra (W.minKInForests (k + 1))`
     whenever `(W.minKInForests k).Nonempty` and `W.IsEqConvexAt k`.
   - `WeightedDigraph.forestAtoms_eq_succ_of_isEqConvexAt`: coincidence of the atom partitions
     `Digraph.forestAtoms` at `k` and `k + 1`.
   - `WeightedDigraph.labeledForestAtoms_eq_succ_of_isEqConvexAt` and
     `WeightedDigraph.unlabeledForestAtoms_eq_succ_of_isEqConvexAt`: coincidence of both labeled
     and unlabeled atom families at `k` and `k + 1`.
2. **Atom-induced forest realization**:
   - `WeightedDigraph.induce_mem_of_pred_of_isEqConvexAt`: for every atom `E` at level `k` and
     every `F ∈ W.minKInForests (k - 1)`, some `G ∈ W.minKInForests k` agrees with `F` on `E`.
   - `WeightedDigraph.induce_mem_of_succ_of_isEqConvexAt`: for every atom `E` at level `k` and
     every `H ∈ W.minKInForests (k + 1)`, some `G ∈ W.minKInForests k` agrees with `H` on `E`.

## Main declarations

- `WeightedDigraph.forestAlgebra_eq_succ_of_isEqConvexAt`
- `WeightedDigraph.forestAtoms_eq_succ_of_isEqConvexAt`
- `WeightedDigraph.labeledForestAtoms_eq_succ_of_isEqConvexAt`
- `WeightedDigraph.unlabeledForestAtoms_eq_succ_of_isEqConvexAt`
- `WeightedDigraph.induce_mem_of_pred_of_isEqConvexAt`
- `WeightedDigraph.induce_mem_of_succ_of_isEqConvexAt`

## References

* Vasily Buslov, *When a forest, narrowed to an atom of subset algebra, turns out to be a tree*,
  arXiv:2501.19068 (2025) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace WeightedDigraph

variable {V : Type*}

private lemma sameMembership_forestGenerators_iff [Finite V] {F : Set (Digraph V)}
    (hF : ∀ G ∈ F, G.IsInForest) {u₁ u₂ : V} :
    SetAlgebra.sameMembership (Digraph.forestGenerators F) u₁ u₂ ↔
      ∀ G ∈ F, G.inForestRoot u₁ = G.inForestRoot u₂ := by
  rw [SetAlgebra.sameMembership_def]
  constructor
  · intro hsame G hGF
    have hG := hF G hGF
    let r := G.inForestRoot u₁
    have hr : r ∈ G.inForestRoots := Digraph.mem_inForestRoots_iff.mpr (hG.inForestRoot_isSink u₁)
    have hgen : G.inSubtreeVerts r ∈ Digraph.forestGenerators F :=
      Digraph.mem_forestGenerators_iff.mpr ⟨G, hGF, r, hr, rfl⟩
    have hu₂ : u₂ ∈ G.inSubtreeVerts r :=
      (hsame _ hgen).mp (Digraph.mem_inSubtreeVerts_iff.mpr (hG.reflTransGen_inForestRoot u₁))
    exact ((hG.mem_inSubtreeVerts_iff_inForestRoot_eq hr u₂).mp hu₂).symm
  · intro hall S hS
    obtain ⟨G, hGF, r, hr, rfl⟩ := Digraph.mem_forestGenerators_iff.mp hS
    have hG := hF G hGF
    rw [hG.mem_inSubtreeVerts_iff_inForestRoot_eq hr u₁,
      hG.mem_inSubtreeVerts_iff_inForestRoot_eq hr u₂, hall G hGF]

private lemma setAlgebraAtoms_eq_of_setAlgebra_eq {B₁ B₂ : Set (Set V)}
    (halg : SetAlgebra.setAlgebra B₁ = SetAlgebra.setAlgebra B₂) :
    SetAlgebra.setAlgebraAtoms B₁ = SetAlgebra.setAlgebraAtoms B₂ := by
  have hatom : ∀ u : V, SetAlgebra.atomThrough B₁ u = SetAlgebra.atomThrough B₂ u := by
    intro u
    have h1 : SetAlgebra.atomThrough B₁ u ∈ SetAlgebra.setAlgebra B₂ :=
      halg ▸ SetAlgebra.setAlgebraAtoms_subset_setAlgebra
        (SetAlgebra.atomThrough_mem_setAlgebraAtoms B₁ u)
    have h2 : SetAlgebra.atomThrough B₂ u ∈ SetAlgebra.setAlgebra B₁ :=
      halg.symm ▸ SetAlgebra.setAlgebraAtoms_subset_setAlgebra
        (SetAlgebra.atomThrough_mem_setAlgebraAtoms B₂ u)
    exact Set.Subset.antisymm
      (SetAlgebra.atomThrough_subset_of_mem h2 (SetAlgebra.self_mem_atomThrough B₂ u))
      (SetAlgebra.atomThrough_subset_of_mem h1 (SetAlgebra.self_mem_atomThrough B₁ u))
  ext E
  simp only [SetAlgebra.mem_setAlgebraAtoms_iff, hatom]

private lemma two_le_of_isEqConvexAt [Finite V] [Nonempty V] {W : WeightedDigraph V} {k : ℕ}
    (hk : (W.minKInForests k).Nonempty) (heq : W.IsEqConvexAt k) : 2 ≤ k := by
  obtain ⟨⟨F, hF⟩, _⟩ := W.nonempty_pred_and_succ_of_isEqConvexAt hk heq
  by_contra hlt
  have hk0 : k - 1 = 0 := by omega
  rw [hk0, W.minKInForests_zero_eq_empty] at hF
  exact hF

/-- Under equality convexity at `k`, swapping outgoing arcs on any `H`-component disjoint from
`F.inForestRoots` between `F ∈ W.minKInForests (k - 1)` and `H ∈ W.minKInForests (k + 1)` produces
two minimal `k`-component entering forests. -/
private lemma arcReplace_component_mem_minKInForests_of_isEqConvexAt [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (heq : W.IsEqConvexAt k)
    (hk : (W.minKInForests k).Nonempty) {F H : Digraph V}
    (hF : F ∈ W.minKInForests (k - 1)) (hH : H ∈ W.minKInForests (k + 1))
    {s : V} (hs : s ∈ H.inForestRoots)
    (hdisj : Disjoint (H.inSubtreeVerts s) F.inForestRoots) :
    H.arcReplace F (H.inSubtreeVerts s) ∈ W.minKInForests k ∧
      F.arcReplace H (H.inSubtreeVerts s) ∈ W.minKInForests k := by
  have _ : Nonempty V := ⟨s⟩
  have hk2 : 2 ≤ k := two_le_of_isEqConvexAt hk heq
  have hH_in : H.IsInForest := W.isInForest_of_mem_minKInForests hH
  have hF_in : F.IsInForest := W.isInForest_of_mem_minKInForests hF
  have hF_le : F ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hF).1).1
  have hH_le : H ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hH).1).1
  let D := H.inSubtreeVerts s
  obtain ⟨hP_in, hQ_in⟩ := hH_in.arcReplace_of_component hF_in hs
  obtain ⟨hHcnt_D, hFcnt_D⟩ := roots_inter_component_of_disjoint hH_in hs hdisj
  change (H.inForestRoots ∩ D).ncard = 1 at hHcnt_D
  change (F.inForestRoots ∩ D).ncard = 0 at hFcnt_D
  have hHcnt : H.inForestRootCount = k + 1 := W.inForestRootCount_of_mem_minKInForests hH
  have hFcnt : F.inForestRootCount = k - 1 := W.inForestRootCount_of_mem_minKInForests hF
  have hPcnt : (H.arcReplace F D).inForestRootCount = k := by
    have h := Digraph.inForestRootCount_arcReplace_add_inter H F D
    omega
  have hQcnt : (F.arcReplace H D).inForestRootCount = k := by
    have h := Digraph.inForestRootCount_arcReplace_add_inter F H D
    omega
  have hPk : H.arcReplace F D ∈ W.graph.kInForests k :=
    Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hH_le hF_le D, hP_in, hPcnt⟩
  have hQk : F.arcReplace H D ∈ W.graph.kInForests k :=
    Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hF_le hH_le D, hQ_in, hQcnt⟩
  obtain ⟨G₀, hG₀⟩ := hk
  have hG₀' := W.mem_minKInForests_iff.mp hG₀
  have hG₀P : W.totalWeight G₀ ≤ W.totalWeight (H.arcReplace F D) := by
    have hle := W.minForestWeight_le_of_mem hPk
    rwa [← hG₀'.2, EReal.coe_le_coe_iff] at hle
  have hG₀Q : W.totalWeight G₀ ≤ W.totalWeight (F.arcReplace H D) := by
    have hle := W.minForestWeight_le_of_mem hQk
    rwa [← hG₀'.2, EReal.coe_le_coe_iff] at hle
  have hsum := W.totalWeight_arcReplace_add H F D
  have hconv := W.weight_add_eq_two_mul_of_isEqConvexAt heq hF hG₀ hH
  exact ⟨W.mem_minKInForests_of_le hPk hG₀ (by linarith),
    W.mem_minKInForests_of_le hQk hG₀ (by linarith)⟩

private lemma inForestRoots_arcReplace_component_of_disjoint [Finite V] {F H : Digraph V}
    (hH : H.IsInForest) {s : V} (hs : s ∈ H.inForestRoots)
    (hdisj : Disjoint (H.inSubtreeVerts s) F.inForestRoots) :
    (H.arcReplace F (H.inSubtreeVerts s)).inForestRoots = H.inForestRoots \ {s} := by
  rw [Digraph.arcReplace_inForestRoots]
  ext r
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨hrD, hrF⟩ | ⟨hrD, hrH⟩)
    · exact (Set.disjoint_left.mp hdisj hrD hrF).elim
    · exact ⟨hrH, fun hrs ↦ hrD (hrs ▸ Digraph.self_mem_inSubtreeVerts H s)⟩
  · rintro ⟨hrH, hrs⟩
    refine .inr ⟨fun hrD ↦ hrs ?_, hrH⟩
    have heq := (hH.mem_inSubtreeVerts_iff_inForestRoot_eq hs r).mp hrD
    rwa [hH.inForestRoot_of_isSink (Digraph.mem_inForestRoots_iff.mp hrH)] at heq

private lemma reflTransGen_arcReplace_of_not_mem {F G : Digraph V} {D : Set V} {x r : V}
    (hxr : ReflTransGen F.Adj x r) (hout : ∀ a, ReflTransGen F.Adj a r → a ∉ D) :
    ReflTransGen (F.arcReplace G D).Adj x r := by
  induction hxr using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbr ih =>
    exact .head ((Digraph.arcReplace_adj_of_not_mem (hout a (.head hab hbr)) b).mpr hab) ih

private lemma reflTransGen_arcReplace_of_mem {F G : Digraph V} {D : Set V} {x r : V}
    (hxr : ReflTransGen G.Adj x r) (hin : ∀ a, ReflTransGen G.Adj a r → a ∈ D) :
    ReflTransGen (F.arcReplace G D).Adj x r := by
  induction hxr using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbr ih =>
    exact .head ((Digraph.arcReplace_adj_of_mem (hin a (.head hab hbr)) b).mpr hab) ih

private lemma inForestRoot_arcReplace_component_of_not_mem [Finite V] {F H : Digraph V}
    (hH : H.IsInForest) (hF : F.IsInForest) {s : V} (hs : s ∈ H.inForestRoots)
    (hdisj : Disjoint (H.inSubtreeVerts s) F.inForestRoots)
    {x : V} (hx : x ∉ H.inSubtreeVerts s) :
    (H.arcReplace F (H.inSubtreeVerts s)).inForestRoot x = H.inForestRoot x := by
  let D := H.inSubtreeVerts s
  obtain ⟨hP_in, _⟩ := hH.arcReplace_of_component hF hs
  let r := H.inForestRoot x
  have hrH : r ∈ H.inForestRoots := Digraph.mem_inForestRoots_iff.mpr (hH.inForestRoot_isSink x)
  have hrs : r ≠ s := fun heq ↦
    hx ((hH.mem_inSubtreeVerts_iff_inForestRoot_eq hs x).mpr heq)
  have hrP : (H.arcReplace F D).IsSink r := by
    rw [← Digraph.mem_inForestRoots_iff,
      inForestRoots_arcReplace_component_of_disjoint hH hs hdisj]
    exact ⟨hrH, hrs⟩
  refine hP_in.inForestRoot_eq_of_isSink_of_reflTransGen hrP ?_
  refine reflTransGen_arcReplace_of_not_mem (hH.reflTransGen_inForestRoot x) fun a har haD ↦ ?_
  have har_root : H.inForestRoot a = r :=
    hH.inForestRoot_eq_of_isSink_of_reflTransGen (Digraph.mem_inForestRoots_iff.mp hrH) har
  have has_root : H.inForestRoot a = s :=
    (hH.mem_inSubtreeVerts_iff_inForestRoot_eq hs a).mp haD
  exact hrs (har_root.symm.trans has_root)

private lemma adj_eq_outside_two_components_of_min_hammingDist [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hk2 : 2 ≤ k) {F H : Digraph V}
    (hF : F ∈ W.minKInForests (k - 1)) (hH : H ∈ W.minKInForests (k + 1))
    (hminF : ∀ F' ∈ W.minKInForests (k - 1), H.hammingDist F ≤ H.hammingDist F')
    {s₁ s₂ : V} (hs₁ : s₁ ∈ H.inForestRoots) (hs₂ : s₂ ∈ H.inForestRoots) (hne : s₁ ≠ s₂)
    (hdisj₁ : Disjoint (H.inSubtreeVerts s₁) F.inForestRoots)
    (hdisj₂ : Disjoint (H.inSubtreeVerts s₂) F.inForestRoots) :
    ∀ u, u ∉ H.inSubtreeVerts s₁ ∪ H.inSubtreeVerts s₂ → H.Adj u = F.Adj u := by
  have hH_in : H.IsInForest := W.isInForest_of_mem_minKInForests hH
  have hF_in : F.IsInForest := W.isInForest_of_mem_minKInForests hF
  let D := H.inSubtreeVerts s₁ ∪ H.inSubtreeVerts s₂
  have hin : H.reverse.extBoundary D = ∅ := by
    ext y
    simp only [Digraph.mem_extBoundary_iff, Digraph.outImage_reverse, Digraph.mem_inImage_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨x, hx₁ | hx₂, hyx⟩ hyD
    · exact hyD (Or.inl (Digraph.mem_inSubtreeVerts_of_adj hyx hx₁))
    · exact hyD (Or.inr (Digraph.mem_inSubtreeVerts_of_adj hyx hx₂))
  have hout : H.extBoundary D = ∅ := by
    ext y
    simp only [Digraph.mem_extBoundary_iff, Digraph.mem_outImage_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨x, hx₁ | hx₂, hxy⟩ hyD
    · exact hyD (Or.inl (hH_in.mem_inSubtreeVerts_of_root_of_adj hs₁ hxy hx₁))
    · exact hyD (Or.inr (hH_in.mem_inSubtreeVerts_of_root_of_adj hs₂ hxy hx₂))
  have hH_inter : H.inForestRoots ∩ D = {s₁, s₂} := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hrH, hr₁ | hr₂⟩
      · exact .inl ((hH_in.inForestRoot_of_isSink (Digraph.mem_inForestRoots_iff.mp hrH)).symm.trans
          ((hH_in.mem_inSubtreeVerts_iff_inForestRoot_eq hs₁ r).mp hr₁))
      · exact .inr ((hH_in.inForestRoot_of_isSink (Digraph.mem_inForestRoots_iff.mp hrH)).symm.trans
          ((hH_in.mem_inSubtreeVerts_iff_inForestRoot_eq hs₂ r).mp hr₂))
    · rintro (hr | hr) <;> subst hr
      · exact ⟨hs₁, Or.inl (Digraph.self_mem_inSubtreeVerts H r)⟩
      · exact ⟨hs₂, Or.inr (Digraph.self_mem_inSubtreeVerts H r)⟩
  have hF_inter : F.inForestRoots ∩ D = ∅ := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hrF (hr₁ | hr₂)
    · exact Set.disjoint_left.mp hdisj₁ hr₁ hrF
    · exact Set.disjoint_left.mp hdisj₂ hr₂ hrF
  have hroots : (H.inForestRoots ∩ D).ncard = (F.inForestRoots ∩ D).ncard + 2 := by
    rw [hH_inter, hF_inter, Set.ncard_pair hne, Set.ncard_empty]
  have hF'_min : H.arcReplace F D ∈ W.minKInForests (k - 1) :=
    (W.arcReplace_mem_minKInForests_of_add (by omega) hH hF
      (hH_in.arcReplace_of_inBoundary_eq_empty hF_in hin)
      (hF_in.arcReplace_of_outBoundary_eq_empty hH_in hout) hroots).1
  intro u huD
  by_contra hneq
  have hlt : H.hammingDist (H.arcReplace F D) < H.hammingDist F := by
    refine Digraph.hammingDist_lt_of_eq_on (fun v hv ↦ ?_)
      (Digraph.adj_arcReplace_eq_of_not_mem huD).symm hneq
    by_cases hvD : v ∈ D
    · rwa [Digraph.adj_arcReplace_eq_of_mem hvD] at hv
    · exact ((Digraph.adj_arcReplace_eq_of_not_mem hvD ▸ hv) rfl).elim
  exact absurd (hminF (H.arcReplace F D) hF'_min) (not_le_of_gt hlt)

private lemma mem_components_symm_of_sameMembership [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (heq : W.IsEqConvexAt k) (hk : (W.minKInForests k).Nonempty)
    {u₁ u₂ : V} (hsame_k : ∀ G ∈ W.minKInForests k, G.inForestRoot u₁ = G.inForestRoot u₂)
    {F H : Digraph V} (hF : F ∈ W.minKInForests (k - 1)) (hH : H ∈ W.minKInForests (k + 1))
    (hHF_ne : H.inForestRoot u₁ ≠ H.inForestRoot u₂)
    {s₁ s₂ : V} (hs₁ : s₁ ∈ H.inForestRoots) (hs₂ : s₂ ∈ H.inForestRoots) (hne : s₁ ≠ s₂)
    (hdisj₁ : Disjoint (H.inSubtreeVerts s₁) F.inForestRoots)
    (hdisj₂ : Disjoint (H.inSubtreeVerts s₂) F.inForestRoots) :
    (u₁ ∈ H.inSubtreeVerts s₁ ∧ u₂ ∈ H.inSubtreeVerts s₂) ∨
      (u₁ ∈ H.inSubtreeVerts s₂ ∧ u₂ ∈ H.inSubtreeVerts s₁) := by
  have hH_in : H.IsInForest := W.isInForest_of_mem_minKInForests hH
  have hF_in : F.IsInForest := W.isInForest_of_mem_minKInForests hF
  have hor : ∀ {s}, s ∈ H.inForestRoots → Disjoint (H.inSubtreeVerts s) F.inForestRoots →
      u₁ ∈ H.inSubtreeVerts s ∨ u₂ ∈ H.inSubtreeVerts s := by
    intro s hs hdisj
    by_contra hnot
    push Not at hnot
    have hP := (arcReplace_component_mem_minKInForests_of_isEqConvexAt heq hk hF hH hs hdisj).1
    have h1 := inForestRoot_arcReplace_component_of_not_mem hH_in hF_in hs hdisj hnot.1
    have h2 := inForestRoot_arcReplace_component_of_not_mem hH_in hF_in hs hdisj hnot.2
    exact hHF_ne (h1.symm.trans ((hsame_k _ hP).trans h2))
  have hdisj12 : Disjoint (H.inSubtreeVerts s₁) (H.inSubtreeVerts s₂) :=
    hH_in.pairwiseDisjoint_inSubtreeVerts hs₁ hs₂ hne
  rcases hor hs₁ hdisj₁ with hu₁D₁ | hu₂D₁
  · exact .inl ⟨hu₁D₁, (hor hs₂ hdisj₂).resolve_left (Set.disjoint_left.mp hdisj12 hu₁D₁)⟩
  · exact .inr ⟨(hor hs₂ hdisj₂).resolve_right (Set.disjoint_left.mp hdisj12 hu₂D₁), hu₂D₁⟩

private lemma not_exit_arc_from_second_component [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (heq : W.IsEqConvexAt k)
    (hk : (W.minKInForests k).Nonempty) {u₁ u₂ : V}
    (hsame_k : ∀ G ∈ W.minKInForests k, G.inForestRoot u₁ = G.inForestRoot u₂)
    {F H : Digraph V} (hF : F ∈ W.minKInForests (k - 1)) (hH : H ∈ W.minKInForests (k + 1))
    (hmin : ∀ H' ∈ W.minKInForests (k + 1), ∀ F' ∈ W.minKInForests (k - 1),
      H'.inForestRoot u₁ ≠ H'.inForestRoot u₂ → H.hammingDist F ≤ H'.hammingDist F')
    {s₁ s₂ : V} (hs₁ : s₁ ∈ H.inForestRoots) (hs₂ : s₂ ∈ H.inForestRoots) (hne : s₁ ≠ s₂)
    (hdisj₂ : Disjoint (H.inSubtreeVerts s₂) F.inForestRoots)
    (hu₁ : u₁ ∈ H.inSubtreeVerts s₁) (hu₂ : u₂ ∈ H.inSubtreeVerts s₂)
    (hHF_outside : ∀ u, u ∉ H.inSubtreeVerts s₁ ∪ H.inSubtreeVerts s₂ → H.Adj u = F.Adj u)
    {z w : V} (hz : z ∈ H.inSubtreeVerts s₂)
    (hw : w ∉ H.inSubtreeVerts s₁ ∪ H.inSubtreeVerts s₂) (hzw : F.Adj z w) : False := by
  have hH_in : H.IsInForest := W.isInForest_of_mem_minKInForests hH
  have hF_in : F.IsInForest := W.isInForest_of_mem_minKInForests hF
  let D₁ := H.inSubtreeVerts s₁
  let D₂ := H.inSubtreeVerts s₂
  have hdisj12 : Disjoint D₁ D₂ := hH_in.pairwiseDisjoint_inSubtreeVerts hs₁ hs₂ hne
  let P₂ := H.arcReplace F D₂
  have hP₂_min : P₂ ∈ W.minKInForests k :=
    (arcReplace_component_mem_minKInForests_of_isEqConvexAt heq hk hF hH hs₂ hdisj₂).1
  have hP₂_in : P₂.IsInForest := W.isInForest_of_mem_minKInForests hP₂_min
  have hP₂_roots : P₂.inForestRoots = H.inForestRoots \ {s₂} :=
    inForestRoots_arcReplace_component_of_disjoint hH_in hs₂ hdisj₂
  have hP₂_D₁ : ∀ x ∈ D₁, P₂.inForestRoot x = s₁ := fun x hxD₁ ↦ by
    rw [inForestRoot_arcReplace_component_of_not_mem hH_in hF_in hs₂ hdisj₂
      (Set.disjoint_left.mp hdisj12 hxD₁)]
    exact (hH_in.mem_inSubtreeVerts_iff_inForestRoot_eq hs₁ x).mp hxD₁
  let rw := H.inForestRoot w
  have hrwH : rw ∈ H.inForestRoots :=
    Digraph.mem_inForestRoots_iff.mpr (hH_in.inForestRoot_isSink w)
  have hrw_ne_s₁ : rw ≠ s₁ := fun h ↦
    hw (Or.inl ((hH_in.mem_inSubtreeVerts_iff_inForestRoot_eq hs₁ w).mpr h))
  have hrw_ne_s₂ : rw ≠ s₂ := fun h ↦
    hw (Or.inr ((hH_in.mem_inSubtreeVerts_iff_inForestRoot_eq hs₂ w).mpr h))
  have hrwP₂ : rw ∈ P₂.inForestRoots := hP₂_roots ▸ ⟨hrwH, hrw_ne_s₂⟩
  have hwP₂_root : P₂.inForestRoot w = rw :=
    inForestRoot_arcReplace_component_of_not_mem hH_in hF_in hs₂ hdisj₂ fun hw₂ ↦ hw (Or.inr hw₂)
  let C := P₂.inSubtreeVerts rw
  have hzC : z ∈ C := (hP₂_in.mem_inSubtreeVerts_iff_inForestRoot_eq hrwP₂ z).mpr
    ((hP₂_in.inForestRoot_of_adj ((Digraph.arcReplace_adj_of_mem hz w).mpr hzw)).trans hwP₂_root)
  have hdisj_D₁_C : Disjoint D₁ C := Set.disjoint_left.mpr fun x hxD₁ hxC ↦
    hrw_ne_s₁ (((hP₂_in.mem_inSubtreeVerts_iff_inForestRoot_eq hrwP₂ x).mp hxC).symm.trans
      (hP₂_D₁ x hxD₁))
  have hP₂_inter_C : P₂.inForestRoots ∩ C = {rw} := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hrP₂, hrC⟩ ↦
      (hP₂_in.inForestRoot_of_isSink (Digraph.mem_inForestRoots_iff.mp hrP₂)).symm.trans
        ((hP₂_in.mem_inSubtreeVerts_iff_inForestRoot_eq hrwP₂ r).mp hrC),
      fun hr ↦ hr ▸ ⟨hrwP₂, Digraph.self_mem_inSubtreeVerts P₂ rw⟩⟩
  obtain ⟨hQ_swap, hG_star_in⟩ := hP₂_in.arcReplace_of_component hH_in hrwP₂
  let G_star := H.arcReplace P₂ C
  change G_star.IsInForest at hG_star_in
  have hs₁_Gstar : G_star.IsSink s₁ := by
    rw [← Digraph.mem_inForestRoots_iff, Digraph.arcReplace_inForestRoots]
    exact .inr ⟨Set.disjoint_left.mp hdisj_D₁_C (Digraph.self_mem_inSubtreeVerts H s₁), hs₁⟩
  have hGstar_u₁ : G_star.inForestRoot u₁ = s₁ :=
    hG_star_in.inForestRoot_eq_of_isSink_of_reflTransGen hs₁_Gstar
      (reflTransGen_arcReplace_of_not_mem (Digraph.mem_inSubtreeVerts_iff.mp hu₁)
        fun a has₁ ↦ Set.disjoint_left.mp hdisj_D₁_C (Digraph.mem_inSubtreeVerts_iff.mpr has₁))
  have hrw_Gstar : G_star.IsSink rw := by
    rw [← Digraph.mem_inForestRoots_iff, Digraph.arcReplace_inForestRoots]
    exact .inl ⟨Digraph.self_mem_inSubtreeVerts P₂ rw, hrwP₂⟩
  have hGstar_on_C : ∀ y ∈ C, G_star.inForestRoot y = rw := fun y hyC ↦
    hG_star_in.inForestRoot_eq_of_isSink_of_reflTransGen hrw_Gstar
      (reflTransGen_arcReplace_of_mem (Digraph.mem_inSubtreeVerts_iff.mp hyC)
        fun a hay ↦ Digraph.mem_inSubtreeVerts_iff.mpr hay)
  by_cases hs₂C : s₂ ∈ C
  · have hH_inter_C : H.inForestRoots ∩ C = {rw, s₂} := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hrH, hrC⟩ ↦ ?_, fun hr ↦ hr.elim
        (· ▸ ⟨hrwH, Digraph.self_mem_inSubtreeVerts P₂ rw⟩) (· ▸ ⟨hs₂, hs₂C⟩)⟩
      by_cases hrs₂ : r = s₂
      · exact .inr hrs₂
      · have hmem : r ∈ P₂.inForestRoots ∩ C := ⟨hP₂_roots ▸ ⟨hrH, hrs₂⟩, hrC⟩
        rw [hP₂_inter_C, Set.mem_singleton_iff] at hmem
        exact .inl hmem
    have hroots : (H.inForestRoots ∩ C).ncard = (P₂.inForestRoots ∩ C).ncard + 1 := by
      rw [hH_inter_C, hP₂_inter_C, Set.ncard_pair hrw_ne_s₂, Set.ncard_singleton]
    have hGstar_min : G_star ∈ W.minKInForests k :=
      (W.arcReplace_mem_minKInForests_of_add rfl hH hP₂_min hG_star_in hQ_swap hroots).1
    have hreach_s₂ : ∀ x, ReflTransGen H.Adj x s₂ → G_star.inForestRoot x = rw := by
      intro x hxs₂
      induction hxs₂ using ReflTransGen.head_induction_on with
      | refl => exact hGstar_on_C s₂ hs₂C
      | @head a b hab _ ih =>
        by_cases haC : a ∈ C
        · exact hGstar_on_C a haC
        · exact (hG_star_in.inForestRoot_of_adj
            ((Digraph.arcReplace_adj_of_not_mem haC b).mpr hab)).trans ih
    exact hrw_ne_s₁
      ((hreach_s₂ u₂ (Digraph.mem_inSubtreeVerts_iff.mp hu₂)).symm.trans
        ((hsame_k G_star hGstar_min).symm.trans hGstar_u₁))
  · have hH_inter_C : H.inForestRoots ∩ C = {rw} := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hrH, hrC⟩ ↦ ?_, fun hr ↦ hr ▸ ⟨hrwH, Digraph.self_mem_inSubtreeVerts P₂ rw⟩⟩
      have hmem : r ∈ P₂.inForestRoots ∩ C := ⟨hP₂_roots ▸ ⟨hrH, fun h ↦ hs₂C (h ▸ hrC)⟩, hrC⟩
      rwa [hP₂_inter_C, Set.mem_singleton_iff] at hmem
    have hroots : (H.inForestRoots ∩ C).ncard = (P₂.inForestRoots ∩ C).ncard := by
      rw [hH_inter_C, hP₂_inter_C]
    have hGstar_min : G_star ∈ W.minKInForests (k + 1) :=
      (W.arcReplace_mem_minKInForests_of_eq hH hP₂_min hG_star_in hQ_swap hroots).1
    have hs₂_Gstar : G_star.IsSink s₂ := by
      rw [← Digraph.mem_inForestRoots_iff, Digraph.arcReplace_inForestRoots]
      exact .inr ⟨hs₂C, hs₂⟩
    have hreach_s₂ :
        ∀ x, ReflTransGen H.Adj x s₂ →
          G_star.inForestRoot x = s₂ ∨ G_star.inForestRoot x = rw := by
      intro x hxs₂
      induction hxs₂ using ReflTransGen.head_induction_on with
      | refl => exact .inl (hG_star_in.inForestRoot_of_isSink hs₂_Gstar)
      | @head a b hab _ ih =>
        by_cases haC : a ∈ C
        · exact .inr (hGstar_on_C a haC)
        · rwa [hG_star_in.inForestRoot_of_adj
            ((Digraph.arcReplace_adj_of_not_mem haC b).mpr hab)]
    have hGstar_ne : G_star.inForestRoot u₁ ≠ G_star.inForestRoot u₂ := by
      rw [hGstar_u₁]
      exact (hreach_s₂ u₂ (Digraph.mem_inSubtreeVerts_iff.mp hu₂)).elim
        (· ▸ hne) (· ▸ hrw_ne_s₁.symm)
    have hP₂_eq_F_on_C : ∀ u ∈ C, P₂.Adj u = F.Adj u := fun u huC ↦ by
      by_cases huD₂ : u ∈ D₂
      · exact Digraph.adj_arcReplace_eq_of_mem huD₂
      · rw [Digraph.adj_arcReplace_eq_of_not_mem huD₂]
        exact hHF_outside u fun hu12 ↦
          hu12.elim (fun hu₁' ↦ Set.disjoint_left.mp hdisj_D₁_C hu₁' huC) huD₂
    have hz_neq : F.Adj z ≠ H.Adj z := fun heq_z ↦
      hw (Or.inr (hH_in.mem_inSubtreeVerts_of_root_of_adj hs₂ (heq_z ▸ hzw) hz))
    have hlt : G_star.hammingDist F < H.hammingDist F := by
      rw [Digraph.hammingDist_comm G_star F, Digraph.hammingDist_comm H F]
      refine Digraph.hammingDist_lt_of_eq_on (fun u hu ↦ ?_) ?_ hz_neq
      · by_cases huC : u ∈ C
        · rw [Digraph.adj_arcReplace_eq_of_mem huC, hP₂_eq_F_on_C u huC] at hu
          exact (hu rfl).elim
        · rwa [Digraph.adj_arcReplace_eq_of_not_mem huC] at hu
      · rw [Digraph.adj_arcReplace_eq_of_mem hzC, hP₂_eq_F_on_C z hzC]
    exact absurd (hmin G_star hGstar_min F hF hGstar_ne) (not_le_of_gt hlt)

/-- **Subset-algebra coincidence under equality convexity**: whenever
`(W.minKInForests k).Nonempty` and `W.IsEqConvexAt k` (`φ^{k-1} - φ^k = φ^k - φ^{k+1}`), the subset
algebras generated by minimal `k`-component and `(k + 1)`-component entering forests coincide. -/
theorem forestAlgebra_eq_succ_of_isEqConvexAt [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hk : (W.minKInForests k).Nonempty) (heq : W.IsEqConvexAt k) :
    Digraph.forestAlgebra (W.minKInForests k) =
      Digraph.forestAlgebra (W.minKInForests (k + 1)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · ext A
    simp only [Digraph.forestAlgebra_def, SetAlgebra.mem_setAlgebra_iff]
    exact ⟨fun _ u ↦ hV.elim u, fun _ u ↦ hV.elim u⟩
  obtain ⟨hk_pred, hk_succ⟩ := W.nonempty_pred_and_succ_of_isEqConvexAt hk heq
  have hk2 : 2 ≤ k := two_le_of_isEqConvexAt hk heq
  refine Set.Subset.antisymm (W.forestAlgebra_succ_le hk_succ) ?_
  intro A hA
  rw [Digraph.forestAlgebra_def, SetAlgebra.mem_setAlgebra_iff] at hA ⊢
  intro u₁ hu₁ u₂ hsame_k_gen
  refine hA u₁ hu₁ u₂ ?_
  rw [sameMembership_forestGenerators_iff fun G hG ↦ W.isInForest_of_mem_minKInForests hG]
    at hsame_k_gen ⊢
  intro H₀ hH₀
  by_contra hH₀_ne
  classical
  obtain ⟨F₀, hF₀⟩ := hk_pred
  have hex : ∃ n : ℕ, ∃ H ∈ W.minKInForests (k + 1), ∃ F ∈ W.minKInForests (k - 1),
      H.inForestRoot u₁ ≠ H.inForestRoot u₂ ∧ H.hammingDist F = n :=
    ⟨H₀.hammingDist F₀, H₀, hH₀, F₀, hF₀, hH₀_ne, rfl⟩
  obtain ⟨H, hH, F, hF, hHF_ne, hdist⟩ := Nat.find_spec hex
  have hmin : ∀ H' ∈ W.minKInForests (k + 1), ∀ F' ∈ W.minKInForests (k - 1),
      H'.inForestRoot u₁ ≠ H'.inForestRoot u₂ → H.hammingDist F ≤ H'.hammingDist F' := by
    intro H' hH' F' hF' hne'
    exact hdist ▸ Nat.find_min' hex ⟨H', hH', F', hF', hne', rfl⟩
  have hH_in : H.IsInForest := W.isInForest_of_mem_minKInForests hH
  have hF_in : F.IsInForest := W.isInForest_of_mem_minKInForests hF
  obtain ⟨s₁', hs₁', s₂', hs₂', hne', hdisj₁', hdisj₂'⟩ :=
    exists_two_disjoint_roots_of_add_two hH_in (by omega)
      (W.inForestRootCount_of_mem_minKInForests hF)
      (W.inForestRootCount_of_mem_minKInForests hH)
  obtain ⟨s₁, hs₁, s₂, hs₂, hne, hdisj₁, hdisj₂, hu₁D₁, hu₂D₂⟩ :
      ∃ s₁ ∈ H.inForestRoots, ∃ s₂ ∈ H.inForestRoots, s₁ ≠ s₂ ∧
        Disjoint (H.inSubtreeVerts s₁) F.inForestRoots ∧
        Disjoint (H.inSubtreeVerts s₂) F.inForestRoots ∧
        u₁ ∈ H.inSubtreeVerts s₁ ∧ u₂ ∈ H.inSubtreeVerts s₂ := by
    rcases mem_components_symm_of_sameMembership heq hk hsame_k_gen hF hH hHF_ne
        hs₁' hs₂' hne' hdisj₁' hdisj₂' with ⟨hu₁, hu₂⟩ | ⟨hu₁, hu₂⟩
    · exact ⟨s₁', hs₁', s₂', hs₂', hne', hdisj₁', hdisj₂', hu₁, hu₂⟩
    · exact ⟨s₂', hs₂', s₁', hs₁', hne'.symm, hdisj₂', hdisj₁', hu₁, hu₂⟩
  have hHF_outside := adj_eq_outside_two_components_of_min_hammingDist hk2 hF hH
    (fun F' hF' ↦ hmin H hH F' hF' hHF_ne) hs₁ hs₂ hne hdisj₁ hdisj₂
  have hrF_out : F.inForestRoot u₁ ∉ H.inSubtreeVerts s₁ ∪ H.inSubtreeVerts s₂ := by
    have hrF : F.inForestRoot u₁ ∈ F.inForestRoots :=
      Digraph.mem_inForestRoots_iff.mpr (hF_in.inForestRoot_isSink u₁)
    exact fun h ↦ h.elim (Set.disjoint_left.mp hdisj₁ · hrF) (Set.disjoint_left.mp hdisj₂ · hrF)
  obtain ⟨z, hz, w, hw, hzw⟩ :=
    Digraph.exists_exit_arc_of_mem_inSubtreeVerts (hF_in.reflTransGen_inForestRoot u₁)
      (Or.inl hu₁D₁) hrF_out
  rcases hz with hz₁ | hz₂
  · exact not_exit_arc_from_second_component heq hk
      (fun G hG ↦ (hsame_k_gen G hG).symm) hF hH
      (fun H' hH' F' hF' hne_symm ↦ hmin H' hH' F' hF' hne_symm.symm)
      hs₂ hs₁ hne.symm hdisj₁ hu₂D₂ hu₁D₁
      (fun u hu ↦ hHF_outside u (Set.union_comm _ _ ▸ hu))
      hz₁ (Set.union_comm _ _ ▸ hw) hzw
  · exact not_exit_arc_from_second_component heq hk hsame_k_gen hF hH hmin
      hs₁ hs₂ hne hdisj₂ hu₁D₁ hu₂D₂ hHF_outside hz₂ hw hzw

/-- **Atom coincidence under equality convexity**: whenever `(W.minKInForests k).Nonempty` and
`W.IsEqConvexAt k`, the atom families of the subset algebras at `k` and `k + 1` coincide. -/
theorem forestAtoms_eq_succ_of_isEqConvexAt [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hk : (W.minKInForests k).Nonempty) (heq : W.IsEqConvexAt k) :
    Digraph.forestAtoms (W.minKInForests k) =
      Digraph.forestAtoms (W.minKInForests (k + 1)) := by
  rw [Digraph.forestAtoms_def, Digraph.forestAtoms_def]
  refine setAlgebraAtoms_eq_of_setAlgebra_eq ?_
  rw [← Digraph.forestAlgebra_def, ← Digraph.forestAlgebra_def]
  exact W.forestAlgebra_eq_succ_of_isEqConvexAt hk heq

private lemma exists_free_root_disjoint_atom [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (heq : W.IsEqConvexAt k) (hk : (W.minKInForests k).Nonempty)
    {E : Set V} (hE : E ∈ Digraph.forestAtoms (W.minKInForests k))
    {F H : Digraph V} (hF : F ∈ W.minKInForests (k - 1)) (hH : H ∈ W.minKInForests (k + 1)) :
    ∃ s ∈ H.inForestRoots,
      Disjoint (H.inSubtreeVerts s) F.inForestRoots ∧ Disjoint E (H.inSubtreeVerts s) := by
  obtain ⟨e₀, _⟩ := Digraph.forestAtoms_nonempty hE
  have _ : Nonempty V := ⟨e₀⟩
  have hk2 : 2 ≤ k := two_le_of_isEqConvexAt hk heq
  have hH_in : H.IsInForest := W.isInForest_of_mem_minKInForests hH
  obtain ⟨s₁, hs₁, s₂, hs₂, hne, hdisj₁, hdisj₂⟩ :=
    exists_two_disjoint_roots_of_add_two hH_in (by omega)
      (W.inForestRootCount_of_mem_minKInForests hF)
      (W.inForestRootCount_of_mem_minKInForests hH)
  have hE_succ : E ∈ Digraph.forestAtoms (W.minKInForests (k + 1)) :=
    W.forestAtoms_eq_succ_of_isEqConvexAt hk heq ▸ hE
  obtain ⟨r, hrH, hEr⟩ := Digraph.forestAtom_subset_inSubtreeVerts hH hH_in hE_succ
  by_cases hrs₁ : r = s₁
  · exact ⟨s₂, hs₂, hdisj₂,
      Disjoint.mono_left hEr (hH_in.pairwiseDisjoint_inSubtreeVerts hrH hs₂ (hrs₁ ▸ hne))⟩
  · exact ⟨s₁, hs₁, hdisj₁,
      Disjoint.mono_left hEr (hH_in.pairwiseDisjoint_inSubtreeVerts hrH hs₁ hrs₁)⟩

/-- **Labeled-atom coincidence under equality convexity**: whenever `(W.minKInForests k).Nonempty`
and `W.IsEqConvexAt k`, the labeled atom families at `k` and `k + 1` coincide. -/
theorem labeledForestAtoms_eq_succ_of_isEqConvexAt [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hk : (W.minKInForests k).Nonempty) (heq : W.IsEqConvexAt k) :
    Digraph.labeledForestAtoms (W.minKInForests k) =
      Digraph.labeledForestAtoms (W.minKInForests (k + 1)) := by
  have hatoms := W.forestAtoms_eq_succ_of_isEqConvexAt hk heq
  ext E
  simp only [Digraph.mem_labeledForestAtoms_iff]
  constructor
  · rintro ⟨hE, hlab⟩
    rw [Digraph.isLabeledAtom_def] at hlab ⊢
    obtain ⟨G, hG, r, hrG, hrE⟩ := hlab
    obtain ⟨_, hk_succ⟩ := W.nonempty_pred_and_succ_of_isEqConvexAt hk heq
    obtain ⟨H, hH, _, _, _, hroots_sub, _⟩ := W.exists_minKInForest_refinement hG hk_succ
    exact ⟨hatoms ▸ hE, H, hH, r, hroots_sub hrG, hrE⟩
  · rintro ⟨hE, hlab⟩
    have hEk : E ∈ Digraph.forestAtoms (W.minKInForests k) := hatoms.symm ▸ hE
    obtain ⟨⟨F, hF⟩, _⟩ := W.nonempty_pred_and_succ_of_isEqConvexAt hk heq
    rw [Digraph.isLabeledAtom_def] at hlab ⊢
    obtain ⟨H, hH, r, hrH, hrE⟩ := hlab
    obtain ⟨s, hs, hdisj, hdisjE⟩ := exists_free_root_disjoint_atom heq hk hEk hF hH
    have hP := (arcReplace_component_mem_minKInForests_of_isEqConvexAt heq hk hF hH hs hdisj).1
    have hrs : r ≠ s := fun h ↦
      Set.disjoint_left.mp hdisjE hrE (h ▸ Digraph.self_mem_inSubtreeVerts H r)
    have hrP : r ∈ (H.arcReplace F (H.inSubtreeVerts s)).inForestRoots := by
      rw [inForestRoots_arcReplace_component_of_disjoint
        (W.isInForest_of_mem_minKInForests hH) hs hdisj]
      exact ⟨hrH, hrs⟩
    exact ⟨hEk, _, hP, r, hrP, hrE⟩

/-- **Unlabeled-atom coincidence under equality convexity**: whenever
`(W.minKInForests k).Nonempty` and `W.IsEqConvexAt k`, the unlabeled atom families at `k` and
`k + 1` coincide. -/
theorem unlabeledForestAtoms_eq_succ_of_isEqConvexAt [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hk : (W.minKInForests k).Nonempty) (heq : W.IsEqConvexAt k) :
    Digraph.unlabeledForestAtoms (W.minKInForests k) =
      Digraph.unlabeledForestAtoms (W.minKInForests (k + 1)) := by
  have hatoms := W.forestAtoms_eq_succ_of_isEqConvexAt hk heq
  have hlab := W.labeledForestAtoms_eq_succ_of_isEqConvexAt hk heq
  ext E
  have hlabE := Set.ext_iff.mp hlab E
  simp only [Digraph.mem_labeledForestAtoms_iff] at hlabE
  simp only [Digraph.mem_unlabeledForestAtoms_iff]
  rw [hatoms] at hlabE ⊢
  tauto

/-- **Induced realization from minimal `(k - 1)`-forests under equality convexity**: for every atom
`E` of `Digraph.forestAlgebra (W.minKInForests k)` and every `F ∈ W.minKInForests (k - 1)`, there
exists `G ∈ W.minKInForests k` whose induced subdigraph on `E` agrees with `F.induce E`. -/
theorem induce_mem_of_pred_of_isEqConvexAt [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (heq : W.IsEqConvexAt k) (hk : (W.minKInForests k).Nonempty)
    {E : Set V} (hE : E ∈ Digraph.forestAtoms (W.minKInForests k))
    {F : Digraph V} (hF : F ∈ W.minKInForests (k - 1)) :
    ∃ G ∈ W.minKInForests k, G.induce E = F.induce E := by
  obtain ⟨_, ⟨H, hH⟩⟩ := W.nonempty_pred_and_succ_of_isEqConvexAt hk heq
  obtain ⟨s, hs, hdisj, hdisjE⟩ := exists_free_root_disjoint_atom heq hk hE hF hH
  refine ⟨_, (arcReplace_component_mem_minKInForests_of_isEqConvexAt heq hk hF hH hs hdisj).2,
    Digraph.induce_eq_of_forall_mem fun u huE ↦ ?_⟩
  exact Digraph.adj_arcReplace_eq_of_not_mem (Set.disjoint_left.mp hdisjE huE)

/-- **Induced realization from minimal `(k + 1)`-forests under equality convexity**: for every atom
`E` of `Digraph.forestAlgebra (W.minKInForests k)` and every `H ∈ W.minKInForests (k + 1)`, there
exists `G ∈ W.minKInForests k` whose induced subdigraph on `E` agrees with `H.induce E`. -/
theorem induce_mem_of_succ_of_isEqConvexAt [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (heq : W.IsEqConvexAt k) (hk : (W.minKInForests k).Nonempty)
    {E : Set V} (hE : E ∈ Digraph.forestAtoms (W.minKInForests k))
    {H : Digraph V} (hH : H ∈ W.minKInForests (k + 1)) :
    ∃ G ∈ W.minKInForests k, G.induce E = H.induce E := by
  obtain ⟨⟨F, hF⟩, _⟩ := W.nonempty_pred_and_succ_of_isEqConvexAt hk heq
  obtain ⟨s, hs, hdisj, hdisjE⟩ := exists_free_root_disjoint_atom heq hk hE hF hH
  refine ⟨_, (arcReplace_component_mem_minKInForests_of_isEqConvexAt heq hk hF hH hs hdisj).1,
    Digraph.induce_eq_of_forall_mem fun u huE ↦ ?_⟩
  exact Digraph.adj_arcReplace_eq_of_not_mem (Set.disjoint_left.mp hdisjE huE)

end WeightedDigraph
