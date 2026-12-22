module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial.SubtreeActivity
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Bounded-Degree Generating Bounds for Induced Spanning Trees and Rooted Subtrees

This module establishes the bounded-degree generating-function bounds for rooted induced subtrees
of a finite simple graph that underlie cluster-expansion convergence for the chromatic polynomial,
proved under standard Lean axioms:

1. **Rooted-forest induction and general generating-sum majorant**: For any finite simple graph `G`
   whose vertex neighborhoods have cardinality at most `Δ : ℕ` (in particular when
   `G.maxDegree ≤ Δ`), any real parameters `B ≥ 1` and `x ≥ 0` satisfying `(1 + B * x) ^ Δ ≤ B`,
   any vertex subset `W ⊆ V`, and any root `u ∈ W`, the generating sum
   \[
     \sum_{S \subseteq W,\, u \in S} |\mathcal{T}(G[S])|\, x^{|S| - 1}
   \]
   is at most `B`. Separating the singleton subset `S = {u}` (which contributes `1`) bounds the
   nontrivial (`|S| ≥ 2`) tail by `B - 1`.
2. **Canonical exponential bound**: For `Δ ≥ 1` and `0 ≤ x ≤ 1 / (Real.exp 1 * Δ)`, specializing to
   `B = Real.exp 1` bounds the full generating sum by `Real.exp 1` and the nontrivial tail by
   `Real.exp 1 - 1`.
3. **Three-vertex identities on `Fin 3`**: For arbitrary `x : ℝ`, the rooted generating sum equals
   `1 + 2 * x + 3 * x ^ 2` (with nontrivial tail `2 * x + 3 * x ^ 2`) at vertex `0` of $K_3$, and
   equals `1 + 2 * x + x ^ 2` at the degree-`2` midpoint `1` of $P_3$.

## Main declarations

All public declarations live in `namespace PaperLib.SimpleGraph`:

- **Bounded-degree rooted subtree generating bounds**:
  `sum_card_spanningTreeEdgeFinset_induce_mul_pow_le`,
  `sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_of_maxDegree_le`,
  `sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le`,
  `sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le_of_maxDegree_le`.
- **Canonical exponential generating bounds**:
  `sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_exp`,
  `sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_exp_of_maxDegree_le`,
  `sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le_exp_sub_one`,
  `sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le_exp_sub_one_of_maxDegree_le`.
- **Three-vertex identities on `Fin 3`**:
  `sum_card_spanningTreeEdgeFinset_induce_top_fin_three`,
  `sum_card_spanningTreeEdgeFinset_induce_two_le_top_fin_three`,
  `sum_card_spanningTreeEdgeFinset_induce_pathGraph_three`.

## References

- A. D. Sokal, *Bounds on the complex zeros of (di)chromatic polynomials and Potts-model partition
  functions*, Combin. Probab. Comput. **10** (2001), 41–77, doi:10.1017/S0963548300004612.
- C. Borgs, *Absence of zeros for the chromatic polynomial on bounded degree graphs*,
  Combin. Probab. Comput. **15** (2006), 63–74, doi:10.1017/S0963548305006942.
- R. Fernández and A. Procacci, *Cluster expansion for abstract polymer models. New bounds from an
  old approach*, Comm. Math. Phys. **274** (2007), 123–140, doi:10.1007/s00220-007-0279-2.
- R. Fernández and A. Procacci, *Regions without complex zeros for chromatic polynomials on graphs
  with bounded degree*, Combin. Probab. Comput. **17** (2008), 225–238,
  doi:10.1017/S0963548307008632.
* Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei Yan, *The sharp threshold for rainbow stackings of
  random edge‐colourings*, arXiv:2606.31376 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Rooted-Forest Induction and Bounded-Degree Subtree Generating Bounds -/

section RootedForestBound

private lemma sum_powerset_pow_card {α : Type*} (s : Finset α) (y : ℝ) :
    ∑ t ∈ s.powerset, y ^ t.card = (1 + y) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
        rcases Finset.mem_image.mp ht₂ with ⟨u, _, rfl⟩
        exact ha (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a u))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have ha₁ : a ∉ u₁ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hu₁) h)
      have ha₂ : a ∉ u₂ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hu₂) h)
      have herase := congrArg (·.erase a) heq
      rwa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at herase
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsum_img : ∑ u ∈ s.powerset, y ^ (insert a u).card =
        y * ∑ u ∈ s.powerset, y ^ u.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hau : a ∉ u := fun h ↦ ha (Finset.mem_powerset.mp hu h)
      rw [Finset.card_insert_of_notMem hau, pow_succ']
    rw [hsum_img, ih, Finset.card_insert_of_notMem ha]
    ring

private noncomputable def rootedForestFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S R : Finset V) : Finset (Finset (Sym2 V)) := by
  classical
  exact {F ∈ G.edgeFinset.powerset |
    (∀ e ∈ F, ∀ v ∈ e, v ∈ S) ∧
    (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic ∧
    F.card + R.card = S.card ∧
    (R : Set V).Pairwise fun r₁ r₂ ↦ ¬ (fromEdgeSet (F : Set (Sym2 V))).Reachable r₁ r₂}

private lemma mem_rootedForestFinset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S R : Finset V} {F : Finset (Sym2 V)} :
    F ∈ rootedForestFinset G S R ↔
      (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (∀ e ∈ F, ∀ v ∈ e, v ∈ S) ∧
      (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic ∧
      F.card + R.card = S.card ∧
      (R : Set V).Pairwise fun r₁ r₂ ↦ ¬ (fromEdgeSet (F : Set (Sym2 V))).Reachable r₁ r₂ := by
  classical
  unfold rootedForestFinset
  have h : G.edgeFinset = G.edgeSet.toFinite.toFinset := by ext e; simp
  rw [h, Finset.mem_filter, Finset.mem_powerset, ← Finset.coe_subset, Set.Finite.coe_toFinset]

private lemma reachable_eq_of_notMem_support {V : Type*} {F : Finset (Sym2 V)} {S : Finset V}
    (hsupp : ∀ e ∈ F, ∀ v ∈ e, v ∈ S) {x y : V} (hx : x ∉ S)
    (hr : (fromEdgeSet (F : Set (Sym2 V))).Reachable x y) : x = y := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | @cons _ w _ hadj _ =>
    have hmem : s(x, w) ∈ F := ((fromEdgeSet_adj _).mp hadj).1
    exact absurd (hsupp s(x, w) hmem x (Sym2.mem_mk_left x w)) hx

private lemma isAcyclic_fromEdgeSet_of_card_le {V : Type*} [Fintype V] {F : Finset (Sym2 V)}
    (hle_card : spanningComponentCount F + F.card ≤ Fintype.card V) :
    (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic := by
  classical
  intro v c hc
  cases c with
  | nil => exact hc.not_nil Walk.Nil.nil
  | @cons v w _ hadj p =>
    have hmem : s(v, w) ∈ F := ((fromEdgeSet_adj _).mp hadj).1
    have hnot_mem : s(v, w) ∉ p.edges := (List.nodup_cons.mp hc.edges_nodup).1
    have hp_sub : ∀ e ∈ p.edges,
        e ∈ (fromEdgeSet ((F.erase s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))).edgeSet := by
      intro e he
      have he_edge := p.edges_subset_edgeSet he
      rw [edgeSet_fromEdgeSet] at he_edge ⊢
      exact ⟨Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun heq ↦ hnot_mem (heq ▸ he), he_edge.1⟩), he_edge.2⟩
    have hreach :
        (fromEdgeSet ((F.erase s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v w :=
      (p.transfer _ hp_sub).reachable.symm
    have hcomp : spanningComponentCount F = spanningComponentCount (F.erase s(v, w)) := by
      conv_lhs => rw [← Finset.insert_erase hmem]
      exact spanningComponentCount_insert_of_reachable (F.erase s(v, w)) hreach
    have hle := card_le_spanningComponentCount_add_card (F.erase s(v, w))
    have herase := Finset.card_erase_add_one hmem
    omega

private lemma card_rootedForestFinset_empty_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (rootedForestFinset G S ∅).card = if S = ∅ then 1 else 0 := by
  classical
  split_ifs with hS
  · subst hS
    have heq : rootedForestFinset G ∅ ∅ = {∅} := by
      ext F
      simp only [mem_rootedForestFinset, Finset.notMem_empty, imp_false, Finset.card_empty,
        add_zero, Finset.coe_empty, Set.pairwise_empty, and_true, Finset.mem_singleton]
      refine ⟨fun ⟨_, _, _, hcard⟩ ↦ Finset.card_eq_zero.mp hcard, fun hF ↦ ?_⟩
      subst hF; simp
    rw [heq]; rfl
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro F hF
    rw [mem_rootedForestFinset] at hF
    rcases hF with ⟨hFG, hsupp, hA, hcard, _⟩
    rw [Finset.card_empty, add_zero] at hcard
    obtain ⟨v₀, hv₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
    have hedge : (fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V)) := by
      ext e
      simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
      exact ⟨And.left, fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet (hFG he)⟩⟩
    have hcomp_eq := hA.ncard_edgeSet_add_card_connectedComponent
    rw [hedge, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hcomp_eq
    let H := fromEdgeSet (F : Set (Sym2 V))
    let π : V → H.ConnectedComponent := H.connectedComponentMk
    let U : Finset V := Finset.univ \ S
    have hinj : Set.InjOn π U := fun x hx y _ hxy ↦
      reachable_eq_of_notMem_support hsupp (Finset.mem_sdiff.mp hx).2
        (ConnectedComponent.eq.mp hxy)
    have hv₀_not : π v₀ ∉ U.image π := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
      have hxv₀ := reachable_eq_of_notMem_support hsupp (Finset.mem_sdiff.mp hx).2
        (ConnectedComponent.eq.mp heq)
      exact (Finset.mem_sdiff.mp hx).2 (hxv₀ ▸ hv₀)
    have hle_univ : (insert (π v₀) (U.image π)).card ≤
        Fintype.card (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent :=
      Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hv₀_not, Finset.card_image_of_injOn hinj] at hle_univ
    have hU_card : U.card + S.card = Fintype.card V := by
      simpa [U] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    omega

private lemma card_spanningTreeEdgeFinset_induce_le_rootedForestFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {S : Finset V} {u : V} (hu : u ∈ S) :
    (G.induce (S : Set V)).spanningTreeEdgeFinset.card ≤ (rootedForestFinset G S {u}).card := by
  classical
  let embS : Sym2 (S : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hinj : Set.InjOn (fun T : Finset (Sym2 (S : Set V)) ↦ T.map embS)
      (G.induce (S : Set V)).spanningTreeEdgeFinset :=
    fun _ _ _ _ h ↦ Finset.map_injective embS h
  rw [← Finset.card_image_of_injOn hinj]
  refine Finset.card_le_card fun F hF ↦ ?_
  rcases Finset.mem_image.mp hF with ⟨T, hT, rfl⟩
  have hTcard : T.card + 1 = S.card := by
    simpa [Fintype.card_coe] using (mem_spanningTreeEdgeFinset.mp hT).2.2
  rw [mem_spanningTreeEdgeFinset_iff_isTree] at hT
  rcases hT with ⟨hTG, hTtree⟩
  have hFG : ((T.map embS : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with | _ a b =>
    have hab : (G.induce (S : Set V)).Adj a b := by
      simpa [mem_edgeSet] using hTG (Finset.mem_coe.mpr he₀)
    simpa [embS, mem_edgeSet] using hab
  have hsupp : ∀ e ∈ T.map embS, ∀ v ∈ e, v ∈ S := by
    intro e he v hv
    rcases Finset.mem_map.mp he with ⟨e₀, _, rfl⟩
    induction e₀ using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact a.property
    · exact b.property
  have hwalk_S : ∀ {w v : S}, (fromEdgeSet (T : Set (Sym2 (S : Set V)))).Walk w v →
      (fromEdgeSet ((T.map embS : Finset (Sym2 V)) : Set (Sym2 V))).Reachable w.val v.val := by
    intro w v p
    induction p with
    | nil => exact .rfl
    | @cons a b c hadj _ ih =>
      rcases (fromEdgeSet_adj _).mp hadj with ⟨habT, hab_ne⟩
      have hab_map : s(a.val, b.val) ∈ T.map embS :=
        Finset.mem_map.mpr ⟨s(a, b), Finset.mem_coe.mp habT, rfl⟩
      have hadj' :
          (fromEdgeSet ((T.map embS : Finset (Sym2 V)) : Set (Sym2 V))).Adj a.val b.val :=
        (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr hab_map, fun h ↦ hab_ne (Subtype.ext h)⟩
      exact hadj'.reachable.trans ih
  have hreach_S : ∀ v : S,
      (fromEdgeSet ((T.map embS : Finset (Sym2 V)) : Set (Sym2 V))).Reachable u v.val :=
    fun v ↦ let ⟨p⟩ := hTtree.connected ⟨u, hu⟩ v; hwalk_S p
  have hcomp_le : spanningComponentCount (T.map embS) + (T.map embS).card ≤ Fintype.card V := by
    let H := fromEdgeSet ((T.map embS : Finset (Sym2 V)) : Set (Sym2 V))
    let π : V → H.ConnectedComponent := H.connectedComponentMk
    let U : Finset V := Finset.univ \ S
    have hsurj : (Finset.univ : Finset H.ConnectedComponent) ⊆ insert (π u) (U.image π) := by
      intro c _
      obtain ⟨v, rfl⟩ := c.exists_rep
      by_cases hv : v ∈ S
      · exact Finset.mem_insert.mpr (Or.inl (ConnectedComponent.eq.mpr (hreach_S ⟨v, hv⟩).symm))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩))
    have hc1 : spanningComponentCount (T.map embS) ≤ (insert (π u) (U.image π)).card := by
      rw [spanningComponentCount_eq_card]
      exact Finset.card_le_card hsurj
    have hc2 : (insert (π u) (U.image π)).card ≤ 1 + U.card := by
      calc (insert (π u) (U.image π)).card
          ≤ 1 + (U.image π).card := by
            have := Finset.card_insert_le (π u) (U.image π); omega
        _ ≤ 1 + U.card := Nat.add_le_add_left Finset.card_image_le 1
    have hU_card : U.card + S.card = Fintype.card V := by
      simpa [U] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_map]
    omega
  rw [mem_rootedForestFinset]
  refine ⟨hFG, hsupp, isAcyclic_fromEdgeSet_of_card_le hcomp_le, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_singleton, hTcard]
  · simp [Set.pairwise_singleton]

private lemma sym2_mk_left_injective {V : Type*} (u : V) :
    Function.Injective (fun v : V ↦ s(u, v)) := by
  intro v₁ v₂ h
  rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma notMem_support_walk_of_forall_notMem {V : Type*} {F' : Finset (Sym2 V)} {u : V}
    (hno_u : ∀ e ∈ F', u ∉ e) {a b : V} (ha : a ≠ u)
    (w : (fromEdgeSet (F' : Set (Sym2 V))).Walk a b) : u ∉ w.support := by
  induction w with
  | nil => simp [ha.symm]
  | @cons a c b hadj _ ih =>
    rw [Walk.support_cons, List.mem_cons]
    rintro (rfl | huw)
    · exact ha rfl
    · have hac : s(a, c) ∈ F' := Finset.mem_coe.mp ((fromEdgeSet_adj _).mp hadj).1
      have hcu : c ≠ u := fun h ↦ hno_u s(a, c) hac (h ▸ Sym2.mem_mk_right a c)
      exact ih hcu huw

private lemma card_rootedForestFinset_insert_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {W R S' : Finset V} {u : V}
    (huR : u ∈ R) (huS' : u ∉ S') (hS'W : S' ⊆ W.erase u) :
    (rootedForestFinset G (insert u S') R).card ≤
      ∑ K ∈ ((G.neighborSet u).toFinite.toFinset.filter (· ∈ W \ R)).powerset with K ⊆ S',
        (rootedForestFinset G S' (R.erase u ∪ K)).card := by
  classical
  let N := (G.neighborSet u).toFinite.toFinset.filter (· ∈ W \ R)
  let R' := R.erase u
  let K_of : Finset (Sym2 V) → Finset V := fun F ↦ S'.filter (fun v ↦ s(u, v) ∈ F)
  let F'_of : Finset (Sym2 V) → Finset (Sym2 V) := fun F ↦ F.filter (fun e ↦ u ∉ e)
  have hdecomp : ∀ {F : Finset (Sym2 V)}, F ∈ rootedForestFinset G (insert u S') R →
      F = F'_of F ∪ (K_of F).image (fun v ↦ s(u, v)) := by
    intro F hF
    rcases mem_rootedForestFinset.mp hF with ⟨hFG, hsupp, _, _, _⟩
    ext e
    simp only [F'_of, K_of, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    refine ⟨fun heF ↦ ?_, fun h ↦ ?_⟩
    · by_cases hue : u ∈ e
      · right
        induction e using Sym2.ind with | _ a b =>
        have hab_adj : G.Adj a b := by simpa [mem_edgeSet] using hFG (Finset.mem_coe.mpr heF)
        have hab_ne : a ≠ b := hab_adj.ne
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · have hbS : b ∈ insert u S' := hsupp s(u, b) heF b (Sym2.mem_mk_right u b)
          have hbS' : b ∈ S' := Finset.mem_of_mem_insert_of_ne hbS hab_ne.symm
          exact ⟨b, ⟨hbS', heF⟩, rfl⟩
        · have haS : a ∈ insert u S' := hsupp s(a, u) heF a (Sym2.mem_mk_left a u)
          have haS' : a ∈ S' := Finset.mem_of_mem_insert_of_ne haS hab_ne
          exact ⟨a, ⟨haS', by rwa [Sym2.eq_swap]⟩, Sym2.eq_swap⟩
      · exact Or.inl ⟨heF, hue⟩
    · rcases h with ⟨heF, _⟩ | ⟨v, ⟨_, hvF⟩, rfl⟩
      · exact heF
      · exact hvF
  have hinj : Set.InjOn (fun F ↦ (⟨K_of F, F'_of F⟩ : (K : Finset V) × Finset (Sym2 V)))
      (rootedForestFinset G (insert u S') R) := by
    intro F₁ hF₁ F₂ hF₂ heq
    have hK : K_of F₁ = K_of F₂ := congrArg Sigma.fst heq
    have hF' : F'_of F₁ = F'_of F₂ := by simpa using congrArg Sigma.snd heq
    rw [hdecomp hF₁, hdecomp hF₂, hK, hF']
  rw [← Finset.card_sigma, ← Finset.card_image_of_injOn hinj]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Finset.mem_image.mp hp with ⟨F, hF, rfl⟩
  have hF_full := hF
  rcases mem_rootedForestFinset.mp hF with ⟨hFG, hsupp, hA, hcard, hpair⟩
  have hKS' : K_of F ⊆ S' := Finset.filter_subset _ _
  have hKN : K_of F ⊆ N := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvS', hvF⟩
    have hvW_er : v ∈ W.erase u := hS'W hvS'
    have hvu : v ≠ u := (Finset.mem_erase.mp hvW_er).1
    have hvW : v ∈ W := (Finset.mem_erase.mp hvW_er).2
    have hadj_G : G.Adj u v := by simpa [mem_edgeSet] using hFG (Finset.mem_coe.mpr hvF)
    have hv_notR : v ∉ R := fun hvR ↦ by
      have hadj_F : (fromEdgeSet (F : Set (Sym2 V))).Adj u v :=
        (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr hvF, hvu.symm⟩
      exact hpair huR hvR hvu.symm hadj_F.reachable
    exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hadj_G,
      Finset.mem_sdiff.mpr ⟨hvW, hv_notR⟩⟩
  refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKN, hKS'⟩, ?_⟩
  change F'_of F ∈ rootedForestFinset G S' (R' ∪ K_of F)
  rw [mem_rootedForestFinset]
  have hF'_sub : F'_of F ⊆ F := Finset.filter_subset _ _
  have hle_graph : fromEdgeSet ((F'_of F : Finset (Sym2 V)) : Set (Sym2 V)) ≤
      fromEdgeSet (F : Set (Sym2 V)) :=
    fromEdgeSet_mono (Finset.coe_subset.mpr hF'_sub)
  refine ⟨(Finset.coe_subset.mpr hF'_sub).trans hFG, ?_, hA.anti hle_graph, ?_, ?_⟩
  · intro e he v hv
    rcases Finset.mem_filter.mp he with ⟨heF, hue⟩
    have hv_ins : v ∈ insert u S' := hsupp e heF v hv
    exact Finset.mem_of_mem_insert_of_ne hv_ins (fun hvu ↦ hue (hvu ▸ hv))
  · have hdisj_F : Disjoint (F'_of F) ((K_of F).image (fun v ↦ s(u, v))) :=
      Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        rcases Finset.mem_image.mp he₂ with ⟨v, _, rfl⟩
        exact (Finset.mem_filter.mp he₁).2 (Sym2.mem_mk_left u v)
    have hF_card : F.card = (F'_of F).card + (K_of F).card := by
      conv_lhs => rw [hdecomp hF_full]
      rw [Finset.card_union_of_disjoint hdisj_F,
        Finset.card_image_of_injective _ (sym2_mk_left_injective u)]
    have hdisj_RK : Disjoint R' (K_of F) :=
      Finset.disjoint_left.mpr fun v hvR' hvK ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hKN hvK)).2).2 (Finset.mem_erase.mp hvR').2
    have hRK_card : (R' ∪ K_of F).card = R'.card + (K_of F).card :=
      Finset.card_union_of_disjoint hdisj_RK
    have hR_card : R'.card + 1 = R.card := Finset.card_erase_add_one huR
    have hS_card : (insert u S').card = S'.card + 1 := Finset.card_insert_of_notMem huS'
    omega
  · intro x hx y hy hxy hr
    rw [Finset.mem_coe, Finset.mem_union] at hx hy
    obtain ⟨p₀⟩ := hr
    let P₀ := p₀.toPath
    have hsub_edges : ∀ e ∈ P₀.val.edges,
        e ∈ (fromEdgeSet (F : Set (Sym2 V))).edgeSet := fun e he ↦ by
      have he' := P₀.val.edges_subset_edgeSet he
      rw [edgeSet_fromEdgeSet] at he' ⊢
      exact ⟨Finset.mem_coe.mpr (hF'_sub (Finset.mem_coe.mp he'.1)), he'.2⟩
    let q := P₀.val.transfer (fromEdgeSet (F : Set (Sym2 V))) hsub_edges
    have hq_path : q.IsPath := P₀.property.transfer hsub_edges
    have hx_ne_u : x ≠ u := by
      rcases hx with hxR' | hxK
      · exact (Finset.mem_erase.mp hxR').1
      · exact fun h ↦ huS' (h ▸ hKS' hxK)
    have hu_not_supp : u ∉ q.support := by
      rw [Walk.support_transfer]
      exact notMem_support_walk_of_forall_notMem (fun e he ↦ (Finset.mem_filter.mp he).2)
        hx_ne_u P₀.val
    rcases hx with hxR' | hxK <;> rcases hy with hyR' | hyK
    · exact hpair (Finset.mem_erase.mp hxR').2 (Finset.mem_erase.mp hyR').2 hxy q.reachable
    · have hy_ne_u : y ≠ u := fun h ↦ huS' (h ▸ hKS' hyK)
      have hadj_yu : (fromEdgeSet (F : Set (Sym2 V))).Adj y u :=
        (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr
          (by rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp hyK).2), hy_ne_u⟩
      exact hpair (Finset.mem_erase.mp hxR').2 huR (Finset.mem_erase.mp hxR').1
        (q.reachable.trans hadj_yu.reachable)
    · have hadj_ux : (fromEdgeSet (F : Set (Sym2 V))).Adj u x :=
        (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr (Finset.mem_filter.mp hxK).2, hx_ne_u.symm⟩
      exact hpair huR (Finset.mem_erase.mp hyR').2 (Finset.mem_erase.mp hyR').1.symm
        (hadj_ux.reachable.trans q.reachable)
    · have hy_ne_u : y ≠ u := fun h ↦ huS' (h ▸ hKS' hyK)
      have hadj_ux : (fromEdgeSet (F : Set (Sym2 V))).Adj u x :=
        (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr (Finset.mem_filter.mp hxK).2, hx_ne_u.symm⟩
      have hadj_uy : (fromEdgeSet (F : Set (Sym2 V))).Adj u y :=
        (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr (Finset.mem_filter.mp hyK).2, hy_ne_u.symm⟩
      let P₁ : (fromEdgeSet (F : Set (Sym2 V))).Path u y :=
        ⟨Walk.cons hadj_ux q, hq_path.cons hu_not_supp⟩
      let P₂ : (fromEdgeSet (F : Set (Sym2 V))).Path u y :=
        ⟨Walk.cons hadj_uy Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hy_ne_u.symm])⟩
      have hP_eq : P₁ = P₂ := (isAcyclic_iff_subsingleton_path.mp hA u y).elim P₁ P₂
      have hlen : q.length + 1 = 1 :=
        congrArg (fun P : (fromEdgeSet (F : Set (Sym2 V))).Path u y ↦ P.val.length) hP_eq
      exact hxy (Walk.eq_of_length_eq_zero (by omega : q.length = 0))

private lemma sum_rootedForestFinset_mul_pow_le_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {Δ : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).toFinite.toFinset.card ≤ Δ)
    {B x : ℝ} (hB : 1 ≤ B) (hx0 : 0 ≤ x) (hBx : (1 + B * x) ^ Δ ≤ B) :
    ∀ n : ℕ, ∀ (W R : Finset V), W.card ≤ n → R ⊆ W →
      ∑ S ∈ W.powerset with R ⊆ S,
        ((rootedForestFinset G S R).card : ℝ) * x ^ (S.card - R.card) ≤
          B ^ R.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W R hWn hRW
    by_cases hR : R = ∅
    · subst hR
      have hsum : (∑ S ∈ W.powerset with (∅ : Finset V) ⊆ S,
          ((rootedForestFinset G S ∅).card : ℝ) * x ^ (S.card - (∅ : Finset V).card)) = 1 := by
        rw [Finset.sum_eq_single ∅]
        · rw [card_rootedForestFinset_empty_right]; simp
        · intro S _ hS0
          rw [card_rootedForestFinset_empty_right, ite_eq_right_iff.mpr fun h ↦ absurd h hS0]
          simp
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset W, Finset.Subset.refl _⟩)
            hnot
      rw [hsum]; simp
    · obtain ⟨u, huR⟩ := Finset.ne_empty_iff_nonempty.mp hR
      have huW : u ∈ W := hRW huR
      let W' := W.erase u
      let R' := R.erase u
      let N := (G.neighborSet u).toFinite.toFinset.filter (· ∈ W \ R)
      have hW'_lt : W'.card < n := (Finset.card_erase_lt_of_mem huW).trans_le hWn
      have hR_card : R'.card + 1 = R.card := Finset.card_erase_add_one huR
      have hdom_eq : {S ∈ W.powerset | R ⊆ S} =
          ({S' ∈ W'.powerset | R' ⊆ S'}).image (insert u) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        refine ⟨fun ⟨hSW, hRS⟩ ↦ ⟨S.erase u, ⟨?_, ?_⟩, Finset.insert_erase (hRS huR)⟩, ?_⟩
        · exact Finset.erase_subset_erase u hSW
        · exact Finset.erase_subset_erase u hRS
        · rintro ⟨S', ⟨hS'W', hR'S'⟩, rfl⟩
          refine ⟨Finset.insert_subset_iff.mpr ⟨huW, hS'W'.trans (Finset.erase_subset u W)⟩, ?_⟩
          rw [← Finset.insert_erase huR]
          exact Finset.insert_subset_insert u hR'S'
      have hinj_ins : Set.InjOn (insert u)
          (({S' ∈ W'.powerset | R' ⊆ S'} : Finset (Finset V)) : Set (Finset V)) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have hu₁ : u ∉ S₁ := fun h ↦ (Finset.mem_erase.mp
          (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).1 h)).1 rfl
        have hu₂ : u ∉ S₂ := fun h ↦ (Finset.mem_erase.mp
          (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).1 h)).1 rfl
        have herase := congrArg (·.erase u) heq
        rwa [Finset.erase_insert hu₁, Finset.erase_insert hu₂] at herase
      have hstep1 : (∑ S ∈ W.powerset with R ⊆ S,
          ((rootedForestFinset G S R).card : ℝ) * x ^ (S.card - R.card)) ≤
          ∑ S' ∈ W'.powerset with R' ⊆ S',
            (∑ K ∈ N.powerset with K ⊆ S', ((rootedForestFinset G S' (R' ∪ K)).card : ℝ)) *
              x ^ (S'.card - R'.card) := by
        rw [hdom_eq, Finset.sum_image hinj_ins]
        refine Finset.sum_le_sum fun S' hS' ↦ ?_
        have hS'W' : S' ⊆ W' := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
        have huS' : u ∉ S' := fun h ↦ (Finset.mem_erase.mp (hS'W' h)).1 rfl
        have hcard_sub : (insert u S').card - R.card = S'.card - R'.card := by
          rw [Finset.card_insert_of_notMem huS']; omega
        rw [hcard_sub]
        have hcard_le : ((rootedForestFinset G (insert u S') R).card : ℝ) ≤
            ∑ K ∈ N.powerset with K ⊆ S', ((rootedForestFinset G S' (R' ∪ K)).card : ℝ) := by
          exact_mod_cast card_rootedForestFinset_insert_le G huR huS' hS'W'
        exact mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hx0 _)
      have hstep2 : (∑ S' ∈ W'.powerset with R' ⊆ S',
          (∑ K ∈ N.powerset with K ⊆ S', ((rootedForestFinset G S' (R' ∪ K)).card : ℝ)) *
            x ^ (S'.card - R'.card)) =
          ∑ K ∈ N.powerset, x ^ K.card *
            ∑ S' ∈ W'.powerset with R' ∪ K ⊆ S',
              ((rootedForestFinset G S' (R' ∪ K)).card : ℝ) *
                x ^ (S'.card - (R' ∪ K).card) := by
        simp_rw [Finset.sum_mul]
        trans ∑ S' ∈ W'.powerset with R' ⊆ S', ∑ K ∈ N.powerset,
          if K ⊆ S' then ((rootedForestFinset G S' (R' ∪ K)).card : ℝ) *
            x ^ (S'.card - R'.card) else 0
        · refine Finset.sum_congr rfl fun S' _ ↦ ?_
          rw [Finset.sum_filter]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K hKN ↦ ?_
          have hdisj_RK : Disjoint R' K := Finset.disjoint_left.mpr fun v hvR' hvK ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hKN hvK)).2).2
              (Finset.mem_erase.mp hvR').2
          have hRK_card : (R' ∪ K).card = R'.card + K.card :=
            Finset.card_union_of_disjoint hdisj_RK
          rw [← Finset.sum_filter, Finset.filter_filter, Finset.mul_sum]
          have hfilt_eq : {S' ∈ W'.powerset | R' ⊆ S' ∧ K ⊆ S'} =
              {S' ∈ W'.powerset | R' ∪ K ⊆ S'} := by
            ext S'; simp [Finset.union_subset_iff]
          rw [hfilt_eq]
          refine Finset.sum_congr rfl fun S' hS' ↦ ?_
          have hRKS' : R' ∪ K ⊆ S' := (Finset.mem_filter.mp hS').2
          have hRK_le : (R' ∪ K).card ≤ S'.card := Finset.card_le_card hRKS'
          have hexp : S'.card - R'.card = K.card + (S'.card - (R' ∪ K).card) := by omega
          rw [hexp, pow_add]
          ring
      have hstep3 : (∑ K ∈ N.powerset, x ^ K.card *
          ∑ S' ∈ W'.powerset with R' ∪ K ⊆ S',
            ((rootedForestFinset G S' (R' ∪ K)).card : ℝ) *
              x ^ (S'.card - (R' ∪ K).card)) ≤
          B ^ R'.card * (1 + B * x) ^ N.card := by
        calc (∑ K ∈ N.powerset, x ^ K.card *
              ∑ S' ∈ W'.powerset with R' ∪ K ⊆ S',
                ((rootedForestFinset G S' (R' ∪ K)).card : ℝ) *
                  x ^ (S'.card - (R' ∪ K).card))
            ≤ ∑ K ∈ N.powerset, x ^ K.card * B ^ (R' ∪ K).card := by
              refine Finset.sum_le_sum fun K hKN ↦ ?_
              have hKW' : K ⊆ W' := fun v hvK ↦ by
                have hvWR :=
                  (Finset.mem_filter.mp (Finset.mem_powerset.mp hKN hvK)).2
                rcases Finset.mem_sdiff.mp hvWR with ⟨hvW, hv_notR⟩
                exact Finset.mem_erase.mpr ⟨fun hvu ↦ hv_notR (hvu ▸ huR), hvW⟩
              have hR'K_W' : R' ∪ K ⊆ W' :=
                Finset.union_subset (Finset.erase_subset_erase u hRW) hKW'
              exact mul_le_mul_of_nonneg_left
                (ih W'.card hW'_lt W' (R' ∪ K) le_rfl hR'K_W') (pow_nonneg hx0 _)
          _ = B ^ R'.card * ∑ K ∈ N.powerset, (B * x) ^ K.card := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun K hKN ↦ ?_
              have hdisj_RK : Disjoint R' K := Finset.disjoint_left.mpr fun v hvR' hvK ↦
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hKN hvK)).2).2
                  (Finset.mem_erase.mp hvR').2
              rw [Finset.card_union_of_disjoint hdisj_RK, pow_add, mul_pow]
              ring
          _ = B ^ R'.card * (1 + B * x) ^ N.card := by
              rw [sum_powerset_pow_card]
      have hN_le : N.card ≤ Δ :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (hdeg u)
      have hB0 : 0 ≤ B := by linarith
      have h1_le : (1 : ℝ) ≤ 1 + B * x := by
        have hBx0 : 0 ≤ B * x := mul_nonneg hB0 hx0
        linarith
      have hNB : (1 + B * x) ^ N.card ≤ B :=
        (pow_le_pow_right₀ h1_le hN_le).trans hBx
      have hstep4 : B ^ R'.card * (1 + B * x) ^ N.card ≤ B ^ R.card := by
        calc B ^ R'.card * (1 + B * x) ^ N.card
            ≤ B ^ R'.card * B :=
              mul_le_mul_of_nonneg_left hNB (pow_nonneg hB0 _)
          _ = B ^ R.card := by rw [← pow_succ, hR_card]
      exact (hstep1.trans_eq hstep2).trans (hstep3.trans hstep4)

private lemma card_neighborSet_toFinset_le_of_maxDegree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ) (v : V) :
    (G.neighborSet v).toFinite.toFinset.card ≤ Δ := by
  have hnbhd : (G.neighborSet v).toFinite.toFinset = G.neighborFinset v := by ext w; simp
  rw [hnbhd, G.card_neighborFinset_eq_degree v]
  exact (G.degree_le_maxDegree v).trans hdeg

/-- **Bounded-degree rooted subtree generating bound**: For any finite simple graph `G` in which
every vertex neighborhood has cardinality at most `Δ : ℕ`, any vertex subset `W ⊆ V`, any root
vertex `u ∈ W`, and any real parameters `B ≥ 1` and `x ≥ 0` satisfying `(1 + B * x) ^ Δ ≤ B`, the
generating sum of induced spanning-tree counts `|𝒯(G[S])| * x ^ (|S| - 1)` over subsets `S ⊆ W`
containing `u` is at most `B`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_mul_pow_le {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) {Δ : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).toFinite.toFinset.card ≤ Δ)
    (W : Finset V) {u : V} (hu : u ∈ W) {B x : ℝ} (hB : 1 ≤ B) (hx0 : 0 ≤ x)
    (hBx : (1 + B * x) ^ Δ ≤ B) :
    ∑ S ∈ W.powerset with u ∈ S,
      ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) * x ^ (S.card - 1) ≤ B := by
  let _ := Fintype.ofFinite V
  have hfilt : {S ∈ W.powerset | u ∈ S} = {S ∈ W.powerset | ({u} : Finset V) ⊆ S} := by
    ext S; simp
  rw [hfilt]
  calc (∑ S ∈ W.powerset with ({u} : Finset V) ⊆ S,
        ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) * x ^ (S.card - 1))
      ≤ ∑ S ∈ W.powerset with ({u} : Finset V) ⊆ S,
          ((rootedForestFinset G S {u}).card : ℝ) *
            x ^ (S.card - ({u} : Finset V).card) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have huS : u ∈ S := Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hS).2
        rw [Finset.card_singleton]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_spanningTreeEdgeFinset_induce_le_rootedForestFinset G huS)
          (pow_nonneg hx0 _)
    _ ≤ B ^ ({u} : Finset V).card :=
        sum_rootedForestFinset_mul_pow_le_aux G hdeg hB hx0 hBx W.card W {u} le_rfl
          (Finset.singleton_subset_iff.mpr hu)
    _ = B := by simp

/-- Specialization of
`PaperLib.SimpleGraph.sum_card_spanningTreeEdgeFinset_induce_mul_pow_le` under
`G.maxDegree ≤ Δ`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_of_maxDegree_le {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : G.maxDegree ≤ Δ) (W : Finset V) {u : V} (hu : u ∈ W) {B x : ℝ} (hB : 1 ≤ B)
    (hx0 : 0 ≤ x) (hBx : (1 + B * x) ^ Δ ≤ B) :
    ∑ S ∈ W.powerset with u ∈ S,
      ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) * x ^ (S.card - 1) ≤ B :=
  sum_card_spanningTreeEdgeFinset_induce_mul_pow_le G
    (card_neighborSet_toFinset_le_of_maxDegree_le hdeg) W hu hB hx0 hBx

/-- **Nontrivial rooted subtree tail bound**: Under the hypotheses of
`PaperLib.SimpleGraph.sum_card_spanningTreeEdgeFinset_induce_mul_pow_le`, restricting the sum to
vertex subsets `S ⊆ W` with `u ∈ S` and `2 ≤ S.card` bounds the generating sum by `B - 1`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le {V : Type*} [Finite V]
    [DecidableEq V] (G : SimpleGraph V) {Δ : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).toFinite.toFinset.card ≤ Δ)
    (W : Finset V) {u : V} (hu : u ∈ W) {B x : ℝ} (hB : 1 ≤ B) (hx0 : 0 ≤ x)
    (hBx : (1 + B * x) ^ Δ ≤ B) :
    ∑ S ∈ W.powerset with u ∈ S ∧ 2 ≤ S.card,
      ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) * x ^ (S.card - 1) ≤ B - 1 := by
  have htot := sum_card_spanningTreeEdgeFinset_induce_mul_pow_le G hdeg W hu hB hx0 hBx
  have hu_mem : ({u} : Finset V) ∈ {S ∈ W.powerset | u ∈ S} :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu),
      Finset.mem_singleton_self u⟩
  have herase_eq : {S ∈ W.powerset | u ∈ S ∧ 2 ≤ S.card} =
      ({S ∈ W.powerset | u ∈ S}).erase {u} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨hSW, huS, h2⟩ ↦ ⟨?_, hSW, huS⟩, fun ⟨hne, hSW, huS⟩ ↦ ⟨hSW, huS, ?_⟩⟩
    · rintro rfl; simp at h2
    · by_contra hlt
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨u, huS⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      subst hw
      exact hne (by rw [Finset.mem_singleton.mp huS])
  have huniq : Unique (({u} : Finset V) : Set V) :=
    ⟨⟨⟨u, by simp⟩⟩, fun ⟨v, hv⟩ ↦ Subtype.ext (by simpa using hv)⟩
  rw [← Finset.add_sum_erase _ _ hu_mem, ← herase_eq] at htot
  rw [card_spanningTreeEdgeFinset_of_unique, Finset.card_singleton] at htot
  norm_num at htot
  linarith

/-- Specialization of
`PaperLib.SimpleGraph.sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le` under
`G.maxDegree ≤ Δ`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le_of_maxDegree_le {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : G.maxDegree ≤ Δ) (W : Finset V) {u : V} (hu : u ∈ W) {B x : ℝ} (hB : 1 ≤ B)
    (hx0 : 0 ≤ x) (hBx : (1 + B * x) ^ Δ ≤ B) :
    ∑ S ∈ W.powerset with u ∈ S ∧ 2 ≤ S.card,
      ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) * x ^ (S.card - 1) ≤ B - 1 :=
  sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le G
    (card_neighborSet_toFinset_le_of_maxDegree_le hdeg) W hu hB hx0 hBx

private lemma one_add_exp_mul_pow_le_exp {Δ : ℕ} (hΔ : 1 ≤ Δ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / (Real.exp 1 * (Δ : ℝ))) :
    (1 + Real.exp 1 * x) ^ Δ ≤ Real.exp 1 := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hmul : (Δ : ℝ) * (Real.exp 1 * x) ≤ 1 := by
    calc (Δ : ℝ) * (Real.exp 1 * x)
        ≤ (Δ : ℝ) * (Real.exp 1 * (1 / (Real.exp 1 * (Δ : ℝ)))) := by gcongr
      _ = 1 := by field_simp
  calc (1 + Real.exp 1 * x) ^ Δ
      ≤ (Real.exp (Real.exp 1 * x)) ^ Δ :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (Real.exp 1 * x)]) Δ
    _ = Real.exp ((Δ : ℝ) * (Real.exp 1 * x)) := (Real.exp_natCast_mul Δ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hmul

/-- **Canonical exponential rooted subtree generating bound**: For `Δ ≥ 1`, any neighborhood-bounded
finite simple graph `G`, `W ⊆ V`, `u ∈ W`, and `0 ≤ x ≤ 1 / (Real.exp 1 * Δ)`, the rooted
spanning-tree generating sum is at most `Real.exp 1`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_exp {V : Type*} [Finite V]
    [DecidableEq V] (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (G.neighborSet v).toFinite.toFinset.card ≤ Δ)
    (W : Finset V) {u : V} (hu : u ∈ W) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / (Real.exp 1 * (Δ : ℝ))) :
    ∑ S ∈ W.powerset with u ∈ S,
      ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) * x ^ (S.card - 1) ≤
        Real.exp 1 :=
  sum_card_spanningTreeEdgeFinset_induce_mul_pow_le G hdeg W hu (Real.one_le_exp zero_le_one)
    hx0 (one_add_exp_mul_pow_le_exp hΔ hx0 hx)

/-- Specialization of
`PaperLib.SimpleGraph.sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_exp` under
`G.maxDegree ≤ Δ`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_exp_of_maxDegree_le {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : G.maxDegree ≤ Δ) (W : Finset V) {u : V} (hu : u ∈ W) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / (Real.exp 1 * (Δ : ℝ))) :
    ∑ S ∈ W.powerset with u ∈ S,
      ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) * x ^ (S.card - 1) ≤
        Real.exp 1 :=
  sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_of_maxDegree_le G hdeg W hu
    (Real.one_le_exp zero_le_one) hx0 (one_add_exp_mul_pow_le_exp hΔ hx0 hx)

/-- **Canonical exponential nontrivial tail bound**: Under the hypotheses of
`PaperLib.SimpleGraph.sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_exp`, restricting to
`2 ≤ S.card` bounds the generating sum by `Real.exp 1 - 1`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le_exp_sub_one {V : Type*}
    [Finite V] [DecidableEq V] (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (G.neighborSet v).toFinite.toFinset.card ≤ Δ)
    (W : Finset V) {u : V} (hu : u ∈ W) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / (Real.exp 1 * (Δ : ℝ))) :
    ∑ S ∈ W.powerset with u ∈ S ∧ 2 ≤ S.card,
      ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) * x ^ (S.card - 1) ≤
        Real.exp 1 - 1 :=
  sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le G hdeg W hu
    (Real.one_le_exp zero_le_one) hx0 (one_add_exp_mul_pow_le_exp hΔ hx0 hx)

/-- Specialization of
`PaperLib.SimpleGraph.sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le_exp_sub_one`
under `G.maxDegree ≤ Δ`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le_exp_sub_one_of_maxDegree_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : G.maxDegree ≤ Δ) (W : Finset V) {u : V} (hu : u ∈ W) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / (Real.exp 1 * (Δ : ℝ))) :
    ∑ S ∈ W.powerset with u ∈ S ∧ 2 ≤ S.card,
      ((G.induce (S : Set V)).spanningTreeEdgeFinset.card : ℝ) * x ^ (S.card - 1) ≤
        Real.exp 1 - 1 :=
  sum_card_spanningTreeEdgeFinset_induce_two_le_mul_pow_le_of_maxDegree_le G hdeg W hu
    (Real.one_le_exp zero_le_one) hx0 (one_add_exp_mul_pow_le_exp hΔ hx0 hx)

end RootedForestBound

/-! ### 2. Three-Vertex Identities on `Fin 3` and Non-Vacuity Examples -/

section Witnesses

private lemma card_spanningTreeEdgeFinset_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).spanningTreeEdgeFinset.card = 1 := by
  have heq : (⊤ : SimpleGraph (Fin 2)).spanningTreeEdgeFinset =
      (⊤ : SimpleGraph (Fin 2)).edgeFinset.powersetCard 1 := by
    ext T
    rw [spanningTreeEdgeFinset_eq_filter, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_powersetCard, Fintype.card_fin]
    refine ⟨fun ⟨hTG, _, hcard⟩ ↦ ⟨hTG, by omega⟩, fun ⟨hTG, hcard⟩ ↦ ⟨hTG, ?_, by omega⟩⟩
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp
      ((⊤ : SimpleGraph (Fin 2)).not_isDiag_of_mem_edgeFinset
        (hTG (Finset.mem_singleton_self _)))
    have hnr :
        ¬ (fromEdgeSet ((∅ : Finset (Sym2 (Fin 2))) : Set (Sym2 (Fin 2)))).Reachable a b := by
      rintro ⟨p⟩
      cases p with
      | nil => exact hab rfl
      | cons h _ => simp at h
    have hc := spanningComponentCount_insert_of_not_reachable (∅ : Finset (Sym2 (Fin 2))) hnr
    rw [spanningComponentCount_empty, Fintype.card_fin] at hc
    change spanningComponentCount {s(a, b)} + 1 = 2 at hc
    omega
  rw [heq, Finset.card_powersetCard]
  have hedges : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [hedges]; rfl

private lemma card_spanningTreeEdgeFinset_induce_pair_of_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    (G.induce (({a, b} : Finset V) : Set V)).spanningTreeEdgeFinset.card = 1 := by
  have hne : a ≠ b := hab.ne
  let f : Fin 2 → (({a, b} : Finset V) : Set V) :=
    fun i ↦ if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [f, hne, hne.symm] at hij ⊢
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨0, by simp [f]⟩
      · exact ⟨1, by simp [f]⟩
  let hiso : (⊤ : SimpleGraph (Fin 2)) ≃g G.induce (({a, b} : Finset V) : Set V) :=
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [Equiv.ofBijective, f, hab, hab.symm] }
  rw [← hiso.card_spanningTreeEdgeFinset_eq, card_spanningTreeEdgeFinset_top_fin_two]

private lemma card_spanningTreeEdgeFinset_induce_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.induce (Finset.univ : Finset V)).spanningTreeEdgeFinset.card =
      G.spanningTreeEdgeFinset.card := by
  let hiso : G.induce (Finset.univ : Finset V) ≃g G :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact hiso.card_spanningTreeEdgeFinset_eq

/-- On the complete graph $K_3$ on `Fin 3`, the rooted subtree generating sum at vertex `0` equals
`1 + 2 * x + 3 * x ^ 2` for every real weight `x : ℝ`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_top_fin_three (x : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset with (0 : Fin 3) ∈ S,
      (((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))).spanningTreeEdgeFinset.card : ℝ) *
        x ^ (S.card - 1) = 1 + 2 * x + 3 * x ^ 2 := by
  have hdom : {S ∈ (Finset.univ : Finset (Fin 3)).powerset | (0 : Fin 3) ∈ S} =
      {({0} : Finset (Fin 3)), {0, 1}, {0, 2}, Finset.univ} := by decide
  rw [hdom]
  have h0 : Unique (({0} : Finset (Fin 3)) : Set (Fin 3)) :=
    ⟨⟨⟨0, by simp⟩⟩, fun ⟨v, hv⟩ ↦ Subtype.ext (by simpa using hv)⟩
  have h01 := card_spanningTreeEdgeFinset_induce_pair_of_adj
    (G := (⊤ : SimpleGraph (Fin 3))) (a := 0) (b := 1) (by decide)
  have h02 := card_spanningTreeEdgeFinset_induce_pair_of_adj
    (G := (⊤ : SimpleGraph (Fin 3))) (a := 0) (b := 2) (by decide)
  have huniv : ((⊤ : SimpleGraph (Fin 3)).induce
      (Finset.univ : Finset (Fin 3))).spanningTreeEdgeFinset.card = 3 := by
    rw [card_spanningTreeEdgeFinset_induce_univ, card_spanningTreeEdgeFinset_top_fin_three]
  have hne1 : ({0} : Finset (Fin 3)) ∉
      ({({0, 1} : Finset (Fin 3)), {0, 2}, Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have hne2 : ({0, 1} : Finset (Fin 3)) ∉
      ({({0, 2} : Finset (Fin 3)), Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have hne3 : ({0, 2} : Finset (Fin 3)) ≠ (Finset.univ : Finset (Fin 3)) := by decide
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
  rw [card_spanningTreeEdgeFinset_of_unique, h01, h02, huniv]
  have hc0 : ({0} : Finset (Fin 3)).card = 1 := by decide
  have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hcuniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  rw [hc0, hc01, hc02, hcuniv]
  norm_num
  ring

/-- On $K_3$, the nontrivial (`2 ≤ S.card`) rooted subtree generating sum at vertex `0` equals
`2 * x + 3 * x ^ 2` for every real weight `x : ℝ`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_two_le_top_fin_three (x : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset with (0 : Fin 3) ∈ S ∧ 2 ≤ S.card,
      (((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))).spanningTreeEdgeFinset.card : ℝ) *
        x ^ (S.card - 1) = 2 * x + 3 * x ^ 2 := by
  have hdom : {S ∈ (Finset.univ : Finset (Fin 3)).powerset | (0 : Fin 3) ∈ S ∧ 2 ≤ S.card} =
      {({0, 1} : Finset (Fin 3)), {0, 2}, Finset.univ} := by decide
  rw [hdom]
  have h01 := card_spanningTreeEdgeFinset_induce_pair_of_adj
    (G := (⊤ : SimpleGraph (Fin 3))) (a := 0) (b := 1) (by decide)
  have h02 := card_spanningTreeEdgeFinset_induce_pair_of_adj
    (G := (⊤ : SimpleGraph (Fin 3))) (a := 0) (b := 2) (by decide)
  have huniv : ((⊤ : SimpleGraph (Fin 3)).induce
      (Finset.univ : Finset (Fin 3))).spanningTreeEdgeFinset.card = 3 := by
    rw [card_spanningTreeEdgeFinset_induce_univ, card_spanningTreeEdgeFinset_top_fin_three]
  have hne2 : ({0, 1} : Finset (Fin 3)) ∉
      ({({0, 2} : Finset (Fin 3)), Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have hne3 : ({0, 2} : Finset (Fin 3)) ≠ (Finset.univ : Finset (Fin 3)) := by decide
  rw [Finset.sum_insert hne2, Finset.sum_pair hne3, h01, h02, huniv]
  have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hcuniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  rw [hc01, hc02, hcuniv]
  norm_num
  ring

/-- On the $3$-vertex path $P_3$ (`pathGraph 3`), the rooted subtree generating sum at the
degree-`2` midpoint `1` equals `1 + 2 * x + x ^ 2` for every real weight `x : ℝ`. -/
theorem sum_card_spanningTreeEdgeFinset_induce_pathGraph_three (x : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset with (1 : Fin 3) ∈ S,
      (((pathGraph 3).induce (S : Set (Fin 3))).spanningTreeEdgeFinset.card : ℝ) *
        x ^ (S.card - 1) = 1 + 2 * x + x ^ 2 := by
  have hdom : {S ∈ (Finset.univ : Finset (Fin 3)).powerset | (1 : Fin 3) ∈ S} =
      {({1} : Finset (Fin 3)), {0, 1}, {1, 2}, Finset.univ} := by decide
  rw [hdom]
  have h1 : Unique (({1} : Finset (Fin 3)) : Set (Fin 3)) :=
    ⟨⟨⟨1, by simp⟩⟩, fun ⟨v, hv⟩ ↦ Subtype.ext (by simpa using hv)⟩
  have h01 := card_spanningTreeEdgeFinset_induce_pair_of_adj
    (G := pathGraph 3) (a := 0) (b := 1) (by decide)
  have h12 := card_spanningTreeEdgeFinset_induce_pair_of_adj
    (G := pathGraph 3) (a := 1) (b := 2) (by decide)
  have huniv : ((pathGraph 3).induce (Finset.univ : Finset (Fin 3))).spanningTreeEdgeFinset.card =
      1 := by
    rw [card_spanningTreeEdgeFinset_induce_univ, card_spanningTreeEdgeFinset_pathGraph_three]
  have hne1 : ({1} : Finset (Fin 3)) ∉
      ({({0, 1} : Finset (Fin 3)), {1, 2}, Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have hne2 : ({0, 1} : Finset (Fin 3)) ∉
      ({({1, 2} : Finset (Fin 3)), Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have hne3 : ({1, 2} : Finset (Fin 3)) ≠ (Finset.univ : Finset (Fin 3)) := by decide
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
  rw [card_spanningTreeEdgeFinset_of_unique, h01, h12, huniv]
  have hc1 : ({1} : Finset (Fin 3)).card = 1 := by decide
  have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hcuniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  rw [hc1, hc01, hc12, hcuniv]
  norm_num
  ring

example :
    ∑ S ∈ (Finset.univ : Finset (Fin 2)).powerset with (0 : Fin 2) ∈ S,
      (((⊥ : SimpleGraph (Fin 2)).induce (S : Set (Fin 2))).spanningTreeEdgeFinset.card : ℝ) *
        (1 : ℝ) ^ (S.card - 1) ≤ 1 := by
  have hdeg : (⊥ : SimpleGraph (Fin 2)).maxDegree ≤ 0 := by decide
  exact sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_of_maxDegree_le
    (⊥ : SimpleGraph (Fin 2)) (Δ := 0) hdeg Finset.univ (Finset.mem_univ 0) (B := 1) (x := 1)
    le_rfl zero_le_one (by norm_num)

example :
    ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset with (0 : Fin 3) ∈ S,
      (((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))).spanningTreeEdgeFinset.card : ℝ) *
        (1 / 4 : ℝ) ^ (S.card - 1) ≤ 4 := by
  have hdeg : (⊤ : SimpleGraph (Fin 3)).maxDegree ≤ 2 := by decide
  exact sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_of_maxDegree_le
    (⊤ : SimpleGraph (Fin 3)) (Δ := 2) hdeg Finset.univ (Finset.mem_univ 0) (B := 4) (x := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)

example :
    ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset with (0 : Fin 3) ∈ S,
      (((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))).spanningTreeEdgeFinset.card : ℝ) *
        (1 / (2 * Real.exp 1)) ^ (S.card - 1) ≤ Real.exp 1 := by
  have hdeg : (⊤ : SimpleGraph (Fin 3)).maxDegree ≤ 2 := by decide
  exact sum_card_spanningTreeEdgeFinset_induce_mul_pow_le_exp_of_maxDegree_le
    (⊤ : SimpleGraph (Fin 3)) (Δ := 2) (by decide) hdeg Finset.univ (Finset.mem_univ 0)
    (by positivity) (by norm_num; rw [mul_comm])

end Witnesses

end PaperLib.SimpleGraph
