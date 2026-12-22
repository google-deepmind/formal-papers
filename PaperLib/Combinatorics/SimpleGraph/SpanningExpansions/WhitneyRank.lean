module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Whitney Spanning-Subgraph Expansion and Codegree-`r` Graph-Copy Expansion

This module develops Whitney's spanning-subgraph edge-subset expansion of the chromatic polynomial
`P_G(X) = ∑_{S ⊆ E(G)} (-1)^{|S|} X^{ω(V, S)}` and its grouping by isomorphism classes of
graphs without isolated vertices of fixed rank `|V(H)| - ω(H) = r` (`RankIsoClass r`).

## Main declarations

- **Whitney edge-subset expansion**:
  `SimpleGraph.chromaticPolynomial_eq_sum_powerset_edgeFinset`,
  `SimpleGraph.card_verts_sub_card_connectedComponent_le_card`,
  `SimpleGraph.edgeFinset_fromEdgeSet_of_subset`.
- **Isolated-free subgraphs and rank**:
  `SimpleGraph.card_verts_le_two_mul_rank_of_hasNoIsolatedVertices`,
  `SimpleGraph.nonIsolatedSubgraph`, `SimpleGraph.nonIsolatedSubgraph_hasNoIsolatedVertices`,
  `SimpleGraph.nonIsolatedSubgraph_card_edgeSet`, `SimpleGraph.card_rank_nonIsolatedSubgraph`,
  `SimpleGraph.rank_fromEdgeSet_eq_iff_coeff`, `SimpleGraph.isAcyclic_fromEdgeSet_of_card_le_two`,
  `SimpleGraph.card_verts_sub_card_connectedComponent_of_isAcyclic`.
- **Codegree-`r` graph-copy expansion**:
  `SimpleGraph.RankIsoClass`, `SimpleGraph.RankIsoClass.mk`,
  `SimpleGraph.RankIsoClass.copyCount_mul_autCount`,
  `SimpleGraph.coeff_chromaticPolynomial_card_sub`.

## References

* Tristram Bogart, Santiago Jiménez-Salazar, *Strongly regular graph, strongly polynomial
  sequences, and two-level polynomials*, arXiv:2609.32077 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function Polynomial

namespace SimpleGraph

/-! ### 1. Whitney Edge-Subset Expansion -/

section WhitneyExpansion

/-- For `S ⊆ G.edgeFinset`, the edge finset of `fromEdgeSet (S : Set (Sym2 V))` equals `S`. -/
theorem edgeFinset_fromEdgeSet_of_subset {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    [Fintype (fromEdgeSet (S : Set (Sym2 V))).edgeSet] :
    (fromEdgeSet (S : Set (Sym2 V))).edgeFinset = S := by
  ext e
  rw [mem_edgeFinset, edgeSet_fromEdgeSet]
  refine ⟨fun ⟨he, _⟩ ↦ he, fun he ↦ ⟨he, ?_⟩⟩
  simpa only [Sym2.mem_diagSet] using G.not_isDiag_of_mem_edgeFinset (hS he)

private def coloringEquivNonDiagMaps {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) :
    G.Coloring (Fin k) ≃
      {f : V → Fin k // ∀ e ∈ G.edgeFinset, ¬ (Sym2.map f e).IsDiag} :=
  { toFun := fun C ↦ ⟨⇑C, fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact C.valid (G.mem_edgeSet.mp (mem_edgeFinset.mp he))⟩
    invFun := fun f ↦ Coloring.mk f.val fun {u v} huv ↦ by
      have h := f.property s(u, v) (mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv))
      rwa [Sym2.map_mk, Sym2.mk_isDiag_iff] at h
    left_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
    right_inv := fun _ ↦ Subtype.ext rfl }

private def nonDiagSetEquivComponentFun {V : Type*} (S : Finset (Sym2 V)) (k : ℕ) :
    {f : V → Fin k // ∀ e ∈ S, (Sym2.map f e).IsDiag} ≃
      ((fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent → Fin k) :=
  { toFun := fun f c ↦ c.liftOn f.val fun u v huv ↦ by
      obtain ⟨w⟩ := huv
      induction w with
      | nil => rfl
      | @cons a b c hab _ ih =>
        rw [fromEdgeSet_adj] at hab
        have hdiag := f.property s(a, b) hab.1
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
        exact hdiag.trans ih
    invFun := fun g ↦ ⟨fun v ↦ g ((fromEdgeSet (S : Set (Sym2 V))).connectedComponentMk v),
      fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        by_cases huv : u = v
        · subst huv; rfl
        · have hadj : (fromEdgeSet (S : Set (Sym2 V))).Adj u v := by
            rw [fromEdgeSet_adj]; exact ⟨he, huv⟩
          rw [ConnectedComponent.sound hadj.reachable]⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun g ↦ funext fun c ↦ c.ind fun _ ↦ rfl }

/-- **Whitney's edge-subset expansion** of the chromatic polynomial:
`P_G(X) = ∑_{S ⊆ E(G)} (-1)^|S| X^{ω(V, S)}`. -/
theorem chromaticPolynomial_eq_sum_powerset_edgeFinset {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (PaperLib.Combinatorics.chromaticPolynomial G) =
      ∑ S ∈ G.edgeFinset.powerset, (-1 : Polynomial ℤ) ^ #S *
        Polynomial.X ^ Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  symm
  refine eq_chromaticPolynomial_of_eval_natCast fun k ↦ ?_
  rw [eval_finsetSum]
  simp_rw [eval_mul, eval_pow, eval_neg, eval_one, eval_X]
  have hcol : (Fintype.card (G.Coloring (Fin k)) : ℤ) =
      ∑ f : V → Fin k, ∏ e ∈ G.edgeFinset,
        (1 - if (Sym2.map f e).IsDiag then (1 : ℤ) else 0) := by
    rw [Fintype.card_congr (coloringEquivNonDiagMaps G k), Fintype.card_subtype,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs with hf
    · rw [Nat.cast_one]
      exact (Finset.prod_eq_one fun e he ↦ by
        split_ifs with hdiag
        · exact absurd hdiag (hf e he)
        · simp).symm
    · rw [Nat.cast_zero]
      push Not at hf
      obtain ⟨e, he, hdiag⟩ := hf
      exact (Finset.prod_eq_zero he (by simp [hdiag])).symm
  rw [hcol]
  have hexp : ∀ f : V → Fin k,
      (∏ e ∈ G.edgeFinset, (1 - if (Sym2.map f e).IsDiag then (1 : ℤ) else 0)) =
        ∑ S ∈ G.edgeFinset.powerset,
          (-1 : ℤ) ^ #S * if ∀ e ∈ S, (Sym2.map f e).IsDiag then 1 else 0 := by
    intro f
    rw [Finset.prod_sub]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one]
    congr 1
    split_ifs with hS
    · exact Finset.prod_eq_one fun e he ↦ by
        split_ifs with hdiag
        · norm_num
        · exact absurd (hS e he) hdiag
    · push Not at hS
      obtain ⟨e, he, hnd⟩ := hS
      exact Finset.prod_eq_zero he (by simp [hnd])
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hcnt : (∑ f : V → Fin k, if ∀ e ∈ S, (Sym2.map f e).IsDiag then (1 : ℤ) else 0) =
      (Fintype.card {f : V → Fin k // ∀ e ∈ S, (Sym2.map f e).IsDiag} : ℤ) := by
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp
  rw [hcnt, Fintype.card_congr (nonDiagSetEquivComponentFun S k), Fintype.card_fun,
    Fintype.card_fin, ← Nat.card_eq_fintype_card (α := (fromEdgeSet _).ConnectedComponent),
    Nat.cast_pow]

/-- For any edge subset `S ⊆ G.edgeFinset`, the rank `|V| - ω(V, S)` is at most `|S|`. -/
theorem card_verts_sub_card_connectedComponent_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) :
    Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent ≤ #S := by
  classical
  let H := fromEdgeSet (S : Set (Sym2 V))
  have : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have hcomp : ∀ c : H.ConnectedComponent,
      c.supp.ncard ≤ c.toSimpleGraph.edgeSet.ncard + 1 := fun c ↦ by
    have hle := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rwa [← c.ncard_supp, Nat.card_coe_set_eq] at hle
  have hle : Fintype.card V ≤ H.edgeFinset.card + Nat.card H.ConnectedComponent := by
    have hsum : ∑ c : H.ConnectedComponent, c.supp.ncard ≤
        ∑ c : H.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard + 1) :=
      Finset.sum_le_sum fun c _ ↦ hcomp c
    rw [H.sum_connectedComponent_ncard_supp, Finset.sum_add_distrib,
      H.sum_connectedComponent_ncard_edgeSet, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, ← H.coe_edgeFinset, Set.ncard_coe_finset] at hsum
    simpa [Nat.card_eq_fintype_card] using hsum
  dsimp only [H] at hle
  rw [edgeFinset_fromEdgeSet_of_subset hS] at hle
  omega

/-- Every edge subset of cardinality at most `2` spans an acyclic graph. -/
theorem isAcyclic_fromEdgeSet_of_card_le_two {V : Type*} {S : Finset (Sym2 V)}
    (hS : #S ≤ 2) : (fromEdgeSet (S : Set (Sym2 V))).IsAcyclic := by
  classical
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hsub : c.edges.toFinset ⊆ S := by
    intro e he
    have he' := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [edgeSet_fromEdgeSet] at he'
    exact he'.1
  have hcard : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  have hle : c.length ≤ #S := hcard ▸ Finset.card_le_card hsub
  omega

/-- When `S ⊆ G.edgeFinset` is acyclic, the rank `|V| - ω(V, S)` equals `#S`. -/
theorem card_verts_sub_card_connectedComponent_of_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (hacyc : (fromEdgeSet (S : Set (Sym2 V))).IsAcyclic) :
    Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = #S := by
  classical
  let H := fromEdgeSet (S : Set (Sym2 V))
  have h := hacyc.ncard_edgeSet_add_card_connectedComponent
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, edgeFinset_fromEdgeSet_of_subset hS,
    Nat.card_eq_fintype_card (α := V)] at h
  omega

end WhitneyExpansion

/-! ### 2. Codegree-`r` Graph-Copy Expansion -/

section CodegreeExpansion

theorem hasNoIsolatedVertices_iff_forall_not_isIsolated {W : Type*} (H : SimpleGraph W) :
    H.HasNoIsolatedVertices ↔ ∀ v, ¬ H.IsIsolated v := by
  simp [hasNoIsolatedVertices_iff, IsIsolated]

theorem hasNoIsolatedVertices_iff_forall_degree_pos {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    H.HasNoIsolatedVertices ↔ ∀ v, 0 < H.degree v := by
  rw [hasNoIsolatedVertices_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← card_neighborFinset_eq_degree, Finset.card_pos]
  simp [Finset.Nonempty]

@[local simp]
theorem hasNoIsolatedVertices_of_isEmpty {W : Type*} [IsEmpty W] (H : SimpleGraph W) :
    H.HasNoIsolatedVertices :=
  fun v ↦ isEmptyElim v

@[local simp]
theorem hasNoIsolatedVertices_bot_iff {W : Type*} :
    (⊥ : SimpleGraph W).HasNoIsolatedVertices ↔ IsEmpty W := by
  refine ⟨fun h ↦ ⟨fun v ↦ (h v).elim fun _ hbot ↦ hbot⟩, fun _ v ↦ isEmptyElim v⟩

@[local simp]
theorem hasNoIsolatedVertices_top_iff {W : Type*} :
    (⊤ : SimpleGraph W).HasNoIsolatedVertices ↔ IsEmpty W ∨ Nontrivial W := by
  rw [hasNoIsolatedVertices_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · rcases isEmpty_or_nonempty W with hem | ⟨⟨v⟩⟩
    · exact Or.inl hem
    · obtain ⟨w, hvw⟩ := h v
      exact Or.inr ⟨⟨v, w, hvw⟩⟩
  · rcases h with hem | ⟨⟨a, b, hab⟩⟩
    · exact isEmptyElim v
    · by_cases hva : v = a
      · exact ⟨b, hva ▸ hab⟩
      · exact ⟨a, hva⟩

@[local simp]
theorem hasNoIsolatedVertices_top_of_nontrivial {W : Type*} [Nontrivial W] :
    (⊤ : SimpleGraph W).HasNoIsolatedVertices :=
  hasNoIsolatedVertices_top_iff.mpr (Or.inr ‹Nontrivial W›)

/-- Every finite graph without isolated vertices satisfies
`|V(H)| ≤ 2 * (|V(H)| - ω(H))`. -/
theorem card_verts_le_two_mul_rank_of_hasNoIsolatedVertices {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hiso : H.HasNoIsolatedVertices) :
    Fintype.card W ≤ 2 * (Fintype.card W - Nat.card H.ConnectedComponent) := by
  classical
  have hcomp_two : ∀ c : H.ConnectedComponent, 2 ≤ c.supp.ncard := by
    intro c
    obtain ⟨v, hv⟩ := c.exists_rep
    obtain ⟨w, hvw⟩ := H.hasNoIsolatedVertices_iff.mp hiso v
    have hsub : ({v, w} : Finset W) ⊆ c.supp.toFinset := by
      intro x hx
      rw [Set.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv
      · rw [Finset.mem_singleton.mp hx', ConnectedComponent.mem_supp_iff, ← hv]
        exact ConnectedComponent.sound hvw.reachable.symm
    have h2 : 2 ≤ c.supp.toFinset.card :=
      (Finset.card_pair hvw.ne).symm.trans_le (Finset.card_le_card hsub)
    rwa [← Set.coe_toFinset c.supp, Set.ncard_coe_finset]
  have hsum : 2 * Nat.card H.ConnectedComponent ≤ Fintype.card W := by
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card (α := H.ConnectedComponent), ← Finset.card_univ,
      mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    calc ∑ _c : H.ConnectedComponent, 2 ≤ ∑ c : H.ConnectedComponent, c.supp.ncard :=
          Finset.sum_le_sum fun c _ ↦ hcomp_two c
      _ = Nat.card W := H.sum_connectedComponent_ncard_supp
      _ = Fintype.card W := Nat.card_eq_fintype_card
  have hle : Nat.card H.ConnectedComponent ≤ Fintype.card W := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective H.connectedComponentMk Quot.exists_rep
  omega

/-- Graph isomorphism setoid on isolated-free graphs of rank `r` with at most `2 * r` vertices. -/
@[expose]
def rankGraphSetoid (r : ℕ) :
    Setoid {p : Σ k : Fin (2 * r + 1), SimpleGraph (Fin k) //
      HasNoIsolatedVertices p.2 ∧ (p.1 : ℕ) - Nat.card p.2.ConnectedComponent = r} where
  r p q := Nonempty (p.val.2 ≃g q.val.2)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of finite simple graphs without isolated vertices and rank
`|V(H)| - ω(H) = r`. -/
@[expose]
def RankIsoClass (r : ℕ) : Type :=
  Quotient (rankGraphSetoid r)

noncomputable instance instFintypeRankIsoClass (r : ℕ) : Fintype (RankIsoClass r) := by
  classical
  exact Quotient.fintype (rankGraphSetoid r)

/-- Construct a `RankIsoClass r` from a graph on `Fin k` (`k ≤ 2 * r`) without isolated vertices
and rank `k - ω(H) = r`. -/
@[expose]
def RankIsoClass.mk {r k : ℕ} (hk : k ≤ 2 * r) (H : SimpleGraph (Fin k))
    (hiso : HasNoIsolatedVertices H) (hrank : k - Nat.card H.ConnectedComponent = r) :
    RankIsoClass r :=
  Quotient.mk (rankGraphSetoid r)
    ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, H⟩, hiso, hrank⟩

private lemma copyCount_eq_natCard_subgraph {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = Nat.card {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} := by
  classical
  rw [copyCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma copyCount_congr_iso {V W₁ W₂ : Type*} [Fintype V]
    (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.copyCount H₁ = G.copyCount H₂ := by
  rw [copyCount_eq_natCard_subgraph, copyCount_eq_natCard_subgraph]
  exact Nat.card_congr
    { toFun := fun ⟨G', hG'⟩ ↦ ⟨G', hG'.map fun f ↦ e.symm.trans f⟩
      invFun := fun ⟨G', hG'⟩ ↦ ⟨G', hG'.map fun f ↦ e.trans f⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma labelledCopyCount_congr_iso {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.labelledCopyCount H₁ = G.labelledCopyCount H₂ := by
  classical
  rw [labelledCopyCount, labelledCopyCount]
  exact Fintype.card_congr
    { toFun := fun c ↦ c.comp e.symm.toCopy
      invFun := fun c ↦ c.comp e.toCopy
      left_inv := fun c ↦ Copy.ext fun w ↦ by simp
      right_inv := fun c ↦ Copy.ext fun w ↦ by simp }

private lemma autCount_congr_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : Nat.card (H₁ ≃g H₁) = Nat.card (H₂ ≃g H₂) :=
  Nat.card_congr
    { toFun := fun φ ↦ (e.symm.trans φ).trans e
      invFun := fun ψ ↦ (e.trans ψ).trans e.symm
      left_inv := fun φ ↦ RelIso.ext fun x ↦ by simp
      right_inv := fun ψ ↦ RelIso.ext fun x ↦ by simp }

private lemma edgeCount_congr_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : Nat.card H₁.edgeSet = Nat.card H₂.edgeSet :=
  Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Sym2.map e x, e.map_mem_edgeSet_iff.mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨Sym2.map e.symm y, e.symm.map_mem_edgeSet_iff.mpr hy⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) }

/-- Number of edges of any representative of `c : RankIsoClass r`. -/
@[expose]
noncomputable def RankIsoClass.edgeCount {r : ℕ} (c : RankIsoClass r) : ℕ :=
  Quotient.lift (fun p ↦ Nat.card p.val.2.edgeSet)
    (fun _ _ h ↦ by rcases h with ⟨e⟩; exact edgeCount_congr_iso e) c

/-- Unlabeled subgraph copy count of `c : RankIsoClass r` in `G`. -/
@[expose]
noncomputable def RankIsoClass.copyCount {V : Type*} [Fintype V] {r : ℕ}
    (c : RankIsoClass r) (G : SimpleGraph V) : ℕ :=
  Quotient.lift (fun p ↦ G.copyCount p.val.2)
    (fun _ _ h ↦ by rcases h with ⟨e⟩; exact copyCount_congr_iso G e) c

/-- Labelled subgraph copy count of `c : RankIsoClass r` in `G`. -/
@[expose]
noncomputable def RankIsoClass.labelledCopyCount {V : Type*} [Fintype V] {r : ℕ}
    (c : RankIsoClass r) (G : SimpleGraph V) : ℕ :=
  Quotient.lift (fun p ↦ G.labelledCopyCount p.val.2)
    (fun _ _ h ↦ by rcases h with ⟨e⟩; exact labelledCopyCount_congr_iso G e) c

/-- Automorphism group cardinality `|Aut(H)|` of any representative of `c : RankIsoClass r`. -/
@[expose]
noncomputable def RankIsoClass.autCount {r : ℕ} (c : RankIsoClass r) : ℕ :=
  Quotient.lift (fun p ↦ Nat.card (p.val.2 ≃g p.val.2))
    (fun _ _ h ↦ by rcases h with ⟨e⟩; exact autCount_congr_iso e) c

theorem RankIsoClass.mk_eq_mk_iff {r k₁ k₂ : ℕ} {hk₁ : k₁ ≤ 2 * r} {hk₂ : k₂ ≤ 2 * r}
    {H₁ : SimpleGraph (Fin k₁)} {H₂ : SimpleGraph (Fin k₂)}
    {hiso₁ : HasNoIsolatedVertices H₁} {hiso₂ : HasNoIsolatedVertices H₂}
    {hrank₁ : k₁ - Nat.card H₁.ConnectedComponent = r}
    {hrank₂ : k₂ - Nat.card H₂.ConnectedComponent = r} :
    RankIsoClass.mk hk₁ H₁ hiso₁ hrank₁ = RankIsoClass.mk hk₂ H₂ hiso₂ hrank₂ ↔
      Nonempty (H₁ ≃g H₂) :=
  Quotient.eq

@[simp]
theorem RankIsoClass.edgeCount_mk {r k : ℕ} (hk : k ≤ 2 * r) (H : SimpleGraph (Fin k))
    (hiso : HasNoIsolatedVertices H) (hrank : k - Nat.card H.ConnectedComponent = r) :
    (RankIsoClass.mk hk H hiso hrank).edgeCount = Nat.card H.edgeSet := rfl

@[simp]
theorem RankIsoClass.copyCount_mk {V : Type*} [Fintype V] {r k : ℕ} (hk : k ≤ 2 * r)
    (H : SimpleGraph (Fin k)) (hiso : HasNoIsolatedVertices H)
    (hrank : k - Nat.card H.ConnectedComponent = r) (G : SimpleGraph V) :
    (RankIsoClass.mk hk H hiso hrank).copyCount G = G.copyCount H := rfl

@[simp]
theorem RankIsoClass.labelledCopyCount_mk {V : Type*} [Fintype V] {r k : ℕ} (hk : k ≤ 2 * r)
    (H : SimpleGraph (Fin k)) (hiso : HasNoIsolatedVertices H)
    (hrank : k - Nat.card H.ConnectedComponent = r) (G : SimpleGraph V) :
    (RankIsoClass.mk hk H hiso hrank).labelledCopyCount G = G.labelledCopyCount H := rfl

@[simp]
theorem RankIsoClass.autCount_mk {r k : ℕ} (hk : k ≤ 2 * r) (H : SimpleGraph (Fin k))
    (hiso : HasNoIsolatedVertices H) (hrank : k - Nat.card H.ConnectedComponent = r) :
    (RankIsoClass.mk hk H hiso hrank).autCount = Nat.card (H ≃g H) := rfl

theorem RankIsoClass.copyCount_mul_autCount {V : Type*} [Fintype V] {r : ℕ}
    (c : RankIsoClass r) (G : SimpleGraph V) :
    c.copyCount G * c.autCount = c.labelledCopyCount G := by
  induction c using Quotient.ind with
  | _ p => exact G.copyCount_mul_card_aut p.val.2

theorem RankIsoClass.exists_graph {r : ℕ} (c : RankIsoClass r) :
    ∃ (k : ℕ) (hk : k ≤ 2 * r) (H : SimpleGraph (Fin k)) (hiso : HasNoIsolatedVertices H)
      (hrank : k - Nat.card H.ConnectedComponent = r),
      c = RankIsoClass.mk hk H hiso hrank := by
  induction c using Quotient.ind with
  | _ p =>
    exact ⟨p.val.1.val, Nat.le_of_lt_succ p.val.1.isLt, p.val.2, p.property.1, p.property.2, rfl⟩

/-- Non-isolated vertices of the edge subset `S : Finset (Sym2 V)`. -/
@[expose]
def nonIsolatedVerts {V : Type*} (S : Finset (Sym2 V)) : Set V :=
  {v : V | ∃ w : V, (fromEdgeSet (S : Set (Sym2 V))).Adj v w}

/-- Membership characterization for `SimpleGraph.nonIsolatedVerts`. -/
theorem mem_nonIsolatedVerts_iff {V : Type*} {S : Finset (Sym2 V)} {v : V} :
    v ∈ nonIsolatedVerts S ↔ ∃ w : V, (fromEdgeSet (S : Set (Sym2 V))).Adj v w := Iff.rfl

/-- The subgraph of `G` formed by the edges `S ⊆ G.edgeFinset` and all non-isolated vertices
incident to `S`. -/
@[expose]
def nonIsolatedSubgraph {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) : G.Subgraph where
  verts := nonIsolatedVerts S
  Adj u v := (fromEdgeSet (S : Set (Sym2 V))).Adj u v
  adj_sub h := by
    rw [fromEdgeSet_adj] at h
    exact G.mem_edgeSet.mp (mem_edgeFinset.mp (hS h.1))
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩

theorem mem_nonIsolatedSubgraph_verts {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) {v : V} :
    v ∈ (nonIsolatedSubgraph hS).verts ↔ v ∈ nonIsolatedVerts S := Iff.rfl

theorem nonIsolatedSubgraph_verts_eq {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) :
    (nonIsolatedSubgraph hS).verts = nonIsolatedVerts S := rfl

theorem nonIsolatedSubgraph_adj {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) {u v : V} :
    (nonIsolatedSubgraph hS).Adj u v ↔ (fromEdgeSet (S : Set (Sym2 V))).Adj u v := Iff.rfl

/-- `nonIsolatedSubgraph hS` has no isolated vertices. -/
theorem nonIsolatedSubgraph_hasNoIsolatedVertices {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) :
    (nonIsolatedSubgraph hS).coe.HasNoIsolatedVertices := by
  rintro ⟨v, w, hvw⟩
  exact ⟨⟨w, v, hvw.symm⟩, hvw⟩

/-- The induced edge count of `nonIsolatedSubgraph hS` equals `#S`. -/
theorem nonIsolatedSubgraph_card_edgeSet {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) :
    Nat.card (nonIsolatedSubgraph hS).coe.edgeSet = #S := by
  classical
  have heqv : (nonIsolatedSubgraph hS).coe.edgeSet ≃ {e : Sym2 V // e ∈ S} :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map Subtype.val e, by
        induction e using Sym2.ind with | _ u v =>
        change (fromEdgeSet (S : Set (Sym2 V))).Adj u.val v.val at he
        rw [fromEdgeSet_adj] at he
        rw [Sym2.map_mk]
        exact he.1⟩
      invFun := fun ⟨e, he⟩ ↦ by
        have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset (hS he)
        have h1 : ∀ u ∈ e, u ∈ nonIsolatedVerts S := fun u hu ↦ by
          induction e using Sym2.ind with | _ a b =>
          rw [Sym2.mk_isDiag_iff] at hnd
          have hab : (fromEdgeSet (S : Set (Sym2 V))).Adj a b := by
            rw [fromEdgeSet_adj]; exact ⟨he, hnd⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact ⟨b, hab⟩
          · exact ⟨a, hab.symm⟩
        exact ⟨e.pmap (fun x hx ↦ ⟨x, hx⟩) h1, by
          induction e using Sym2.ind with | _ a b =>
          rw [Sym2.mk_isDiag_iff] at hnd
          change (fromEdgeSet (S : Set (Sym2 V))).Adj a b
          rw [fromEdgeSet_adj]
          exact ⟨he, hnd⟩⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by induction e using Sym2.ind with | _ a b => rfl)
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by induction e using Sym2.ind with | _ a b => rfl) }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma nonIsolatedSubgraph_edgeSet_toFinset {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    [Fintype (nonIsolatedSubgraph hS).edgeSet] :
    (nonIsolatedSubgraph hS).edgeSet.toFinset = S := by
  ext e
  rw [Set.mem_toFinset]
  induction e using Sym2.ind with | _ a b =>
  rw [Subgraph.mem_edgeSet, nonIsolatedSubgraph_adj, fromEdgeSet_adj]
  refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
  have hnd := G.not_isDiag_of_mem_edgeFinset (hS he)
  rwa [Sym2.mk_isDiag_iff] at hnd

private lemma reachable_nonIsolatedSubgraph_iff {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (u v : (nonIsolatedSubgraph hS).verts) :
    (nonIsolatedSubgraph hS).coe.Reachable u v ↔
      (fromEdgeSet (S : Set (Sym2 V))).Reachable u.val v.val := by
  refine ⟨fun ⟨w⟩ ↦ ⟨w.map ⟨Subtype.val, fun h ↦ h⟩⟩, fun ⟨w⟩ ↦ ?_⟩
  suffices h : ∀ {a b : V} (ha : a ∈ nonIsolatedVerts S) (hb : b ∈ nonIsolatedVerts S),
      (fromEdgeSet (S : Set (Sym2 V))).Walk a b →
        (nonIsolatedSubgraph hS).coe.Reachable ⟨a, ha⟩ ⟨b, hb⟩ from
    h u.property v.property w
  intro a b ha hb p
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy q ih =>
    have hy : y ∈ nonIsolatedVerts S := ⟨x, hxy.symm⟩
    exact Adj.reachable (show (nonIsolatedSubgraph hS).coe.Adj ⟨x, ha⟩ ⟨y, hy⟩ from hxy) |>.trans
      (ih hy hb)

private noncomputable def fromEdgeSetConnectedComponentEquiv {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) :
    (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent ≃
      (nonIsolatedSubgraph hS).coe.ConnectedComponent ⊕
        {v : V // v ∉ nonIsolatedVerts S} := by
  classical
  have hmem_of_reach : ∀ {u v : V},
      (fromEdgeSet (S : Set (Sym2 V))).Reachable u v → u ∈ nonIsolatedVerts S →
        v ∈ nonIsolatedVerts S := by
    intro u v huv hu
    obtain ⟨p⟩ := huv
    induction p with
    | nil => exact hu
    | cons hxy q ih =>
      cases q with
      | nil => exact ⟨_, hxy.symm⟩
      | cons hyz _ => exact ih ⟨_, hyz⟩
  have hnot_eq : ∀ {u v : V},
      (fromEdgeSet (S : Set (Sym2 V))).Reachable u v → u ∉ nonIsolatedVerts S → u = v := by
    intro u v huv hu
    obtain ⟨p⟩ := huv
    cases p with
    | nil => rfl
    | cons hxy _ => exact False.elim (hu ⟨_, hxy⟩)
  refine
    { toFun := ConnectedComponent.lift (fun v ↦ if hv : v ∈ nonIsolatedVerts S then
        Sum.inl ((nonIsolatedSubgraph hS).coe.connectedComponentMk ⟨v, hv⟩)
      else Sum.inr ⟨v, hv⟩) fun u v huv _ ↦ by
        by_cases hu : u ∈ nonIsolatedVerts S
        · have hv := hmem_of_reach ⟨huv⟩ hu
          simp only [hu, hv, ↓reduceDIte]
          congr 1
          exact ConnectedComponent.sound
            ((reachable_nonIsolatedSubgraph_iff hS ⟨u, hu⟩ ⟨v, hv⟩).mpr ⟨huv⟩)
        · have heq := hnot_eq ⟨huv⟩ hu
          subst heq
          simp [hu]
      invFun := Sum.elim
        (ConnectedComponent.lift
          (fun u ↦ (fromEdgeSet (S : Set (Sym2 V))).connectedComponentMk u.val)
          fun u v huv _ ↦
            ConnectedComponent.sound ((reachable_nonIsolatedSubgraph_iff hS u v).mp ⟨huv⟩))
        (fun v ↦ (fromEdgeSet (S : Set (Sym2 V))).connectedComponentMk v.val)
      left_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with
        | _ v =>
          rw [ConnectedComponent.lift_mk]
          split_ifs <;> simp [ConnectedComponent.lift_mk]
      right_inv := ?_ }
  rintro (c | ⟨v, hv⟩)
  · induction c using ConnectedComponent.ind with
    | _ u =>
      simp only [Sum.elim_inl, ConnectedComponent.lift_mk]
      split_ifs with h
      · rfl
      · exact absurd u.property h
  · simp only [Sum.elim_inr, ConnectedComponent.lift_mk]
    split_ifs; rfl

/-- The rank `|V| - ω(V, S)` of an edge subset equals the rank of its non-isolated subgraph. -/
theorem card_rank_nonIsolatedSubgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) :
    Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent =
      Nat.card (nonIsolatedSubgraph hS).verts -
        Nat.card (nonIsolatedSubgraph hS).coe.ConnectedComponent := by
  classical
  let _ : Fintype (nonIsolatedSubgraph hS).verts := Fintype.ofFinite _
  have hcomp := Nat.card_congr (fromEdgeSetConnectedComponentEquiv hS)
  rw [Nat.card_sum] at hcomp
  have hcompl : Nat.card {v : V // v ∉ nonIsolatedVerts S} +
      Nat.card (nonIsolatedSubgraph hS).verts = Fintype.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have heqv : {v : V // v ∉ nonIsolatedVerts S} ⊕ (nonIsolatedSubgraph hS).verts ≃ V :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun v ↦ if hv : v ∈ nonIsolatedVerts S then Sum.inr ⟨v, hv⟩ else Sum.inl ⟨v, hv⟩
        left_inv := by
          rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> dsimp only <;> split_ifs with h <;>
            first | rfl | exact absurd hv h | exact absurd h hv
        right_inv := fun v ↦ by dsimp only; split_ifs <;> rfl }
    rw [← Fintype.card_sum]
    exact Fintype.card_congr heqv
  have hle₁ : Nat.card (nonIsolatedSubgraph hS).coe.ConnectedComponent ≤
      Nat.card (nonIsolatedSubgraph hS).verts :=
    Nat.card_le_card_of_surjective _ Quot.exists_rep
  omega

private lemma subgraph_eq_nonIsolated_of_no_iso {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] (G' : G.Subgraph) (hiso : G'.coe.HasNoIsolatedVertices) :
    let _ : Fintype G'.edgeSet :=
      Set.Finite.fintype (Set.toFinite G.edgeSet |>.subset G'.edgeSet_subset)
    ∃ hS : G'.edgeSet.toFinset ⊆ G.edgeFinset,
      nonIsolatedSubgraph hS = G' := by
  classical
  let _ : Fintype G'.edgeSet :=
    Set.Finite.fintype (Set.toFinite G.edgeSet |>.subset G'.edgeSet_subset)
  have hsub : G'.edgeSet.toFinset ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (G'.edgeSet_subset (Set.mem_toFinset.mp he))
  refine ⟨hsub, ?_⟩
  ext u v
  · refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hu ↦ ?_⟩
    · rw [fromEdgeSet_adj] at hw
      have hed : s(u, w) ∈ G'.edgeSet := Set.mem_toFinset.mp hw.1
      exact G'.edge_vert hed
    · obtain ⟨⟨w, hw⟩, huw⟩ := hiso ⟨u, hu⟩
      refine ⟨w, ?_⟩
      rw [fromEdgeSet_adj]
      exact ⟨Set.mem_toFinset.mpr huw, fun heq ↦ by subst heq; exact G'.loopless.irrefl u huw⟩
  · change (fromEdgeSet _).Adj u v ↔ G'.Adj u v
    rw [fromEdgeSet_adj, Finset.mem_coe, Set.mem_toFinset, Subgraph.mem_edgeSet]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun heq ↦ by subst heq; exact G'.loopless.irrefl u h⟩⟩

/-- Whitney rank sum representation for the codegree-`r` coefficient of `G.chromaticPolynomial`. -/
theorem rank_fromEdgeSet_eq_iff_coeff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {r : ℕ} (hr : r ≤ Fintype.card V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).coeff (Fintype.card V - r) =
      ∑ S ∈ G.edgeFinset.powerset.filter (fun S : Finset (Sym2 V) ↦
        Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = r),
        (-1 : ℤ) ^ #S := by
  classical
  rw [chromaticPolynomial_eq_sum_powerset_edgeFinset, Polynomial.finsetSum_coeff]
  have hterm : ∀ S ∈ G.edgeFinset.powerset,
      ((-1 : Polynomial ℤ) ^ #S *
          Polynomial.X ^ Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent).coeff
        (Fintype.card V - r) =
        if Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = r
        then (-1 : ℤ) ^ #S else 0 := by
    intro S _
    have hC : (-1 : Polynomial ℤ) ^ #S = Polynomial.C ((-1 : ℤ) ^ #S) := by simp [map_pow]
    rw [hC, Polynomial.coeff_C_mul_X_pow]
    have hle : Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card (α := V)]
      exact Nat.card_le_card_of_surjective _ Quot.exists_rep
    have hiff : Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = Fintype.card V - r ↔
        Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = r := by
      omega
    by_cases h1 : Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = r
    · split_ifs with h2
      · rfl
      · exfalso; exact h2 (hiff.mpr h1).symm
    · split_ifs with h2
      · exfalso; exact h1 (hiff.mp h2.symm)
      · rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]

private lemma iso_hasNoIsolatedVertices {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (hG₁ : G₁.HasNoIsolatedVertices) :
    G₂.HasNoIsolatedVertices := fun w ↦
  let ⟨u, hu⟩ := hG₁ (e.symm w)
  ⟨e u, by simpa using e.map_adj_iff.mpr hu⟩

/-- **Codegree-`r` graph-copy expansion** of the chromatic polynomial: for `r ≤ |V|`,
the coefficient of `X^{|V| - r}` in `P_G(X)` equals
`∑_{c ∈ RankIsoClass r} (-1)^{|E(c)|} copyCount_c(G)`. -/
theorem coeff_chromaticPolynomial_card_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r : ℕ} (hr : r ≤ Fintype.card V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).coeff (Fintype.card V - r) =
      ∑ c : RankIsoClass r, (-1 : ℤ) ^ c.edgeCount * (c.copyCount G : ℤ) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  rw [rank_fromEdgeSet_eq_iff_coeff G hr]
  let GoodS := {S : Finset (Sym2 V) // S ⊆ G.edgeFinset ∧
    Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = r}
  have hsum_sub : (∑ S ∈ G.edgeFinset.powerset.filter (fun S : Finset (Sym2 V) ↦
      Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = r),
      (-1 : ℤ) ^ #S) = ∑ S : GoodS, (-1 : ℤ) ^ #S.val := by
    let Filt := G.edgeFinset.powerset.filter (fun S : Finset (Sym2 V) ↦
      Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = r)
    rw [← Finset.sum_coe_sort Filt]
    refine Fintype.sum_equiv
      { toFun := fun ⟨S, hS⟩ ↦ ⟨S, by
          simp only [Filt, Finset.mem_filter, Finset.mem_powerset] at hS
          exact hS⟩
        invFun := fun ⟨S, hS⟩ ↦ ⟨S, by
          simp only [Filt, Finset.mem_filter, Finset.mem_powerset]
          exact hS⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      _ _ fun ⟨S, hS⟩ ↦ rfl
  rw [hsum_sub]
  let classOf (S : GoodS) : RankIsoClass r :=
    let G' := nonIsolatedSubgraph S.property.1
    let _ : Fintype G'.verts := Fintype.ofFinite _
    let e := Fintype.equivFin G'.verts
    let H : SimpleGraph (Fin (Fintype.card G'.verts)) := G'.coe.comap e.symm
    have hiso_coe := nonIsolatedSubgraph_hasNoIsolatedVertices S.property.1
    have hcoe_iso : G'.coe ≃g H :=
      { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [H] }
    have hiso : H.HasNoIsolatedVertices := iso_hasNoIsolatedVertices hcoe_iso hiso_coe
    have hrank : Fintype.card G'.verts - Nat.card H.ConnectedComponent = r := by
      rw [← Nat.card_congr hcoe_iso.connectedComponentEquiv,
        ← Nat.card_eq_fintype_card (α := G'.verts), ← card_rank_nonIsolatedSubgraph S.property.1]
      exact S.property.2
    have hle : Fintype.card G'.verts ≤ 2 * r := by
      have hcard := card_verts_le_two_mul_rank_of_hasNoIsolatedVertices hiso
      rw [Fintype.card_fin] at hcard
      omega
    RankIsoClass.mk hle H hiso hrank
  rw [← Fintype.sum_fiberwise classOf (fun S : GoodS ↦ (-1 : ℤ) ^ #S.val)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨k, hk, H, hiso, hrank, rfl⟩ := c.exists_graph
  rw [RankIsoClass.edgeCount_mk, RankIsoClass.copyCount_mk, copyCount_eq_natCard_subgraph,
    Nat.card_eq_fintype_card (α := H.edgeSet), Nat.card_eq_fintype_card (α := {G' // _})]
  have hfib_equiv : {S : GoodS // classOf S = RankIsoClass.mk hk H hiso hrank} ≃
      {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} := by
    refine
      { toFun := fun S ↦ ⟨nonIsolatedSubgraph S.val.property.1, by
          have hc := S.property
          dsimp only [classOf] at hc
          rw [RankIsoClass.mk_eq_mk_iff] at hc
          obtain ⟨f⟩ := hc
          let _ : Fintype (nonIsolatedSubgraph S.val.property.1).verts := Fintype.ofFinite _
          let e := Fintype.equivFin (nonIsolatedSubgraph S.val.property.1).verts
          let hcoe : (nonIsolatedSubgraph S.val.property.1).coe ≃g
              ((nonIsolatedSubgraph S.val.property.1).coe.comap e.symm) :=
            { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp }
          exact ⟨(hcoe.trans f).symm⟩⟩
        invFun := fun ⟨G', hG'⟩ ↦ by
          let _ : Fintype G'.edgeSet := Fintype.ofFinite _
          refine ⟨⟨G'.edgeSet.toFinset, fun e he ↦
            mem_edgeFinset.mpr (G'.edgeSet_subset (Set.mem_toFinset.mp he)), ?_⟩, ?_⟩
          · obtain ⟨e⟩ := hG'
            have hisoG' : G'.coe.HasNoIsolatedVertices := iso_hasNoIsolatedVertices e hiso
            obtain ⟨hsub, hG'_eq⟩ := subgraph_eq_nonIsolated_of_no_iso G' hisoG'
            rw [card_rank_nonIsolatedSubgraph hsub, hG'_eq]
            have heq_card : Nat.card G'.verts = k := by
              rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
            have heq_comp : Nat.card G'.coe.ConnectedComponent = Nat.card H.ConnectedComponent :=
              (Nat.card_congr e.connectedComponentEquiv).symm
            rw [heq_card, heq_comp, hrank]
          · obtain ⟨e⟩ := hG'
            have hisoG' : G'.coe.HasNoIsolatedVertices := iso_hasNoIsolatedVertices e hiso
            obtain ⟨hsub, hG'_eq⟩ := subgraph_eq_nonIsolated_of_no_iso G' hisoG'
            dsimp only [classOf]
            rw [RankIsoClass.mk_eq_mk_iff]
            let _ : Fintype (nonIsolatedSubgraph hsub).verts := Fintype.ofFinite _
            let e' := Fintype.equivFin (nonIsolatedSubgraph hsub).verts
            let hcoe : (nonIsolatedSubgraph hsub).coe ≃g
                ((nonIsolatedSubgraph hsub).coe.comap e'.symm) :=
              { toEquiv := e', map_rel_iff' := fun {a b} ↦ by simp }
            have hcoeG' : (nonIsolatedSubgraph hsub).coe ≃g G'.coe := by
              rw [hG'_eq]
            exact ⟨hcoe.symm.trans (hcoeG'.trans e.symm)⟩
        left_inv := fun S ↦ by
          apply Subtype.ext; apply Subtype.ext
          let _ : Fintype (nonIsolatedSubgraph S.val.property.1).edgeSet := Fintype.ofFinite _
          exact nonIsolatedSubgraph_edgeSet_toFinset S.val.property.1
        right_inv := fun ⟨G', hG'⟩ ↦ by
          apply Subtype.ext
          obtain ⟨e⟩ := hG'
          exact (subgraph_eq_nonIsolated_of_no_iso G'
            (iso_hasNoIsolatedVertices e hiso)).2 }
  have hval : ∀ S : {S : GoodS // classOf S = RankIsoClass.mk hk H hiso hrank},
      (-1 : ℤ) ^ #S.val.val = (-1 : ℤ) ^ Fintype.card H.edgeSet := by
    intro S
    have hc := S.property
    dsimp only [classOf] at hc
    rw [RankIsoClass.mk_eq_mk_iff] at hc
    obtain ⟨f⟩ := hc
    let _ : Fintype (nonIsolatedSubgraph S.val.property.1).verts := Fintype.ofFinite _
    let e := Fintype.equivFin (nonIsolatedSubgraph S.val.property.1).verts
    let hcoe : (nonIsolatedSubgraph S.val.property.1).coe ≃g
        ((nonIsolatedSubgraph S.val.property.1).coe.comap e.symm) :=
      { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp }
    rw [← nonIsolatedSubgraph_card_edgeSet S.val.property.1, edgeCount_congr_iso (hcoe.trans f),
      Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl fun S _ ↦ hval S, Finset.sum_const, Finset.card_univ,
    Fintype.card_congr hfib_equiv, nsmul_eq_mul, mul_comm]

end CodegreeExpansion

end SimpleGraph
