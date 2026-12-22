module

public import PaperLib.Combinatorics.GraphFactor.ParityFactor
public import Mathlib.Combinatorics.SimpleGraph.Tutte

import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Variable-Capacity Amahashi Blow-Up Graph and $(0, h)$-Parity Factor Theorem

This module constructs the variable-capacity Amahashi blow-up graph $G^*_h$ associated to a simple
graph $G$ on a vertex type $V$ and a capacity function $h : V \to \mathbb{N}$, establishes that
every perfect matching of $G^*_h$ projects to a $(0, h)$-parity factor of $G$, reduces arbitrary
Tutte violators of $G^*_h$ to fiber-saturated blow-up subsets $U_S$, bounds the odd-component count
of $G^*_h - U_S$ by the $h$-odd component count of $G - S$, and deduces the Tutte-type
characterization of $(0, h)$-parity factors on finite graphs.

## Main declarations

- `SimpleGraph.HAmahashiVert`, `SimpleGraph.hAmahashiGraph`, `SimpleGraph.hAmahashiGraph_def`,
  `SimpleGraph.hAmahashiGraph_adj_inl_inl`, `SimpleGraph.hAmahashiGraph_adj_inl_inr`,
  `SimpleGraph.hAmahashiGraph_adj_inr_inl`, `SimpleGraph.hAmahashiGraph_adj_inr_inr`: vertex type
  and adjacency relation of the variable-capacity Amahashi blow-up graph $G^*_h$.
- `SimpleGraph.hAmahashiBlowupSet`, `SimpleGraph.hAmahashiBlowupSet_def`,
  `SimpleGraph.inl_mem_hAmahashiBlowupSet`, `SimpleGraph.inr_notMem_hAmahashiBlowupSet`,
  `SimpleGraph.ncard_hAmahashiBlowupSet`: fiber-saturated vertex blow-up set $U_S$ and its
  cardinality $\sum_{v \in S} h(v)$.
- `SimpleGraph.factorOfHAmahashiSubgraph`, `SimpleGraph.factorOfHAmahashiSubgraph_adj`,
  `SimpleGraph.factorOfHAmahashiSubgraph_le`: spanning subgraph of $G$ extracted from a subgraph of
  $G^*_h$ by retaining edges whose dart pairs are not matched to each other.
- `SimpleGraph.isZeroHParityFactor_factorOfHAmahashiSubgraph`: every perfect matching of $G^*_h$
  induces a $(0, h)$-parity factor of $G$.
- `SimpleGraph.isTutteViolator_hAmahashiGraph_sdiff_inr`,
  `SimpleGraph.isTutteViolator_hAmahashiGraph_sdiff_inl`,
  `SimpleGraph.exists_isTutteViolator_hAmahashiBlowupSet`: single-vertex Tutte violator reduction
  to fiber-saturated blow-up sets $U_S$ with $h(v) > 0$ for all $v \notin S$.
- `SimpleGraph.oddComponentsCard_hAmahashiBlowupSet_le`: odd components of $G^*_h - U_S$ inject
  into $h$-odd components of $G - S$ whenever $h(v) > 0$ for all $v \notin S$.
- `SimpleGraph.hasZeroHParityFactor_of_forall_finset_oddHComponentsCard_le`: Tutte-type sufficiency
  criterion for the existence of a $(0, h)$-parity factor on a finite graph.
- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 3`.
-/

@[expose] public section

namespace SimpleGraph

section Helpers

private theorem even_ncard_of_involutive {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → α) (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_ne : ∀ x ∈ s, f x ≠ x) : Even s.ncard := by
  suffices ∀ n : ℕ, ∀ t : Set α, t.Finite → t.ncard = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even n from
    this s.ncard s hs rfl hf_mem hf_inv hf_ne
  intro n
  refine Nat.strongRecOn n fun n ih t ht hcard hmem hinv hne ↦ ?_
  rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Set.ncard_empty] at hcard; subst hcard; exact ⟨0, rfl⟩
  · let p : Set α := {x, f x}
    have hp_sub : p ⊆ t := by
      intro y hy; rcases hy with rfl | rfl
      · exact hx
      · exact hmem x hx
    have hp_card : p.ncard = 2 := Set.ncard_pair (hne x hx).symm
    let t' : Set α := t \ p
    have ht'_fin : t'.Finite := ht.sdiff
    have hsum : t'.ncard + 2 = n := by
      rw [← hp_card, ← Set.ncard_union_eq Set.disjoint_sdiff_left ht'_fin (Set.toFinite p),
        Set.sdiff_union_of_subset hp_sub, hcard]
    have ht'_mem : ∀ y ∈ t', f y ∈ t' := by
      intro y ⟨hyt, hyp⟩
      refine ⟨hmem y hyt, fun hfy ↦ ?_⟩
      rcases hfy with hfx | hffx
      · have hy : y = f x := by rw [← hinv y hyt, hfx]
        exact hyp (Or.inr hy)
      · have hy : y = x := by rw [← hinv y hyt, hffx, hinv x hx]
        exact hyp (Or.inl hy)
    obtain ⟨r, hr⟩ := ih t'.ncard (by omega) t' ht'_fin rfl ht'_mem
      (fun y hy ↦ hinv y hy.1) (fun y hy ↦ hne y hy.1)
    exact ⟨r + 1, by omega⟩

private theorem ncard_le_two_of_forall_triple {α : Type*} {s : Set α} (hs : s.Finite)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a = b ∨ a = c ∨ b = c) : s.ncard ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (s := s) (by omega)
  have hb_card : (s \ {a}).ncard = s.ncard - 1 := by
    have := Set.ncard_sdiff_singleton_add_one ha hs; omega
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ s, b ≠ a := by
    obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (s := s \ {a}) (by omega)
    exact ⟨b, hb.1, hb.2⟩
  have hc_card : ((s \ {a}) \ {b}).ncard = (s \ {a}).ncard - 1 := by
    have := Set.ncard_sdiff_singleton_add_one (s := s \ {a}) ⟨hb, hba⟩ hs.sdiff; omega
  obtain ⟨c, ⟨hc, hca⟩, hcb⟩ := Set.nonempty_of_ncard_ne_zero (s := (s \ {a}) \ {b}) (by omega)
  rcases h a ha b hb c hc with rfl | rfl | rfl
  · exact hba rfl
  · exact hca rfl
  · exact hcb rfl

private theorem deleteVerts_top_coe_adj {W : Type*} {H : SimpleGraph W} {U : Set W}
    {a b : ((⊤ : H.Subgraph).deleteVerts U).verts} :
    ((⊤ : H.Subgraph).deleteVerts U).coe.Adj a b ↔ H.Adj a.val b.val := by
  change ((⊤ : H.Subgraph).deleteVerts U).Adj a.val b.val ↔ H.Adj a.val b.val
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj,
    fun hadj ↦ ⟨Set.mem_univ _, a.property.2, Set.mem_univ _, b.property.2, hadj⟩⟩

private theorem finite_dart {V : Type*} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective Dart.toProd Dart.toProd_injective

end Helpers

section AmahashiBlowup

variable {V : Type*}

/-- The vertex type of the variable-capacity Amahashi blow-up graph $G^*_h$: a disjoint union of
a clique fiber `Fin (h v)` for each vertex `v : V` and the set of darts `G.Dart`. -/
abbrev HAmahashiVert (G : SimpleGraph V) (h : V → ℕ) :=
  (Σ v : V, Fin (h v)) ⊕ G.Dart

private theorem finite_hAmahashiVert [Finite V] (G : SimpleGraph V) (h : V → ℕ) :
    Finite (HAmahashiVert G h) := by
  have : Finite G.Dart := finite_dart G
  infer_instance

/-- The variable-capacity Amahashi blow-up graph $G^*_h$ associated to `G` and `h : V → ℕ`.
Each vertex `v : V` is replaced by a clique `{inl ⟨v, i⟩ | i : Fin (h v)}` completely joined to all
outgoing darts `{inr d | d.fst = v}`, and each dart `inr d` is adjacent to its reversal
`inr d.symm`. -/
def hAmahashiGraph (G : SimpleGraph V) (h : V → ℕ) : SimpleGraph (HAmahashiVert G h) where
  Adj
    | .inl p, .inl q => p.1 = q.1 ∧ p ≠ q
    | .inl p, .inr d => d.fst = p.1
    | .inr d, .inl p => d.fst = p.1
    | .inr d₁, .inr d₂ => d₂ = d₁.symm
  symm.symm := by
    rintro (p | d₁) (q | d₂) hadj
    · exact ⟨hadj.1.symm, hadj.2.symm⟩
    · exact hadj
    · exact hadj
    · subst hadj; exact (Dart.symm_symm d₁).symm
  loopless.irrefl := by
    rintro (p | d) hadj
    · exact hadj.2 rfl
    · exact d.symm_ne hadj.symm

theorem hAmahashiGraph_def (G : SimpleGraph V) (h : V → ℕ) :
    (G.hAmahashiGraph h).Adj = fun x y ↦ match x, y with
      | .inl p, .inl q => p.1 = q.1 ∧ p ≠ q
      | .inl p, .inr d => d.fst = p.1
      | .inr d, .inl p => d.fst = p.1
      | .inr d₁, .inr d₂ => d₂ = d₁.symm := rfl

@[simp, grind =]
theorem hAmahashiGraph_adj_inl_inl (G : SimpleGraph V) (h : V → ℕ) (p q : Σ v : V, Fin (h v)) :
    (G.hAmahashiGraph h).Adj (.inl p) (.inl q) ↔ p.1 = q.1 ∧ p ≠ q := Iff.rfl

@[simp, grind =]
theorem hAmahashiGraph_adj_inl_inr (G : SimpleGraph V) (h : V → ℕ) (p : Σ v : V, Fin (h v))
    (d : G.Dart) : (G.hAmahashiGraph h).Adj (.inl p) (.inr d) ↔ d.fst = p.1 := Iff.rfl

@[simp, grind =]
theorem hAmahashiGraph_adj_inr_inl (G : SimpleGraph V) (h : V → ℕ) (d : G.Dart)
    (p : Σ v : V, Fin (h v)) : (G.hAmahashiGraph h).Adj (.inr d) (.inl p) ↔ d.fst = p.1 := Iff.rfl

@[simp, grind =]
theorem hAmahashiGraph_adj_inr_inr (G : SimpleGraph V) (h : V → ℕ) (d₁ d₂ : G.Dart) :
    (G.hAmahashiGraph h).Adj (.inr d₁) (.inr d₂) ↔ d₂ = d₁.symm := Iff.rfl

/-- The fiber-saturated vertex subset $U_S \subseteq V(G^*_h)$ consisting of all clique-fiber
vertices over `S : Set V`. -/
def hAmahashiBlowupSet (G : SimpleGraph V) (h : V → ℕ) (S : Set V) : Set (HAmahashiVert G h) :=
  Sum.inl '' {p : Σ v : V, Fin (h v) | p.1 ∈ S}

theorem hAmahashiBlowupSet_def (G : SimpleGraph V) (h : V → ℕ) (S : Set V) :
    G.hAmahashiBlowupSet h S = Sum.inl '' {p : Σ v : V, Fin (h v) | p.1 ∈ S} := rfl

@[simp, grind =]
theorem inl_mem_hAmahashiBlowupSet (G : SimpleGraph V) (h : V → ℕ) (S : Set V)
    (p : Σ v : V, Fin (h v)) :
    (.inl p : HAmahashiVert G h) ∈ G.hAmahashiBlowupSet h S ↔ p.1 ∈ S := by
  simp [hAmahashiBlowupSet_def]

@[simp]
theorem inr_notMem_hAmahashiBlowupSet (G : SimpleGraph V) (h : V → ℕ) (S : Set V) (d : G.Dart) :
    (.inr d : HAmahashiVert G h) ∉ G.hAmahashiBlowupSet h S := by
  simp [hAmahashiBlowupSet_def]

/-- The cardinality of the blow-up set $U_S$ for a finite vertex subset `S` equals
$\sum_{v \in S} h(v)$. -/
theorem ncard_hAmahashiBlowupSet (G : SimpleGraph V) (h : V → ℕ) (S : Finset V) :
    (G.hAmahashiBlowupSet h (S : Set V)).ncard = ∑ v ∈ S, h v := by
  rw [hAmahashiBlowupSet_def, Set.ncard_image_of_injective _ Sum.inl_injective]
  have hcoe : {p : Σ v : V, Fin (h v) | p.1 ∈ (S : Set V)} =
      ((S.sigma fun v ↦ (Finset.univ : Finset (Fin (h v))) : Finset (Σ v : V, Fin (h v))) :
        Set (Σ v : V, Fin (h v))) := by
    ext ⟨v, i⟩; simp
  rw [hcoe, Set.ncard_coe_finset, Finset.card_sigma]
  simp

/-- The spanning subgraph of `G` associated to a subgraph `M` of $G^*_h$: an edge `{u, v}` of `G`
is retained if and only if its opposite darts are not matched to each other in `M`. -/
def factorOfHAmahashiSubgraph (G : SimpleGraph V) (h : V → ℕ)
    (M : (G.hAmahashiGraph h).Subgraph) : SimpleGraph V where
  Adj u v := ∃ d : G.Dart, d.fst = u ∧ d.snd = v ∧ ¬ M.Adj (.inr d) (.inr d.symm)
  symm.symm := by
    rintro u v ⟨d, rfl, rfl, hnot⟩
    refine ⟨d.symm, rfl, rfl, fun hadj ↦ hnot ?_⟩
    rw [Dart.symm_symm] at hadj
    exact hadj.symm
  loopless.irrefl := by
    rintro u ⟨d, rfl, hsnd, -⟩
    exact d.fst_ne_snd hsnd.symm

@[simp, grind =]
theorem factorOfHAmahashiSubgraph_adj (G : SimpleGraph V) (h : V → ℕ)
    (M : (G.hAmahashiGraph h).Subgraph) (u v : V) :
    (G.factorOfHAmahashiSubgraph h M).Adj u v ↔
      ∃ d : G.Dart, d.fst = u ∧ d.snd = v ∧ ¬ M.Adj (.inr d) (.inr d.symm) := Iff.rfl

/-- Every subgraph extracted via `SimpleGraph.factorOfHAmahashiSubgraph` is a spanning subgraph of
`G`. -/
theorem factorOfHAmahashiSubgraph_le (G : SimpleGraph V) (h : V → ℕ)
    (M : (G.hAmahashiGraph h).Subgraph) : G.factorOfHAmahashiSubgraph h M ≤ G := by
  rintro u v ⟨d, rfl, rfl, -⟩
  exact d.adj

end AmahashiBlowup

section PerfectMatchingToFactor

variable {V : Type*}

/-- Every perfect matching `M` of the variable-capacity Amahashi blow-up graph $G^*_h$ projects via
`SimpleGraph.factorOfHAmahashiSubgraph` to a $(0, h)$-parity factor of `G`. -/
theorem isZeroHParityFactor_factorOfHAmahashiSubgraph {G : SimpleGraph V} {h : V → ℕ}
    {M : (G.hAmahashiGraph h).Subgraph} (hM : M.IsPerfectMatching) :
    (G.factorOfHAmahashiSubgraph h M).IsZeroHParityFactor h G := by
  classical
  refine isZeroHParityFactor_iff.mpr ⟨G.factorOfHAmahashiSubgraph_le h M, fun v ↦ ?_⟩
  let A : Set (Fin (h v)) := {i | ∃ d : G.Dart, M.Adj (.inl ⟨v, i⟩) (.inr d)}
  let B : Set (Fin (h v)) := Aᶜ
  have hdeg_eq : ((G.factorOfHAmahashiSubgraph h M).neighborSet v).ncard = A.ncard := by
    have h_toNeighbor : ∀ i : A,
        (G.factorOfHAmahashiSubgraph h M).Adj v i.property.choose.snd := fun i ↦ by
      have hd : M.Adj (.inl ⟨v, i.val⟩) (.inr i.property.choose) := i.property.choose_spec
      have hfst : i.property.choose.fst = v := (hAmahashiGraph_adj_inl_inr G h _ _).mp hd.adj_sub
      refine ⟨i.property.choose, hfst, rfl, fun hsymm ↦ ?_⟩
      cases hM.1.eq_of_adj_right hd hsymm.symm
    have h_toFiber : ∀ u : (G.factorOfHAmahashiSubgraph h M).neighborSet v,
        ∃ i : Fin (h v), M.Adj (.inl ⟨v, i⟩) (.inr ⟨(v, u.val),
          G.factorOfHAmahashiSubgraph_le h M u.property⟩) := fun u ↦ by
      let d : G.Dart := ⟨(v, u.val), G.factorOfHAmahashiSubgraph_le h M u.property⟩
      have hnot : ¬ M.Adj (.inr d) (.inr d.symm) := by
        obtain ⟨d', hfst, hsnd, hnot'⟩ := u.property
        have hdeq : d' = d := Dart.ext _ _ (Prod.ext hfst hsnd)
        exact hdeq ▸ hnot'
      obtain ⟨w, hdw, -⟩ := hM.1 (hM.2 (.inr d))
      rcases w with ⟨v', i⟩ | d₂
      · have hv' : v = v' := (hAmahashiGraph_adj_inr_inl G h d ⟨v', i⟩).mp hdw.adj_sub
        subst hv'; exact ⟨i, hdw.symm⟩
      · have hd₂ : d₂ = d.symm := (hAmahashiGraph_adj_inr_inr G h d d₂).mp hdw.adj_sub
        subst hd₂; exact (hnot hdw).elim
    let e : A ≃ (G.factorOfHAmahashiSubgraph h M).neighborSet v :=
      { toFun := fun i ↦ ⟨i.property.choose.snd, h_toNeighbor i⟩
        invFun := fun u ↦ ⟨(h_toFiber u).choose, ⟨_, (h_toFiber u).choose_spec⟩⟩
        left_inv := fun i ↦ by
          apply Subtype.ext
          have hd : M.Adj (.inl ⟨v, i.val⟩) (.inr i.property.choose) := i.property.choose_spec
          have hfst : i.property.choose.fst = v :=
              (hAmahashiGraph_adj_inl_inr G h _ _).mp hd.adj_sub
          have hdeq : (⟨(v, i.property.choose.snd),
              G.factorOfHAmahashiSubgraph_le h M (h_toNeighbor i)⟩ : G.Dart) = i.property.choose :=
            Dart.ext _ _ (Prod.ext hfst.symm rfl)
          have hchoose : M.Adj (.inl ⟨v,
              (h_toFiber ⟨i.property.choose.snd, h_toNeighbor i⟩).choose⟩)
              (.inr i.property.choose) := by
            convert (h_toFiber ⟨i.property.choose.snd, h_toNeighbor i⟩).choose_spec using 2
            exact hdeq.symm
          exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hM.1.eq_of_adj_right hchoose hd))).2
        right_inv := fun u ↦ by
          apply Subtype.ext
          let d : G.Dart := ⟨(v, u.val), G.factorOfHAmahashiSubgraph_le h M u.property⟩
          let i := (h_toFiber u).choose
          have hi : M.Adj (.inl ⟨v, i⟩) (.inr d) := (h_toFiber u).choose_spec
          have hmem : i ∈ A := ⟨d, hi⟩
          have heq : hmem.choose = d := Sum.inr.inj (hM.1.eq_of_adj_left hmem.choose_spec hi)
          exact congrArg (fun x : G.Dart ↦ x.snd) heq }
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e.symm
  have hB_partner : ∀ i ∈ B, ∃ j : Fin (h v), M.Adj (.inl ⟨v, i⟩) (.inl ⟨v, j⟩) ∧ j ∈ B ∧
      j ≠ i := by
    intro i hiB
    obtain ⟨w, hiw, -⟩ := hM.1 (hM.2 (.inl ⟨v, i⟩))
    rcases w with ⟨v', j⟩ | d
    · have hadj := (hAmahashiGraph_adj_inl_inl G h ⟨v, i⟩ ⟨v', j⟩).mp hiw.adj_sub
      have hv' : v' = v := hadj.1.symm
      subst hv'
      refine ⟨j, hiw, fun ⟨d, hjd⟩ ↦ ?_, fun hjeq ↦ hadj.2 (by rw [hjeq])⟩
      cases hM.1.eq_of_adj_left hjd hiw.symm
    · exact (hiB ⟨d, hiw⟩).elim
  let τ : Fin (h v) → Fin (h v) := fun i ↦ if hi : i ∈ B then (hB_partner i hi).choose else i
  have hB_even : Even B.ncard := by
    refine even_ncard_of_involutive (Set.toFinite B) τ ?_ ?_ ?_
    · intro i hi; simp only [τ, hi, ↓reduceDIte]; exact (hB_partner i hi).choose_spec.2.1
    · intro i hi
      have hspec := (hB_partner i hi).choose_spec
      have hj : τ i ∈ B := by simp only [τ, hi, ↓reduceDIte]; exact hspec.2.1
      have hspec2 := (hB_partner (τ i) hj).choose_spec
      simp only [τ, hi, ↓reduceDIte, hspec.2.1] at hspec2 ⊢
      exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hM.1.eq_of_adj_left hspec2.1 hspec.1.symm))).2
    · intro i hi; simp only [τ, hi, ↓reduceDIte]; exact (hB_partner i hi).choose_spec.2.2
  have hsum : A.ncard + B.ncard = h v := by
    rw [Set.ncard_add_ncard_compl A, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨r, hr⟩ := hB_even
  rw [hdeg_eq]
  refine ⟨by omega, ?_⟩
  rw [Nat.ModEq]
  omega

end PerfectMatchingToFactor

section TutteViolatorReduction

variable {V : Type*}

private def deleteVertsInclHom {W : Type*} (H : SimpleGraph W) (U : Set W) (x : W) :
    ((⊤ : H.Subgraph).deleteVerts U).coe →g ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe where
  toFun y := ⟨y.val, ⟨Set.mem_univ _, fun hy ↦ y.property.2 hy.1⟩⟩
  map_rel' hadj :=
    (deleteVerts_top_coe_adj (U := U \ {x})).mpr ((deleteVerts_top_coe_adj (U := U)).mp hadj)

private theorem deleteVertsInclHom_injective {W : Type*} (H : SimpleGraph W) (U : Set W) (x : W) :
    Function.Injective (deleteVertsInclHom H U x) := fun _ _ hab ↦
  Subtype.ext (congrArg (fun z : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).verts ↦ z.val) hab)

private theorem supp_map_deleteVertsInclHom {W : Type*} {H : SimpleGraph W} {U : Set W} {x : W}
    {C : ((⊤ : H.Subgraph).deleteVerts U).coe.ConnectedComponent}
    (hCN : ¬ ∃ y : ((⊤ : H.Subgraph).deleteVerts U).verts, y ∈ C.supp ∧ H.Adj x y.val) :
    (C.map (deleteVertsInclHom H U x)).supp = deleteVertsInclHom H U x '' C.supp := by
  let ι := deleteVertsInclHom H U x
  have hwalk : ∀ {a z : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).verts},
      ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe.Walk a z →
      (∃ y, y ∈ C.supp ∧ a = ι y) → ∃ y', y' ∈ C.supp ∧ z = ι y' := by
    intro a z p
    induction p with
    | nil => exact id
    | @cons a b z hab p ih =>
      rintro ⟨y, hyC, rfl⟩
      have hb_ne : b.val ≠ x := fun hbx ↦ hCN ⟨y, hyC, by
        have h : H.Adj y.val b.val := (deleteVerts_top_coe_adj (U := U \ {x})).mp hab
        rw [hbx] at h; exact h.symm⟩
      let y₁ : ((⊤ : H.Subgraph).deleteVerts U).verts :=
        ⟨b.val, ⟨Set.mem_univ _, fun hbU ↦ b.property.2 ⟨hbU, hb_ne⟩⟩⟩
      have hyy₁ : ((⊤ : H.Subgraph).deleteVerts U).coe.Adj y y₁ :=
        (deleteVerts_top_coe_adj (U := U)).mpr ((deleteVerts_top_coe_adj (U := U \ {x})).mp hab)
      have hy₁C : y₁ ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hyC ⊢
        exact (ConnectedComponent.sound hyy₁.reachable).symm.trans hyC
      exact ih ⟨y₁, hy₁C, Subtype.ext rfl⟩
  ext z
  constructor
  · intro hz
    obtain ⟨y, hyC⟩ := C.nonempty_supp
    have hC : ((⊤ : H.Subgraph).deleteVerts U).coe.connectedComponentMk y = C :=
      (ConnectedComponent.mem_supp_iff _ _).mp hyC
    have hreach : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe.Reachable (ι y) z := by
      rw [← ConnectedComponent.eq, (ConnectedComponent.mem_supp_iff _ _).mp hz, ← hC]; rfl
    obtain ⟨p⟩ := hreach
    obtain ⟨y', hy'C, rfl⟩ := hwalk p ⟨y, hyC, rfl⟩
    exact ⟨y', hy'C, rfl⟩
  · rintro ⟨y, hyC, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff _ _).mp hyC]
    rfl

private theorem isTutteViolator_sdiff_singleton_of_ncard_neighborComponents_le_two
    {W : Type*} [Finite W] {H : SimpleGraph W} {U : Set W} {x : W}
    (hU : H.IsTutteViolator U) (hx : x ∈ U)
    (hN : ({C : ((⊤ : H.Subgraph).deleteVerts U).coe.ConnectedComponent |
      ∃ y : ((⊤ : H.Subgraph).deleteVerts U).verts, y ∈ C.supp ∧ H.Adj x y.val}).ncard ≤ 2) :
    H.IsTutteViolator (U \ {x}) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let HU := ((⊤ : H.Subgraph).deleteVerts U).coe
  let HU' := ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe
  let N : Set HU.ConnectedComponent :=
    {C | ∃ y : ((⊤ : H.Subgraph).deleteVerts U).verts, y ∈ C.supp ∧ H.Adj x y.val}
  let ι := deleteVertsInclHom H U x
  have hι_inj := deleteVertsInclHom_injective H U x
  let x' : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).verts :=
    ⟨x, ⟨Set.mem_univ _, fun h ↦ h.2 rfl⟩⟩
  let Kx : HU'.ConnectedComponent := HU'.connectedComponentMk x'
  let φ : HU.ConnectedComponent → HU'.ConnectedComponent := ConnectedComponent.map ι
  have hφ_in : ∀ C ∈ N, φ C = Kx := by
    rintro C ⟨y, hyC, hxy⟩
    rw [← (ConnectedComponent.mem_supp_iff _ _).mp hyC]
    exact ConnectedComponent.sound ((deleteVerts_top_coe_adj (U := U \ {x})).mpr hxy.symm).reachable
  have hφ_ne_Kx : ∀ {C : HU.ConnectedComponent}, C ∉ N → φ C ≠ Kx := by
    intro C hCN hEq
    have hxmem : x' ∈ (φ C).supp := by rw [hEq, ConnectedComponent.mem_supp_iff]
    rw [supp_map_deleteVertsInclHom hCN] at hxmem
    obtain ⟨y, -, hyx⟩ := hxmem
    exact y.property.2 (congrArg Subtype.val hyx ▸ hx)
  have hφ_injOn : Set.InjOn φ Nᶜ := by
    intro C₁ hC₁ C₂ hC₂ hEq
    obtain ⟨y, hy₁⟩ := C₁.nonempty_supp
    have hmem : ι y ∈ (φ C₂).supp := by
      rw [← hEq, supp_map_deleteVertsInclHom hC₁]; exact ⟨y, hy₁, rfl⟩
    rw [supp_map_deleteVertsInclHom hC₂] at hmem
    obtain ⟨y', hy₂, hyy'⟩ := hmem
    rw [hι_inj hyy'] at hy₂
    exact ConnectedComponent.eq_of_common_vertex hy₁ hy₂
  have hKx_supp : Kx.supp = insert x' (⋃ C ∈ N, ι '' C.supp) := by
    ext z
    constructor
    · intro hz
      by_cases hzx : z = x'
      · exact Or.inl hzx
      · refine Or.inr ?_
        let y : ((⊤ : H.Subgraph).deleteVerts U).verts :=
          ⟨z.val, ⟨Set.mem_univ _, fun hzU ↦ z.property.2 ⟨hzU, fun h ↦ hzx (Subtype.ext h)⟩⟩⟩
        let C : HU.ConnectedComponent := HU.connectedComponentMk y
        have hφC : φ C = Kx := by rw [← (ConnectedComponent.mem_supp_iff _ _).mp hz]; rfl
        have hCN : C ∈ N := by_contra fun hnot ↦ hφ_ne_Kx hnot hφC
        exact Set.mem_biUnion hCN
          ⟨y, (ConnectedComponent.mem_supp_iff C y).mpr rfl, Subtype.ext rfl⟩
    · rintro (rfl | hz)
      · exact (ConnectedComponent.mem_supp_iff Kx x').mpr rfl
      · obtain ⟨C, hCN, y, hyC, rfl⟩ := Set.mem_iUnion₂.mp hz
        rw [ConnectedComponent.mem_supp_iff, ← hφ_in C hCN,
          ← (ConnectedComponent.mem_supp_iff _ _).mp hyC]
        rfl
  let O_out : Set HU.ConnectedComponent := HU.oddComponents \ N
  let O_in : Set HU.ConnectedComponent := HU.oddComponents ∩ N
  have hHU_split : HU.oddComponents.ncard = O_out.ncard + O_in.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_inter]
  have hO_out_le : O_out.ncard ≤ (HU'.oddComponents \ {Kx}).ncard := by
    let g : O_out → (HU'.oddComponents \ {Kx} : Set HU'.ConnectedComponent) := fun ⟨C, hCodd, hCN⟩ ↦
      ⟨φ C, by
        refine ⟨?_, hφ_ne_Kx hCN⟩
        change Odd (φ C).supp.ncard
        rw [supp_map_deleteVertsInclHom hCN, Set.ncard_image_of_injective _ hι_inj]
        exact hCodd⟩
    have hg_inj : Function.Injective g := fun ⟨C₁, _, h₁⟩ ⟨C₂, _, h₂⟩ hEq ↦
      Subtype.ext (hφ_injOn h₁ h₂ (congrArg Subtype.val hEq))
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective g hg_inj
  have hO_in_le : O_in.ncard ≤ 2 :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans hN
  have hodd_bound : HU.oddComponents.ncard ≤ HU'.oddComponents.ncard + 1 := by
    by_cases h2 : O_in.ncard ≤ 1
    · have hle' : (HU'.oddComponents \ {Kx}).ncard ≤ HU'.oddComponents.ncard :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
      omega
    · have hO_in_eq2 : O_in.ncard = 2 := by omega
      have hKx_card : Kx.supp.ncard = 1 + ∑ C ∈ N.toFinset, C.supp.ncard := by
        rw [Set.ncard_eq_toFinset_card' Kx.supp]
        have hfin_eq : Kx.supp.toFinset =
            insert x' (N.toFinset.biUnion fun C ↦ (ι '' C.supp).toFinset) := by
          ext z; simp [hKx_supp]
        rw [hfin_eq, Finset.card_insert_of_notMem]
        · rw [Finset.card_biUnion]
          · rw [add_comm]; congr 1
            refine Finset.sum_congr rfl fun C _ ↦ ?_
            rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ hι_inj]
          · intro C₁ _ C₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro z hz₁ hz₂
            rw [Set.mem_toFinset] at hz₁ hz₂
            obtain ⟨y₁, hy₁, rfl⟩ := hz₁
            obtain ⟨y₂, hy₂, hy⟩ := hz₂
            rw [hι_inj hy] at hy₂
            exact hne (ConnectedComponent.eq_of_common_vertex hy₁ hy₂)
        · simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_image, not_exists, not_and]
          intro C _ y _ hyx
          exact y.property.2 (congrArg Subtype.val hyx ▸ hx)
      have hKx_odd : Kx ∈ HU'.oddComponents := by
        change Odd Kx.supp.ncard
        rw [hKx_card]
        have heven_sum : Even (∑ C ∈ N.toFinset, C.supp.ncard) := by
          rw [← Nat.not_odd_iff_even, Finset.odd_sum_iff_odd_card_odd]
          have hfilt : (N.toFinset.filter fun C ↦ Odd C.supp.ncard) = O_in.toFinset := by
            ext C
            rw [Finset.mem_filter, Set.mem_toFinset, Set.mem_toFinset]
            exact ⟨fun ⟨hNC, hO⟩ ↦ ⟨hO, hNC⟩, fun ⟨hO, hNC⟩ ↦ ⟨hNC, hO⟩⟩
          rw [hfilt, ← Set.ncard_eq_toFinset_card', hO_in_eq2]
          decide
        obtain ⟨r, hr⟩ := heven_sum
        exact ⟨r, by omega⟩
      have hdiff_add : (HU'.oddComponents \ {Kx}).ncard + 1 = HU'.oddComponents.ncard :=
        Set.ncard_sdiff_singleton_add_one hKx_odd (Set.toFinite _)
      omega
  have hU_card : (U \ {x}).ncard + 1 = U.ncard :=
    Set.ncard_sdiff_singleton_add_one hx (Set.toFinite U)
  change (U \ {x}).ncard < HU'.oddComponents.ncard
  change U.ncard < HU.oddComponents.ncard at hU
  omega

/-- Deleting a dart vertex `.inr d` from a Tutte violator `U` of $G^*_h$ yields another Tutte
violator, since `.inr d` meets at most two components of $G^*_h - U$. -/
theorem isTutteViolator_hAmahashiGraph_sdiff_inr [Finite V] {G : SimpleGraph V} {h : V → ℕ}
    {U : Set (HAmahashiVert G h)} (hU : (G.hAmahashiGraph h).IsTutteViolator U) {d : G.Dart}
    (hd : (.inr d : HAmahashiVert G h) ∈ U) :
    (G.hAmahashiGraph h).IsTutteViolator (U \ {.inr d}) := by
  have : Finite (HAmahashiVert G h) := finite_hAmahashiVert G h
  refine isTutteViolator_sdiff_singleton_of_ncard_neighborComponents_le_two hU hd ?_
  refine ncard_le_two_of_forall_triple (Set.toFinite _) ?_
  let HU := ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).coe
  have hsame_inl : ∀ {Ca Cb : HU.ConnectedComponent}
      {ya yb : ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).verts},
      ya ∈ Ca.supp → yb ∈ Cb.supp →
      (G.hAmahashiGraph h).Adj (.inr d) ya.val → (G.hAmahashiGraph h).Adj (.inr d) yb.val →
      ∀ {pa pb : Σ v : V, Fin (h v)}, ya.val = .inl pa → yb.val = .inl pb → Ca = Cb := by
    intro Ca Cb ya yb hya hyb hadja hadjb pa pb hpa hpb
    rw [hpa] at hadja; rw [hpb] at hadjb
    have hfst : pa.1 = pb.1 :=
      ((hAmahashiGraph_adj_inr_inl G h d pa).mp hadja).symm.trans
        ((hAmahashiGraph_adj_inr_inl G h d pb).mp hadjb)
    rw [← (ConnectedComponent.mem_supp_iff Ca ya).mp hya,
      ← (ConnectedComponent.mem_supp_iff Cb yb).mp hyb]
    by_cases hp : pa = pb
    · rw [(Subtype.ext (by rw [hpa, hpb, hp]) : ya = yb)]
    · refine ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr ?_).reachable
      rw [hpa, hpb, hAmahashiGraph_adj_inl_inl]; exact ⟨hfst, hp⟩
  have hsame_inr : ∀ {Ca Cb : HU.ConnectedComponent}
      {ya yb : ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).verts},
      ya ∈ Ca.supp → yb ∈ Cb.supp →
      (G.hAmahashiGraph h).Adj (.inr d) ya.val → (G.hAmahashiGraph h).Adj (.inr d) yb.val →
      ∀ {da db : G.Dart}, ya.val = .inr da → yb.val = .inr db → Ca = Cb := by
    intro Ca Cb ya yb hya hyb hadja hadjb da db hda hdb
    rw [hda] at hadja; rw [hdb] at hadjb
    have heqa : da = d.symm := (hAmahashiGraph_adj_inr_inr G h d da).mp hadja
    have heqb : db = d.symm := (hAmahashiGraph_adj_inr_inr G h d db).mp hadjb
    rw [← (ConnectedComponent.mem_supp_iff Ca ya).mp hya,
      ← (ConnectedComponent.mem_supp_iff Cb yb).mp hyb,
      (Subtype.ext (by rw [hda, hdb, heqa, heqb]) : ya = yb)]
  rintro C₁ ⟨y₁, hy₁C, hy₁adj⟩ C₂ ⟨y₂, hy₂C, hy₂adj⟩ C₃ ⟨y₃, hy₃C, hy₃adj⟩
  cases hy₁ : y₁.val with
  | inl p₁ =>
    cases hy₂ : y₂.val with
    | inl p₂ => exact Or.inl (hsame_inl hy₁C hy₂C hy₁adj hy₂adj hy₁ hy₂)
    | inr d₂ =>
      cases hy₃ : y₃.val with
      | inl p₃ => exact Or.inr (Or.inl (hsame_inl hy₁C hy₃C hy₁adj hy₃adj hy₁ hy₃))
      | inr d₃ => exact Or.inr (Or.inr (hsame_inr hy₂C hy₃C hy₂adj hy₃adj hy₂ hy₃))
  | inr d₁ =>
    cases hy₂ : y₂.val with
    | inr d₂ => exact Or.inl (hsame_inr hy₁C hy₂C hy₁adj hy₂adj hy₁ hy₂)
    | inl p₂ =>
      cases hy₃ : y₃.val with
      | inr d₃ => exact Or.inr (Or.inl (hsame_inr hy₁C hy₃C hy₁adj hy₃adj hy₁ hy₃))
      | inl p₃ => exact Or.inr (Or.inr (hsame_inl hy₂C hy₃C hy₂adj hy₃adj hy₂ hy₃))

/-- Deleting a fiber vertex `.inl ⟨v, i⟩` from a Tutte violator `U` of $G^*_h$ yields another Tutte
violator whenever another vertex `.inl ⟨v, j⟩` in the same fiber lies outside `U`. -/
theorem isTutteViolator_hAmahashiGraph_sdiff_inl [Finite V] {G : SimpleGraph V} {h : V → ℕ}
    {U : Set (HAmahashiVert G h)} (hU : (G.hAmahashiGraph h).IsTutteViolator U)
    {v : V} {i j : Fin (h v)}
    (hi : (.inl ⟨v, i⟩ : HAmahashiVert G h) ∈ U)
    (hj : (.inl ⟨v, j⟩ : HAmahashiVert G h) ∉ U) :
    (G.hAmahashiGraph h).IsTutteViolator (U \ {.inl ⟨v, i⟩}) := by
  have : Finite (HAmahashiVert G h) := finite_hAmahashiVert G h
  refine isTutteViolator_sdiff_singleton_of_ncard_neighborComponents_le_two hU hi ?_
  let HU := ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).coe
  let y₀ : ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).verts :=
    ⟨.inl ⟨v, j⟩, ⟨Set.mem_univ _, hj⟩⟩
  let C₀ : HU.ConnectedComponent := HU.connectedComponentMk y₀
  have hsub : {C : HU.ConnectedComponent |
      ∃ y : ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).verts,
        y ∈ C.supp ∧ (G.hAmahashiGraph h).Adj (.inl ⟨v, i⟩) y.val} ⊆ {C₀} := by
    rintro C ⟨y, hyC, hyadj⟩
    rw [Set.mem_singleton_iff, ← (ConnectedComponent.mem_supp_iff C y).mp hyC]
    cases hy : y.val with
    | inl p =>
      rw [hy, hAmahashiGraph_adj_inl_inl] at hyadj
      by_cases hp : p = ⟨v, j⟩
      · rw [(Subtype.ext (by rw [hy, hp]) : y = y₀)]
      · refine ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr ?_).reachable
        rw [hy, hAmahashiGraph_adj_inl_inl]; exact ⟨hyadj.1.symm, hp⟩
    | inr d =>
      rw [hy, hAmahashiGraph_adj_inl_inr] at hyadj
      refine ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr ?_).reachable
      rw [hy, hAmahashiGraph_adj_inr_inl]; exact hyadj
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton C₀)).trans (by simp)

/-- Every Tutte violator of $G^*_h$ can be reduced to a fiber-saturated blow-up set $U_S$ such that
`0 < h v` for all `v ∉ S`. -/
theorem exists_isTutteViolator_hAmahashiBlowupSet [Finite V] {G : SimpleGraph V} {h : V → ℕ}
    {U : Set (HAmahashiVert G h)} (hU : (G.hAmahashiGraph h).IsTutteViolator U) :
    ∃ S : Finset V, (G.hAmahashiGraph h).IsTutteViolator (G.hAmahashiBlowupSet h (S : Set V)) ∧
      ∀ v ∉ S, 0 < h v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite (HAmahashiVert G h) := finite_hAmahashiVert G h
  suffices ∀ n : ℕ, ∀ W : Set (HAmahashiVert G h), W.ncard = n →
      (G.hAmahashiGraph h).IsTutteViolator W →
      ∃ S : Finset V, (G.hAmahashiGraph h).IsTutteViolator (G.hAmahashiBlowupSet h (S : Set V)) ∧
        ∀ v ∉ S, 0 < h v from
    this U.ncard U rfl hU
  intro n
  refine Nat.strongRecOn n fun n ih W hcard hW ↦ ?_
  by_cases hdrt : ∃ d : G.Dart, (.inr d : HAmahashiVert G h) ∈ W
  · obtain ⟨d, hd⟩ := hdrt
    have hlt : (W \ {.inr d}).ncard < n := by
      have := Set.ncard_sdiff_singleton_add_one hd (Set.toFinite W); omega
    exact ih _ hlt _ rfl (isTutteViolator_hAmahashiGraph_sdiff_inr hW hd)
  · by_cases hsplit : ∃ (v : V) (i j : Fin (h v)),
        (.inl ⟨v, i⟩ : HAmahashiVert G h) ∈ W ∧ (.inl ⟨v, j⟩ : HAmahashiVert G h) ∉ W
    · obtain ⟨v, i, j, hi, hj⟩ := hsplit
      have hlt : (W \ {.inl ⟨v, i⟩}).ncard < n := by
        have := Set.ncard_sdiff_singleton_add_one hi (Set.toFinite W); omega
      exact ih _ hlt _ rfl (isTutteViolator_hAmahashiGraph_sdiff_inl hW hi hj)
    · push Not at hdrt hsplit
      let S : Finset V := Finset.univ.filter fun v ↦
        ∀ i : Fin (h v), (.inl ⟨v, i⟩ : HAmahashiVert G h) ∈ W
      have hW_eq : W = G.hAmahashiBlowupSet h (S : Set V) := by
        ext x
        rcases x with ⟨v, i⟩ | d
        · rw [inl_mem_hAmahashiBlowupSet]
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hi j ↦ hsplit v i j hi, fun hall ↦ hall i⟩
        · simp [hdrt d]
      refine ⟨S, hW_eq ▸ hW, fun v hv ↦ ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hv
      obtain ⟨i, -⟩ := hv
      exact Nat.zero_lt_of_lt i.isLt

end TutteViolatorReduction

section ParityFactorTheorem

variable {V : Type*}

private def liftInlBlowup (G : SimpleGraph V) (h : V → ℕ) (S : Set V)
    (u : ((⊤ : G.Subgraph).deleteVerts S).verts) (i : Fin (h u.val)) :
    ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts (G.hAmahashiBlowupSet h S)).verts :=
  ⟨.inl ⟨u.val, i⟩, ⟨Set.mem_univ _, by simpa using u.property.2⟩⟩

private def liftDartBlowup (G : SimpleGraph V) (h : V → ℕ) (S : Set V) (d : G.Dart) :
    ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts (G.hAmahashiBlowupSet h S)).verts :=
  ⟨.inr d, ⟨Set.mem_univ _, inr_notMem_hAmahashiBlowupSet G h S d⟩⟩

private theorem reachable_liftInlBlowup_iff {G : SimpleGraph V} {h : V → ℕ} {S : Set V}
    (hpos : ∀ v ∉ S, 0 < h v) {u v : ((⊤ : G.Subgraph).deleteVerts S).verts}
    (i : Fin (h u.val)) (j : Fin (h v.val)) :
    ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts (G.hAmahashiBlowupSet h S)).coe.Reachable
      (liftInlBlowup G h S u i) (liftInlBlowup G h S v j) ↔
      ((⊤ : G.Subgraph).deleteVerts S).coe.Reachable u v := by
  let U := G.hAmahashiBlowupSet h S
  let HS := ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).coe
  let GS := ((⊤ : G.Subgraph).deleteVerts S).coe
  constructor
  · intro hreach
    let C : GS.ConnectedComponent := GS.connectedComponentMk u
    let inComp : ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).verts → Prop := fun z ↦
      match z.val with
      | .inl p => ∃ hp : p.1 ∈ ((⊤ : G.Subgraph).deleteVerts S).verts, ⟨p.1, hp⟩ ∈ C.supp
      | .inr d =>
          (∃ h1 : d.fst ∈ ((⊤ : G.Subgraph).deleteVerts S).verts, ⟨d.fst, h1⟩ ∈ C.supp) ∨
          (∃ h2 : d.snd ∈ ((⊤ : G.Subgraph).deleteVerts S).verts, ⟨d.snd, h2⟩ ∈ C.supp)
    have hstep : ∀ {z z'}, inComp z → HS.Adj z z' → inComp z' := by
      intro z z' hz hadj
      have hH : (G.hAmahashiGraph h).Adj z.val z'.val := deleteVerts_top_coe_adj.mp hadj
      cases hz1 : z.val with
      | inl p =>
        cases hz2 : z'.val with
        | inl q =>
          rw [hz1, hz2, hAmahashiGraph_adj_inl_inl] at hH
          simp only [inComp, hz1] at hz; simp only [inComp, hz2]
          rcases hz with ⟨hp, hpC⟩
          exact ⟨hH.1 ▸ hp, by convert hpC using 1; exact Subtype.ext hH.1.symm⟩
        | inr d =>
          rw [hz1, hz2, hAmahashiGraph_adj_inl_inr] at hH
          simp only [inComp, hz1] at hz; simp only [inComp, hz2]
          rcases hz with ⟨hp, hpC⟩
          exact Or.inl ⟨hH.symm ▸ hp, by convert hpC using 1; exact Subtype.ext hH⟩
      | inr d =>
        cases hz2 : z'.val with
        | inl q =>
          rw [hz1, hz2, hAmahashiGraph_adj_inr_inl] at hH
          simp only [inComp, hz1] at hz; simp only [inComp, hz2]
          have hq_mem : q.1 ∈ ((⊤ : G.Subgraph).deleteVerts S).verts :=
            ⟨Set.mem_univ _, by have := z'.property.2; rw [hz2] at this; simpa [U] using this⟩
          refine ⟨hq_mem, ?_⟩
          rcases hz with ⟨h1, h1C⟩ | ⟨h2, h2C⟩
          · convert h1C using 1; exact Subtype.ext hH.symm
          · have hG : G.Adj q.1 d.snd := by rw [← hH]; exact d.adj
            have hGS : GS.Adj ⟨q.1, hq_mem⟩ ⟨d.snd, h2⟩ := deleteVerts_top_coe_adj.mpr hG
            rw [ConnectedComponent.mem_supp_iff] at h2C ⊢
            exact (ConnectedComponent.sound hGS.reachable).trans h2C
        | inr d₂ =>
          rw [hz1, hz2, hAmahashiGraph_adj_inr_inr] at hH
          simp only [inComp, hz1] at hz; simp only [inComp, hz2]
          subst hH; exact hz.symm
    obtain ⟨p⟩ := hreach
    have hpres : ∀ {a b}, HS.Walk a b → inComp a → inComp b := by
      intro a b w; induction w with
      | nil => exact id
      | cons hab _ ih => intro ha; exact ih (hstep ha hab)
    have hend : inComp (liftInlBlowup G h S v j) :=
      hpres p ⟨u.property, (ConnectedComponent.mem_supp_iff C u).mpr rfl⟩
    rcases hend with ⟨hv, hvC⟩
    have hvC' : v ∈ C.supp := by convert hvC
    exact (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff C v).mp hvC')).symm
  · intro hruv
    obtain ⟨p⟩ := hruv
    induction p with
    | @nil u =>
      by_cases hij : i = j
      · subst hij; exact Reachable.refl _
      · refine (deleteVerts_top_coe_adj.mpr ?_).reachable
        change (G.hAmahashiGraph h).Adj (.inl ⟨u.val, i⟩) (.inl ⟨u.val, j⟩)
        rw [hAmahashiGraph_adj_inl_inl]
        exact ⟨rfl, fun heq ↦ hij (eq_of_heq (Sigma.mk.inj heq).2)⟩
    | @cons u w v huw p ih =>
      let d : G.Dart := ⟨(u.val, w.val), deleteVerts_top_coe_adj.mp huw⟩
      let k : Fin (h w.val) := ⟨0, hpos w.val w.property.2⟩
      have h1 : HS.Adj (liftInlBlowup G h S u i) (liftDartBlowup G h S d) :=
        deleteVerts_top_coe_adj.mpr (by simp [liftInlBlowup, liftDartBlowup, d])
      have h2 : HS.Adj (liftDartBlowup G h S d) (liftDartBlowup G h S d.symm) :=
        deleteVerts_top_coe_adj.mpr (by simp [liftDartBlowup])
      have h3 : HS.Adj (liftDartBlowup G h S d.symm) (liftInlBlowup G h S w k) :=
        deleteVerts_top_coe_adj.mpr (by simp [liftInlBlowup, liftDartBlowup, d])
      exact ((h1.reachable.trans h2.reachable).trans h3.reachable).trans (ih k j)

private theorem even_ncard_inrPart_hAmahashiBlowupSet [Finite V] (G : SimpleGraph V) (h : V → ℕ)
    (S : Set V)
    (K : ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts
      (G.hAmahashiBlowupSet h S)).coe.ConnectedComponent) :
    Even ({x ∈ K.supp | ∃ d : G.Dart, x.val = .inr d}).ncard := by
  have : Finite (HAmahashiVert G h) := finite_hAmahashiVert G h
  let HS := ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts (G.hAmahashiBlowupSet h S)).coe
  let σ : ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts (G.hAmahashiBlowupSet h S)).verts →
      ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts (G.hAmahashiBlowupSet h S)).verts :=
    fun x ↦ match x.val with
      | .inl _ => x
      | .inr d => liftDartBlowup G h S d.symm
  have hσ_inr : ∀ (x : ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts
      (G.hAmahashiBlowupSet h S)).verts) (d : G.Dart),
      x.val = .inr d → σ x = liftDartBlowup G h S d.symm := by
    intro x d hxd; dsimp only [σ]; rw [hxd]
  refine even_ncard_of_involutive (Set.toFinite _) σ ?_ ?_ ?_
  · rintro x ⟨hxK, d, hxd⟩
    rw [hσ_inr x d hxd]
    have hadj : HS.Adj x (liftDartBlowup G h S d.symm) :=
      deleteVerts_top_coe_adj.mpr (by
        rw [hxd]; exact (hAmahashiGraph_adj_inr_inr G h d d.symm).mpr rfl)
    have hmemK : liftDartBlowup G h S d.symm ∈ K.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hxK ⊢
      exact (ConnectedComponent.sound hadj.reachable).symm.trans hxK
    exact ⟨hmemK, d.symm, rfl⟩
  · rintro x ⟨-, d, hxd⟩
    rw [hσ_inr x d hxd, hσ_inr _ d.symm rfl]
    apply Subtype.ext
    simp [liftDartBlowup, hxd]
  · rintro x ⟨-, d, hxd⟩ heq
    rw [hσ_inr x d hxd] at heq
    have : (.inr d.symm : HAmahashiVert G h) = .inr d := by
      simpa [liftDartBlowup, hxd] using congrArg Subtype.val heq
    exact d.symm_ne (Sum.inr.inj this)

/-- Whenever `0 < h v` for all `v ∉ S`, the number of odd components of $G^*_h - U_S$ is bounded
above by the number of $h$-odd components of $G - S$. -/
theorem oddComponentsCard_hAmahashiBlowupSet_le [Fintype V] (G : SimpleGraph V) (h : V → ℕ)
    (S : Finset V) (hpos : ∀ v ∉ S, 0 < h v) :
    (((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts
      (G.hAmahashiBlowupSet h (S : Set V))).coe.oddComponents).ncard ≤
      G.oddHComponentsCard h (S : Set V) := by
  classical
  have : Finite (HAmahashiVert G h) := finite_hAmahashiVert G h
  let U := G.hAmahashiBlowupSet h (S : Set V)
  let HS := ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).coe
  let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  let inlPart (K : HS.ConnectedComponent) :
      Set ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).verts :=
    {x ∈ K.supp | ∃ p, x.val = .inl p}
  let inrPart (K : HS.ConnectedComponent) :
      Set ((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts U).verts :=
    {x ∈ K.supp | ∃ d, x.val = .inr d}
  have hK_split : ∀ K : HS.ConnectedComponent,
      K.supp.ncard = (inlPart K).ncard + (inrPart K).ncard := fun K ↦ by
    have hdisj : Disjoint (inlPart K) (inrPart K) := by
      rw [Set.disjoint_left]; rintro x ⟨-, p, hp⟩ ⟨-, d, hd⟩; rw [hp] at hd; cases hd
    have hunion : inlPart K ∪ inrPart K = K.supp := by
      ext x
      constructor
      · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
      · intro hx
        cases hx1 : x.val with
        | inl p => exact Or.inl ⟨hx, p, hx1⟩
        | inr d => exact Or.inr ⟨hx, d, hx1⟩
    rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hexists_comp : ∀ K : HS.ConnectedComponent, K ∈ HS.oddComponents →
      ∃ C : GS.ConnectedComponent, C ∈ G.oddHComponents h (S : Set V) ∧
        ∀ (u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) (i : Fin (h u.val)),
          liftInlBlowup G h (S : Set V) u i ∈ K.supp ↔ u ∈ C.supp := by
    intro K hKodd
    have hinl_odd : Odd (inlPart K).ncard := by
      have hsp := hK_split K
      obtain ⟨r, hr⟩ := even_ncard_inrPart_hAmahashiBlowupSet G h (S : Set V) K
      change (inrPart K).ncard = r + r at hr
      obtain ⟨m, hm⟩ := hKodd
      change K.supp.ncard = 2 * m + 1 at hm
      exact ⟨m - r, by omega⟩
    obtain ⟨x₀, hx₀K, ⟨v₀, i₀⟩, hx₀eq⟩ := Set.nonempty_of_ncard_ne_zero fun h0 ↦ by
      rw [h0] at hinl_odd; exact Nat.not_odd_zero hinl_odd
    have hv₀_notS : v₀ ∉ (S : Set V) := by
      have := x₀.property.2; rw [hx₀eq] at this; simpa [U] using this
    let u₀ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨v₀, ⟨Set.mem_univ _, hv₀_notS⟩⟩
    have hx₀_lift : x₀ = liftInlBlowup G h (S : Set V) u₀ i₀ := Subtype.ext hx₀eq
    let C : GS.ConnectedComponent := GS.connectedComponentMk u₀
    have hiff : ∀ (u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) (i : Fin (h u.val)),
        liftInlBlowup G h (S : Set V) u i ∈ K.supp ↔ u ∈ C.supp := by
      intro u i
      have hK_eq : HS.connectedComponentMk (liftInlBlowup G h (S : Set V) u₀ i₀) = K :=
        (ConnectedComponent.mem_supp_iff K _).mp (hx₀_lift ▸ hx₀K)
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff, ← hK_eq,
        ConnectedComponent.eq, ConnectedComponent.eq]
      exact reachable_liftInlBlowup_iff (u := u) (v := u₀) (fun v hv ↦ hpos v hv) i i₀
    have hcard_eq : (inlPart K).ncard = G.compHSum h C := by
      let e : inlPart K ≃ Σ u : C.supp, Fin (h u.val.val) :=
        { toFun := fun ⟨x, hxK, hxex⟩ ↦
            let p := hxex.choose
            have hp : x.val = .inl p := hxex.choose_spec
            let u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts :=
              ⟨p.1, ⟨Set.mem_univ _, by
                have := x.property.2; rw [hp] at this; simpa [U] using this⟩⟩
            ⟨⟨u, (hiff u p.2).mp ((Subtype.ext hp : x = liftInlBlowup G h (S : Set V) u p.2) ▸
              hxK)⟩, p.2⟩
          invFun := fun ⟨⟨u, huC⟩, i⟩ ↦
            ⟨liftInlBlowup G h (S : Set V) u i, (hiff u i).mpr huC, ⟨u.val, i⟩, rfl⟩
          left_inv := fun ⟨_, _, hxex⟩ ↦ Subtype.ext (Subtype.ext hxex.choose_spec.symm)
          right_inv := fun ⟨⟨u, _⟩, i⟩ ↦ by
            have hspec :=
              (⟨⟨u.val, i⟩, rfl⟩ : ∃ p, (liftInlBlowup G h (S : Set V) u i).val =
                  .inl p).choose_spec
            refine Sigma.ext (Subtype.ext (Subtype.ext ?_)) ?_
            · exact congrArg Sigma.fst (Sum.inl.inj hspec.symm)
            · exact (Sigma.mk.inj (Sum.inl.inj hspec.symm)).2 }
      rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
        Fintype.card_sigma, G.compHSum_eq_sum h C]
      simp only [Fintype.card_fin]
      rw [← Finset.sum_coe_sort C.supp.toFinset (fun u ↦ h u.val)]
      exact Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun (_ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ↦
          Set.mem_toFinset.symm)
        (fun u : C.supp ↦ h u.val.val) (fun u : C.supp.toFinset ↦ h u.val.val) fun _ ↦ rfl
    refine ⟨C, (G.mem_oddHComponents_iff h (S : Set V) C).mpr (hcard_eq ▸ hinl_odd), hiff⟩
  let f : HS.oddComponents → G.oddHComponents h (S : Set V) :=
    fun ⟨K, hK⟩ ↦ ⟨(hexists_comp K hK).choose, (hexists_comp K hK).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ hEq
    apply Subtype.ext
    have hCeq : (hexists_comp K₁ hK₁).choose = (hexists_comp K₂ hK₂).choose :=
      congrArg Subtype.val hEq
    obtain ⟨u, huC⟩ := (hexists_comp K₁ hK₁).choose.nonempty_supp
    let i : Fin (h u.val) := ⟨0, hpos u.val u.property.2⟩
    exact ConnectedComponent.eq_of_common_vertex
      (((hexists_comp K₁ hK₁).choose_spec.2 u i).mpr huC)
      (((hexists_comp K₂ hK₂).choose_spec.2 u i).mpr (hCeq ▸ huC))
  rw [G.oddHComponentsCard_def h (S : Set V), ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf_inj

/-- **Tutte-type sufficiency theorem for $(0, h)$-parity factors**: if a finite graph `G` satisfies
`G.oddHComponentsCard h S ≤ ∑ v ∈ S, h v` for every vertex finset `S : Finset V`, then `G` admits a
$(0, h)$-parity factor. -/
theorem hasZeroHParityFactor_of_forall_finset_oddHComponentsCard_le [Fintype V]
    {G : SimpleGraph V} {h : V → ℕ}
    (hcond : ∀ S : Finset V, G.oddHComponentsCard h (S : Set V) ≤ ∑ v ∈ S, h v) :
    G.HasZeroHParityFactor h := by
  have : Finite (HAmahashiVert G h) := finite_hAmahashiVert G h
  have hpm : ∃ M : (G.hAmahashiGraph h).Subgraph, M.IsPerfectMatching := by
    refine SimpleGraph.tutte.mpr fun U hU ↦ ?_
    obtain ⟨S, hSviol, hpos⟩ := exists_isTutteViolator_hAmahashiBlowupSet hU
    have hcard : (G.hAmahashiBlowupSet h (S : Set V)).ncard = ∑ v ∈ S, h v :=
      G.ncard_hAmahashiBlowupSet h S
    have hle := G.oddComponentsCard_hAmahashiBlowupSet_le h S hpos
    have hScond := hcond S
    change (G.hAmahashiBlowupSet h (S : Set V)).ncard <
      (((⊤ : (G.hAmahashiGraph h).Subgraph).deleteVerts
        (G.hAmahashiBlowupSet h (S : Set V))).coe.oddComponents).ncard at hSviol
    omega
  obtain ⟨M, hM⟩ := hpm
  exact ⟨G.factorOfHAmahashiSubgraph h M, isZeroHParityFactor_factorOfHAmahashiSubgraph hM⟩

end ParityFactorTheorem

section Witnesses

/-- Positive witness applying `hasZeroHParityFactor_of_forall_finset_oddHComponentsCard_le` on
`Fin 3` with non-constant capacities `h = fun i ↦ if i = 0 then 2 else 1`: the complete graph
$K_3$ admits a $(0, h)$-parity factor. -/
theorem hasZeroHParityFactor_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).HasZeroHParityFactor (fun i ↦ if i = 0 then 2 else 1) := by
  let h : Fin 3 → ℕ := fun i ↦ if i = 0 then 2 else 1
  refine hasZeroHParityFactor_of_forall_finset_oddHComponentsCard_le (h := h) fun S ↦ ?_
  by_cases hS : S = ∅
  · subst hS
    have hempty : (⊤ : SimpleGraph (Fin 3)).oddHComponents h
        ((∅ : Finset (Fin 3)) : Set (Fin 3)) = ∅ := by
      ext C
      simp only [mem_oddHComponents_iff, Set.mem_empty_iff_false, iff_false]
      have hsupp : C.supp = Set.univ := by
        ext v
        simp only [Set.mem_univ, iff_true]
        obtain ⟨u, hu⟩ := C.nonempty_supp
        rw [ConnectedComponent.mem_supp_iff] at hu ⊢
        rw [← hu]
        by_cases huv : v = u
        · rw [huv]
        · exact ConnectedComponent.sound
            (deleteVerts_top_coe_adj.mpr (Subtype.val_injective.ne huv)).reachable
      have hsum : (⊤ : SimpleGraph (Fin 3)).compHSum h C = 4 := by
        classical
        rw [(⊤ : SimpleGraph (Fin 3)).compHSum_eq_sum h C]
        have hfin : C.supp.toFinset = Finset.univ := by ext v; simp [hsupp]
        rw [hfin]
        let e : ((⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph).deleteVerts
            ((∅ : Finset (Fin 3)) : Set (Fin 3))).verts ≃ Fin 3 :=
          { toFun := Subtype.val
            invFun := fun i ↦ ⟨i, ⟨Set.mem_univ _, by simp⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.sum_equiv e (fun x ↦ h x.val) h (fun _ ↦ rfl)]
        decide
      rw [hsum]
      decide
    rw [oddHComponentsCard_def, hempty, Set.ncard_empty]
    exact Nat.zero_le _
  · obtain ⟨v₀, hv₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
    have hsum_pos : 1 ≤ ∑ v ∈ S, h v := by
      have h1 : 1 ≤ h v₀ := by fin_cases v₀ <;> decide
      exact h1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv₀)
    have hsub : Subsingleton
        ((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))ᶜ).ConnectedComponent := by
      constructor
      intro C D
      obtain ⟨u, hu⟩ := C.nonempty_supp
      obtain ⟨v, hv⟩ := D.nonempty_supp
      rw [← (ConnectedComponent.mem_supp_iff C u).mp hu,
        ← (ConnectedComponent.mem_supp_iff D v).mp hv]
      by_cases huv : u = v
      · rw [huv]
      · have hadj : ((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))ᶜ).Adj u v :=
          Subtype.val_injective.ne huv
        exact ConnectedComponent.sound hadj.reachable
    have hcomp_le : (⊤ : SimpleGraph (Fin 3)).componentsCard (S : Set (Fin 3)) ≤ 1 := by
      rw [componentsCard_def]
      rcases isEmpty_or_nonempty
          ((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))ᶜ).ConnectedComponent with hE | hNE
      · rw [Nat.card_eq_zero.mpr (Or.inl hE)]; exact Nat.zero_le 1
      · have : Unique ((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))ᶜ).ConnectedComponent :=
          { default := hNE.some, uniq := fun x ↦ hsub.elim x _ }
        rw [Nat.card_unique]
    exact ((⊤ : SimpleGraph (Fin 3)).oddHComponentsCard_le_componentsCard h (S : Set (Fin 3))).trans
      (hcomp_le.trans hsum_pos)

/-- Negative witness on `Fin 3`: the edgeless graph on `Fin 3` admits no $(0, 1)$-parity factor. -/
theorem not_hasZeroHParityFactor_bot_fin_three_const_one :
    ¬ (⊥ : SimpleGraph (Fin 3)).HasZeroHParityFactor (fun _ ↦ 1) := by
  rintro ⟨J, hJ⟩
  have hle : J = ⊥ := le_bot_iff.mp hJ.le
  have hmod := hJ.ncard_neighborSet_modEq_two 0
  rw [hle] at hmod
  simp [Nat.ModEq] at hmod

/-- Negative witness on `Fin 3`: `∅` is a Tutte violator of the Amahashi blow-up graph of the
edgeless graph on `Fin 3` with constant capacity `1`. -/
theorem isTutteViolator_empty_hAmahashiGraph_bot_fin_three :
    ((⊥ : SimpleGraph (Fin 3)).hAmahashiGraph (fun _ ↦ 1)).IsTutteViolator ∅ := by
  have : Finite (HAmahashiVert (⊥ : SimpleGraph (Fin 3)) (fun _ ↦ 1)) :=
    finite_hAmahashiVert _ _
  refine IsTutteViolator.empty ?_
  have he : IsEmpty (⊥ : SimpleGraph (Fin 3)).Dart := ⟨fun d ↦ d.adj⟩
  have hcard : Nat.card (HAmahashiVert (⊥ : SimpleGraph (Fin 3)) (fun _ ↦ 1)) = 3 := by
    classical
    have : Fintype (⊥ : SimpleGraph (Fin 3)).Dart := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_eq_zero]
    simp
  rw [hcard]
  decide

end Witnesses

end SimpleGraph
