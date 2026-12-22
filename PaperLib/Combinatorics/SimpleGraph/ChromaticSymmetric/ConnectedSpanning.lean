module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticSymmetric.Basic

/-!
# Alternating Positivity of Connected Spanning Subgraphs

This module proves that for every connected finite simple graph $G = (V, E)$, the leading
single-part power-sum coefficient $[p_{(|V|)}](X_G)$ equals the signed count of connected spanning
subgraphs $\sum_{S \subseteq E,\, (V, S)\text{ conn}} (-1)^{|S|}$ and is strictly nonzero,
satisfying
$$(-1)^{|V| - 1} \sum_{\substack{S \subseteq E \\ (V, S)\text{ connected}}} (-1)^{|S|} \ge 1$$
by deletion-contraction on finite loopless multigraphs.

## Main declarations

- `SimpleGraph.connectedSpanningSignedCount`, `SimpleGraph.connectedSpanningSignedCount_def`
- `SimpleGraph.stablePsumBasis_repr_stableChromaticSymm_indiscrete`
- `SimpleGraph.one_le_alternating_connectedSpanningSignedCount`
- `SimpleGraph.connectedSpanningSignedCount_ne_zero`

## References

* John M. Campbell, *A lift of chromatic symmetric functions to $\textsf{NSym}$*,
  arXiv:2410.04669 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset TauCeti

section ConnectedSpanningSignedCount

/-- For a finite simple graph $G = (V, E)$, the alternating sum over connected spanning subgraphs
$$\sum_{\substack{S \subseteq E(G) \\ (V, S)\text{ connected}}} (-1)^{|S|} \in \mathbb{Z},$$
which equals the coefficient $[p_{(|V|)}](X_G)$ when $V$ is nonempty. -/
noncomputable def connectedSpanningSignedCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℤ := by
  classical
  exact ∑ S ∈ (G.edgeFinset.powerset.filter fun S : Finset (Sym2 V) ↦
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Connected),
    (-1 : ℤ) ^ S.card

/-- Definitional expansion of `SimpleGraph.connectedSpanningSignedCount` under decidable
adjacency. -/
theorem connectedSpanningSignedCount_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    connectedSpanningSignedCount G =
      @Finset.sum (Finset (Sym2 V)) ℤ _
        (@Finset.filter (Finset (Sym2 V))
          (fun S ↦ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Connected)
          (Classical.decPred _) G.edgeFinset.powerset)
        (fun S ↦ (-1 : ℤ) ^ S.card) := by
  rw [connectedSpanningSignedCount]
  convert rfl

/-- Over a commutative $\mathbb{Q}$-algebra $R$ and for a nonempty finite simple graph $G$, the
coefficient of $p_{(|V|)}$ in `stableChromaticSymm R G` equals
`connectedSpanningSignedCount G`. -/
theorem stablePsumBasis_repr_stableChromaticSymm_indiscrete {V : Type*} [Fintype V] [Nonempty V]
    (R : Type*) [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) :
    (stablePsumBasis R (Fintype.card V)).repr (stableChromaticSymm R G)
        (Nat.Partition.indiscrete (Fintype.card V)) =
      (connectedSpanningSignedCount G : R) := by
  classical
  rw [stableChromaticSymm_eq_sum_stablePsumPart, map_sum, sum_apply]
  simp only [map_smul, stablePsumBasis_repr_stablePsumPart, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_apply, connectedSpanningSignedCount_def, Int.cast_sum, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  have hcond : ∀ S : Finset (Sym2 V),
      (Nat.Partition.indiscrete (Fintype.card V) =
          componentPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 V)))) ↔
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Connected := fun S ↦ by
    rw [eq_comm, componentPartition_eq_indiscrete_iff]
  simp_rw [hcond]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp

private structure LooplessMultigraph (V : Type*) (E : Type*) where
  ends : E → Sym2 V
  loopless : ∀ e : E, ¬ (ends e).IsDiag

private def LooplessMultigraph.spanningGraph {V : Type*} {E : Type*} [DecidableEq V]
    (H : LooplessMultigraph V E) (S : Finset E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((S.image H.ends : Finset (Sym2 V)) : Set (Sym2 V))

private lemma LooplessMultigraph.spanningGraph_adj {V : Type*} {E : Type*} [DecidableEq V]
    (H : LooplessMultigraph V E) (S : Finset E) (x y : V) :
    (H.spanningGraph S).Adj x y ↔ ∃ e ∈ S, H.ends e = s(x, y) := by
  simp only [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, hed⟩, _⟩
    exact ⟨e, he, hed⟩
  · rintro ⟨e, he, hed⟩
    refine ⟨⟨e, he, hed⟩, fun hxy ↦ H.loopless e ?_⟩
    subst hxy
    simp [hed]

private noncomputable def LooplessMultigraph.signedCount {V : Type*} {E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] (H : LooplessMultigraph V E) : ℤ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Finset E)).filter fun S ↦ (H.spanningGraph S).Connected,
    (-1 : ℤ) ^ S.card

private lemma LooplessMultigraph.one_le_alternating_signedCount.{u, v} :
    ∀ (N : ℕ) (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E]
      (H : LooplessMultigraph V E),
      Fintype.card V + Fintype.card E = N →
      (H.spanningGraph Finset.univ).Connected →
      1 ≤ (-1 : ℤ) ^ (Fintype.card V - 1) * H.signedCount := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V E _ _ _ H hN hconn
    classical
    rcases Nat.lt_trichotomy (Fintype.card V) 1 with hV0 | hV1 | hV2
    · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
      exact absurd hconn.nonempty (not_nonempty_iff.mpr hEmpty)
    · -- Case |V| = 1
      have hE_empty : IsEmpty E := ⟨fun e ↦ by
        rcases he_eq : H.ends e with ⟨u, v⟩
        have huv : u ≠ v := fun h ↦ H.loopless e (by rw [he_eq, h]; simp [Sym2.IsDiag])
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1.le
        exact huv (Subsingleton.elim u v)⟩
      have hsub_V : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1.le
      have hne_V : Nonempty V := hconn.nonempty
      have huniv : ((Finset.univ : Finset (Finset E)).filter
          fun S ↦ (H.spanningGraph S).Connected) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext e; exact (hE_empty.false e).elim
        · rintro rfl; exact ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
      rw [LooplessMultigraph.signedCount]
      have hfin : ((Finset.univ : Finset (Finset E)).filter
          fun S ↦ (H.spanningGraph S).Connected) = {∅} := by
        convert huniv
      rw [hfin, Finset.sum_singleton, Finset.card_empty, pow_zero, hV1, Nat.sub_self, pow_zero,
        one_mul]
    · -- Case |V| ≥ 2
      have hE_ne : Nonempty E := by
        by_contra! hE_empty
        have huniv_empty : (Finset.univ : Finset E) = ∅ := Finset.univ_eq_empty_iff.mpr hE_empty
        have hbot : H.spanningGraph Finset.univ = ⊥ := by
          ext x y
          rw [huniv_empty]
          simp [LooplessMultigraph.spanningGraph_adj]
        obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hV2
        have hr := hconn.preconnected x y
        rw [hbot, SimpleGraph.reachable_bot] at hr
        exact hxy hr
      obtain ⟨e₀⟩ := hE_ne
      let E' : Type v := {e : E // e ≠ e₀}
      let Hdel : LooplessMultigraph V E' :=
        ⟨fun e ↦ H.ends e.val, fun e ↦ H.loopless e.val⟩
      have hcardE' : Fintype.card E' + 1 = Fintype.card E := by
        have he0 : Fintype.card E' = (Finset.univ.erase e₀).card := by
          refine Finset.card_bij (fun e _ ↦ e.val)
            (fun e _ ↦ Finset.mem_erase.mpr ⟨e.property, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun e he ↦ ⟨⟨e, (Finset.mem_erase.mp he).1⟩, Finset.mem_univ _, rfl⟩)
        rw [he0, Finset.card_erase_add_one (Finset.mem_univ e₀), Finset.card_univ]
      have hdel_sum : (∑ S ∈ (Finset.univ : Finset (Finset E)).filter
            (fun S ↦ (H.spanningGraph S).Connected ∧ e₀ ∉ S), (-1 : ℤ) ^ S.card) =
          Hdel.signedCount := by
        rw [LooplessMultigraph.signedCount]
        exact (Finset.sum_bij (s := (Finset.univ : Finset (Finset E')).filter
            fun S' ↦ (Hdel.spanningGraph S').Connected)
          (t := (Finset.univ : Finset (Finset E)).filter
            (fun S ↦ (H.spanningGraph S).Connected ∧ e₀ ∉ S))
          (fun S' _ ↦ S'.image Subtype.val)
          (fun S' hS' ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
            have hgr : H.spanningGraph (S'.image Subtype.val) = Hdel.spanningGraph S' := by
              ext x y
              simp only [LooplessMultigraph.spanningGraph_adj, Finset.mem_image, Subtype.exists,
                Hdel]
              constructor
              · rintro ⟨e, ⟨a, ha, hmem, heq⟩, hed⟩
                subst heq
                exact ⟨⟨a, ha⟩, hmem, hed⟩
              · rintro ⟨⟨e, ha⟩, hmem, hed⟩
                exact ⟨e, ⟨e, ha, hmem, rfl⟩, hed⟩
            refine ⟨hgr ▸ hS', ?_⟩
            simp only [Finset.mem_image, Subtype.exists]
            rintro ⟨e, hne, _, heq⟩; exact hne heq)
          (fun S₁ _ S₂ _ h ↦ by
            ext e
            have hmem := Finset.ext_iff.mp h e.val
            have h1 : e.val ∈ S₁.image Subtype.val ↔ e ∈ S₁ := by
              simp only [Finset.mem_image, Subtype.exists]
              exact ⟨fun ⟨a, ha, hmem', heq⟩ ↦ by
                have he' : e = ⟨a, ha⟩ := Subtype.ext heq.symm
                exact he' ▸ hmem', fun he ↦ ⟨e.val, e.property, he, rfl⟩⟩
            have h2 : e.val ∈ S₂.image Subtype.val ↔ e ∈ S₂ := by
              simp only [Finset.mem_image, Subtype.exists]
              exact ⟨fun ⟨a, ha, hmem', heq⟩ ↦ by
                have he' : e = ⟨a, ha⟩ := Subtype.ext heq.symm
                exact he' ▸ hmem', fun he ↦ ⟨e.val, e.property, he, rfl⟩⟩
            exact h1.symm.trans (hmem.trans h2))
          (fun S hS ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            let S' : Finset E' := Finset.univ.filter fun e ↦ e.val ∈ S
            have hS_eq : S'.image Subtype.val = S := by
              ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Subtype.exists, exists_and_right, exists_eq_right, S']
              exact ⟨fun ⟨_, h⟩ ↦ h, fun he ↦ ⟨ne_of_mem_of_not_mem he hS.2, he⟩⟩
            have hgr : Hdel.spanningGraph S' = H.spanningGraph S := by
              ext x y
              simp only [LooplessMultigraph.spanningGraph_adj, Hdel]
              constructor
              · rintro ⟨e, heS', hed⟩
                exact ⟨e.val, (Finset.mem_filter.mp heS').2, hed⟩
              · rintro ⟨e, heS, hed⟩
                exact ⟨⟨e, ne_of_mem_of_not_mem heS hS.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩, hed⟩
            exact ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgr ▸ hS.1⟩, hS_eq⟩)
          fun S' _ ↦ by
            rw [Finset.card_image_of_injective S' Subtype.val_injective]).symm
      have hsplit : H.signedCount =
          Hdel.signedCount +
            ∑ S ∈ (Finset.univ : Finset (Finset E)).filter
              (fun S ↦ (H.spanningGraph S).Connected ∧ e₀ ∈ S), (-1 : ℤ) ^ S.card := by
        rw [LooplessMultigraph.signedCount, ← hdel_sum, add_comm]
        have hpart := Finset.sum_filter_add_sum_filter_not
          ((Finset.univ : Finset (Finset E)).filter fun S ↦ (H.spanningGraph S).Connected)
          (fun S ↦ e₀ ∈ S) (fun S ↦ (-1 : ℤ) ^ S.card)
        rw [← hpart]
        congr 1
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext S; simp [Finset.mem_filter, and_comm]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext S; simp [Finset.mem_filter, and_comm]
      by_cases hpar : ∃ e₁ : E, e₁ ≠ e₀ ∧ H.ends e₁ = H.ends e₀
      · -- Case 1: e₀ has a parallel edge e₁
        obtain ⟨e₁, he₁_ne, he₁_eq⟩ := hpar
        have hdel_conn : (Hdel.spanningGraph Finset.univ).Connected := by
          have heq : Hdel.spanningGraph Finset.univ = H.spanningGraph Finset.univ := by
            ext x y
            simp only [LooplessMultigraph.spanningGraph_adj, Finset.mem_univ, true_and, Hdel]
            constructor
            · rintro ⟨e, he⟩; exact ⟨e.val, he⟩
            · rintro ⟨e, he⟩
              by_cases h : e = e₀
              · subst h; exact ⟨⟨e₁, he₁_ne⟩, he₁_eq.trans he⟩
              · exact ⟨⟨e, h⟩, he⟩
          exact heq ▸ hconn
        have hzero : (∑ S ∈ (Finset.univ : Finset (Finset E)).filter
            (fun S ↦ (H.spanningGraph S).Connected ∧ e₀ ∈ S), (-1 : ℤ) ^ S.card) = 0 := by
          refine Finset.sum_involution
            (fun S _ ↦ if e₁ ∈ S then S.erase e₁ else insert e₁ S)
            (fun S _ ↦ ?_) (fun S _ _ h ↦ ?_) (fun S hS ↦ ?_) (fun S _ ↦ ?_)
          · split_ifs with hm
            · rw [← Finset.insert_erase hm, Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
                Finset.erase_insert (Finset.notMem_erase _ _), pow_succ]
              ring
            · rw [Finset.card_insert_of_notMem hm, pow_succ]
              ring
          · by_cases hm : e₁ ∈ S
            · rw [ite_eq_left hm] at h
              exact Finset.notMem_erase e₁ S (h.symm ▸ hm)
            · rw [ite_eq_right hm] at h
              exact hm (h ▸ Finset.mem_insert_self e₁ S)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            have hgr : ∀ T : Finset E, e₀ ∈ T →
                (∀ e ∈ T, e ∈ S ∨ e = e₁) → (∀ e ∈ S, e ∈ T ∨ e = e₁) →
                H.spanningGraph T = H.spanningGraph S := fun T hT0 hTS hST ↦ by
              ext x y
              simp only [LooplessMultigraph.spanningGraph_adj]
              constructor
              · rintro ⟨e, heT, hed⟩
                rcases hTS e heT with heS | rfl
                · exact ⟨e, heS, hed⟩
                · exact ⟨e₀, hS.2, he₁_eq ▸ hed⟩
              · rintro ⟨e, heS, hed⟩
                rcases hST e heS with heT | rfl
                · exact ⟨e, heT, hed⟩
                · exact ⟨e₀, hT0, he₁_eq ▸ hed⟩
            split_ifs with hm
            · refine ⟨(hgr (S.erase e₁) (Finset.mem_erase.mpr ⟨he₁_ne.symm, hS.2⟩)
                  (fun e he ↦ Or.inl (Finset.mem_of_mem_erase he))
                  (fun e he ↦ by
                    by_cases h : e = e₁
                    · exact Or.inr h
                    · exact Or.inl (Finset.mem_erase.mpr ⟨h, he⟩))) ▸ hS.1,
                Finset.mem_erase.mpr ⟨he₁_ne.symm, hS.2⟩⟩
            · refine ⟨(hgr (insert e₁ S) (Finset.mem_insert_of_mem hS.2)
                  (fun e he ↦ by
                    rcases Finset.mem_insert.mp he with rfl | heS
                    · exact Or.inr rfl
                    · exact Or.inl heS)
                  (fun e he ↦ Or.inl (Finset.mem_insert_of_mem he))) ▸ hS.1,
                Finset.mem_insert_of_mem hS.2⟩
          · by_cases hm : e₁ ∈ S
            · have hnm : e₁ ∉ S.erase e₁ := Finset.notMem_erase e₁ S
              rw [ite_eq_left hm, ite_eq_right hnm, Finset.insert_erase hm]
            · have him : e₁ ∈ insert e₁ S := Finset.mem_insert_self e₁ S
              rw [ite_eq_right hm, ite_eq_left him, Finset.erase_insert hm]
        rw [hsplit, hzero, add_zero]
        exact ih (Fintype.card V + Fintype.card E') (by omega) V E' Hdel rfl hdel_conn
      · -- Case 2: e₀ has no parallel edges
        push Not at hpar
        let u : V := (H.ends e₀).out.1
        let v : V := (H.ends e₀).out.2
        have he₀_eq : H.ends e₀ = s(u, v) := Sym2.mk_fst_out_snd_out (H.ends e₀) |>.symm
        have huv : u ≠ v := fun h ↦
          H.loopless e₀ (by rw [he₀_eq, h]; simp [Sym2.IsDiag])
        let V' : Type u := {x : V // x ≠ v}
        let q : V → V' := fun x ↦ if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
        have hq_diag : ∀ e : E, e ≠ e₀ → ¬ (Sym2.map q (H.ends e)).IsDiag := fun e he hdiag ↦ by
          rcases hEnd : H.ends e with ⟨a, b⟩
          have hab : a ≠ b := fun h ↦
            H.loopless e (by rw [hEnd, h]; simp [Sym2.IsDiag])
          have hqab : q a = q b := by
            rw [hEnd, Sym2.map_mk] at hdiag
            simpa [Sym2.IsDiag] using hdiag
          have hpair : s(a, b) = s(u, v) := by
            by_cases ha : a = v <;> by_cases hb : b = v
            · exact absurd (ha.trans hb.symm) hab
            · subst ha
              simp only [q, dite_eq_left rfl, dite_eq_right hb] at hqab
              have hbu : u = b := congrArg Subtype.val hqab
              rw [← hbu]
              exact Sym2.eq_swap
            · subst hb
              simp only [q, dite_eq_right ha, dite_eq_left rfl] at hqab
              have hau : a = u := congrArg Subtype.val hqab
              rw [hau]
            · simp only [q, dite_eq_right ha, dite_eq_right hb] at hqab
              exact absurd (congrArg Subtype.val hqab) hab
          exact hpar e he (hEnd.trans (hpair.trans he₀_eq.symm))
        let Hcon : LooplessMultigraph V' E' :=
          ⟨fun e ↦ Sym2.map q (H.ends e.val), fun e ↦ hq_diag e.val e.property⟩
        have hcon_iff : ∀ S' : Finset E',
            (H.spanningGraph (insert e₀ (S'.image Subtype.val))).Connected ↔
              (Hcon.spanningGraph S').Connected := fun S' ↦ by
          let G₁ := H.spanningGraph (insert e₀ (S'.image Subtype.val))
          let G₂ := Hcon.spanningGraph S'
          have hq_reach : ∀ x : V, G₁.Reachable x (q x).val := fun x ↦ by
            by_cases hx : x = v
            · subst hx
              simp only [q, dite_eq_left rfl]
              exact Adj.reachable ((H.spanningGraph_adj _ v u).mpr
                ⟨e₀, Finset.mem_insert_self _ _, he₀_eq.trans Sym2.eq_swap⟩)
            · simp only [q, dite_eq_right hx]
              exact Reachable.refl x
          have hhom : ∀ ⦃x y : V⦄, G₁.Adj x y → q x = q y ∨ G₂.Adj (q x) (q y) :=
            fun x y hadj ↦ by
              obtain ⟨e, he, hed⟩ := (H.spanningGraph_adj _ x y).mp hadj
              rcases Finset.mem_insert.mp he with rfl | him
              · left
                have hxy : s(x, y) = s(u, v) := hed.symm.trans he₀_eq
                rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [q, huv]
              · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp him
                right
                rw [Hcon.spanningGraph_adj]
                refine ⟨e', he', ?_⟩
                change Sym2.map q (H.ends e'.val) = s(q x, q y)
                rw [hed, Sym2.map_mk]
          have hpush : ∀ ⦃x y : V⦄, G₁.Reachable x y → G₂.Reachable (q x) (q y) := by
            intro x y hxy
            obtain ⟨w⟩ := hxy
            induction w with
            | nil => exact Reachable.refl _
            | @cons a b c hab _ ih =>
              rcases hhom hab with hEq | hadj2
              · exact hEq ▸ ih
              · exact (Adj.reachable hadj2).trans ih
          have hpull : ∀ ⦃x' y' : V'⦄, G₂.Reachable x' y' → G₁.Reachable x'.val y'.val := by
            intro x' y' hxy
            obtain ⟨w⟩ := hxy
            induction w with
            | nil => exact Reachable.refl _
            | @cons a' b' c' hab' _ ih =>
              obtain ⟨e', heS', hed'⟩ := (Hcon.spanningGraph_adj S' a' b').mp hab'
              rcases hed_ab : H.ends e'.val with ⟨a, b⟩
              have hqab : s(q a, q b) = s(a', b') := by
                have hed_map : Sym2.map q (H.ends e'.val) = s(a', b') := hed'
                rw [hed_ab, Sym2.map_mk] at hed_map
                exact hed_map
              have hadj1 : G₁.Adj a b := (H.spanningGraph_adj _ a b).mpr
                ⟨e'.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ heS'), hed_ab⟩
              have hr_ab : G₁.Reachable (q a).val (q b).val :=
                (hq_reach a).symm.trans ((Adj.reachable hadj1).trans (hq_reach b))
              have hr_a'b' : G₁.Reachable a'.val b'.val := by
                rcases Sym2.eq_iff.mp hqab with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rwa [← h1, ← h2]
                · exact (h2 ▸ h1 ▸ hr_ab).symm
              exact hr_a'b'.trans ih
          constructor
          · intro h1
            have hp : G₂.Preconnected := fun x' y' ↦ by
              have hqx' : q x'.val = x' := by simp [q, x'.property]
              have hqy' : q y'.val = y' := by simp [q, y'.property]
              simpa only [hqx', hqy'] using hpush (h1.preconnected x'.val y'.val)
            exact { preconnected := hp, nonempty := ⟨⟨u, huv⟩⟩ }
          · intro h2
            have hp : G₁.Preconnected := fun x y ↦ (hq_reach x).trans
              ((hpull (h2.preconnected (q x) (q y))).trans (hq_reach y).symm)
            exact { preconnected := hp, nonempty := ⟨u⟩ }
        have hcon_conn : (Hcon.spanningGraph Finset.univ).Connected := by
          rw [← hcon_iff Finset.univ]
          have huniv : insert e₀ ((Finset.univ : Finset E').image Subtype.val) = Finset.univ := by
            ext e
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
              Subtype.exists, iff_true]
            by_cases h : e = e₀
            · exact Or.inl h
            · exact Or.inr ⟨e, h, rfl⟩
          exact huniv ▸ hconn
        have hcon_sum : (∑ S ∈ (Finset.univ : Finset (Finset E)).filter
            (fun S ↦ (H.spanningGraph S).Connected ∧ e₀ ∈ S), (-1 : ℤ) ^ S.card) =
            - Hcon.signedCount := by
          rw [LooplessMultigraph.signedCount, ← Finset.sum_neg_distrib]
          exact (Finset.sum_bij (s := (Finset.univ : Finset (Finset E')).filter
              fun S' ↦ (Hcon.spanningGraph S').Connected)
            (t := (Finset.univ : Finset (Finset E)).filter
              (fun S ↦ (H.spanningGraph S).Connected ∧ e₀ ∈ S))
            (fun S' _ ↦ insert e₀ (S'.image Subtype.val))
            (fun S' hS' ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
              exact ⟨(hcon_iff S').mpr hS', Finset.mem_insert_self _ _⟩)
            (fun S₁ _ S₂ _ h ↦ by
              ext e
              have hmem := Finset.ext_iff.mp h e.val
              have h1 : (e.val ∈ insert e₀ (S₁.image Subtype.val)) ↔ e ∈ S₁ := by
                simp only [Finset.mem_insert, e.property, false_or, Finset.mem_image,
                  Subtype.exists]
                exact ⟨fun ⟨a, ha, hmem', heq⟩ ↦ by
                  have he' : e = ⟨a, ha⟩ := Subtype.ext heq.symm
                  exact he' ▸ hmem', fun hS₁ ↦ ⟨e.val, e.property, hS₁, rfl⟩⟩
              have h2 : (e.val ∈ insert e₀ (S₂.image Subtype.val)) ↔ e ∈ S₂ := by
                simp only [Finset.mem_insert, e.property, false_or, Finset.mem_image,
                  Subtype.exists]
                exact ⟨fun ⟨a, ha, hmem', heq⟩ ↦ by
                  have he' : e = ⟨a, ha⟩ := Subtype.ext heq.symm
                  exact he' ▸ hmem', fun hS₂ ↦ ⟨e.val, e.property, hS₂, rfl⟩⟩
              exact h1.symm.trans (hmem.trans h2))
            (fun S hS ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
              let S' : Finset E' := Finset.univ.filter fun e ↦ e.val ∈ S
              have hS_eq : insert e₀ (S'.image Subtype.val) = S := by
                ext e
                simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and, Subtype.exists, exists_and_right, exists_eq_right, S']
                constructor
                · rintro (rfl | ⟨_, heS⟩)
                  · exact hS.2
                  · exact heS
                · intro heS; by_cases h : e = e₀ <;> [exact Or.inl h; exact Or.inr ⟨h, heS⟩]
              exact ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hcon_iff S').mp (hS_eq ▸ hS.1)⟩, hS_eq⟩)
            fun S' _ ↦ by
              have hnot : e₀ ∉ S'.image Subtype.val := by
                simp only [Finset.mem_image, Subtype.exists]
                rintro ⟨a, ha, _, heq⟩; exact ha heq
              rw [Finset.card_insert_of_notMem hnot,
                Finset.card_image_of_injective S' Subtype.val_injective, pow_succ]
              ring).symm
        have hcardV' : Fintype.card V' + 1 = Fintype.card V := by
          have hv : Fintype.card V' = (Finset.univ.erase v).card := by
            refine Finset.card_bij (fun x _ ↦ x.val)
              (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
          rw [hv, Finset.card_erase_add_one (Finset.mem_univ v), Finset.card_univ]
        have hih_con := ih (Fintype.card V' + Fintype.card E') (by omega) V' E' Hcon rfl hcon_conn
        have hsign : (-1 : ℤ) ^ (Fintype.card V - 1) * (- Hcon.signedCount) =
            (-1 : ℤ) ^ (Fintype.card V' - 1) * Hcon.signedCount := by
          have hpow : (-1 : ℤ) ^ (Fintype.card V - 1) =
              - (-1 : ℤ) ^ (Fintype.card V' - 1) := by
            rw [show Fintype.card V - 1 = (Fintype.card V' - 1) + 1 by omega, pow_succ]
            ring
          rw [hpow]
          ring
        have hmul_eq : (-1 : ℤ) ^ (Fintype.card V - 1) * H.signedCount =
            (-1 : ℤ) ^ (Fintype.card V - 1) * Hdel.signedCount +
              (-1 : ℤ) ^ (Fintype.card V' - 1) * Hcon.signedCount := by
          rw [hsplit, hcon_sum, mul_add, hsign]
        rw [hmul_eq]
        by_cases hdel_conn : (Hdel.spanningGraph Finset.univ).Connected
        · have hih_del := ih (Fintype.card V + Fintype.card E') (by omega) V E' Hdel rfl hdel_conn
          linarith
        · have hdel_zero : Hdel.signedCount = 0 := by
            rw [LooplessMultigraph.signedCount]
            refine Finset.sum_eq_zero fun S' hS' ↦ ?_
            exfalso
            apply hdel_conn
            have hsub : Hdel.spanningGraph S' ≤ Hdel.spanningGraph Finset.univ := by
              intro x y hadj
              obtain ⟨e, _, hed⟩ := (Hdel.spanningGraph_adj S' x y).mp hadj
              exact (Hdel.spanningGraph_adj Finset.univ x y).mpr ⟨e, Finset.mem_univ _, hed⟩
            exact (Finset.mem_filter.mp hS').2.mono hsub
          rw [hdel_zero, mul_zero, zero_add]
          exact hih_con

/-- For every connected finite simple graph $G = (V, E)$, the alternating signed count of
connected spanning subgraphs is nonzero and satisfies
$$(-1)^{|V|-1} \sum_{\substack{S \subseteq E(G) \\ (V, S)\text{ connected}}} (-1)^{|S|} \ge 1.$$ -/
theorem one_le_alternating_connectedSpanningSignedCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    1 ≤ (-1 : ℤ) ^ (Fintype.card V - 1) * connectedSpanningSignedCount G := by
  classical
  let H : LooplessMultigraph V G.edgeSet :=
    ⟨Subtype.val, fun e hdiag ↦ G.not_isDiag_of_mem_edgeSet e.property hdiag⟩
  have hH_univ : H.spanningGraph Finset.univ = G := by
    ext x y
    rw [H.spanningGraph_adj]
    constructor
    · rintro ⟨e, _, hed⟩
      exact G.mem_edgeSet.mp (hed ▸ e.property)
    · intro hxy
      exact ⟨⟨s(x, y), G.mem_edgeSet.mpr hxy⟩, Finset.mem_univ _, rfl⟩
  have hcount : H.signedCount = connectedSpanningSignedCount G := by
    rw [LooplessMultigraph.signedCount, connectedSpanningSignedCount_def]
    refine Finset.sum_bij
      (s := (Finset.univ : Finset (Finset G.edgeSet)).filter fun S ↦
        (H.spanningGraph S).Connected)
      (t := @Finset.filter (Finset (Sym2 V))
        (fun S ↦ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Connected)
        (Classical.decPred _) G.edgeFinset.powerset)
      (fun S _ ↦ S.image Subtype.val)
      (fun S hS ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hS ⊢
        have hsub : S.image Subtype.val ⊆ G.edgeFinset := by
          intro e he
          obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
          exact G.mem_edgeFinset.mpr e'.property
        exact ⟨hsub, hS⟩)
      (fun S₁ _ S₂ _ h ↦ Finset.image_injective Subtype.val_injective h)
      (fun T hT ↦ by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        let S : Finset G.edgeSet := Finset.univ.filter fun e ↦ e.val ∈ T
        have hS_eq : S.image Subtype.val = T := by
          ext e
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Subtype.exists, exists_and_right, exists_eq_right, S]
          exact ⟨fun ⟨_, heT⟩ ↦ heT, fun heT ↦ ⟨G.mem_edgeFinset.mp (hT.1 heT), heT⟩⟩
        have hconnS : (H.spanningGraph S).Connected := by
          change (SimpleGraph.fromEdgeSet
            ((S.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V))).Connected
          rw [hS_eq]
          exact hT.2
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconnS⟩, hS_eq⟩)
      fun S _ ↦ by rw [Finset.card_image_of_injective S Subtype.val_injective]
  rw [← hcount]
  exact LooplessMultigraph.one_le_alternating_signedCount
    (Fintype.card V + Fintype.card G.edgeSet) V G.edgeSet H rfl (hH_univ.symm ▸ hconn)

/-- For every connected finite simple graph $G$, `connectedSpanningSignedCount G ≠ 0`. -/
theorem connectedSpanningSignedCount_ne_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) : connectedSpanningSignedCount G ≠ 0 := by
  intro h0
  have h := one_le_alternating_connectedSpanningSignedCount G hconn
  rw [h0, mul_zero] at h
  omega

end ConnectedSpanningSignedCount

end SimpleGraph
