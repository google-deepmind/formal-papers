module

public import PaperLib.Combinatorics.Hypergraph.Berge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Greedy Berge-Forest Embeddings and Degeneracy Bounds Outside Forbidden Sets

This module develops greedy embeddings of arbitrary finite acyclic graphs (forests) as Berge
copies inside finite `k`-uniform hypergraphs (`TauCeti.UniformHypergraph k V`), avoiding a
forbidden vertex subset `Z` while placing distinct graph vertices into distinct fibers of a
coloring or partition map `partOf : V → ι`, together with the resulting degeneracy, edge-count,
and linear Berge saturation consequences.

1. **Greedy outside-`Z` distinct-part Berge-forest embedding**: if `J : UniformHypergraph k V` is
   not hereditarily `γ`-degenerate for `γ := (#Z + a * Nat.card R).choose (k - 1) + Nat.card R`,
   where every `partOf`-fiber outside `Z` has size at most `a`, then `J` contains a Berge copy of
   any finite acyclic graph `T` on `R` whose core vertices avoid `Z` and lie in pairwise distinct
   `partOf`-fibers (`exists_bergeCopy_outside_of_not_isSubhypergraphDegenerate`).
2. **Contrapositive degeneracy and edge-difference bounds**: failure to admit such a Berge copy
   forces hereditary `γ`-degeneracy (`isSubhypergraphDegenerate_of_not_exists_bergeCopy_outside`),
   `γ`-degeneracy (`isDegenerate_of_not_exists_bergeCopy_outside`), the linear edge bound
   `#J.edges ≤ γ * Fintype.card V` for `1 ≤ k` (`card_edges_le_of_not_exists_bergeCopy_outside`),
   and the relative extension bound `#H.edges ≤ #H₀.edges + γ * Fintype.card V` whenever
   `H₀.edges ⊆ H.edges` (`card_edges_sdiff_le_of_not_exists_bergeCopy_outside`).
3. **Asymptotic linear Berge saturation wrapper**: combining greedy saturation extension with a
   linear-sized Berge-`F`-free base `H₀` whose Berge-`F`-free extensions have linear difference
   yields `sat_k(n, Berge-F) = O(n)` (`bergeSaturationNumber_isBigO_of_extension_degeneracy`).
4. **Non-vacuity and sharpness witnesses**: concrete examples on `Fin 3`, `Fin 4`, and `Fin 7`
   demonstrating nontrivial `Z`, nontrivial `partOf`, and exact threshold sharpness
   (`exists_nontrivial_bergeTreeDegeneracy_witnesses`).

## Main declarations

- `TauCeti.UniformHypergraph.exists_bergeCopy_outside_of_not_isSubhypergraphDegenerate`
- `TauCeti.UniformHypergraph.isSubhypergraphDegenerate_of_not_exists_bergeCopy_outside`
- `TauCeti.UniformHypergraph.isDegenerate_of_not_exists_bergeCopy_outside`
- `TauCeti.UniformHypergraph.card_edges_le_of_not_exists_bergeCopy_outside`
- `TauCeti.UniformHypergraph.card_edges_sdiff_le_of_not_exists_bergeCopy_outside`
- `TauCeti.UniformHypergraph.bergeSaturationNumber_isBigO_of_extension_degeneracy`
- `TauCeti.UniformHypergraph.exists_nontrivial_bergeTreeDegeneracy_witnesses`

## References

* Tianying Xie, *A linear upper bound for Berge saturation numbers*, arXiv:2610.11409 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Private acyclic-graph peeling and hypergraph degree helpers -/

section Helpers

private lemma card_edgeFinset_lt_of_isAcyclic {R : Type*} [Fintype R] [Nonempty R]
    {T : SimpleGraph R} [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    #T.edgeFinset < Fintype.card R := by
  have h := hT.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card] at h
  have hcard : T.edgeSet.ncard = #T.edgeFinset := by
    rw [← Set.ncard_coe_finset T.edgeFinset, SimpleGraph.edgeFinset, Set.coe_toFinset]
  omega

private lemma exists_degree_le_one_of_isAcyclic {R : Type*} [Fintype R] [Nonempty R]
    {T : SimpleGraph R} [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    ∃ v : R, T.degree v ≤ 1 := by
  by_contra! h
  have hsum : 2 * Fintype.card R ≤ ∑ v : R, T.degree v := by
    calc 2 * Fintype.card R
        = ∑ _v : R, 2 := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : R, T.degree v := sum_le_sum fun v _ ↦ h v
  rw [T.sum_degrees_eq_twice_card_edges] at hsum
  have hlt := card_edgeFinset_lt_of_isAcyclic hT
  omega

private lemma degree_eq_zero_of_zero {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 0 V) (v : V) : H.degree v = 0 := by
  rw [degree_def, card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
  have hcard : #e = 0 := H.edge_card e heH
  have hpos : 0 < #e := card_pos.mpr ⟨v, hve⟩
  omega

private lemma card_incEdges_filter_subset_le_choose {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (Y : Finset V) {x : V} (hx : x ∈ Y) :
    #((H.incEdges x).filter (· ⊆ Y)) ≤ (#Y - 1).choose (k - 1) := by
  have hcard : #((H.incEdges x).filter (· ⊆ Y)) ≤ #((Y.erase x).powersetCard (k - 1)) := by
    refine card_le_card_of_injOn (fun e ↦ e.erase x) ?_ ?_
    · intro e he
      rcases mem_filter.mp (mem_coe.mp he) with ⟨heInc, heY⟩
      rcases mem_incEdges_iff.mp heInc with ⟨heH, hxe⟩
      refine mem_coe.mpr (mem_powersetCard.mpr ⟨erase_subset_erase x heY, ?_⟩)
      rw [card_erase_of_mem hxe, H.edge_card e heH]
    · intro e₁ he₁ e₂ he₂ hEq
      have hx₁ : x ∈ e₁ := (mem_incEdges_iff.mp (mem_filter.mp (mem_coe.mp he₁)).1).2
      have hx₂ : x ∈ e₂ := (mem_incEdges_iff.mp (mem_filter.mp (mem_coe.mp he₂)).1).2
      dsimp only at hEq
      rw [← insert_erase hx₁, ← insert_erase hx₂, hEq]
  exact hcard.trans_eq (by rw [card_powersetCard, card_erase_of_mem hx])

private lemma degree_induce_le_choose {k : ℕ} {V : Type*} [DecidableEq V]
    (J : UniformHypergraph k V) (W : Finset V) {x : V} (hx : x ∈ W) :
    (J.induce W).degree x ≤ (#W - 1).choose (k - 1) := by
  have hfil : ((J.induce W).incEdges x).filter (· ⊆ W) = (J.induce W).incEdges x := by
    ext e
    simp only [mem_filter, mem_incEdges_iff, mem_induce_edges_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1.2⟩⟩
  rw [degree_def, ← hfil]
  exact card_incEdges_filter_subset_le_choose (J.induce W) W hx

private lemma one_le_k_and_lt_card_of_induce_degree {k : ℕ} {V : Type*} [DecidableEq V]
    {J : UniformHypergraph k V} {W : Finset V} (hW : W.Nonempty) {m c : ℕ}
    (hdeg : ∀ x ∈ W, m.choose (k - 1) + c < (J.induce W).degree x) :
    1 ≤ k ∧ m < #W := by
  rcases hW with ⟨x, hx⟩
  have hdx := hdeg x hx
  have hk : 1 ≤ k := by
    by_contra! hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    rw [degree_eq_zero_of_zero] at hdx
    omega
  refine ⟨hk, ?_⟩
  by_contra! hWm
  have hle : (J.induce W).degree x ≤ (#W - 1).choose (k - 1) :=
    degree_induce_le_choose J W hx
  have hch : (#W - 1).choose (k - 1) ≤ m.choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  omega

private lemma exists_bergeCopy_induce_outside {k : ℕ} {V ι R : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq ι] [Fintype R]
    {J : UniformHypergraph k V} {W Z : Finset V} {partOf : V → ι} {a : ℕ}
    (ha : ∀ i : ι, #(univ.filter (fun v : V ↦ v ∉ Z ∧ partOf v = i)) ≤ a)
    (hWsize : #Z + a * Fintype.card R < #W)
    (hWdeg : ∀ x ∈ W,
      (#Z + a * Fintype.card R).choose (k - 1) + Fintype.card R < (J.induce W).degree x)
    {T : SimpleGraph R} (hT : T.IsAcyclic) :
    ∀ (n : ℕ) (S : Finset R), #S = n →
      ∃ b : BergeCopy (T.induce (S : Set R)) (J.induce W),
        (∀ r : ↥S, b.toVert r ∈ W) ∧ (∀ r : ↥S, b.toVert r ∉ Z) ∧
          Function.Injective (fun r : ↥S ↦ partOf (b.toVert r)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hSn
    have hSem : S = ∅ := card_eq_zero.mp hSn
    have : IsEmpty ↥S := ⟨fun ⟨r, hr⟩ ↦ by rw [hSem] at hr; exact notMem_empty r hr⟩
    have : IsEmpty (T.induce (S : Set R)).edgeSet :=
      ⟨fun ⟨e, he⟩ ↦ Sym2.ind (fun u _ _ ↦ isEmptyElim u) e he⟩
    refine ⟨{ toVert := Function.Embedding.ofIsEmpty
              toEdge := Function.Embedding.ofIsEmpty
              mem_toEdge := fun e ↦ isEmptyElim e },
      fun r ↦ isEmptyElim r, fun r ↦ isEmptyElim r, fun r ↦ isEmptyElim r⟩
  | succ m ih =>
    intro S hSn
    have hSne : S.Nonempty := card_pos.mp (by omega)
    have : Nonempty ↥S := hSne.to_subtype
    rcases exists_degree_le_one_of_isAcyclic (hT.induce (S : Set R)) with ⟨v₀, hv₀_deg⟩
    let v : R := v₀.val
    have hvS : v ∈ S := v₀.property
    let S' : Finset R := S.erase v
    have hS'card : #S' = m := by rw [card_erase_of_mem hvS, hSn, Nat.add_sub_cancel]
    rcases ih S' hS'card with ⟨b', hb'W, hb'Z, hb'inj⟩
    let Y : Finset V :=
      Z ∪ (univ : Finset ↥S').biUnion (fun u ↦
        univ.filter (fun w : V ↦ w ∉ Z ∧ partOf w = partOf (b'.toVert u)))
    have hZY : Z ⊆ Y := subset_union_left
    have hb'Y : ∀ u : ↥S', b'.toVert u ∈ Y := fun u ↦
      mem_union_right _ (mem_biUnion.mpr ⟨u, mem_univ u, mem_filter.mpr ⟨mem_univ _, hb'Z u, rfl⟩⟩)
    have hYcard : #Y ≤ #Z + a * Fintype.card R := by
      calc #Y
          ≤ #Z + #((univ : Finset ↥S').biUnion (fun u ↦
              univ.filter (fun w : V ↦ w ∉ Z ∧ partOf w = partOf (b'.toVert u)))) :=
            card_union_le _ _
        _ ≤ #Z + ∑ u : ↥S',
              #(univ.filter (fun w : V ↦ w ∉ Z ∧ partOf w = partOf (b'.toVert u))) :=
            Nat.add_le_add_left card_biUnion_le _
        _ ≤ #Z + ∑ _u : ↥S', a := Nat.add_le_add_left (sum_le_sum fun u _ ↦ ha _) _
        _ = #Z + a * Fintype.card ↥S' := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
        _ ≤ #Z + a * Fintype.card R := by
            gcongr
            simpa [Fintype.card_coe] using card_le_univ S'
    let inclV : ↥S' ↪ ↥S :=
      ⟨fun u ↦ ⟨u.val, mem_of_mem_erase u.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let inclE : (T.induce (S' : Set R)).edgeSet ↪ (T.induce (S : Set R)).edgeSet :=
      ⟨fun ⟨e, he⟩ ↦ ⟨e.map inclV, by
          revert he
          refine Sym2.ind (fun x y hxy ↦ ?_) e
          exact hxy⟩,
        fun _ _ h ↦ Subtype.ext (Sym2.map.injective inclV.injective (Subtype.mk.inj h))⟩
    have hexists_inclE : ∀ f : (T.induce (S : Set R)).edgeSet, v₀ ∉ f.val →
        ∃ f' : (T.induce (S' : Set R)).edgeSet, inclE f' = f := by
      intro ⟨e, he⟩ hnot
      revert he hnot
      refine Sym2.ind (fun x y hxy hnot ↦ ?_) e
      have hxv : x.val ≠ v := fun hx ↦ hnot (by
        have hEq : x = v₀ := Subtype.ext hx
        simp [hEq])
      have hyv : y.val ≠ v := fun hy ↦ hnot (by
        have hEq : y = v₀ := Subtype.ext hy
        simp [hEq])
      let x' : ↥S' := ⟨x.val, mem_erase.mpr ⟨hxv, x.property⟩⟩
      let y' : ↥S' := ⟨y.val, mem_erase.mpr ⟨hyv, y.property⟩⟩
      exact ⟨⟨s(x', y'), hxy⟩, Subtype.ext rfl⟩
    have hmem_lift : ∀ {f : (T.induce (S : Set R)).edgeSet}
        {f' : (T.induce (S' : Set R)).edgeSet}, inclE f' = f →
        ∀ {r : ↥S} (hr : r ∈ f.val) (hr0 : r ≠ v₀),
        (⟨r.val, mem_erase.mpr ⟨fun h ↦ hr0 (Subtype.ext h), r.property⟩⟩ : ↥S') ∈ f'.val := by
      intro f f' hEq r hr hr0
      have hr' : inclV ⟨r.val, mem_erase.mpr ⟨fun h ↦ hr0 (Subtype.ext h), r.property⟩⟩ ∈
          f'.val.map inclV := by
        change r ∈ (inclE f').val
        rw [hEq]
        exact hr
      rcases Sym2.mem_map.mp hr' with ⟨u, hu, hu_eq⟩
      rwa [← inclV.injective hu_eq]
    have hne_of_notMem : ∀ {f : (T.induce (S : Set R)).edgeSet},
        v₀ ∉ f.val → ∀ {r : ↥S}, r ∈ f.val → r ≠ v₀ := fun hnot _ hr hEq ↦ hnot (hEq ▸ hr)
    have mkVert_props : ∀ (y : V), y ∈ W → y ∉ Y →
        ∃ (toVert : ↥S ↪ V),
          (toVert v₀ = y) ∧
          (∀ {r : ↥S} (hr : r ≠ v₀),
            toVert r = b'.toVert ⟨r.val, mem_erase.mpr ⟨fun h ↦ hr (Subtype.ext h), r.property⟩⟩) ∧
          (∀ r : ↥S, toVert r ∈ W) ∧
          (∀ r : ↥S, toVert r ∉ Z) ∧
          Function.Injective (fun r : ↥S ↦ partOf (toVert r)) := by
      intro y hyW hyY
      let toVertFun (r : ↥S) : V :=
        if hr : r = v₀ then y
        else b'.toVert ⟨r.val, mem_erase.mpr ⟨fun h ↦ hr (Subtype.ext h), r.property⟩⟩
      let toVert : ↥S ↪ V :=
        ⟨toVertFun, fun r₁ r₂ hEq ↦ by
          dsimp only [toVertFun] at hEq
          split_ifs at hEq with h1 h2
          · exact h1.trans h2.symm
          · exact absurd (hEq ▸ hb'Y _) hyY
          · exact absurd (hEq.symm ▸ hb'Y _) hyY
          · exact Subtype.ext (Subtype.mk.inj (b'.toVert.injective hEq))⟩
      refine ⟨toVert, by change toVertFun v₀ = y; simp [toVertFun],
        fun {r} hr ↦ by change toVertFun r = _; simp [toVertFun, hr],
        fun r ↦ ?_, fun r ↦ ?_, fun r₁ r₂ hEq ↦ ?_⟩
      · change toVertFun r ∈ W
        dsimp only [toVertFun]
        split_ifs
        · exact hyW
        · exact hb'W _
      · change toVertFun r ∉ Z
        dsimp only [toVertFun]
        split_ifs
        · exact fun hz ↦ hyY (hZY hz)
        · exact hb'Z _
      · have hyZ : y ∉ Z := fun hz ↦ hyY (hZY hz)
        change partOf (toVertFun r₁) = partOf (toVertFun r₂) at hEq
        dsimp only [toVertFun] at hEq
        split_ifs at hEq with h1 h2
        · exact h1.trans h2.symm
        · have hy_in : y ∈ Y := mem_union_right _ (mem_biUnion.mpr
            ⟨_, mem_univ _, mem_filter.mpr ⟨mem_univ _, hyZ, hEq⟩⟩)
          exact absurd hy_in hyY
        · have hy_in : y ∈ Y := mem_union_right _ (mem_biUnion.mpr
            ⟨_, mem_univ _, mem_filter.mpr ⟨mem_univ _, hyZ, hEq.symm⟩⟩)
          exact absurd hy_in hyY
        · exact Subtype.ext (Subtype.mk.inj (hb'inj hEq))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv₀_deg with hdeg0 | hdeg1
    · have hWY : (W \ Y).Nonempty := by
        by_contra hEmp
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hEmp
        have hle := (card_le_card hEmp).trans hYcard
        omega
      rcases hWY with ⟨y, hy⟩
      rcases mem_sdiff.mp hy with ⟨hyW, hyY⟩
      rcases mkVert_props y hyW hyY with ⟨toVert, _, htoVert_ne, hW_all, hZ_all, hinj_all⟩
      have hv_notMem : ∀ f : (T.induce (S : Set R)).edgeSet, v₀ ∉ f.val := by
        intro ⟨e, he⟩ hmem
        revert he hmem
        refine Sym2.ind (fun a b hab hmem ↦ ?_) e
        have hadj : ∃ w : ↥S, (T.induce (S : Set R)).Adj v₀ w := by
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact ⟨b, hab⟩
          · exact ⟨a, hab.symm⟩
        have hpos : 0 < (T.induce (S : Set R)).degree v₀ :=
          (T.induce (S : Set R)).degree_pos_iff_exists_adj v₀ |>.mpr hadj
        omega
      let lift (f : (T.induce (S : Set R)).edgeSet) :
          (T.induce (S' : Set R)).edgeSet :=
        Classical.choose (hexists_inclE f (hv_notMem f))
      have hlift_spec : ∀ f, inclE (lift f) = f :=
        fun f ↦ Classical.choose_spec (hexists_inclE f (hv_notMem f))
      let toEdge : (T.induce (S : Set R)).edgeSet ↪ (J.induce W).edges :=
        ⟨fun f ↦ b'.toEdge (lift f), fun f₁ f₂ hEq ↦ by
          have hl : lift f₁ = lift f₂ := b'.toEdge.injective hEq
          rw [← hlift_spec f₁, ← hlift_spec f₂, hl]⟩
      refine ⟨{ toVert := toVert, toEdge := toEdge, mem_toEdge := fun f r hr ↦ ?_ },
        hW_all, hZ_all, hinj_all⟩
      have hr0 : r ≠ v₀ := hne_of_notMem (hv_notMem f) hr
      rw [htoVert_ne hr0]
      exact b'.mem_toEdge (lift f) (hmem_lift (hlift_spec f) hr hr0)
    · rcases SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg1 with ⟨p, hvp, hp_uniq⟩
      have hp_ne : p ≠ v₀ := hvp.ne.symm
      let p' : ↥S' := ⟨p.val, mem_erase.mpr ⟨fun h ↦ hp_ne (Subtype.ext h), p.property⟩⟩
      let x : V := b'.toVert p'
      have hxW : x ∈ W := hb'W p'
      have hxY : x ∈ Y := hb'Y p'
      let f₀ : (T.induce (S : Set R)).edgeSet :=
        ⟨s(v₀, p), (T.induce (S : Set R)).mem_edgeSet.mpr hvp⟩
      have hf₀_uniq : ∀ f : (T.induce (S : Set R)).edgeSet, v₀ ∈ f.val → f = f₀ := by
        intro ⟨e, he⟩ hmem
        revert he hmem
        refine Sym2.ind (fun a b hab hmem ↦ ?_) e
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · have hb : b = p := hp_uniq b hab
          exact Subtype.ext (by subst hb; rfl)
        · have ha : a = p := hp_uniq a hab.symm
          exact Subtype.ext (by subst ha; exact Sym2.eq_swap)
      let E_used : Finset (Finset V) :=
        (univ : Finset (T.induce (S' : Set R)).edgeSet).image (fun g ↦ (b'.toEdge g).val)
      have hE_used_lt : #E_used < Fintype.card R := by
        have h1 : #E_used ≤ Fintype.card (T.induce (S' : Set R)).edgeSet :=
          (card_image_le (f := fun g ↦ (b'.toEdge g).val)).trans_eq card_univ
        have h2 : Fintype.card (T.induce (S' : Set R)).edgeSet < Fintype.card R := by
          by_cases hS'ne : S'.Nonempty
          · have : Nonempty ↥S' := hS'ne.to_subtype
            have hlt := card_edgeFinset_lt_of_isAcyclic (hT.induce (S' : Set R))
            have hcardS' : Fintype.card ↥(S' : Set R) = #S' := by simp
            rw [SimpleGraph.edgeFinset_card, hcardS'] at hlt
            exact hlt.trans_le (card_le_univ S')
          · rw [not_nonempty_iff_eq_empty] at hS'ne
            have : IsEmpty ↥S' :=
              ⟨fun ⟨r, hr⟩ ↦ by rw [hS'ne] at hr; exact notMem_empty r hr⟩
            have : IsEmpty (T.induce (S' : Set R)).edgeSet :=
              ⟨fun ⟨e, he⟩ ↦ Sym2.ind (fun u _ _ ↦ isEmptyElim u) e he⟩
            rw [Fintype.card_eq_zero]
            exact Fintype.card_pos_iff.mpr ⟨v⟩
        exact h1.trans_lt h2
      let bad : Finset (Finset V) :=
        ((J.induce W).incEdges x).filter (fun e ↦ e ⊆ Y ∨ e ∈ E_used)
      have hbad_sub : bad ⊆ (J.induce W).incEdges x := filter_subset _ _
      have hbad_lt : #bad < (J.induce W).degree x := by
        have hsub_bad : bad ⊆ ((J.induce W).incEdges x).filter (· ⊆ Y) ∪ E_used := by
          intro e he
          rcases mem_filter.mp he with ⟨heInc, hsubY | heUsed⟩
          · exact mem_union_left _ (mem_filter.mpr ⟨heInc, hsubY⟩)
          · exact mem_union_right _ heUsed
        have hle_sum := (card_le_card hsub_bad).trans (card_union_le _ _)
        have hY_fil : #(((J.induce W).incEdges x).filter (· ⊆ Y)) ≤ (#Y - 1).choose (k - 1) :=
          card_incEdges_filter_subset_le_choose (J.induce W) Y hxY
        have hch : (#Y - 1).choose (k - 1) ≤ (#Z + a * Fintype.card R).choose (k - 1) :=
          Nat.choose_le_choose (k - 1) (by omega)
        have hx_deg := hWdeg x hxW
        omega
      have hgood : (((J.induce W).incEdges x) \ bad).Nonempty := by
        rw [← card_pos]
        have hsub_le : #bad ≤ #((J.induce W).incEdges x) := card_le_card hbad_sub
        have hcs : #(((J.induce W).incEdges x) \ bad) =
            #((J.induce W).incEdges x) - #bad := card_sdiff_of_subset hbad_sub
        rw [degree_def] at hbad_lt
        omega
      rcases hgood with ⟨e, he⟩
      rcases mem_sdiff.mp he with ⟨heInc, heNotBad⟩
      rcases mem_incEdges_iff.mp heInc with ⟨heInd, hxe⟩
      have heNotSub : ¬ e ⊆ Y := fun hsubY ↦
        heNotBad (mem_filter.mpr ⟨heInc, Or.inl hsubY⟩)
      have heNotUsed : e ∉ E_used := fun hused ↦
        heNotBad (mem_filter.mpr ⟨heInc, Or.inr hused⟩)
      rcases not_subset.mp heNotSub with ⟨y, hye, hyY⟩
      have hyW : y ∈ W := (mem_induce_edges_iff.mp heInd).2 hye
      rcases mkVert_props y hyW hyY with
        ⟨toVert, htoVert_v0, htoVert_ne, hW_all, hZ_all, hinj_all⟩
      let lift (f : (T.induce (S : Set R)).edgeSet) (hf : f ≠ f₀) :
          (T.induce (S' : Set R)).edgeSet :=
        Classical.choose (hexists_inclE f fun hv ↦ hf (hf₀_uniq f hv))
      have hlift_spec : ∀ (f : (T.induce (S : Set R)).edgeSet) (hf : f ≠ f₀),
          inclE (lift f hf) = f := fun f hf ↦
        Classical.choose_spec (hexists_inclE f fun hv ↦ hf (hf₀_uniq f hv))
      let toEdgeFun (f : (T.induce (S : Set R)).edgeSet) : (J.induce W).edges :=
        if hf : f = f₀ then ⟨e, heInd⟩ else b'.toEdge (lift f hf)
      let toEdge : (T.induce (S : Set R)).edgeSet ↪ (J.induce W).edges :=
        ⟨toEdgeFun, fun f₁ f₂ hEq ↦ by
          dsimp only [toEdgeFun] at hEq
          split_ifs at hEq with h1 h2 h3
          · exact h1.trans h2.symm
          · have hmem : e ∈ E_used := mem_image.mpr
              ⟨lift f₂ h2, mem_univ _, congrArg Subtype.val hEq.symm⟩
            exact absurd hmem heNotUsed
          · have hmem : e ∈ E_used := mem_image.mpr
              ⟨lift f₁ h1, mem_univ _, congrArg Subtype.val hEq⟩
            exact absurd hmem heNotUsed
          · have hl : lift f₁ h1 = lift f₂ h3 := b'.toEdge.injective hEq
            rw [← hlift_spec f₁ h1, ← hlift_spec f₂ h3, hl]⟩
      refine ⟨{ toVert := toVert, toEdge := toEdge, mem_toEdge := fun f r hr ↦ ?_ },
        hW_all, hZ_all, hinj_all⟩
      change toVert r ∈ (toEdgeFun f).val
      dsimp only [toEdgeFun]
      split_ifs with hf
      · subst hf
        rcases Sym2.mem_iff.mp hr with rfl | rfl
        · rwa [htoVert_v0]
        · rwa [htoVert_ne hp_ne]
      · have hv_not : v₀ ∉ f.val := fun hv ↦ hf (hf₀_uniq f hv)
        have hr0 : r ≠ v₀ := hne_of_notMem hv_not hr
        rw [htoVert_ne hr0]
        exact b'.mem_toEdge (lift f hf) (hmem_lift (hlift_spec f hf) hr hr0)

end Helpers

/-! ### Greedy Berge-forest embeddings, degeneracy bounds, and saturation consequences -/

section BergeTreeDegeneracy

variable {k : ℕ} {V ι R : Type*}

/-- **Greedy Berge-forest embedding outside `Z` with distinct `partOf`-fibers**: if a finite
`k`-uniform hypergraph `J` is not hereditarily `γ`-degenerate for
`γ = (#Z + a * Nat.card R).choose (k - 1) + Nat.card R`, where every fiber of `partOf : V → ι`
outside `Z` has size at most `a`, then `J` contains a Berge copy of any finite acyclic graph `T`
on `R` whose core vertices avoid `Z` and map injectively under `partOf`. -/
theorem exists_bergeCopy_outside_of_not_isSubhypergraphDegenerate
    [Fintype V] [DecidableEq V] [DecidableEq ι] [Finite R]
    (J : UniformHypergraph k V) (Z : Finset V) (partOf : V → ι) (a : ℕ)
    (ha : ∀ i : ι, #(Finset.univ.filter (fun v : V ↦ v ∉ Z ∧ partOf v = i)) ≤ a)
    (T : SimpleGraph R) (hT : T.IsAcyclic)
    (hnot : ¬ J.IsSubhypergraphDegenerate
      ((#Z + a * Nat.card R).choose (k - 1) + Nat.card R)) :
    ∃ b : BergeCopy T J, (∀ r : R, b.toVert r ∉ Z) ∧ Function.Injective (partOf ∘ b.toVert) := by
  classical
  have : Fintype R := Fintype.ofFinite R
  rw [Nat.card_eq_fintype_card] at hnot
  rw [isSubhypergraphDegenerate_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨W, hWne, hWdeg⟩
  rcases one_le_k_and_lt_card_of_induce_degree hWne hWdeg with ⟨_, hWsize⟩
  rcases exists_bergeCopy_induce_outside ha hWsize hWdeg hT (Fintype.card R) univ card_univ with
    ⟨bW, _, hbWZ, hbWinj⟩
  let toUniv : R ↪ ↥(univ : Finset R) :=
    ⟨fun r ↦ ⟨r, mem_univ r⟩, fun _ _ h ↦ Subtype.mk.inj h⟩
  have hEdgeMap : ∀ (e : Sym2 R), e ∈ T.edgeSet →
      e.map toUniv ∈ (T.induce ((univ : Finset R) : Set R)).edgeSet :=
    fun e he ↦ Sym2.ind (fun _ _ hxy ↦ hxy) e he
  let b : BergeCopy T J :=
    { toVert := toUniv.trans bW.toVert
      toEdge :=
        ⟨fun ⟨e, he⟩ ↦
            ⟨(bW.toEdge ⟨e.map toUniv, hEdgeMap e he⟩).val,
              (mem_induce_edges_iff.mp (bW.toEdge _).property).1⟩,
          fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq ↦ by
            have hE : bW.toEdge ⟨e₁.map toUniv, hEdgeMap e₁ he₁⟩ =
                bW.toEdge ⟨e₂.map toUniv, hEdgeMap e₂ he₂⟩ :=
              Subtype.ext (Subtype.mk.inj hEq)
            exact Subtype.ext (Sym2.map.injective toUniv.injective
              (Subtype.mk.inj (bW.toEdge.injective hE)))⟩
      mem_toEdge := fun ⟨e, he⟩ r hr ↦
        bW.mem_toEdge ⟨e.map toUniv, hEdgeMap e he⟩
          (Sym2.mem_map.mpr ⟨r, hr, rfl⟩) }
  refine ⟨b, fun r ↦ hbWZ ⟨r, mem_univ r⟩, fun r₁ r₂ hEq ↦ ?_⟩
  exact congrArg Subtype.val (hbWinj hEq)

/-- Contrapositive hereditary degeneracy bound: if no Berge copy of a finite acyclic graph `T`
on `R` embeds into `J` outside `Z` with pairwise distinct `partOf`-fibers, then `J` is hereditarily
`((#Z + a * Nat.card R).choose (k - 1) + Nat.card R)`-degenerate. -/
theorem isSubhypergraphDegenerate_of_not_exists_bergeCopy_outside
    [Fintype V] [DecidableEq V] [DecidableEq ι] [Finite R]
    (J : UniformHypergraph k V) (Z : Finset V) (partOf : V → ι) (a : ℕ)
    (ha : ∀ i : ι, #(Finset.univ.filter (fun v : V ↦ v ∉ Z ∧ partOf v = i)) ≤ a)
    (T : SimpleGraph R) (hT : T.IsAcyclic)
    (hno : ¬ ∃ b : BergeCopy T J,
      (∀ r : R, b.toVert r ∉ Z) ∧ Function.Injective (partOf ∘ b.toVert)) :
    J.IsSubhypergraphDegenerate ((#Z + a * Nat.card R).choose (k - 1) + Nat.card R) := by
  by_contra hnot
  exact hno (J.exists_bergeCopy_outside_of_not_isSubhypergraphDegenerate Z partOf a ha T hT hnot)

/-- Contrapositive degeneracy bound: if no Berge copy of a finite acyclic graph `T` on `R` embeds
into `J` outside `Z` with pairwise distinct `partOf`-fibers, then `J` is
`((#Z + a * Nat.card R).choose (k - 1) + Nat.card R)`-degenerate. -/
theorem isDegenerate_of_not_exists_bergeCopy_outside
    [Fintype V] [DecidableEq V] [DecidableEq ι] [Finite R]
    (J : UniformHypergraph k V) (Z : Finset V) (partOf : V → ι) (a : ℕ)
    (ha : ∀ i : ι, #(Finset.univ.filter (fun v : V ↦ v ∉ Z ∧ partOf v = i)) ≤ a)
    (T : SimpleGraph R) (hT : T.IsAcyclic)
    (hno : ¬ ∃ b : BergeCopy T J,
      (∀ r : R, b.toVert r ∉ Z) ∧ Function.Injective (partOf ∘ b.toVert)) :
    J.IsDegenerate ((#Z + a * Nat.card R).choose (k - 1) + Nat.card R) :=
  isDegenerate_iff_isSubhypergraphDegenerate.mpr
    (J.isSubhypergraphDegenerate_of_not_exists_bergeCopy_outside Z partOf a ha T hT hno)

/-- Linear hyperedge-count bound (`1 ≤ k`): if no Berge copy of a finite acyclic graph `T` on `R`
embeds into `J` outside `Z` with pairwise distinct `partOf`-fibers, then
`#J.edges ≤ ((#Z + a * Nat.card R).choose (k - 1) + Nat.card R) * Fintype.card V`. -/
theorem card_edges_le_of_not_exists_bergeCopy_outside
    [Fintype V] [DecidableEq V] [DecidableEq ι] [Finite R]
    (J : UniformHypergraph k V) (Z : Finset V) (partOf : V → ι) (a : ℕ)
    (ha : ∀ i : ι, #(Finset.univ.filter (fun v : V ↦ v ∉ Z ∧ partOf v = i)) ≤ a)
    (T : SimpleGraph R) (hT : T.IsAcyclic) (hk : 1 ≤ k)
    (hno : ¬ ∃ b : BergeCopy T J,
      (∀ r : R, b.toVert r ∉ Z) ∧ Function.Injective (partOf ∘ b.toVert)) :
    #J.edges ≤ ((#Z + a * Nat.card R).choose (k - 1) + Nat.card R) * Fintype.card V :=
  (J.isDegenerate_of_not_exists_bergeCopy_outside Z partOf a ha T hT hno).card_edges_le hk

/-- Relative extension edge-count bound (`1 ≤ k`): for `H₀.edges ⊆ H.edges`, if `H.sdiff H₀`
admits no Berge copy of a finite acyclic graph `T` on `R` outside `Z` with pairwise distinct
`partOf`-fibers, then
`#H.edges ≤ #H₀.edges + ((#Z + a * Nat.card R).choose (k - 1) + Nat.card R) * Fintype.card V`. -/
theorem card_edges_sdiff_le_of_not_exists_bergeCopy_outside
    [Fintype V] [DecidableEq V] [DecidableEq ι] [Finite R]
    (H₀ H : UniformHypergraph k V) (hsub : H₀.edges ⊆ H.edges)
    (Z : Finset V) (partOf : V → ι) (a : ℕ)
    (ha : ∀ i : ι, #(Finset.univ.filter (fun v : V ↦ v ∉ Z ∧ partOf v = i)) ≤ a)
    (T : SimpleGraph R) (hT : T.IsAcyclic) (hk : 1 ≤ k)
    (hno : ¬ ∃ b : BergeCopy T (H.sdiff H₀),
      (∀ r : R, b.toVert r ∉ Z) ∧ Function.Injective (partOf ∘ b.toVert)) :
    #H.edges ≤ #H₀.edges +
      ((#Z + a * Nat.card R).choose (k - 1) + Nat.card R) * Fintype.card V := by
  have hsdiff := (H.sdiff H₀).card_edges_le_of_not_exists_bergeCopy_outside
    Z partOf a ha T hT hk hno
  have hcard : #H.edges = #H₀.edges + #(H.sdiff H₀).edges := by
    have hle : #H₀.edges ≤ #H.edges := card_le_card hsub
    rw [edges_sdiff, card_sdiff_of_subset hsub]
    omega
  omega

/-- **Asymptotic linear Berge saturation wrapper**: for `1 ≤ k`, if for every `n ≥ N₀` there exists
a Berge-`F`-free `k`-uniform hypergraph `H₀` on `Fin n` with `#H₀.edges ≤ C₀ * n + C₁` whose
Berge-`F`-free superhypergraphs `H` satisfy `#(H.sdiff H₀).edges ≤ γ * n`, then
`sat_k(n, Berge-F) = O(n)` as `n → ∞`. -/
theorem bergeSaturationNumber_isBigO_of_extension_degeneracy {k : ℕ} {W : Type*}
    (hk : 1 ≤ k) (F : SimpleGraph W) (N₀ C₀ C₁ γ : ℕ)
    (hext : ∀ n : ℕ, N₀ ≤ n →
      ∃ H₀ : UniformHypergraph k (Fin n), H₀.IsBergeFree F ∧ #H₀.edges ≤ C₀ * n + C₁ ∧
        ∀ H : UniformHypergraph k (Fin n), H₀.edges ⊆ H.edges → H.IsBergeFree F →
          #(H.sdiff H₀).edges ≤ γ * n) :
    (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [bergeSaturationNumber_isBigO_iff_exists_le_mul hk F]
  let N₁ := max N₀ 1
  let M := C₀ + γ + C₁ + (range N₁).sup (fun m ↦ bergeSaturationNumber k m F)
  refine ⟨M, fun n ↦ ?_⟩
  by_cases hn : N₁ ≤ n
  · have hn₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hn
    have hn₁ : 1 ≤ n := (le_max_right N₀ 1).trans hn
    rcases hext n hn₀ with ⟨H₀, h₀free, h₀edges, hbound⟩
    rcases exists_subset_isBergeSaturated_of_isBergeFree h₀free with ⟨H, hsub, hsat⟩
    have hsdiff : #(H.sdiff H₀).edges ≤ γ * n :=
      hbound H hsub (isBergeSaturated_iff.mp hsat).1
    have hsat_le : bergeSaturationNumber k n F ≤ #H.edges :=
      bergeSaturationNumber_le_of_isBergeSaturated hsat
    have hcard : #H.edges = #H₀.edges + #(H.sdiff H₀).edges := by
      have hle : #H₀.edges ≤ #H.edges := card_le_card hsub
      rw [edges_sdiff, card_sdiff_of_subset hsub]
      omega
    have hC1 : C₁ ≤ C₁ * n := Nat.le_mul_of_pos_right C₁ hn₁
    have hCM : C₀ + γ + C₁ ≤ M := Nat.le_add_right _ _
    calc bergeSaturationNumber k n F
        ≤ #H₀.edges + #(H.sdiff H₀).edges := hcard ▸ hsat_le
      _ ≤ C₀ * n + C₁ + γ * n := Nat.add_le_add h₀edges hsdiff
      _ ≤ C₀ * n + C₁ * n + γ * n := by omega
      _ = (C₀ + γ + C₁) * n := by rw [Nat.add_mul, Nat.add_mul]; omega
      _ ≤ M * n := Nat.mul_le_mul_right n hCM
  · have hlt : n < N₁ := Nat.lt_of_not_ge hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h0 : bergeSaturationNumber k 0 F ≤ 0 := by
        simpa [Nat.choose_eq_zero_of_lt hk] using bergeSaturationNumber_le_choose k 0 F
      exact h0.trans (Nat.zero_le _)
    · have hsup : bergeSaturationNumber k n F ≤
          (range N₁).sup (fun m ↦ bergeSaturationNumber k m F) :=
        le_sup (f := fun m ↦ bergeSaturationNumber k m F) (mem_range.mpr hlt)
      have hleM : bergeSaturationNumber k n F ≤ M := hsup.trans (Nat.le_add_left _ _)
      exact hleM.trans (Nat.le_mul_of_pos_right M hpos)

end BergeTreeDegeneracy

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma degree_complete_fin_eq {k n : ℕ} (hk : 1 ≤ k) (v : Fin n) :
    (complete k (Fin n)).degree v = (n - 1).choose (k - 1) := by
  rw [degree_def]
  have hbij : #((complete k (Fin n)).incEdges v) = #((univ.erase v).powersetCard (k - 1)) := by
    refine card_bij (fun e _ ↦ e.erase v) ?_ ?_ ?_
    · intro e he
      rcases mem_incEdges_iff.mp he with ⟨heC, hve⟩
      exact mem_powersetCard.mpr ⟨erase_subset_erase v (subset_univ e),
        by rw [card_erase_of_mem hve, mem_edges_complete.mp heC]⟩
    · intro e₁ he₁ e₂ he₂ hEq
      rw [← insert_erase (mem_incEdges_iff.mp he₁).2,
        ← insert_erase (mem_incEdges_iff.mp he₂).2, hEq]
    · intro s hs
      rcases mem_powersetCard.mp hs with ⟨hsub, hcard⟩
      have hvnot : v ∉ s := fun hv ↦ (mem_erase.mp (hsub hv)).1 rfl
      refine ⟨insert v s, mem_incEdges_iff.mpr ⟨mem_edges_complete.mpr ?_, mem_insert_self v s⟩,
        erase_insert hvnot⟩
      rw [card_insert_of_notMem hvnot, hcard, Nat.sub_add_cancel hk]
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

/-- Positive, negative, and sharpness non-vacuity witnesses on `Fin 3`, `Fin 4`, and `Fin 7`
demonstrating nontrivial forbidden sets `Z`, nontrivial partition maps `partOf`, exact
degeneracy threshold sharpness, and the necessity of distinct `partOf`-fibers. -/
theorem exists_nontrivial_bergeTreeDegeneracy_witnesses :
    (¬ (complete 3 (Fin 4)).IsSubhypergraphDegenerate
        ((#({0} : Finset (Fin 4)) + 1 * Nat.card (Fin 1)).choose (3 - 1) + Nat.card (Fin 1))) ∧
      (complete 3 (Fin 4)).IsSubhypergraphDegenerate 3 ∧
      (∃ b : BergeCopy (⊥ : SimpleGraph (Fin 1)) (complete 3 (Fin 4)),
        (∀ r : Fin 1, b.toVert r ∉ ({0} : Finset (Fin 4))) ∧
        Function.Injective ((![0, 0, 1, 2] : Fin 4 → Fin 3) ∘ b.toVert)) ∧
      (¬ (complete 2 (Fin 7)).IsSubhypergraphDegenerate
        ((#({0} : Finset (Fin 7)) + 1 * Nat.card (Fin 2)).choose (2 - 1) + Nat.card (Fin 2))) ∧
      (complete 2 (Fin 7)).IsSubhypergraphDegenerate 6 ∧
      (∃ b : BergeCopy (⊤ : SimpleGraph (Fin 2)) (complete 2 (Fin 7)),
        (∀ r : Fin 2, b.toVert r ∉ ({0} : Finset (Fin 7))) ∧
        Function.Injective ((![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) ∘ b.toVert)) ∧
      (¬ ∃ b : BergeCopy (⊤ : SimpleGraph (Fin 2)) (complete 3 (Fin 4)),
        (∀ r : Fin 2, b.toVert r ∉ ({0, 1} : Finset (Fin 4))) ∧
        Function.Injective ((![0, 0, 1, 1] : Fin 4 → Fin 2) ∘ b.toVert)) ∧
      (∃ b : BergeCopy (⊤ : SimpleGraph (Fin 2)) pathTwoFin3,
        (∀ r : Fin 2, b.toVert r ∉ ({0} : Finset (Fin 3))) ∧
        Function.Injective (id ∘ b.toVert)) ∧
      (¬ ∃ b : BergeCopy (⊤ : SimpleGraph (Fin 2)) pathTwoFin3,
        (∀ r : Fin 2, b.toVert r ∉ ({0} : Finset (Fin 3))) ∧
        Function.Injective ((![0, 1, 1] : Fin 3 → Fin 2) ∘ b.toVert)) := by
  have hfin4_not : ¬ (complete 3 (Fin 4)).IsSubhypergraphDegenerate
      ((#({0} : Finset (Fin 4)) + 1 * Nat.card (Fin 1)).choose (3 - 1) + Nat.card (Fin 1)) := by
    have hval : (#({0} : Finset (Fin 4)) + 1 * Nat.card (Fin 1)).choose (3 - 1) +
        Nat.card (Fin 1) = 2 := by
      simp
    rw [hval]
    exact fun h ↦ exists_complete_three_fin4_degeneracy_sharp.2
      (isDegenerate_iff_isSubhypergraphDegenerate.mpr h)
  have hfin4_yes : (complete 3 (Fin 4)).IsSubhypergraphDegenerate 3 :=
    isDegenerate_iff_isSubhypergraphDegenerate.mp exists_complete_three_fin4_degeneracy_sharp.1
  have hfin4_emb : ∃ b : BergeCopy (⊥ : SimpleGraph (Fin 1)) (complete 3 (Fin 4)),
      (∀ r : Fin 1, b.toVert r ∉ ({0} : Finset (Fin 4))) ∧
      Function.Injective ((![0, 0, 1, 2] : Fin 4 → Fin 3) ∘ b.toVert) := by
    refine (complete 3 (Fin 4)).exists_bergeCopy_outside_of_not_isSubhypergraphDegenerate
      ({0} : Finset (Fin 4)) (![0, 0, 1, 2] : Fin 4 → Fin 3) 1 ?_ (⊥ : SimpleGraph (Fin 1))
      SimpleGraph.isAcyclic_bot hfin4_not
    intro i
    fin_cases i <;> decide
  have hfin7_not : ¬ (complete 2 (Fin 7)).IsSubhypergraphDegenerate
      ((#({0} : Finset (Fin 7)) + 1 * Nat.card (Fin 2)).choose (2 - 1) + Nat.card (Fin 2)) := by
    have hval : (#({0} : Finset (Fin 7)) + 1 * Nat.card (Fin 2)).choose (2 - 1) +
        Nat.card (Fin 2) = 5 := by
      simp
    rw [hval]
    intro h
    rcases isSubhypergraphDegenerate_iff.mp h univ univ_nonempty with ⟨v, _, hdeg⟩
    rw [induce_univ, degree_complete_fin_eq (by omega : 1 ≤ 2)] at hdeg
    exact (by decide : ¬ (7 - 1).choose (2 - 1) ≤ 5) hdeg
  have hfin7_yes : (complete 2 (Fin 7)).IsSubhypergraphDegenerate 6 := by
    rw [isSubhypergraphDegenerate_iff]
    intro S hS
    rcases hS with ⟨v, hv⟩
    refine ⟨v, hv, ?_⟩
    have hle : ((complete 2 (Fin 7)).induce S).degree v ≤ (complete 2 (Fin 7)).degree v :=
      degree_mono_edges (fun _ he ↦ (mem_induce_edges_iff.mp he).1) v
    rw [degree_complete_fin_eq (by omega : 1 ≤ 2)] at hle
    exact hle.trans (by decide)
  have hfin7_emb : ∃ b : BergeCopy (⊤ : SimpleGraph (Fin 2)) (complete 2 (Fin 7)),
      (∀ r : Fin 2, b.toVert r ∉ ({0} : Finset (Fin 7))) ∧
      Function.Injective ((![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) ∘ b.toVert) := by
    refine (complete 2 (Fin 7)).exists_bergeCopy_outside_of_not_isSubhypergraphDegenerate
      ({0} : Finset (Fin 7)) (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) 1 ?_
      (⊤ : SimpleGraph (Fin 2)) (SimpleGraph.IsAcyclic.of_card_le_two (by simp)) hfin7_not
    intro i
    fin_cases i <;> decide
  have hfin4_neg : ¬ ∃ b : BergeCopy (⊤ : SimpleGraph (Fin 2)) (complete 3 (Fin 4)),
      (∀ r : Fin 2, b.toVert r ∉ ({0, 1} : Finset (Fin 4))) ∧
      Function.Injective ((![0, 0, 1, 1] : Fin 4 → Fin 2) ∘ b.toVert) := by
    rintro ⟨b, hz, hinj⟩
    have hmem4 : ∀ x : Fin 4, x ∉ ({0, 1} : Finset (Fin 4)) → x = 2 ∨ x = 3 := by decide
    have h0 := hmem4 (b.toVert 0) (hz 0)
    have h1 := hmem4 (b.toVert 1) (hz 1)
    have hp : (![0, 0, 1, 1] : Fin 4 → Fin 2) (b.toVert 0) =
        (![0, 0, 1, 1] : Fin 4 → Fin 2) (b.toVert 1) := by
      rcases h0 with h0' | h0' <;> rcases h1 with h1' | h1' <;> rw [h0', h1'] <;> rfl
    exact (by decide : (0 : Fin 2) ≠ 1) (hinj hp)
  have hfin3_pos : ∃ b : BergeCopy (⊤ : SimpleGraph (Fin 2)) pathTwoFin3,
      (∀ r : Fin 2, b.toVert r ∉ ({0} : Finset (Fin 3))) ∧
      Function.Injective (id ∘ b.toVert) := by
    have h01 : ∀ u v : Fin 2, u ≠ v → s(u, v) = s((0 : Fin 2), 1) := by decide
    have hvert : ∀ w : Fin 2,
        (if w = 0 then (1 : Fin 3) else 2) ∈ ({1, 2} : Finset (Fin 3)) := by decide
    have hv_inj : Function.Injective (fun r : Fin 2 ↦ if r = 0 then (1 : Fin 3) else 2) := by
      intro r₁ r₂ hEq
      by_cases h1 : r₁ = 0 <;> by_cases h2 : r₂ = 0 <;> simp_all [Fin.eq_one_of_ne_zero]
    let b : BergeCopy (⊤ : SimpleGraph (Fin 2)) pathTwoFin3 :=
      { toVert := ⟨fun r ↦ if r = 0 then 1 else 2, hv_inj⟩
        toEdge := ⟨fun _ ↦ ⟨{1, 2}, by simp⟩, fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ _ ↦ by
          have he₁' : e₁ = s((0 : Fin 2), 1) := Sym2.ind h01 e₁ he₁
          have he₂' : e₂ = s((0 : Fin 2), 1) := Sym2.ind h01 e₂ he₂
          exact Subtype.ext (he₁'.trans he₂'.symm)⟩
        mem_toEdge := fun _ w _ ↦ hvert w }
    refine ⟨b, fun r ↦ ?_, b.toVert.injective⟩
    have hnot : ∀ r : Fin 2, (if r = 0 then (1 : Fin 3) else 2) ∉ ({0} : Finset (Fin 3)) := by
      decide
    exact hnot r
  have hfin3_neg : ¬ ∃ b : BergeCopy (⊤ : SimpleGraph (Fin 2)) pathTwoFin3,
      (∀ r : Fin 2, b.toVert r ∉ ({0} : Finset (Fin 3))) ∧
      Function.Injective ((![0, 1, 1] : Fin 3 → Fin 2) ∘ b.toVert) := by
    rintro ⟨b, hz, hinj⟩
    have hmem3 : ∀ x : Fin 3, x ∉ ({0} : Finset (Fin 3)) → x = 1 ∨ x = 2 := by decide
    have h0 := hmem3 (b.toVert 0) (hz 0)
    have h1 := hmem3 (b.toVert 1) (hz 1)
    have hp : (![0, 1, 1] : Fin 3 → Fin 2) (b.toVert 0) =
        (![0, 1, 1] : Fin 3 → Fin 2) (b.toVert 1) := by
      rcases h0 with h0' | h0' <;> rcases h1 with h1' | h1' <;> rw [h0', h1'] <;> rfl
    exact (by decide : (0 : Fin 2) ≠ 1) (hinj hp)
  exact ⟨hfin4_not, hfin4_yes, hfin4_emb, hfin7_not, hfin7_yes, hfin7_emb, hfin4_neg, hfin3_pos,
    hfin3_neg⟩

end Witnesses

end TauCeti.UniformHypergraph
