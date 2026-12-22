module

public import PaperLib.Combinatorics.GraphMinor.OddMinor
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Odd Clique Minors in Graphs with Independence Number at Most Two

This module develops gluing and color-normalization lemmas for odd clique minors and proves
Kawarabayashi and Song's theorem that every finite simple graph with independence number at most
$2$ contains an odd $K_{\lceil |V|/3 \rceil}$-minor:

1. **Color normalization for odd clique minor models
   (`SimpleGraph.IsOddMinorModel.exists_forall_exists_color_false`,
   `SimpleGraph.HasOddCliqueMinor.exists_isOddMinorModel_forall_exists_color_false`)**:
   every odd minor model of a complete graph can be recolored (either unchanged or globally
   negated) so that every branch set contains a vertex colored `false`.
2. **Induced-subgraph transfer, cliques, and complete-join gluing
   (`SimpleGraph.HasOddCliqueMinor.of_induce`, `SimpleGraph.IsClique.hasOddCliqueMinor`,
   `SimpleGraph.hasOddCliqueMinor_add_of_isCompleteBetween`)**:
   monotonicity along induced subgraphs, cliques of size $k$ yielding odd $K_k$-minors, and
   additivity of odd clique minors across complete joins of disjoint vertex subsets.
3. **Kawarabayashi--Song bound for $\alpha(G) \le 2$
   (`SimpleGraph.hasOddCliqueMinor_card_ceil_div_three_of_indepNum_le_two`,
   `SimpleGraph.hasOddCliqueMinor_ceil_div_three_of_indepNum_le_two`)**:
   every finite graph $G$ with $\alpha(G) \le 2$ contains an odd
   $K_{\lceil |V(G)| / 3 \rceil}$-minor, proved by strong induction on $|V(G)|$ via induced $P_3$
   extraction.

## Main declarations

* `SimpleGraph.IsOddMinorModel.exists_forall_exists_color_false`
* `SimpleGraph.HasOddCliqueMinor.exists_isOddMinorModel_forall_exists_color_false`
* `SimpleGraph.HasOddCliqueMinor.of_induce`
* `SimpleGraph.IsClique.hasOddCliqueMinor`
* `SimpleGraph.hasOddCliqueMinor_add_of_isCompleteBetween`
* `SimpleGraph.hasOddCliqueMinor_card_ceil_div_three_of_indepNum_le_two`
* `SimpleGraph.hasOddCliqueMinor_ceil_div_three_of_indepNum_le_two`

## References

* Marcus Kühn, Lisa Sauermann, Raphael Steiner, Yuval Wigderson, *Disproof of the Odd Hadwiger
  Conjecture*, arXiv:2512.20392 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section OddMinorGluing

variable {W V : Type*}

private lemma isOddMinorModel_flip_color {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} {c : V → Bool} (h : IsOddMinorModel H G B c) (b : Bool) :
    IsOddMinorModel H G B (fun v ↦ xor (c v) b) := by
  have hcut : G.cutSubgraph (fun v ↦ xor (c v) b) = G.cutSubgraph c := by
    ext x y
    simp only [cutSubgraph_adj_iff]
    cases b <;> simp
  refine ⟨h.nonempty, fun u ↦ ?_, fun _ _ hne ↦ h.disjoint hne, fun _ _ hadj ↦ ?_⟩
  · rw [hcut]
    exact h.cut_connected u
  · obtain ⟨x, hx, y, hy, hxy, hc⟩ := h.exists_adj_mono hadj
    exact ⟨x, hx, y, hy, hxy, by dsimp; rw [hc]⟩

/-- For any odd minor model `(B, c)` of a complete graph in `G`, there exists a vertex
$2$-coloring `c'` forming an odd minor model `(B, c')` of the same complete graph in `G` such
that every branch set `B u` contains at least one vertex colored `false`. -/
theorem IsOddMinorModel.exists_forall_exists_color_false {G : SimpleGraph V} {B : W → Set V}
    {c : V → Bool} (h : IsOddMinorModel (completeGraph W) G B c) :
    ∃ c' : V → Bool, IsOddMinorModel (completeGraph W) G B c' ∧
      ∀ u : W, ∃ x ∈ B u, c' x = false := by
  by_cases hsub : ∃ u₀ : W, (B u₀).Subsingleton
  · obtain ⟨u₀, hu₀⟩ := hsub
    obtain ⟨x₀, hx₀⟩ := h.nonempty u₀
    let b : Bool := c x₀
    refine ⟨fun v ↦ xor (c v) b, isOddMinorModel_flip_color h b, fun u ↦ ?_⟩
    by_cases hu : u = u₀
    · subst hu
      exact ⟨x₀, hx₀, by simp [b]⟩
    · obtain ⟨x, hx, y, hy, _, hxy⟩ := h.exists_adj_mono (show (completeGraph W).Adj u₀ u from
        Ne.symm hu)
      have hxeq : x = x₀ := hu₀ hx hx₀
      exact ⟨y, hy, by simp [b, ← hxy, hxeq]⟩
  · push Not at hsub
    refine ⟨c, h, fun u ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hsub u
    obtain ⟨p⟩ := (h.cut_connected u).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    cases p with
    | nil => exact False.elim (hxy rfl)
    | @cons _ z _ hadj _ =>
      have hcne : c x ≠ c z.val := hadj.2
      cases hcx : c x
      · exact ⟨x, hx, hcx⟩
      · cases hcz : c z.val
        · exact ⟨z.val, z.property, hcz⟩
        · exact False.elim (hcne (hcx.trans hcz.symm))

/-- Every graph with an odd $K_t$-minor admits an odd $K_t$-minor model in which every branch set
contains a vertex colored `false`. -/
theorem HasOddCliqueMinor.exists_isOddMinorModel_forall_exists_color_false {G : SimpleGraph V}
    {t : ℕ} (h : G.HasOddCliqueMinor t) :
    ∃ (B : Fin t → Set V) (c : V → Bool),
      IsOddMinorModel (completeGraph (Fin t)) G B c ∧
        ∀ i : Fin t, ∃ x ∈ B i, c x = false := by
  obtain ⟨B, c, hB⟩ := h
  obtain ⟨c', hB', hw⟩ := hB.exists_forall_exists_color_false
  exact ⟨B, c', hB', hw⟩

/-- Odd clique minor containment transfers from any induced subgraph to the ambient graph. -/
theorem HasOddCliqueMinor.of_induce {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (h : (G.induce S).HasOddCliqueMinor k) : G.HasOddCliqueMinor k :=
  IsOddMinor.of_embedding (Embedding.induce S) h

/-- Any finite clique `s` in `G` yields an odd $K_{|s|}$-minor of `G`. -/
theorem IsClique.hasOddCliqueMinor {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsClique (s : Set V)) : G.HasOddCliqueMinor s.card := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  let f : Fin s.card → V := fun i ↦ (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  refine IsOddMinor.of_injective_of_adj hf fun i j hij ↦ ?_
  exact hs (e i).property (e j).property (hf.ne hij)

private lemma cut_connected_image_subtype {G : SimpleGraph V} {S : Set V} {T : Set S}
    {cS : S → Bool} {c : V → Bool} (hc : ∀ x : S, c x.val = cS x)
    (hconn : (((G.induce S).cutSubgraph cS).induce T).Connected) :
    ((G.cutSubgraph c).induce (Subtype.val '' T)).Connected := by
  let ψ : (((G.induce S).cutSubgraph cS).induce T) ≃g
      ((G.cutSubgraph c).induce (Subtype.val '' T)) :=
    { toEquiv := Equiv.Set.image Subtype.val T Subtype.val_injective
      map_rel_iff' := by
        intro a b
        change (G.Adj a.val.val b.val.val ∧ c a.val.val ≠ c b.val.val) ↔
          (G.Adj a.val.val b.val.val ∧ cS a.val ≠ cS b.val)
        rw [hc a.val, hc b.val] }
  exact ψ.connected_iff.mp hconn

private lemma isOddMinor_completeGraph_fin_add {G : SimpleGraph V} {a b : ℕ}
    (h : IsOddMinor (completeGraph (Fin a ⊕ Fin b)) G) :
    G.HasOddCliqueMinor (a + b) := by
  let φ : completeGraph (Fin (a + b)) ≃g completeGraph (Fin a ⊕ Fin b) :=
    { toEquiv := finSumFinEquiv.symm
      map_rel_iff' := by
        intro i j
        exact finSumFinEquiv.symm.injective.ne_iff }
  exact φ.isOddMinor_congr_left.mpr h

/-- If disjoint vertex subsets `A` and `B` have all cross-edges present in `G`, and `G[A]` and
`G[B]` contain odd $K_a$- and $K_b$-minors respectively, then `G` contains an odd
$K_{a + b}$-minor. -/
theorem hasOddCliqueMinor_add_of_isCompleteBetween {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) (hcomp : G.IsCompleteBetween A B) {a b : ℕ}
    (hA : (G.induce A).HasOddCliqueMinor a) (hB : (G.induce B).HasOddCliqueMinor b) :
    G.HasOddCliqueMinor (a + b) := by
  classical
  obtain ⟨BA, cA, hBA, hwA⟩ := hA.exists_isOddMinorModel_forall_exists_color_false
  obtain ⟨BB, cB, hBB, hwB⟩ := hB.exists_isOddMinorModel_forall_exists_color_false
  let Bsum : Fin a ⊕ Fin b → Set V
    | .inl i => Subtype.val '' BA i
    | .inr j => Subtype.val '' BB j
  let c : V → Bool := fun v ↦
    if hvA : v ∈ A then cA ⟨v, hvA⟩ else if hvB : v ∈ B then cB ⟨v, hvB⟩ else false
  have hcA : ∀ x : A, c x.val = cA x := fun x ↦ by simp [c, x.property]
  have hcB : ∀ y : B, c y.val = cB y := fun y ↦ by
    have hyA : y.val ∉ A := fun h ↦ Set.disjoint_left.mp hdisj h y.property
    simp [c, hyA, y.property]
  have hsubA : ∀ i : Fin a, Subtype.val '' BA i ⊆ A := fun i _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
  have hsubB : ∀ j : Fin b, Subtype.val '' BB j ⊆ B := fun j _ ⟨y, _, hy⟩ ↦ hy ▸ y.property
  have hsum : IsOddMinor (completeGraph (Fin a ⊕ Fin b)) G := by
    refine ⟨Bsum, c, fun u ↦ ?_, fun u ↦ ?_, fun u v hne ↦ ?_, fun {u v} hne ↦ ?_⟩
    · rcases u with i | j
      · exact (hBA.nonempty i).image Subtype.val
      · exact (hBB.nonempty j).image Subtype.val
    · rcases u with i | j
      · exact cut_connected_image_subtype hcA (hBA.cut_connected i)
      · exact cut_connected_image_subtype hcB (hBB.cut_connected j)
    · rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
      · exact Set.disjoint_image_of_injective Subtype.val_injective
          (hBA.disjoint fun h ↦ hne (congrArg Sum.inl h))
      · exact hdisj.mono (hsubA i₁) (hsubB j₂)
      · exact (hdisj.mono (hsubA i₂) (hsubB j₁)).symm
      · exact Set.disjoint_image_of_injective Subtype.val_injective
          (hBB.disjoint fun h ↦ hne (congrArg Sum.inr h))
    · rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
      · obtain ⟨x, hx, y, hy, hadj, hc⟩ :=
          hBA.exists_adj_mono (show (completeGraph (Fin a)).Adj i₁ i₂ from
            fun h ↦ hne (congrArg Sum.inl h))
        exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hadj, by rw [hcA, hcA, hc]⟩
      · obtain ⟨x, hx, hcx⟩ := hwA i₁
        obtain ⟨y, hy, hcy⟩ := hwB j₂
        exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hcomp x.property y.property, by
          rw [hcA, hcB, hcx, hcy]⟩
      · obtain ⟨x, hx, hcx⟩ := hwA i₂
        obtain ⟨y, hy, hcy⟩ := hwB j₁
        exact ⟨y.val, ⟨y, hy, rfl⟩, x.val, ⟨x, hx, rfl⟩, (hcomp x.property y.property).symm, by
          rw [hcB, hcA, hcy, hcx]⟩
      · obtain ⟨x, hx, y, hy, hadj, hc⟩ :=
          hBB.exists_adj_mono (show (completeGraph (Fin b)).Adj j₁ j₂ from
            fun h ↦ hne (congrArg Sum.inr h))
        exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hadj, by rw [hcB, hcB, hc]⟩
  exact isOddMinor_completeGraph_fin_add hsum

end OddMinorGluing

section KawarabayashiSong

private lemma not_indep_triple_of_indepNum_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hnxy : ¬ G.Adj x y) (hnyz : ¬ G.Adj y z) (hnxz : ¬ G.Adj x z) : False := by
  classical
  let s : Finset V := {x, y, z}
  have hs_ind : G.IsIndepSet (s : Set V) := by
    intro a ha b hb hab
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact False.elim (hab rfl)
    · exact hnxy
    · exact hnxz
    · exact fun h ↦ hnxy h.symm
    · exact False.elim (hab rfl)
    · exact hnyz
    · exact fun h ↦ hnxz h.symm
    · exact fun h ↦ hnyz h.symm
    · exact False.elim (hab rfl)
  have hcard : s.card = 3 := by
    simp [s, hxy, hxz, hyz]
  have hle : s.card ≤ G.indepNum := hs_ind.card_le_indepNum
  omega

private lemma indepNum_induce_le {V : Type*} [Finite V] {G : SimpleGraph V} (S : Set V) :
    (G.induce S).indepNum ≤ G.indepNum := by
  classical
  have : Finite S := Subtype.finite
  obtain ⟨t, ht_ind, ht_card⟩ := (G.induce S).exists_isNIndepSet_indepNum
  let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : G.IsIndepSet ((t.map f : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact ht_ind ha' hb' (fun h ↦ hab (congrArg Subtype.val h))
  have hle : (t.map f).card ≤ G.indepNum := hmap.card_le_indepNum
  rw [Finset.card_map, ht_card] at hle
  exact hle

private lemma hasOddCliqueMinor_card_ceil_div_three_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.indepNum ≤ 2 → G.HasOddCliqueMinor ((n + 2) / 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hα
    classical
    rcases isEmpty_or_nonempty V with hV_empty | hV_ne
    · have hn0 : n = 0 := by rw [← hcard, Fintype.card_eq_zero]
      subst hn0
      exact hasOddCliqueMinor_zero G
    by_cases hp3 : ∃ u v w : V, u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w
    · obtain ⟨u, v, w, huw, huv, hvw, hnuw⟩ := hp3
      have huv_ne : u ≠ v := huv.ne
      have hvw_ne : v ≠ w := hvw.ne
      let T : Finset V := {u, v, w}
      have hT_card : T.card = 3 := by simp [T, huv_ne, huw, hvw_ne]
      let S : Set V := (T : Set V)ᶜ
      have hcardS : Fintype.card S = n - 3 := by
        rw [← Set.toFinset_card, Set.toFinset_compl, Finset.toFinset_coe, Finset.card_compl,
          hT_card, hcard]
      have hn3 : 3 ≤ n := by
        rw [← hcard]
        calc 3 = T.card := hT_card.symm
          _ ≤ Fintype.card V := Finset.card_le_univ T
      have hlt : Fintype.card S < n := by omega
      have hαS : (G.induce S).indepNum ≤ 2 := (indepNum_induce_le S).trans hα
      have hminorS : (G.induce S).HasOddCliqueMinor ((Fintype.card S + 2) / 3) :=
        ih (Fintype.card S) hlt (G.induce S) rfl hαS
      set k : ℕ := (Fintype.card S + 2) / 3
      have hk_eq : k + 1 = (n + 2) / 3 := by omega
      rw [← hk_eq]
      obtain ⟨B₀, c₀, hB₀, hw₀⟩ := hminorS.exists_isOddMinorModel_forall_exists_color_false
      let B : Fin k ⊕ Fin 1 → Set V
        | .inl i => Subtype.val '' B₀ i
        | .inr _ => (T : Set V)
      let c : V → Bool := fun x ↦
        if hx : x ∈ S then c₀ ⟨x, hx⟩ else decide (x = v)
      have hcS : ∀ x : S, c x.val = c₀ x := fun x ↦ by simp [c, x.property]
      have hu_nS : u ∉ S := by simp [S, T]
      have hv_nS : v ∉ S := by simp [S, T]
      have hw_nS : w ∉ S := by simp [S, T]
      have hcu : c u = false := by simp [c, hu_nS, huv_ne]
      have hcv : c v = true := by simp [c, hv_nS]
      have hcw : c w = false := by simp [c, hw_nS, hvw_ne.symm]
      have hT_sub : ∀ i : Fin k, Subtype.val '' B₀ i ⊆ S := fun i _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
      have hdisjST : Disjoint S (T : Set V) := disjoint_compl_left
      have hbridge : ∀ idx : Fin k, ∃ x ∈ Subtype.val '' B₀ idx,
          ∃ y ∈ (T : Set V), G.Adj x y ∧ c x = c y := fun idx ↦ by
        obtain ⟨x, hx, hcx⟩ := hw₀ idx
        have hxS : x.val ∈ S := x.property
        have hxu : x.val ≠ u := fun h ↦ hu_nS (h ▸ hxS)
        have hxw : x.val ≠ w := fun h ↦ hw_nS (h ▸ hxS)
        have hadj_uw : G.Adj x.val u ∨ G.Adj x.val w := by
          by_contra hnot
          push Not at hnot
          exact not_indep_triple_of_indepNum_le_two hα hxu huw hxw hnot.1 hnuw hnot.2
        rcases hadj_uw with hxu_adj | hxw_adj
        · exact ⟨x.val, ⟨x, hx, rfl⟩, u, by simp [T], hxu_adj, by rw [hcS, hcx, hcu]⟩
        · exact ⟨x.val, ⟨x, hx, rfl⟩, w, by simp [T], hxw_adj, by rw [hcS, hcx, hcw]⟩
      have hsum : IsOddMinor (completeGraph (Fin k ⊕ Fin 1)) G := by
        refine ⟨B, c, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun {i j} hij ↦ ?_⟩
        · rcases i with i | _
          · exact (hB₀.nonempty i).image Subtype.val
          · exact ⟨u, by simp [B, T]⟩
        · rcases i with i | _
          · exact cut_connected_image_subtype hcS (hB₀.cut_connected i)
          · have hvT : v ∈ (T : Set V) := by simp [T]
            have huT : u ∈ (T : Set V) := by simp [T]
            have hwT : w ∈ (T : Set V) := by simp [T]
            have hvu_cut : ((G.cutSubgraph c).induce (T : Set V)).Adj ⟨v, hvT⟩ ⟨u, huT⟩ :=
              ⟨huv.symm, by simp [hcv, hcu]⟩
            have hvw_cut : ((G.cutSubgraph c).induce (T : Set V)).Adj ⟨v, hvT⟩ ⟨w, hwT⟩ :=
              ⟨hvw, by simp [hcv, hcw]⟩
            rw [connected_iff_exists_forall_reachable]
            refine ⟨⟨v, hvT⟩, fun ⟨x, hx⟩ ↦ ?_⟩
            simp only [B, T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl
            · exact hvu_cut.reachable
            · exact .refl _
            · exact hvw_cut.reachable
        · rcases i with i | a <;> rcases j with j | b
          · exact Set.disjoint_image_of_injective Subtype.val_injective
              (hB₀.disjoint fun h ↦ hij (congrArg Sum.inl h))
          · exact hdisjST.mono_left (hT_sub i)
          · exact (hdisjST.mono_left (hT_sub j)).symm
          · exact False.elim (hij (congrArg Sum.inr (Subsingleton.elim a b)))
        · rcases i with i | a <;> rcases j with j | b
          · obtain ⟨x, hx, y, hy, hadj, hc⟩ :=
              hB₀.exists_adj_mono (show (completeGraph (Fin k)).Adj i j from
                fun h ↦ hij (congrArg Sum.inl h))
            exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hadj, by rw [hcS, hcS, hc]⟩
          · exact hbridge i
          · obtain ⟨x, hx, y, hy, hadj, hc⟩ := hbridge j
            exact ⟨y, hy, x, hx, hadj.symm, hc.symm⟩
          · exact False.elim (hij (congrArg Sum.inr (Subsingleton.elim a b)))
      exact isOddMinor_completeGraph_fin_add hsum
    · push Not at hp3
      obtain ⟨v₀⟩ := hV_ne
      let C₁ : Finset V := Finset.univ.filter fun x ↦ x = v₀ ∨ G.Adj v₀ x
      let C₂ : Finset V := Finset.univ \ C₁
      have hC₁ : G.IsClique (C₁ : Set V) := by
        intro x hx y hy hxy
        simp only [C₁, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
        rcases hx with rfl | hxv <;> rcases hy with rfl | hyv
        · exact False.elim (hxy rfl)
        · exact hyv
        · exact hxv.symm
        · exact hp3 x v₀ y hxy hxv.symm hyv
      have hC₂ : G.IsClique (C₂ : Set V) := by
        intro x hx y hy hxy
        simp only [C₂, C₁, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
          true_and, not_or] at hx hy
        by_contra hnxy
        exact not_indep_triple_of_indepNum_le_two hα (Ne.symm hx.1) hxy (Ne.symm hy.1)
          hx.2 hnxy hy.2
      have hsum : C₁.card + C₂.card = n := by
        rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C₁),
          Finset.card_univ, hcard]
      by_cases hle : (n + 2) / 3 ≤ C₁.card
      · exact hC₁.hasOddCliqueMinor.mono hle
      · exact hC₂.hasOddCliqueMinor.mono (by omega)

/-- **Kawarabayashi--Song Theorem (2007)**: every finite simple graph `G` with independence number
at most `2` contains an odd $K_{\lceil |V| / 3 \rceil}$-minor (written in `ℕ` as
`(Fintype.card V + 2) / 3`). -/
theorem hasOddCliqueMinor_card_ceil_div_three_of_indepNum_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hα : G.indepNum ≤ 2) :
    G.HasOddCliqueMinor ((Fintype.card V + 2) / 3) :=
  hasOddCliqueMinor_card_ceil_div_three_aux (Fintype.card V) G rfl hα

/-- `Nat.card` version of Kawarabayashi--Song's theorem: every finite simple graph `G` with
independence number at most `2` contains an odd $K_{\lceil |V| / 3 \rceil}$-minor. -/
theorem hasOddCliqueMinor_ceil_div_three_of_indepNum_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hα : G.indepNum ≤ 2) :
    G.HasOddCliqueMinor ((Nat.card V + 2) / 3) := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact hasOddCliqueMinor_card_ceil_div_three_of_indepNum_le_two hα

end KawarabayashiSong

end SimpleGraph
