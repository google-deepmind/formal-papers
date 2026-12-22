module

public import PaperLib.Combinatorics.SimpleGraph.Strength
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components
import TauCeti.Combinatorics.SimpleGraph.Bipartite.MooreBound

/-!
# Strength Bounds, Complete Multipartite Stability, and Bipartite Separation

Reusable Layer-3 graph theory extending `PaperLib.Combinatorics.SimpleGraph.Strength` on
canonical Mathlib `SimpleGraph` carriers:

1. **Minimum-degree and independence-number strength bounds**:
   - `SimpleGraph.minDegree_eq_of_iso`, `SimpleGraph.card_add_minDegree_le_strength`,
   - `SimpleGraph.two_mul_card_sub_two_mul_indepNum_add_one_le_strength`,
   - `SimpleGraph.strength_le_two_mul_card_sub_indepNum`,
   - `SimpleGraph.indepNum_eq_one_iff_eq_top`,
   - `SimpleGraph.two_mul_card_sub_two_mul_indepNum_add_one_eq_two_mul_card_sub_indepNum_iff`,
   - `SimpleGraph.strength_bounds_witnesses`.
2. **Complete multipartite graphs and edge-deletion stability**:
   - `SimpleGraph.indepNum_completeMultipartiteGraph`,
   - `SimpleGraph.indepNum_completeMultipartiteGraphFin`,
   - `SimpleGraph.minDegree_completeMultipartiteGraph`,
   - `SimpleGraph.minDegree_completeMultipartiteGraphFin`,
   - `SimpleGraph.card_add_minDegree_eq_two_mul_card_sub_indepNum_completeMultipartiteGraphFin`,
   - `SimpleGraph.IsCompleteMultipartite.card_add_minDegree_eq_two_mul_card_sub_indepNum`,
   - `SimpleGraph.strength_completeMultipartiteGraphFin_of_le`,
   - `SimpleGraph.minDegree_sdiff_completeMultipartiteGraphFin`,
   - `SimpleGraph.indepNum_sdiff_completeMultipartiteGraphFin`,
   - `SimpleGraph.strength_sdiff_completeMultipartiteGraphFin_eq`.
3. **Connected bipartite uniqueness, matchings, and bound separation**:
   - `SimpleGraph.IsBipartiteWith.eq_or_eq_swap_of_connected`,
   - `SimpleGraph.IsBipartiteWith.isIndepSet_left`,
   - `SimpleGraph.IsBipartiteWith.isIndepSet_right`,
   - `SimpleGraph.indepNum_le_of_isMatching`,
   - `SimpleGraph.IsBipartiteWith.indepNum_eq_of_isMatching`,
   - `SimpleGraph.IsBipartiteWith.card_add_minDegree_lt_two_mul_card_sub_indepNum`.

## References

* Rikio Ichishima, Francesc A. Muntaner-Batle, Yukio Takahashi, *A method to compute the
  strength using bounds*, arXiv:2311.14923 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Minimum-Degree and Independence-Number Bounds -/

section Bounds

variable {V W : Type*}

/-- Graph isomorphisms preserve the minimum degree `minDegree`. -/
theorem minDegree_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.minDegree = H.minDegree := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.symm.toEquiv.isEmpty
    simp
  · have : Nonempty W := hV.map e.toEquiv
    refine le_antisymm ?_ ?_
    · refine H.le_minDegree_of_forall_le_degree _ fun w ↦ ?_
      rw [← e.apply_symm_apply w, e.degree_eq (e.symm w)]
      exact G.minDegree_le_degree (e.symm w)
    · refine G.le_minDegree_of_forall_le_degree _ fun v ↦ ?_
      rw [← e.degree_eq v]
      exact H.minDegree_le_degree (e v)

/-- **Minimum-degree strength lower bound**: if `1 ≤ G.minDegree`, then
`Fintype.card V + G.minDegree ≤ G.strength`. -/
theorem card_add_minDegree_le_strength [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : 1 ≤ G.minDegree) : Fintype.card V + G.minDegree ≤ G.strength := by
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp at hδ
  exact card_add_le_strength_of_le_degree hδ fun v ↦ G.minDegree_le_degree v

private lemma indepNum_lt_card_of_ne_bot [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    G.indepNum < Fintype.card V := by
  classical
  rw [ne_eq, eq_bot_iff_forall_not_adj] at hG
  push Not at hG
  obtain ⟨u, v, huv⟩ := hG
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  by_contra hge
  push Not at hge
  have hSuniv : S = Finset.univ :=
    Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) hge)
  have hu : u ∈ S := hSuniv ▸ Finset.mem_univ u
  have hv : v ∈ S := hSuniv ▸ Finset.mem_univ v
  exact hS.isIndepSet hu hv huv.ne huv

/-- **Independence-number lower bound**: for every finite graph `G ≠ ⊥`,
`2 * Fintype.card V - 2 * G.indepNum + 1 ≤ G.strength`. -/
theorem two_mul_card_sub_two_mul_indepNum_add_one_le_strength [Fintype V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) : 2 * Fintype.card V - 2 * G.indepNum + 1 ≤ G.strength := by
  classical
  have hlt : G.indepNum < Fintype.card V := indepNum_lt_card_of_ne_bot hG
  rw [le_strength_iff]
  intro f hf
  let k := Fintype.card V - G.indepNum
  have hk1 : 1 ≤ k := by omega
  let A : Finset V := Finset.univ.filter fun v ↦ k ≤ f v
  have hA_card : A.card = G.indepNum + 1 := by
    have himg : A.image f = Finset.Icc k (Fintype.card V) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc, A]
      refine ⟨fun ⟨v, hv, hfv⟩ ↦ hfv ▸ ⟨hv, hf.le_fintypeCard v⟩, fun ⟨hkm, hmn⟩ ↦ ?_⟩
      have hmn' : m ≤ Nat.card V := Nat.card_eq_fintype_card (α := V) ▸ hmn
      obtain ⟨v, hv, -⟩ := hf.exists_eq (hk1.trans hkm) hmn'
      exact ⟨v, hv ▸ hkm, hv⟩
    rw [← Finset.card_image_of_injective A hf.injective, himg, Nat.card_Icc]
    omega
  have hnotind : ¬ G.IsIndepSet (A : Set V) := fun hind ↦ by
    have hle := hind.card_le_indepNum
    omega
  rw [IsIndepSet, Set.Pairwise] at hnotind
  push Not at hnotind
  obtain ⟨u, huA, v, hvA, _, huv⟩ := hnotind
  have hu_lo : k ≤ f u := (Finset.mem_filter.mp huA).2
  have hv_lo : k ≤ f v := (Finset.mem_filter.mp hvA).2
  have hne : f u ≠ f v := fun h ↦ huv.ne (hf.injective h)
  have hsum := add_le_orderingStrength f huv
  omega

/-- **Independence-number upper bound**: for every finite graph `G`,
`G.strength ≤ 2 * Fintype.card V - G.indepNum`. -/
theorem strength_le_two_mul_card_sub_indepNum [Fintype V] (G : SimpleGraph V) :
    G.strength ≤ 2 * Fintype.card V - G.indepNum := by
  classical
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  let R : Finset V := Finset.univ \ S
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hR_card : R.card = Fintype.card V - G.indepNum := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS.card_eq]
  let eR : {v : V // v ∈ R} ≃ Fin (Fintype.card V - G.indepNum) :=
    (Fintype.equivFinOfCardEq (by simp [hR_card]))
  let eS : {v : V // v ∈ S} ≃ Fin G.indepNum :=
    (Fintype.equivFinOfCardEq (by simp [hS.card_eq]))
  let eSum : V ≃ Fin (Fintype.card V - G.indepNum) ⊕ Fin G.indepNum :=
    { toFun := fun v ↦
        if h : v ∈ R then Sum.inl (eR ⟨v, h⟩)
        else Sum.inr (eS ⟨v, by
          have := Finset.mem_univ v
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, R] at h
          exact h⟩)
      invFun := Sum.elim (fun i ↦ (eR.symm i).val) (fun j ↦ (eS.symm j).val)
      left_inv := fun v ↦ by
        by_cases h : v ∈ R
        · simp [h]
        · simp [h]
      right_inv := by
        rintro (i | j)
        · have hm : (eR.symm i).val ∈ R := (eR.symm i).property
          simp [hm]
        · have hm : (eS.symm j).val ∈ S := (eS.symm j).property
          have hnm : (eS.symm j).val ∉ R := by simp [R, hm]
          simp [hnm] }
  have hind_le : G.indepNum ≤ Fintype.card V := hS.card_eq ▸ hS_le
  let eFin : V ≃ Fin (Nat.card V) :=
    eSum.trans (finSumFinEquiv.trans (finCongr (by rw [Nat.card_eq_fintype_card]; omega)))
  let f : V → ℕ := fun v ↦ (eFin v : ℕ) + 1
  have hf : IsVertexOrdering V f := isVertexOrdering_of_equiv_fin eFin
  refine (G.strength_le_orderingStrength hf).trans (orderingStrength_le_iff.mpr fun u v huv ↦ ?_)
  have hu_le : f u ≤ Fintype.card V := hf.le_fintypeCard u
  have hv_le : f v ≤ Fintype.card V := hf.le_fintypeCard v
  have hnotboth : ¬ (u ∈ S ∧ v ∈ S) := fun ⟨huS, hvS⟩ ↦ hS.isIndepSet huS hvS huv.ne huv
  have hle_of_mem_R : ∀ w ∈ R, f w ≤ Fintype.card V - G.indepNum := fun w hw ↦ by
    have heSum : eSum w = Sum.inl (eR ⟨w, hw⟩) := by simp [eSum, hw]
    simp only [f, eFin, Equiv.trans_apply, heSum, finSumFinEquiv_apply_left, finCongr_apply,
      Fin.val_cast, Fin.val_castAdd]
    exact (eR ⟨w, hw⟩).isLt
  have hle' : f u + f v ≤ 2 * Fintype.card V - G.indepNum := by
    by_cases huS : u ∈ S
    · have hvS : v ∉ S := fun hv ↦ hnotboth ⟨huS, hv⟩
      have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
      have hfv := hle_of_mem_R v hvR
      omega
    · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩
      have hfu := hle_of_mem_R u huR
      omega
  exact hle'

/-- On a nonempty finite type, `G.indepNum = 1` if and only if `G = ⊤`. -/
theorem indepNum_eq_one_iff_eq_top [Nonempty V] [Finite V] {G : SimpleGraph V} :
    G.indepNum = 1 ↔ G = ⊤ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun hind ↦ ?_, fun htop ↦ htop ▸ indepNum_top_of_nonempty⟩
  rw [eq_top_iff_forall_ne_adj]
  intro u v huv
  by_contra hnadj
  have hind2 : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hnadj
    · exact fun h ↦ hnadj h.symm
    · exact absurd rfl hab
  have hcard2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hle := hind2.card_le_indepNum
  omega

/-- For a finite graph `G ≠ ⊥`, the lower and upper independence-number strength bounds coincide
if and only if `G = ⊤` (automatically of order at least `2`). -/
theorem two_mul_card_sub_two_mul_indepNum_add_one_eq_two_mul_card_sub_indepNum_iff
    [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 * Fintype.card V - 2 * G.indepNum + 1 = 2 * Fintype.card V - G.indepNum ↔ G = ⊤ := by
  have hlt : G.indepNum < Fintype.card V := indepNum_lt_card_of_ne_bot hG
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hG (Subsingleton.elim G ⊥)
  have hpos : 1 ≤ G.indepNum := by
    obtain ⟨v₀⟩ := hne
    have : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp [IsIndepSet]
    simpa using this.card_le_indepNum
  have heq : 2 * Fintype.card V - 2 * G.indepNum + 1 = 2 * Fintype.card V - G.indepNum ↔
      G.indepNum = 1 := by omega
  exact heq.trans indepNum_eq_one_iff_eq_top

/-- Concrete sharpness witnesses for the strength bounds:
`pathGraph 3` attains `4`, `cycleGraph 4` attains `6`, and `(⊥ : SimpleGraph (Fin 2))` shows
that `G ≠ ⊥` is necessary in `two_mul_card_sub_two_mul_indepNum_add_one_le_strength`. -/
theorem strength_bounds_witnesses :
    (Fintype.card (Fin 3) + (pathGraph 3).minDegree ≤ (pathGraph 3).strength ∧
      (pathGraph 3).strength = 2 * Fintype.card (Fin 3) - (pathGraph 3).indepNum) ∧
    (Fintype.card (Fin 4) + (cycleGraph 4).minDegree = (cycleGraph 4).strength ∧
      (cycleGraph 4).strength = 2 * Fintype.card (Fin 4) - (cycleGraph 4).indepNum) ∧
    ((⊥ : SimpleGraph (Fin 2)).strength <
      2 * Fintype.card (Fin 2) - 2 * (⊥ : SimpleGraph (Fin 2)).indepNum + 1) := by
  have hp_ind : (pathGraph 3).indepNum = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS⟩ := (pathGraph 3).exists_isNIndepSet_indepNum
      rw [← hS.card_eq]
      by_contra hgt
      push Not at hgt
      have hSuniv : S = Finset.univ :=
        Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by simp; omega))
      have h0 : (0 : Fin 3) ∈ S := hSuniv ▸ Finset.mem_univ 0
      have h1 : (1 : Fin 3) ∈ S := hSuniv ▸ Finset.mem_univ 1
      exact hS.isIndepSet h0 h1 (by decide) (by decide)
    · have hind : (pathGraph 3).IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
        intro a ha b hb hab
        fin_cases a <;> fin_cases b <;> revert ha hb hab <;> decide
      simpa using hind.card_le_indepNum
  have hc_ind : (cycleGraph 4).indepNum = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS⟩ := (cycleGraph 4).exists_isNIndepSet_indepNum
      rw [← hS.card_eq]
      by_contra hgt
      push Not at hgt
      have hle : 3 ≤ S.card := by omega
      by_cases h0 : (0 : Fin 4) ∈ S
      · by_cases h1 : (1 : Fin 4) ∈ S
        · exact hS.isIndepSet h0 h1 (by decide) (by decide)
        · have hsub : S ⊆ ({0, 2, 3} : Finset (Fin 4)) := fun x _ ↦ by
            fin_cases x <;> simp_all
          have h2 : (2 : Fin 4) ∈ S := by
            by_contra hn2
            have hsub' : S ⊆ ({0, 3} : Finset (Fin 4)) := fun x hx ↦ by
              have := hsub hx; fin_cases x <;> simp_all
            have hc := Finset.card_le_card hsub'
            simp at hc; omega
          have h3 : (3 : Fin 4) ∈ S := by
            by_contra hn3
            have hsub' : S ⊆ ({0, 2} : Finset (Fin 4)) := fun x hx ↦ by
              have := hsub hx; fin_cases x <;> simp_all
            have hc := Finset.card_le_card hsub'
            simp at hc; omega
          exact hS.isIndepSet h2 h3 (by decide) (by decide)
      · have hsub : S ⊆ ({1, 2, 3} : Finset (Fin 4)) := fun x hx ↦ by
          fin_cases x <;> simp_all
        have heq : S = ({1, 2, 3} : Finset (Fin 4)) :=
          Finset.eq_of_subset_of_card_le hsub (by simp; omega)
        have h1 : (1 : Fin 4) ∈ S := heq ▸ by simp
        have h2 : (2 : Fin 4) ∈ S := heq ▸ by simp
        exact hS.isIndepSet h1 h2 (by decide) (by decide)
    · have hind : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        intro a ha b hb hab
        fin_cases a <;> fin_cases b <;> revert ha hb hab <;> decide
      simpa using hind.card_le_indepNum
  have hp_min : (pathGraph 3).minDegree = 1 := by
    refine le_antisymm ?_ ?_
    · exact ((pathGraph 3).minDegree_le_degree 0).trans (by decide)
    · refine (pathGraph 3).le_minDegree_of_forall_le_degree 1 fun v ↦ ?_
      fin_cases v <;> decide
  have hc_min : (cycleGraph 4).minDegree = 2 := by
    refine le_antisymm ?_ ?_
    · exact ((cycleGraph 4).minDegree_le_degree 0).trans (by decide)
    · refine (cycleGraph 4).le_minDegree_of_forall_le_degree 2 fun v ↦ ?_
      fin_cases v <;> decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hp_min, strength_pathGraph_three]; simp
  · rw [hp_ind, strength_pathGraph_three]; simp
  · rw [hc_min, strength_cycleGraph_four]; simp
  · rw [hc_ind, strength_cycleGraph_four]; simp
  · simp [strength_bot, indepNum_bot]

end Bounds

/-! ### 2. Complete Multipartite Graphs and Edge-Deletion Stability -/

section Multipartite

/-- The independence number of `completeMultipartiteGraph V` equals the supremum of part sizes. -/
theorem indepNum_completeMultipartiteGraph {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, Finite (V i)] :
    (completeMultipartiteGraph V).indepNum = Finset.univ.sup (fun i ↦ Nat.card (V i)) := by
  classical
  have : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (completeMultipartiteGraph V).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    rcases S.eq_empty_or_nonempty with rfl | ⟨⟨i, v⟩, hiv⟩
    · simp
    · have hsame : ∀ x ∈ S, x.1 = i := fun ⟨i', v'⟩ hx ↦ by
        by_contra hne
        exact hS.isIndepSet hx hiv (fun h ↦ hne (congrArg Sigma.fst h)) hne
      let emb : {x // x ∈ S} ↪ V i :=
        ⟨fun ⟨x, hx⟩ ↦ (hsame x hx) ▸ x.2,
          fun ⟨⟨i₁, v₁⟩, h₁⟩ ⟨⟨i₂, v₂⟩, h₂⟩ heq ↦ by
            have h1 := hsame ⟨i₁, v₁⟩ h₁
            have h2 := hsame ⟨i₂, v₂⟩ h₂
            exact Subtype.ext (Sigma.ext (h1.trans h2.symm) (by
              cases h1; cases h2
              exact heq_of_eq heq))⟩
      have hcard : S.card ≤ Nat.card (V i) := by
        rw [Nat.card_eq_fintype_card]
        simpa using Fintype.card_le_of_embedding emb
      exact hcard.trans (Finset.le_sup (f := fun j ↦ Nat.card (V j)) (Finset.mem_univ i))
  · refine Finset.sup_le fun i _ ↦ ?_
    let S : Finset (Σ j : ι, V j) :=
      Finset.univ.map ⟨fun v ↦ ⟨i, v⟩, fun _ _ h ↦ by cases h; rfl⟩
    have hind : (completeMultipartiteGraph V).IsIndepSet (S : Set (Σ j : ι, V j)) := by
      intro x hx y hy hne hadj
      simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range, S] at hx hy
      obtain ⟨_, rfl⟩ := hx
      obtain ⟨_, rfl⟩ := hy
      exact hadj rfl
    have hcard : S.card = Nat.card (V i) := by
      simp [S, Nat.card_eq_fintype_card]
    exact hcard ▸ hind.card_le_indepNum

/-- The independence number of `completeMultipartiteGraphFin p` equals `Finset.univ.sup p`. -/
theorem indepNum_completeMultipartiteGraphFin {k : ℕ} (p : Fin k → ℕ) :
    (completeMultipartiteGraphFin p).indepNum = Finset.univ.sup p := by
  simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
    indepNum_completeMultipartiteGraph (fun i : Fin k ↦ Fin (p i))

/-- The minimum degree of `completeMultipartiteGraph V` equals
`(∑ i, Fintype.card (V i)) - Finset.univ.sup (fun i ↦ Fintype.card (V i))`. -/
theorem minDegree_completeMultipartiteGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] :
    (completeMultipartiteGraph V).minDegree =
      (∑ i, Fintype.card (V i)) - Finset.univ.sup (fun i ↦ Fintype.card (V i)) := by
  rcases isEmpty_or_nonempty (Σ i : ι, V i) with hemp | hne
  · have hv0 : ∀ i, Fintype.card (V i) = 0 := fun i ↦
      Fintype.card_eq_zero_iff.mpr ⟨fun v ↦ hemp.false ⟨i, v⟩⟩
    simp [hv0]
  · have : Nonempty (Σ i : ι, V i) := hne
    obtain ⟨⟨i₀, v₀⟩⟩ := hne
    have hne_fin : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨im, _, him⟩ :=
      Finset.exists_mem_eq_sup (Finset.univ : Finset ι) hne_fin (fun i ↦ Fintype.card (V i))
    have him_nonempty : Nonempty (V im) := by
      rw [← Fintype.card_pos_iff, ← him]
      exact lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨v₀⟩)
        (Finset.le_sup (f := fun i ↦ Fintype.card (V i)) (Finset.mem_univ i₀))
    obtain ⟨vm⟩ := him_nonempty
    refine le_antisymm ?_ ?_
    · refine ((completeMultipartiteGraph V).minDegree_le_degree ⟨im, vm⟩).trans ?_
      rw [degree_completeMultipartiteGraph, him]
    · refine (completeMultipartiteGraph V).le_minDegree_of_forall_le_degree _ fun u ↦ ?_
      rw [degree_completeMultipartiteGraph]
      exact Nat.sub_le_sub_left (Finset.le_sup (Finset.mem_univ u.1)) _

/-- The minimum degree of `completeMultipartiteGraphFin p` equals
`(∑ i, p i) - Finset.univ.sup p`. -/
theorem minDegree_completeMultipartiteGraphFin {k : ℕ} (p : Fin k → ℕ) :
    (completeMultipartiteGraphFin p).minDegree = (∑ i, p i) - Finset.univ.sup p := by
  simpa [Fintype.card_fin] using minDegree_completeMultipartiteGraph (fun i : Fin k ↦ Fin (p i))

/-- For `completeMultipartiteGraphFin p`, `|V| + δ(G) = 2|V| - β(G)`. -/
theorem card_add_minDegree_eq_two_mul_card_sub_indepNum_completeMultipartiteGraphFin
    {k : ℕ} (p : Fin k → ℕ) :
    Fintype.card (Σ i : Fin k, Fin (p i)) + (completeMultipartiteGraphFin p).minDegree =
      2 * Fintype.card (Σ i : Fin k, Fin (p i)) - (completeMultipartiteGraphFin p).indepNum := by
  have hcard : Fintype.card (Σ i : Fin k, Fin (p i)) = ∑ i, p i := by
    simp [Fintype.card_sigma]
  have hsup : Finset.univ.sup p ≤ ∑ i, p i :=
    Finset.sup_le fun i _ ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [minDegree_completeMultipartiteGraphFin, indepNum_completeMultipartiteGraphFin, hcard]
  omega

/-- For every finite complete multipartite graph `G`,
`Fintype.card V + G.minDegree = 2 * Fintype.card V - G.indepNum`. -/
theorem IsCompleteMultipartite.card_add_minDegree_eq_two_mul_card_sub_indepNum {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCompleteMultipartite) :
    Fintype.card V + G.minDegree = 2 * Fintype.card V - G.indepNum := by
  classical
  let e := hG.iso
  rw [Fintype.card_congr e.toEquiv, minDegree_eq_of_iso e, indepNum_eq_of_iso e,
    minDegree_completeMultipartiteGraph, indepNum_completeMultipartiteGraph]
  have hcard : Fintype.card (Σ c : Quotient hG.setoid, {x // hG.setoid.r c.out x}) =
      ∑ c : Quotient hG.setoid, Fintype.card {x // hG.setoid.r c.out x} := Fintype.card_sigma
  have hsup : Finset.univ.sup (fun c : Quotient hG.setoid ↦
      Fintype.card {x // hG.setoid.r c.out x}) ≤
      ∑ c : Quotient hG.setoid, Fintype.card {x // hG.setoid.r c.out x} :=
    Finset.sup_le fun c _ ↦ Finset.single_le_sum
      (f := fun c : Quotient hG.setoid ↦ Fintype.card {x // hG.setoid.r c.out x})
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
  simp only [Nat.card_eq_fintype_card]
  rw [hcard]
  omega

private lemma sup_eq_of_erase_sum_le {k : ℕ} (p : Fin k → ℕ) (i₀ : Fin k)
    (hle : (∑ i ∈ Finset.univ.erase i₀, p i) ≤ p i₀) : Finset.univ.sup p = p i₀ := by
  refine le_antisymm ?_ (Finset.le_sup (Finset.mem_univ i₀))
  refine Finset.sup_le fun j _ ↦ ?_
  by_cases hij : j = i₀
  · exact hij ▸ le_rfl
  · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)).trans hle

/-- If `2 ≤ k`, `∀ i, 1 ≤ p i`, and `(∑ i ∈ Finset.univ.erase i₀, p i) ≤ p i₀`, then the strength
of `completeMultipartiteGraphFin p` equals `2 * (∑ i, p i) - p i₀`. -/
theorem strength_completeMultipartiteGraphFin_of_le {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) (i₀ : Fin k) (hle : (∑ i ∈ Finset.univ.erase i₀, p i) ≤ p i₀) :
    (completeMultipartiteGraphFin p).strength = 2 * (∑ i, p i) - p i₀ := by
  have hsup : Finset.univ.sup p = p i₀ := sup_eq_of_erase_sum_le p i₀ hle
  have hsum : (∑ i ∈ Finset.univ.erase i₀, p i) + p i₀ = ∑ i, p i :=
    Finset.sum_erase_add Finset.univ p (Finset.mem_univ i₀)
  have hother_pos : 1 ≤ ∑ i ∈ Finset.univ.erase i₀, p i := by
    have hcard_pos : 0 < (Finset.univ.erase i₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard_pos
    exact (hp j).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj)
  have hcard : Fintype.card (Σ i : Fin k, Fin (p i)) = ∑ i, p i := by simp
  have hmin : (completeMultipartiteGraphFin p).minDegree = ∑ i ∈ Finset.univ.erase i₀, p i := by
    rw [minDegree_completeMultipartiteGraphFin, hsup]
    omega
  have hind : (completeMultipartiteGraphFin p).indepNum = p i₀ := by
    rw [indepNum_completeMultipartiteGraphFin, hsup]
  have hlb := card_add_minDegree_le_strength (G := completeMultipartiteGraphFin p) (by omega)
  have hub := strength_le_two_mul_card_sub_indepNum (completeMultipartiteGraphFin p)
  rw [hcard, hmin] at hlb
  rw [hcard, hind] at hub
  omega

/-- Deleting any set of edges outside part `i₀` from `completeMultipartiteGraphFin p` (when
`∀ i, 1 ≤ p i`, and `∑ i ≠ i₀, p i ≤ p i₀`) preserves `minDegree`. -/
theorem minDegree_sdiff_completeMultipartiteGraphFin {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) (i₀ : Fin k) (hle : (∑ i ∈ Finset.univ.erase i₀, p i) ≤ p i₀)
    {H' : (completeMultipartiteGraphFin p).Subgraph}
    (hH' : H' ≤ (⊤ : (completeMultipartiteGraphFin p).Subgraph).induce {v | v.1 ≠ i₀})
    [DecidableRel (completeMultipartiteGraphFin p \ H'.spanningCoe).Adj] :
    (completeMultipartiteGraphFin p \ H'.spanningCoe).minDegree =
      ∑ i ∈ Finset.univ.erase i₀, p i := by
  let G := completeMultipartiteGraphFin p
  let G' := G \ H'.spanningCoe
  have hdeg_le : ∀ v : Σ i : Fin k, Fin (p i), ∑ i ∈ Finset.univ.erase i₀, p i ≤ G'.degree v := by
    intro v
    by_cases hv : v.1 = i₀
    · have hnbr : G.neighborFinset v ⊆ G'.neighborFinset v := by
        intro w hw
        rw [mem_neighborFinset] at hw ⊢
        refine ⟨hw, fun hadj ↦ ?_⟩
        have hadj' : H'.Adj v w := hadj
        exact (hH'.2 hadj').1 hv
      have hcard_nbr : (G.neighborFinset v).card = ∑ i ∈ Finset.univ.erase i₀, p i := by
        rw [card_neighborFinset_eq_degree, degree_completeMultipartiteGraphFin, hv]
        have hsum := Finset.sum_erase_add Finset.univ p (Finset.mem_univ i₀)
        omega
      rw [← card_neighborFinset_eq_degree]
      exact hcard_nbr ▸ Finset.card_le_card hnbr
    · let S : Finset (Σ i : Fin k, Fin (p i)) :=
        Finset.univ.map ⟨fun j ↦ ⟨i₀, j⟩, fun _ _ h ↦ by cases h; rfl⟩
      have hS_sub : S ⊆ G'.neighborFinset v := by
        intro u hu
        simp only [Finset.mem_map, Finset.mem_univ, true_and, S] at hu
        obtain ⟨j, rfl⟩ := hu
        rw [mem_neighborFinset]
        refine ⟨hv, fun hadj ↦ ?_⟩
        exact (hH'.2 hadj).2.1 rfl
      have hS_card : S.card = p i₀ := by simp [S]
      rw [← card_neighborFinset_eq_degree]
      exact hle.trans (hS_card ▸ Finset.card_le_card hS_sub)
  have hne : Nonempty (Σ i : Fin k, Fin (p i)) := ⟨⟨i₀, ⟨0, hp i₀⟩⟩⟩
  refine le_antisymm ?_ (G'.le_minDegree_of_forall_le_degree _ hdeg_le)
  have hle_G : G' ≤ G := sdiff_le
  refine (minDegree_le_minDegree hle_G).trans ?_
  have hsum := Finset.sum_erase_add Finset.univ p (Finset.mem_univ i₀)
  have hsup : Finset.univ.sup p = p i₀ := sup_eq_of_erase_sum_le p i₀ hle
  rw [minDegree_completeMultipartiteGraphFin, hsup]
  omega

/-- Deleting any set of edges outside part `i₀` from `completeMultipartiteGraphFin p` (when
`∑ i ≠ i₀, p i ≤ p i₀`) preserves `indepNum`. -/
theorem indepNum_sdiff_completeMultipartiteGraphFin (k : ℕ) (p : Fin k → ℕ)
    (i₀ : Fin k) (hle : (∑ i ∈ Finset.univ.erase i₀, p i) ≤ p i₀)
    {H' : (completeMultipartiteGraphFin p).Subgraph}
    (hH' : H' ≤ (⊤ : (completeMultipartiteGraphFin p).Subgraph).induce {v | v.1 ≠ i₀}) :
    (completeMultipartiteGraphFin p \ H'.spanningCoe).indepNum = p i₀ := by
  classical
  let G := completeMultipartiteGraphFin p
  let G' := G \ H'.spanningCoe
  have hsup : Finset.univ.sup p = p i₀ := sup_eq_of_erase_sum_le p i₀ hle
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := G'.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    by_cases hmem : ∃ u ∈ S, u.1 = i₀
    · obtain ⟨u, huS, hui⟩ := hmem
      have hall : ∀ v ∈ S, v.1 = i₀ := fun v hvS ↦ by
        by_contra hne
        have hadj : G'.Adj u v := by
          refine ⟨?_, fun hadj ↦ (hH'.2 hadj).1 hui⟩
          rw [comap_adj]
          exact hui ▸ Ne.symm hne
        exact hS.isIndepSet huS hvS (fun h ↦ hne (h ▸ hui)) hadj
      let emb : {x // x ∈ S} ↪ Fin (p i₀) :=
        ⟨fun ⟨x, hx⟩ ↦ ⟨x.2.val, by rw [← hall x hx]; exact x.2.isLt⟩,
          fun ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq ↦ by
            have h1 := hall ⟨i₁, j₁⟩ h₁
            have h2 := hall ⟨i₂, j₂⟩ h₂
            exact Subtype.ext (Sigma.ext (h1.trans h2.symm) (by
              cases h1; cases h2
              exact heq_of_eq (Fin.ext (congrArg Fin.val heq))))⟩
      simpa [Fintype.card_fin] using Fintype.card_le_of_embedding emb
    · push Not at hmem
      have hsub : S ⊆ (Finset.univ.erase i₀).sigma (fun i ↦ Finset.univ) := by
        intro v hv
        simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true]
        exact hmem v hv
      have hcard :
          ((Finset.univ.erase i₀).sigma (fun i ↦ (Finset.univ : Finset (Fin (p i))))).card =
          ∑ i ∈ Finset.univ.erase i₀, p i := by
        simp [Finset.card_sigma]
      exact (Finset.card_le_card hsub).trans (hcard.le.trans hle)
  · have hle_G : G' ≤ G := sdiff_le
    have hind_anti := indepNum_anti hle_G
    rw [indepNum_completeMultipartiteGraphFin, hsup] at hind_anti
    exact hind_anti

/-- **Edge-deletion stability for complete multipartite strength**: if `2 ≤ k`, `∀ i, 1 ≤ p i`,
`(∑ i ∈ Finset.univ.erase i₀, p i) ≤ p i₀`, and `H'` is a subgraph of
`completeMultipartiteGraphFin p` whose edges avoid part `i₀`, then deleting `E(H')` leaves the
strength unchanged:
`(completeMultipartiteGraphFin p \ H'.spanningCoe).strength =
  (completeMultipartiteGraphFin p).strength`. -/
theorem strength_sdiff_completeMultipartiteGraphFin_eq {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) (i₀ : Fin k) (hle : (∑ i ∈ Finset.univ.erase i₀, p i) ≤ p i₀)
    {H' : (completeMultipartiteGraphFin p).Subgraph}
    (hH' : H' ≤ (⊤ : (completeMultipartiteGraphFin p).Subgraph).induce {v | v.1 ≠ i₀}) :
    (completeMultipartiteGraphFin p \ H'.spanningCoe).strength =
      (completeMultipartiteGraphFin p).strength := by
  classical
  have hother_pos : 1 ≤ ∑ i ∈ Finset.univ.erase i₀, p i := by
    have hcard_pos : 0 < (Finset.univ.erase i₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard_pos
    exact (hp j).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj)
  have hmin : (completeMultipartiteGraphFin p \ H'.spanningCoe).minDegree =
      ∑ i ∈ Finset.univ.erase i₀, p i :=
    minDegree_sdiff_completeMultipartiteGraphFin p hp i₀ hle hH'
  have hlb := card_add_minDegree_le_strength (G := completeMultipartiteGraphFin p \ H'.spanningCoe)
    (by omega)
  have hmono : (completeMultipartiteGraphFin p \ H'.spanningCoe).strength ≤
      (completeMultipartiteGraphFin p).strength := strength_mono sdiff_le
  have hG := strength_completeMultipartiteGraphFin_of_le hk p hp i₀ hle
  have hcard : Fintype.card (Σ i : Fin k, Fin (p i)) = ∑ i, p i := by simp
  have hsum : (∑ i ∈ Finset.univ.erase i₀, p i) + p i₀ = ∑ i, p i :=
    Finset.sum_erase_add Finset.univ p (Finset.mem_univ i₀)
  rw [hcard, hmin] at hlb
  omega

end Multipartite

/-! ### 3. Connected Bipartite Uniqueness, Matchings, and Bound Separation -/

section Bipartite

variable {V : Type*}

/-- Every bipartition `G.IsBipartiteWith U W` makes `U` an independent set of `G`. -/
theorem IsBipartiteWith.isIndepSet_left {G : SimpleGraph V} {U W : Set V}
    (hb : G.IsBipartiteWith U W) : G.IsIndepSet U := fun _ hu₁ _ hu₂ _ hadj ↦
  Set.disjoint_left.mp hb.disjoint hu₂ (hb.mem_of_mem_adj hu₁ hadj)

/-- Every bipartition `G.IsBipartiteWith U W` makes `W` an independent set of `G`. -/
theorem IsBipartiteWith.isIndepSet_right {G : SimpleGraph V} {U W : Set V}
    (hb : G.IsBipartiteWith U W) : G.IsIndepSet W :=
  hb.symm.isIndepSet_left

/-- **Uniqueness of the bipartition of a connected bipartite graph**: any two full vertex-set
bipartitions `(U₁, W₁)` and `(U₂, W₂)` agree up to swapping the two parts. -/
theorem IsBipartiteWith.eq_or_eq_swap_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {U₁ W₁ U₂ W₂ : Set V} (hb₁ : G.IsBipartiteWith U₁ W₁) (hu₁ : U₁ ∪ W₁ = Set.univ)
    (hb₂ : G.IsBipartiteWith U₂ W₂) (hu₂ : U₂ ∪ W₂ = Set.univ) :
    (U₁ = U₂ ∧ W₁ = W₂) ∨ (U₁ = W₂ ∧ W₁ = U₂) := by
  classical
  let toCol {U W : Set V} (hb : G.IsBipartiteWith U W) : G.Coloring Bool :=
    ⟨fun v ↦ decide (v ∈ U), fun {u v} huv ↦ by
      rcases hb.mem_of_adj huv with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
      · have hvU : v ∉ U := Set.disjoint_right.mp hb.disjoint hvW
        simp [huU, hvU]
      · have huU : u ∉ U := Set.disjoint_right.mp hb.disjoint huW
        simp [huU, hvU]⟩
  have hmemW {U W : Set V} (hb : G.IsBipartiteWith U W) (hu : U ∪ W = Set.univ) (v : V) :
      v ∈ W ↔ v ∉ U :=
    ⟨fun hvW hvU ↦ Set.disjoint_left.mp hb.disjoint hvU hvW,
      fun hvU ↦ (Set.eq_univ_iff_forall.mp hu v).resolve_left hvU⟩
  rcases Coloring.eq_or_eq_recolorOfEquiv_boolNot hconn.preconnected (toCol hb₁) (toCol hb₂) with
      heq | hswap
  · refine Or.inl ⟨Set.ext fun v ↦ ?_, Set.ext fun v ↦ ?_⟩
    · have h := DFunLike.congr_fun heq v
      simpa [toCol] using h.symm
    · have h := DFunLike.congr_fun heq v
      have hU : v ∈ U₁ ↔ v ∈ U₂ := by simpa [toCol] using h.symm
      rw [hmemW hb₁ hu₁, hmemW hb₂ hu₂, hU]
  · refine Or.inr ⟨Set.ext fun v ↦ ?_, Set.ext fun v ↦ ?_⟩
    · have h := DFunLike.congr_fun hswap v
      change decide (v ∈ U₂) = !decide (v ∈ U₁) at h
      rw [hmemW hb₂ hu₂]
      cases h1 : decide (v ∈ U₁) <;> cases h2 : decide (v ∈ U₂) <;> simp_all
    · have h := DFunLike.congr_fun hswap v
      change decide (v ∈ U₂) = !decide (v ∈ U₁) at h
      rw [hmemW hb₁ hu₁]
      cases h1 : decide (v ∈ U₁) <;> cases h2 : decide (v ∈ U₂) <;> simp_all

/-- Any matching `M` on `2 * n` vertices in a finite graph `G` bounds the independence number by
`Fintype.card V - n`. -/
theorem indepNum_le_of_isMatching [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {n : ℕ} (hcard : Nat.card M.verts = 2 * n) :
    G.indepNum ≤ Fintype.card V - n := by
  classical
  let MV : Finset V := M.verts.toFinset
  have hMV_card : MV.card = 2 * n := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hcard]
  have hM_edges : Fintype.card M.edgeSet = n := by
    have h2 : 2 * M.coe.edgeFinset.card = MV.card := by
      rw [← M.coe.sum_degrees_eq_twice_card_edges]
      have hdeg : ∀ v : M.verts, M.degree v = 1 := fun v ↦ by
        obtain ⟨w, hvw, hw⟩ := hM v.property
        simpa using degree_eq_one_iff_existsUnique_adj (G := M.coe) (v := v) |>.mpr
          ⟨⟨w, M.edge_vert hvw.symm⟩, hvw, fun y hy ↦ Subtype.ext (hw y.val hy)⟩
      simp [hdeg, MV, Set.toFinset_card]
    let φ : M.coe.edgeSet → M.edgeSet := fun ⟨e, he⟩ ↦
      ⟨e.map Subtype.val, by
        induction e using Sym2.inductionOn with
        | _ a b => exact he⟩
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ heq ↦ Subtype.ext ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq)
      · induction e using Sym2.inductionOn with
        | _ a b =>
          exact ⟨⟨s(⟨a, M.edge_vert he⟩, ⟨b, M.edge_vert he.symm⟩), he⟩, rfl⟩
    have hcoe : Fintype.card M.edgeSet = M.coe.edgeFinset.card :=
      (Fintype.card_of_bijective hφ_bij).symm.trans (Set.toFinset_card M.coe.edgeSet).symm
    rw [hcoe]
    omega
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  have hsplit : S.card = (S ∩ MV).card + (S \ MV).card :=
    (Finset.card_inter_add_card_sdiff S MV).symm
  have hinj : Function.Injective (fun v : {x // x ∈ S ∩ MV} ↦
      hM.toEdge ⟨v.val, Set.mem_toFinset.mp (Finset.mem_inter.mp v.property).2⟩) := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ heq
    by_contra hne
    have huv_ne : u ≠ v := fun h ↦ hne (Subtype.ext h)
    have huM : u ∈ M.verts := Set.mem_toFinset.mp (Finset.mem_inter.mp hu).2
    have hvM : v ∈ M.verts := Set.mem_toFinset.mp (Finset.mem_inter.mp hv).2
    have hmem : (⟨u, huM⟩ : M.verts) ∈ hM.toEdge ⁻¹' {hM.toEdge ⟨v, hvM⟩} := heq
    obtain ⟨w, hvw, -⟩ := hM hvM
    have hEdge : hM.toEdge ⟨v, hvM⟩ = ⟨s(v, w), hvw⟩ := hM.toEdge_eq_of_adj hvw
    rw [hEdge, hM.toEdge_preimage_singleton hvw] at hmem
    rcases hmem with h1 | h2
    · exact huv_ne (congrArg Subtype.val h1)
    · have huw : u = w := congrArg Subtype.val h2
      have hadj : G.Adj v u := huw ▸ M.adj_sub hvw
      exact hS.isIndepSet (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hu).1 huv_ne.symm hadj
  have h1 : (S ∩ MV).card ≤ n := by
    rw [← Fintype.card_coe (S ∩ MV), ← hM_edges]
    exact Fintype.card_le_of_injective _ hinj
  have h2 : (S \ MV).card ≤ Fintype.card V - 2 * n := by
    have hsub : S \ MV ⊆ Finset.univ \ MV := Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ MV), Finset.card_univ, hMV_card] at hle
    exact hle
  have h2n : 2 * n ≤ Fintype.card V := by
    rw [← hMV_card]
    exact Finset.card_le_univ MV
  omega

/-- If `G` is a finite bipartite graph with full bipartition `(U, W)` of sizes `|U| = m` and
`|W| = n`, and contains a matching of order `2 * n`, then `G.indepNum = m`. -/
theorem IsBipartiteWith.indepNum_eq_of_isMatching [Finite V] {G : SimpleGraph V} {U W : Set V}
    (hb : G.IsBipartiteWith U W) (hu : U ∪ W = Set.univ) {m n : ℕ}
    (hm : Nat.card U = m) (hn : Nat.card W = n)
    {M : G.Subgraph} (hM : M.IsMatching) (hcard : Nat.card M.verts = 2 * n) :
    G.indepNum = m := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hV_card : Fintype.card V = m + n := by
    have hdisj : Disjoint U.toFinset W.toFinset := Set.disjoint_toFinset.mpr hb.disjoint
    have hunion : U.toFinset ∪ W.toFinset = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      exact Set.eq_univ_iff_forall.mp hu v
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj,
      Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hm, hn]
  refine le_antisymm ?_ ?_
  · have hle := indepNum_le_of_isMatching hM hcard
    omega
  · have hU_card : U.toFinset.card = m := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hm]
    have hind : G.IsIndepSet (U.toFinset : Set V) := by
      simpa using hb.isIndepSet_left
    exact hU_card ▸ hind.card_le_indepNum

/-- **Bipartite bound-separation theorem**: if `G` is a finite bipartite graph with full
bipartition `(U, W)` of sizes `|U| = m ≥ n = |W|` (`1 ≤ n`), admits a matching of order `2 * n`,
and is not isomorphic to `completeBipartiteGraph U W`, then
`Fintype.card V + G.minDegree < 2 * Fintype.card V - G.indepNum`. -/
theorem IsBipartiteWith.card_add_minDegree_lt_two_mul_card_sub_indepNum [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Set V}
    (hb : G.IsBipartiteWith U W) (hu : U ∪ W = Set.univ) {m n : ℕ}
    (hm : Nat.card U = m) (hn : Nat.card W = n) (hn1 : 1 ≤ n) (hnm : n ≤ m)
    {M : G.Subgraph} (hM : M.IsMatching) (hcard : Nat.card M.verts = 2 * n)
    (hnot_kmn : ¬ Nonempty (G ≃g completeBipartiteGraph U W)) :
    Fintype.card V + G.minDegree < 2 * Fintype.card V - G.indepNum := by
  classical
  have hind : G.indepNum = m := hb.indepNum_eq_of_isMatching hu hm hn hM hcard
  have hV_card : Fintype.card V = m + n := by
    have hdisj : Disjoint U.toFinset W.toFinset := Set.disjoint_toFinset.mpr hb.disjoint
    have hunion : U.toFinset ∪ W.toFinset = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      exact Set.eq_univ_iff_forall.mp hu v
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj,
      Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hm, hn]
  have hex_miss : ∃ u ∈ U, ∃ w ∈ W, ¬ G.Adj u w := by
    by_contra hcompl
    push Not at hcompl
    let eV : U ⊕ W ≃ V :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun v ↦
          if h : v ∈ U then Sum.inl ⟨v, h⟩
          else Sum.inr ⟨v, (Set.eq_univ_iff_forall.mp hu v).resolve_left h⟩
        left_inv := by
          rintro (⟨u, huU⟩ | ⟨w, hwW⟩)
          · simp [huU]
          · have hwU : w ∉ U := Set.disjoint_right.mp hb.disjoint hwW
            simp [hwU]
        right_inv := fun v ↦ by
          by_cases hv : v ∈ U <;> simp [hv] }
    refine hnot_kmn ⟨{ toEquiv := eV.symm, map_rel_iff' := ?_ }⟩
    intro x y
    have hx := eV.apply_symm_apply x
    have hy := eV.apply_symm_apply y
    rcases hx' : eV.symm x with ⟨u, huU⟩ | ⟨w, hwW⟩ <;>
      rcases hy' : eV.symm y with ⟨u', huU'⟩ | ⟨w', hwW'⟩
    · rw [hx'] at hx; rw [hy'] at hy; dsimp [eV] at hx hy; subst hx; subst hy
      simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl]
      constructor
      · intro h; simp at h
      · intro hadj
        exact False.elim (Set.disjoint_left.mp hb.disjoint huU' (hb.mem_of_mem_adj huU hadj))
    · rw [hx'] at hx; rw [hy'] at hy; dsimp [eV] at hx hy; subst hx; subst hy
      simp [hcompl u huU w' hwW']
    · rw [hx'] at hx; rw [hy'] at hy; dsimp [eV] at hx hy; subst hx; subst hy
      simp [(hcompl u' huU' w hwW).symm]
    · rw [hx'] at hx; rw [hy'] at hy; dsimp [eV] at hx hy; subst hx; subst hy
      simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr]
      constructor
      · intro h; simp at h
      · intro hadj
        exact False.elim (Set.disjoint_right.mp hb.disjoint hwW' (hb.mem_of_mem_adj' hwW hadj.symm))
  obtain ⟨u, huU, w, hwW, hnotadj⟩ := hex_miss
  have hsub : G.neighborFinset u ⊆ W.toFinset.erase w := by
    intro x hx
    rw [Finset.mem_erase, Set.mem_toFinset]
    rw [mem_neighborFinset] at hx
    exact ⟨fun heq ↦ hnotadj (heq ▸ hx), hb.mem_of_mem_adj huU hx⟩
  have hdeg_lt : G.degree u < n := by
    have hW_card : W.toFinset.card = n := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hn]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr hwW), hW_card] at hle
    rw [← card_neighborFinset_eq_degree]
    omega
  have hmin_lt : G.minDegree < n := lt_of_le_of_lt (G.minDegree_le_degree u) hdeg_lt
  omega

end Bipartite

end SimpleGraph
