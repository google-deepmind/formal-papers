/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic

/-!
# Nested BFS Leveling and Induced Subdivided Stars from Small-Ball Colorability

This module proves the nested breadth-first leveling theorem used in the theory of
$\chi$-boundedness for subdivided stars: in any finite graph whose open neighborhoods are
$c$-colorable and whose closed $(l + 1)$-balls are $M$-colorable, sufficiently large chromatic
number forces an induced subdivided star $S_d^l$ consisting of a root vertex adjacent to the
initial vertices of $d$ pairwise disjoint, pairwise anticomplete induced paths of order $l$.

## Main definitions

- `PaperLib.SimpleGraph.subdividedStarLevelBound`: explicit computable chromatic threshold
  forcing an induced subdivided star from neighborhood and closed-ball colorability bounds.

## Main results

- `PaperLib.SimpleGraph.exists_induced_shortest_path_of_edist`: extracts an induced shortest path
  from `r` to `v` of length `t` whenever `G.edist v r = t`, tracking distances to `v` at every step.
- `PaperLib.SimpleGraph.hasInducedSubdividedStar_of_not_colorable_of_ball_colorable`: nested BFS
  leveling combined with a three-color Ramsey argument forces an induced subdivided star $S_d^l$.

## References

- R. Diestel, *Graph Theory*, 6th ed., Springer, Berlin, 2025.
- A. Scott, *Induced trees in graphs of large chromatic number*,
  J. Graph Theory **24** (1997), 297–311.
- A. Scott and P. Seymour, *A survey of $\chi$-boundedness*,
  J. Graph Theory **95** (2020), 473–504.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ShortestPath

private lemma edist_walk_getVert_le {V : Type*} {G : _root_.SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    ∀ k ≤ w.length, G.edist u (w.getVert k) ≤ (k : ℕ∞) ∧
      G.edist (w.getVert k) v ≤ ((w.length - k : ℕ) : ℕ∞) := by
  induction w with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | @cons a b c hadj w ih =>
    intro k hk
    cases k with
    | zero =>
      refine ⟨by simp, ?_⟩
      simpa using G.edist_le (Walk.cons hadj w)
    | succ k =>
      have hk' : k ≤ w.length := Nat.le_of_succ_le_succ hk
      obtain ⟨h1, h2⟩ := ih k hk'
      have hadj_le : G.edist a b ≤ 1 := by
        simpa using G.edist_le (Walk.cons hadj Walk.nil)
      refine ⟨?_, ?_⟩
      · calc
          G.edist a (w.getVert k) ≤ G.edist a b + G.edist b (w.getVert k) :=
            G.edist_triangle
          _ ≤ 1 + (k : ℕ∞) := add_le_add hadj_le h1
          _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast; omega
      · simpa [Walk.length_cons, Nat.succ_sub_succ] using h2

private lemma edist_adj_le_one {V : Type*} {G : _root_.SimpleGraph V} {u v : V}
    (h : G.Adj u v) : G.edist u v ≤ 1 := by
  simpa using G.edist_le (Walk.cons h Walk.nil)

private lemma hom_edist_le {V W : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (f : G →g H) (u v : V) : H.edist (f u) (f v) ≤ G.edist u v := by
  by_cases htop : G.edist u v = ⊤
  · simp [htop]
  · obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top htop
    rw [← hw]
    simpa [Walk.length_map] using H.edist_le (w.map f)

/-- Every pair of vertices `r, v` at finite graph distance `G.edist v r = t` is joined by an
induced shortest path `p : pathGraph (t + 1) ↪g G` from `r` to `v` whose `m`-th vertex lies at
distance `t - m` from `v`. -/
theorem exists_induced_shortest_path_of_edist {V : Type*} {G : _root_.SimpleGraph V}
    {r v : V} {t : ℕ} (ht : G.edist v r = t) :
    ∃ p : _root_.SimpleGraph.pathGraph (t + 1) ↪g G,
      p 0 = r ∧ p ⟨t, Nat.lt_succ_self t⟩ = v ∧
      ∀ m : Fin (t + 1), G.edist v (p m) = (t - m.val : ℕ) := by
  have hrv : G.edist r v = t := by rwa [G.edist_comm]
  have hne : G.edist r v ≠ ⊤ := by rw [hrv]; exact ENat.natCast_ne_top t
  obtain ⟨w, hw_edist⟩ := G.exists_walk_of_edist_ne_top hne
  have hw_len : w.length = t := by
    have : (w.length : ℕ∞) = (t : ℕ∞) := hw_edist.trans hrv
    exact_mod_cast this
  let f : Fin (t + 1) → V := fun m ↦ w.getVert m.val
  have hf_dist : ∀ m : Fin (t + 1),
      G.edist r (f m) = (m.val : ℕ∞) ∧ G.edist (f m) v = ((t - m.val : ℕ) : ℕ∞) := by
    intro m
    have hm : m.val ≤ w.length := by omega
    obtain ⟨h1, h2⟩ := edist_walk_getVert_le w m.val hm
    rw [hw_len] at h2
    have htri : (t : ℕ∞) ≤ G.edist r (f m) + G.edist (f m) v := by
      rw [← hrv]
      exact G.edist_triangle
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1)
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h2)
    rw [← ha] at h1 htri
    rw [← hb] at h2 htri
    have h1' : a ≤ m.val := by exact_mod_cast h1
    have h2' : b ≤ t - m.val := by exact_mod_cast h2
    have htri' : t ≤ a + b := by exact_mod_cast htri
    have ha_eq : a = m.val := by omega
    have hb_eq : b = t - m.val := by omega
    exact ⟨by rw [← ha, ha_eq], by rw [← hb, hb_eq]⟩
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ h
    have heq : (m₁.val : ℕ∞) = (m₂.val : ℕ∞) := by
      rw [← (hf_dist m₁).1, ← (hf_dist m₂).1, h]
    exact Fin.ext (by exact_mod_cast heq)
  let p : _root_.SimpleGraph.pathGraph (t + 1) ↪g G :=
    ⟨⟨f, hf_inj⟩, by
      intro m₁ m₂
      constructor
      · intro hadj
        have hne_v : m₁ ≠ m₂ := fun h ↦ G.loopless.irrefl _ (h ▸ hadj)
        have h12 : G.edist (f m₁) (f m₂) ≤ 1 := edist_adj_le_one hadj
        have h21 : G.edist (f m₂) (f m₁) ≤ 1 := edist_adj_le_one hadj.symm
        have hle₁ : (m₁.val : ℕ∞) ≤ (m₂.val : ℕ∞) + 1 := by
          calc
            (m₁.val : ℕ∞) = G.edist r (f m₁) := (hf_dist m₁).1.symm
            _ ≤ G.edist r (f m₂) + G.edist (f m₂) (f m₁) := G.edist_triangle
            _ ≤ (m₂.val : ℕ∞) + 1 := add_le_add (le_of_eq (hf_dist m₂).1) h21
        have hle₂ : (m₂.val : ℕ∞) ≤ (m₁.val : ℕ∞) + 1 := by
          calc
            (m₂.val : ℕ∞) = G.edist r (f m₂) := (hf_dist m₂).1.symm
            _ ≤ G.edist r (f m₁) + G.edist (f m₁) (f m₂) := G.edist_triangle
            _ ≤ (m₁.val : ℕ∞) + 1 := add_le_add (le_of_eq (hf_dist m₁).1) h12
        have hle₁' : m₁.val ≤ m₂.val + 1 := by exact_mod_cast hle₁
        have hle₂' : m₂.val ≤ m₁.val + 1 := by exact_mod_cast hle₂
        rw [pathGraph_adj]
        have hne_val : m₁.val ≠ m₂.val := fun h ↦ hne_v (Fin.ext h)
        omega
      · intro hadj
        rw [pathGraph_adj] at hadj
        rcases hadj with h | h
        · have hlt : m₁.val < w.length := by omega
          simpa [f, h] using w.adj_getVert_succ hlt
        · have hlt : m₂.val < w.length := by omega
          exact (by simpa [f, h] using w.adj_getVert_succ hlt : G.Adj (f m₂) (f m₁)).symm⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · change w.getVert 0 = r
    exact w.getVert_zero
  · change w.getVert t = v
    rw [← hw_len]
    exact w.getVert_length
  · intro m
    rw [G.edist_comm]
    exact (hf_dist m).2

private def slicePath {V : Type*} {G : _root_.SimpleGraph V} {n : ℕ}
    (P : _root_.SimpleGraph.pathGraph n ↪g G) (a l : ℕ) (h : a + l ≤ n) :
    _root_.SimpleGraph.pathGraph l ↪g G where
  toFun j := P ⟨a + j.val, by omega⟩
  inj' j₁ j₂ hj := by
    have h1 := P.injective hj
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  map_rel_iff' {j₁ j₂} := by
    change G.Adj (P ⟨a + j₁.val, by omega⟩) (P ⟨a + j₂.val, by omega⟩) ↔
      (_root_.SimpleGraph.pathGraph l).Adj j₁ j₂
    rw [P.map_rel_iff, pathGraph_adj, pathGraph_adj]
    change (a + j₁.val) + 1 = a + j₂.val ∨ (a + j₂.val) + 1 = a + j₁.val ↔
      j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val
    omega

end ShortestPath

section ThreeColorRamsey

private lemma isNIndepSet_induce_iff_aux {V : Type*} (G : _root_.SimpleGraph V) (s : Set V)
    (t : Finset s) (n : ℕ) :
    (G.induce s).IsNIndepSet n t ↔ G.IsNIndepSet n (t.map (.subtype _)) := by
  have hcompl : (G.induce s)ᶜ = Gᶜ.induce s := by ext u v; simp [Subtype.ext_iff]
  rw [← isNClique_compl, hcompl, isNClique_induce_iff, isNClique_compl]

private lemma exists_isNClique_or_isNIndepSet_choose {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) {s t : ℕ} (h : (s + t).choose s ≤ Nat.card V) :
    (∃ A, G.IsNClique (s + 1) A) ∨ (∃ B, G.IsNIndepSet (t + 1) B) := by
  induction s generalizing V t with
  | zero =>
    rw [zero_add, Nat.choose_zero_right] at h
    obtain ⟨v₀⟩ := (Nat.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h)).1
    exact Or.inl ⟨{v₀}, by simp⟩
  | succ s ihs =>
    induction t generalizing V with
    | zero =>
      rw [add_zero, Nat.choose_self] at h
      obtain ⟨v₀⟩ := (Nat.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h)).1
      exact Or.inr ⟨{v₀}, by simp [← isNClique_compl]⟩
    | succ t iht =>
      classical
      cases nonempty_fintype V
      have hpos : 0 < (s + 1 + (t + 1)).choose (s + 1) := Nat.choose_pos (by omega)
      obtain ⟨v₀⟩ := (Nat.card_pos_iff.mp (lt_of_lt_of_le hpos h)).1
      let S₁ : Finset V := (Finset.univ.erase v₀).filter (G.Adj v₀)
      let S₀ : Finset V := (Finset.univ.erase v₀).filter (fun u ↦ ¬ G.Adj v₀ u)
      have hpart : S₁.card + S₀.card + 1 = Nat.card V := by
        rw [Finset.card_filter_add_card_filter_not,
          Finset.card_erase_add_one (Finset.mem_univ v₀), Finset.card_univ,
          Nat.card_eq_fintype_card]
      have hsplit :
          (s + (t + 1)).choose s ≤ S₁.card ∨ (s + 1 + t).choose (s + 1) ≤ S₀.card := by
        have hpascal : (s + (t + 1) + 1).choose (s + 1) =
            (s + (t + 1)).choose s + (s + (t + 1)).choose (s + 1) :=
          Nat.choose_succ_succ (s + (t + 1)) s
        rw [show s + (t + 1) + 1 = s + 1 + (t + 1) by omega,
          show (s + (t + 1)).choose (s + 1) = (s + 1 + t).choose (s + 1) by congr 1; omega]
          at hpascal
        omega
      rcases hsplit with hle₁ | hle₀
      · rcases ihs (G.induce (S₁ : Set V)) (by simpa using hle₁) with ⟨A', hA'⟩ | ⟨B', hB'⟩
        · have hA : G.IsNClique (s + 1) (A'.map (.subtype _)) :=
            (G.isNClique_induce_iff _ _ _).mp hA'
          refine Or.inl ⟨insert v₀ (A'.map (.subtype _)), hA.insert fun u hu ↦ ?_⟩
          obtain ⟨⟨u, huS⟩, -, rfl⟩ := Finset.mem_map.mp hu
          exact (Finset.mem_filter.mp huS).2
        · exact Or.inr ⟨B'.map (.subtype _), (isNIndepSet_induce_iff_aux G _ _ _).mp hB'⟩
      · rcases iht (G.induce (S₀ : Set V)) (by simpa using hle₀) with ⟨A', hA'⟩ | ⟨B', hB'⟩
        · exact Or.inl ⟨A'.map (.subtype _), (G.isNClique_induce_iff _ _ _).mp hA'⟩
        · have hB : Gᶜ.IsNClique (t + 1) (B'.map (.subtype _)) :=
            G.isNClique_compl.mpr ((isNIndepSet_induce_iff_aux G _ _ _).mp hB')
          refine Or.inr ⟨insert v₀ (B'.map (.subtype _)), G.isNClique_compl.mp ?_⟩
          refine hB.insert fun u hu ↦ ?_
          obtain ⟨⟨u, huS⟩, -, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨huErase, hnotAdj⟩ := Finset.mem_filter.mp huS
          exact (G.compl_adj v₀ u).mpr ⟨(Finset.ne_of_mem_erase huErase).symm, hnotAdj⟩

private lemma exists_isNClique_or_isNIndepSet_aux {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (h : (s + t - 2).choose (s - 1) ≤ Nat.card V) :
    (∃ A, G.IsNClique s A) ∨ (∃ B, G.IsNIndepSet t B) := by
  have h' : ((s - 1) + (t - 1)).choose (s - 1) ≤ Nat.card V := by
    rwa [show (s - 1) + (t - 1) = s + t - 2 by omega]
  rcases exists_isNClique_or_isNIndepSet_choose G h' with ⟨A, hA⟩ | ⟨B, hB⟩
  exacts [Or.inl ⟨A, Nat.sub_add_cancel hs ▸ hA⟩, Or.inr ⟨B, Nat.sub_add_cancel ht ▸ hB⟩]

private def ramsey3 (a b q : ℕ) : ℕ :=
  (a + (b + q - 2).choose (b - 1) - 2).choose (a - 1)

private lemma ramsey3_fin {a b q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q)
    (χ : Fin (ramsey3 a b q) → Fin (ramsey3 a b q) → Fin 3) :
    (∃ e : Fin a ↪o Fin (ramsey3 a b q), ∀ i j : Fin a, i < j → χ (e i) (e j) = 0) ∨
    (∃ e : Fin b ↪o Fin (ramsey3 a b q), ∀ i j : Fin b, i < j → χ (e i) (e j) = 1) ∨
    (∃ e : Fin q ↪o Fin (ramsey3 a b q), ∀ i j : Fin q, i < j → χ (e i) (e j) = 2) := by
  classical
  let N := ramsey3 a b q
  let t := (b + q - 2).choose (b - 1)
  have ht : 1 ≤ t := Nat.choose_pos (by omega)
  let G₀ : _root_.SimpleGraph (Fin N) :=
    { Adj u v := (u < v ∧ χ u v = 0) ∨ (v < u ∧ χ v u = 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl u hlt⟩ }
  have hN : (a + t - 2).choose (a - 1) ≤ Nat.card (Fin N) := by
    simp [N, ramsey3, t]
  rcases exists_isNClique_or_isNIndepSet_aux G₀ ha ht hN with ⟨A, hA⟩ | ⟨B, hB⟩
  · refine Or.inl ⟨A.orderEmbOfFin hA.card_eq, fun i j hij ↦ ?_⟩
    have hlt : A.orderEmbOfFin hA.card_eq i < A.orderEmbOfFin hA.card_eq j :=
      (A.orderEmbOfFin hA.card_eq).strictMono hij
    have hadj : G₀.Adj (A.orderEmbOfFin hA.card_eq i) (A.orderEmbOfFin hA.card_eq j) :=
      hA.isClique (A.orderEmbOfFin_mem hA.card_eq i) (A.orderEmbOfFin_mem hA.card_eq j)
        (ne_of_lt hlt)
    rcases hadj with ⟨_, h0⟩ | ⟨hgt, _⟩
    · exact h0
    · exact absurd hgt (not_lt_of_gt hlt)
  · let G₁ : _root_.SimpleGraph B :=
      { Adj u v := (u.val < v.val ∧ χ u.val v.val = 1) ∨ (v.val < u.val ∧ χ v.val u.val = 1)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl u.val hlt⟩ }
    have hBcard : (b + q - 2).choose (b - 1) ≤ Nat.card B := by
      simp [t, hB.card_eq]
    rcases exists_isNClique_or_isNIndepSet_aux G₁ hb hq hBcard with ⟨A₁, hA₁⟩ | ⟨A₂, hA₂⟩
    · let A : Finset (Fin N) := A₁.map (Function.Embedding.subtype (· ∈ B))
      have hA_card : A.card = b := by simp [A, hA₁.card_eq]
      refine Or.inr (Or.inl ⟨A.orderEmbOfFin hA_card, fun i j hij ↦ ?_⟩)
      have hlt : A.orderEmbOfFin hA_card i < A.orderEmbOfFin hA_card j :=
        (A.orderEmbOfFin hA_card).strictMono hij
      have hiA : A.orderEmbOfFin hA_card i ∈ A := A.orderEmbOfFin_mem hA_card i
      have hjA : A.orderEmbOfFin hA_card j ∈ A := A.orderEmbOfFin_mem hA_card j
      obtain ⟨ui, hui, hEq_i⟩ := Finset.mem_map.mp hiA
      obtain ⟨uj, huj, hEq_j⟩ := Finset.mem_map.mp hjA
      have hEq_i' : ui.val = A.orderEmbOfFin hA_card i := hEq_i
      have hEq_j' : uj.val = A.orderEmbOfFin hA_card j := hEq_j
      have hne : ui ≠ uj := fun h ↦ (ne_of_lt hlt) (by rw [← hEq_i', ← hEq_j', h])
      have hadj : G₁.Adj ui uj := hA₁.isClique hui huj hne
      have hlt' : ui.val < uj.val := by rw [hEq_i', hEq_j']; exact hlt
      rcases hadj with ⟨_, h1⟩ | ⟨hgt, _⟩
      · rw [← hEq_i', ← hEq_j']; exact h1
      · exact absurd hgt (not_lt_of_gt hlt')
    · let A : Finset (Fin N) := A₂.map (Function.Embedding.subtype (· ∈ B))
      have hA_card : A.card = q := by simp [A, hA₂.card_eq]
      refine Or.inr (Or.inr ⟨A.orderEmbOfFin hA_card, fun i j hij ↦ ?_⟩)
      have hlt : A.orderEmbOfFin hA_card i < A.orderEmbOfFin hA_card j :=
        (A.orderEmbOfFin hA_card).strictMono hij
      have hiA : A.orderEmbOfFin hA_card i ∈ A := A.orderEmbOfFin_mem hA_card i
      have hjA : A.orderEmbOfFin hA_card j ∈ A := A.orderEmbOfFin_mem hA_card j
      obtain ⟨ui, hui, hEq_i⟩ := Finset.mem_map.mp hiA
      obtain ⟨uj, huj, hEq_j⟩ := Finset.mem_map.mp hjA
      have hEq_i' : ui.val = A.orderEmbOfFin hA_card i := hEq_i
      have hEq_j' : uj.val = A.orderEmbOfFin hA_card j := hEq_j
      have hne : ui ≠ uj := fun h ↦ (ne_of_lt hlt) (by rw [← hEq_i', ← hEq_j', h])
      have hlt' : ui.val < uj.val := by rw [hEq_i', hEq_j']; exact hlt
      have hnot0 : χ ui.val uj.val ≠ 0 := fun h0 ↦
        hB.isIndepSet ui.property uj.property (ne_of_lt hlt') (Or.inl ⟨hlt', h0⟩)
      have hnot1 : χ ui.val uj.val ≠ 1 := fun h1 ↦
        hA₂.isIndepSet hui huj hne (Or.inl ⟨hlt', h1⟩)
      have h2 : χ ui.val uj.val = 2 := by
        have hlt3 := (χ ui.val uj.val).isLt
        have h0' : (χ ui.val uj.val).val ≠ 0 := fun h ↦ hnot0 (Fin.ext h)
        have h1' : (χ ui.val uj.val).val ≠ 1 := fun h ↦ hnot1 (Fin.ext h)
        exact Fin.ext (by omega)
      rw [← hEq_i', ← hEq_j']
      exact h2

end ThreeColorRamsey

section NestedBFS

private def levelColorBound (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * levelColorBound M k + M

private lemma colorable_of_forall_connectedComponent {V : Type*} {G : _root_.SimpleGraph V}
    {m : ℕ} (h : ∀ c : G.ConnectedComponent, (G.induce c.supp).Colorable m) :
    G.Colorable m := by
  classical
  let φ : ∀ c : G.ConnectedComponent, (G.induce c.supp).Coloring (Fin m) := fun c ↦ (h c).some
  refine ⟨Coloring.mk (fun v ↦ φ (G.connectedComponentMk v) ⟨v, rfl⟩) ?_⟩
  intro u v hadj
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.eq.mpr hadj.reachable
  have hval : ∀ {c₁ c₂ : G.ConnectedComponent} (_ : c₁ = c₂) (hv₁ : v ∈ c₁.supp)
      (hv₂ : v ∈ c₂.supp), φ c₂ ⟨v, hv₂⟩ = φ c₁ ⟨v, hv₁⟩ := by
    rintro c _ rfl _ _
    rfl
  rw [hval hcomp (hcomp.symm : v ∈ (G.connectedComponentMk u).supp) rfl]
  exact (φ (G.connectedComponentMk u)).valid hadj

private lemma connected_induce_supp {V : Type*} {G : _root_.SimpleGraph V}
    (c : G.ConnectedComponent) : (G.induce c.supp).Connected := by
  have : Nonempty c.supp := c.nonempty_supp.to_subtype
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have hreach : G.Reachable u v := ConnectedComponent.exact (hu.trans hv.symm)
  obtain ⟨w⟩ := hreach
  suffices ∀ {a b : V} (_ : G.Walk a b) (ha : a ∈ c.supp) (hb : b ∈ c.supp),
      (G.induce c.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from this w hu hv
  intro a b w
  induction w with
  | nil =>
    intro _ _
    exact Reachable.refl _
  | @cons a b d hadj _ ih =>
    intro ha hd
    have hb : b ∈ c.supp := (ConnectedComponent.eq.mpr hadj.reachable).symm.trans ha
    have hstep : (G.induce c.supp).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hadj
    exact hstep.reachable.trans (ih hb hd)

private lemma exists_connected_induce_not_colorable {V : Type*} {G : _root_.SimpleGraph V}
    {S : Set V} {m : ℕ} (hS : ¬ (G.induce S).Colorable m) :
    ∃ T : Set V, T ⊆ S ∧ (G.induce T).Connected ∧ ¬ (G.induce T).Colorable m := by
  have hex : ∃ c : (G.induce S).ConnectedComponent,
      ¬ ((G.induce S).induce c.supp).Colorable m := by
    by_contra hall
    push Not at hall
    exact hS (colorable_of_forall_connectedComponent hall)
  obtain ⟨c, hc⟩ := hex
  let T : Set V := Subtype.val '' c.supp
  have hTS : T ⊆ S := by
    rintro x ⟨⟨y, hyS⟩, -, rfl⟩
    exact hyS
  let e : (G.induce S).induce c.supp ≃g G.induce T :=
    { toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
      invFun x :=
        ⟨⟨x.val, hTS x.property⟩, by
          rcases x.property with ⟨⟨y, hyS⟩, hyc, hyEq⟩
          have : (⟨x.val, hTS ⟨⟨y, hyS⟩, hyc, hyEq⟩⟩ : S) = ⟨y, hyS⟩ := Subtype.ext hyEq.symm
          simpa [this] using hyc⟩
      left_inv x := rfl
      right_inv x := rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨T, hTS, ?_, ?_⟩
  · exact e.connected_iff.mp (connected_induce_supp c)
  · intro hcol
    exact hc (hcol.of_hom e.toHom)

private lemma colorable_even_or_odd_levels {V : Type*} {G : _root_.SimpleGraph V}
    {C₀ C' : Set V} {v₀ : V} (hv₀ : v₀ ∈ C₀) (hsub : C' ⊆ C₀) {m : ℕ}
    (P : ℕ → Prop)
    (hP : ∀ s₁ s₂ : ℕ, P s₁ → P s₂ → s₁ ≤ s₂ + 1 → s₂ ≤ s₁ + 1 → s₁ = s₂)
    (hlevels : ∀ s : ℕ,
      (G.induce {x : V | ∃ hx : x ∈ C',
        (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x, hsub hx⟩ = s}).Colorable m) :
    (G.induce {x : V | ∃ s : ℕ, P s ∧ ∃ hx : x ∈ C',
      (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x, hsub hx⟩ = s}).Colorable m := by
  classical
  let L : ℕ → Set V := fun s ↦
    {x : V | ∃ hx : x ∈ C', (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x, hsub hx⟩ = s}
  let φ : ∀ s : ℕ, (G.induce (L s)).Coloring (Fin m) := fun s ↦ (hlevels s).some
  let S : Set V := {x : V | ∃ s : ℕ, P s ∧ x ∈ L s}
  let idx : S → ℕ := fun x ↦
    ((G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x.val, hsub x.property.choose_spec.2.1⟩).toNat
  have hidx_eq : ∀ x : S,
      (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x.val, hsub x.property.choose_spec.2.1⟩ = idx x := by
    intro x
    obtain ⟨s, -, -, hs⟩ := x.property
    have hEq : (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x.val, hsub x.property.choose_spec.2.1⟩ = s := hs
    simp [idx, hEq]
  have hidx_P : ∀ x : S, P (idx x) := by
    intro x
    rcases x.property with ⟨s, hPs, ⟨_, hs⟩⟩
    have hEq : idx x = s := by
      have hcast : ((idx x : ℕ) : ℕ∞) = (s : ℕ∞) := (hidx_eq x).symm.trans hs
      exact_mod_cast hcast
    rwa [hEq]
  have hidx_mem : ∀ x : S, x.val ∈ L (idx x) := fun x ↦ ⟨x.property.choose_spec.2.1, hidx_eq x⟩
  refine ⟨Coloring.mk (fun x ↦ φ (idx x) ⟨x.val, hidx_mem x⟩) ?_⟩
  intro x y hadj
  have hadj₀ : (G.induce C₀).Adj ⟨x.val, hsub x.property.choose_spec.2.1⟩ ⟨y.val,
    hsub y.property.choose_spec.2.1⟩ :=
    hadj
  have hle1 : (idx x : ℕ∞) ≤ (idx y : ℕ∞) + 1 := by
    calc
      (idx x : ℕ∞) = (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x.val, hsub x.property.choose_spec.2.1⟩ :=
        (hidx_eq x).symm
      _ ≤ (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨y.val, hsub y.property.choose_spec.2.1⟩ +
          (G.induce C₀).edist ⟨y.val, hsub y.property.choose_spec.2.1⟩ ⟨x.val,
            hsub x.property.choose_spec.2.1⟩ :=
        (G.induce C₀).edist_triangle
      _ ≤ (idx y : ℕ∞) + 1 := add_le_add (le_of_eq (hidx_eq y)) (edist_adj_le_one hadj₀.symm)
  have hle2 : (idx y : ℕ∞) ≤ (idx x : ℕ∞) + 1 := by
    calc
      (idx y : ℕ∞) = (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨y.val, hsub y.property.choose_spec.2.1⟩ :=
        (hidx_eq y).symm
      _ ≤ (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x.val, hsub x.property.choose_spec.2.1⟩ +
          (G.induce C₀).edist ⟨x.val, hsub x.property.choose_spec.2.1⟩ ⟨y.val,
            hsub y.property.choose_spec.2.1⟩ :=
        (G.induce C₀).edist_triangle
      _ ≤ (idx x : ℕ∞) + 1 := add_le_add (le_of_eq (hidx_eq x)) (edist_adj_le_one hadj₀)
  have hEq : idx x = idx y := hP _ _ (hidx_P x) (hidx_P y) (by exact_mod_cast hle1)
    (by exact_mod_cast hle2)
  have hval : ∀ {s₁ s₂ : ℕ} (_ : s₁ = s₂) (hy₁ : y.val ∈ L s₁) (hy₂ : y.val ∈ L s₂),
      φ s₂ ⟨y.val, hy₂⟩ = φ s₁ ⟨y.val, hy₁⟩ := by
    rintro s _ rfl _ _
    rfl
  rw [hval hEq (hEq ▸ hidx_mem y) (hidx_mem y)]
  exact (φ (idx x)).valid hadj

private lemma colorable_induce_of_subset_union_aux {V : Type*} {G : _root_.SimpleGraph V}
    {s t₁ t₂ : Set V} {c₁ c₂ : ℕ} (hst : s ⊆ t₁ ∪ t₂) (h₁ : (G.induce t₁).Colorable c₁)
    (h₂ : (G.induce t₂).Colorable c₂) : (G.induce s).Colorable (c₁ + c₂) := by
  classical
  obtain ⟨C₁⟩ := h₁
  obtain ⟨C₂⟩ := h₂
  let C : (G.induce s).Coloring (Fin c₁ ⊕ Fin c₂) :=
    Coloring.mk
      (fun v ↦ if hv : v.val ∈ t₁ then Sum.inl (C₁ ⟨v.val, hv⟩)
        else Sum.inr (C₂ ⟨v.val, (hst v.property).resolve_left hv⟩))
      (by
        intro u v hadj
        by_cases hu : u.val ∈ t₁ <;> by_cases hv : v.val ∈ t₁
        · simp only [hu, hv, ↓reduceDIte]
          exact Sum.inl_injective.ne (C₁.valid hadj)
        · simp [hu, hv]
        · simp [hu, hv]
        · simp only [hu, hv, ↓reduceDIte]
          exact Sum.inr_injective.ne (C₂.valid hadj))
  simpa [Fintype.card_sum] using C.colorable

private lemma nested_bfs_chain {V : Type*} {G : _root_.SimpleGraph V} {l M : ℕ}
    (hball : ∀ v : V, (G.induce {x : V | G.edist v x ≤ (l + 1 : ℕ)}).Colorable M) :
    ∀ (k : ℕ) (C₀ : Set V),
      (G.induce C₀).Connected →
      ¬ (G.induce C₀).Colorable (levelColorBound M k) →
      ∃ (C : Fin (k + 1) → Set V) (v : Fin k → V) (t : Fin k → ℕ),
        C 0 = C₀ ∧
        (∀ i : Fin (k + 1), (G.induce (C i)).Connected) ∧
        (C (Fin.last k)).Nonempty ∧
        (∃ (hsub : ∀ i : Fin k, C i.succ ⊆ C i.castSucc) (hv : ∀ i : Fin k, v i ∈ C i.castSucc),
          (∀ (i : Fin k) (x : V) (hx : x ∈ C i.succ),
            (G.induce (C i.castSucc)).edist ⟨v i, hv i⟩ ⟨x, hsub i hx⟩ = t i) ∧
          (∀ (i : Fin k) (x : V), x ∈ C i.succ → ((l + 1 : ℕ) : ℕ∞) < G.edist (v i) x)) := by
  intro k
  induction k with
  | zero =>
    intro C₀ hconn hcol
    have hne : C₀.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      exact hcol (Colorable.of_isEmpty (G := G.induce ∅) 0)
    exact ⟨fun _ ↦ C₀, Fin.elim0, Fin.elim0, rfl, fun _ ↦ hconn, hne,
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  | succ k ih =>
    intro C₀ hconn hcol
    have hC₀_ne : C₀.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      exact hcol (Colorable.of_isEmpty (G := G.induce ∅) _)
    obtain ⟨v₀, hv₀⟩ := hC₀_ne
    let B : Set V := {x : V | G.edist v₀ x ≤ (l + 1 : ℕ)}
    let C' : Set V := C₀ \ B
    have hC'_sub : C' ⊆ C₀ := Set.sdiff_subset
    have hC'_not_col : ¬ (G.induce C').Colorable (2 * levelColorBound M k) := by
      intro hc'
      have hcov : C₀ ⊆ C' ∪ B := fun x hx ↦ by
        by_cases hxB : x ∈ B
        · exact Or.inr hxB
        · exact Or.inl ⟨hx, hxB⟩
      have htot := colorable_induce_of_subset_union_aux hcov hc' (hball v₀)
      exact hcol htot
    let L : ℕ → Set V := fun s ↦
      {x : V | ∃ hx : x ∈ C', (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x, hC'_sub hx⟩ = s}
    have hex_t₀ : ∃ t₀ : ℕ, ¬ (G.induce (L t₀)).Colorable (levelColorBound M k) := by
      by_contra hall
      push Not at hall
      have heven := colorable_even_or_odd_levels hv₀ hC'_sub Even
        (fun s₁ s₂ ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 ↦ by omega) hall
      have hodd := colorable_even_or_odd_levels hv₀ hC'_sub Odd
        (fun s₁ s₂ ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 ↦ by omega) hall
      have hcov : C' ⊆
          {x : V | ∃ s : ℕ, Even s ∧ ∃ hx : x ∈ C',
            (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x, hC'_sub hx⟩ = s} ∪
          {x : V | ∃ s : ℕ, Odd s ∧ ∃ hx : x ∈ C',
            (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x, hC'_sub hx⟩ = s} := by
        intro x hx
        have hne_top : (G.induce C₀).edist ⟨v₀, hv₀⟩ ⟨x, hC'_sub hx⟩ ≠ ⊤ :=
          (G.induce C₀).edist_ne_top_iff_reachable.mpr (hconn ⟨v₀, hv₀⟩ ⟨x, hC'_sub hx⟩)
        obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp hne_top
        rcases Nat.even_or_odd s with hE | hO
        · exact Or.inl ⟨s, hE, hx, hs.symm⟩
        · exact Or.inr ⟨s, hO, hx, hs.symm⟩
      have htot := colorable_induce_of_subset_union_aux hcov heven hodd
      rw [← two_mul] at htot
      exact hC'_not_col htot
    obtain ⟨t₀, ht₀⟩ := hex_t₀
    obtain ⟨C₁, hC₁_sub_L, hC₁_conn, hC₁_not_col⟩ := exists_connected_induce_not_colorable ht₀
    have hC₁_sub_C₀ : C₁ ⊆ C₀ := fun x hx ↦ hC'_sub (hC₁_sub_L hx).1
    obtain ⟨C_tail, v_tail, t_tail, hC_tail0, hconn_tail, hlast_tail,
      hsub_tail, hv_tail, hedist_tail, hfar_tail⟩ := ih C₁ hC₁_conn hC₁_not_col
    let C : Fin (k + 2) → Set V := Fin.cons C₀ C_tail
    let v : Fin (k + 1) → V := Fin.cons v₀ v_tail
    let t : Fin (k + 1) → ℕ := Fin.cons t₀ t_tail
    have hsub_all : ∀ i : Fin (k + 1), C i.succ ⊆ C i.castSucc := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [C, hC_tail0] using hC₁_sub_C₀
      · intro j
        simpa [C] using hsub_tail j
    have hv_all : ∀ i : Fin (k + 1), v i ∈ C i.castSucc := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [C, v] using hv₀
      · intro j
        simpa [C, v] using hv_tail j
    refine ⟨C, v, t, rfl, ?_, ?_, hsub_all, hv_all, ?_, ?_⟩
    · intro i
      refine Fin.cases hconn hconn_tail i
    · have hlast_eq : Fin.last (k + 1) = (Fin.last k).succ := Fin.ext rfl
      rw [hlast_eq]
      simpa [C] using hlast_tail
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro x hx
        have hx1 : x ∈ C₁ := by simpa [C, hC_tail0] using hx
        exact (hC₁_sub_L hx1).2
      · intro j x hx
        exact hedist_tail j x hx
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro x hx
        have hx1 : x ∈ C₁ := by simpa [C, hC_tail0] using hx
        have hxB : x ∉ B := (hC₁_sub_L hx1).1.2
        exact lt_of_not_ge hxB
      · intro j x hx
        exact hfar_tail j x hx

private lemma chain_antitone {V : Type*} {N : ℕ} {C : Fin (N + 1) → Set V}
    (hsub : ∀ i : Fin N, C i.succ ⊆ C i.castSucc) {a b : Fin (N + 1)} (hab : a ≤ b) :
    C b ⊆ C a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  induction d generalizing b with
  | zero =>
    have hEq : b = a := Fin.ext (by omega)
    rw [hEq]
  | succ d ih =>
    have hlt : a.val + d < N := by omega
    let mid : Fin N := ⟨a.val + d, hlt⟩
    have hb_eq : b = mid.succ := Fin.ext (by simp [mid]; omega)
    rw [hb_eq]
    exact (hsub mid).trans (ih (by simp [mid, Fin.le_iff_val_le_val]) (by simp [mid]))

end NestedBFS

section SubdividedStarLeveling

/-- Explicit chromatic threshold forcing an induced subdivided star `S_d^l` in any graph whose
open neighborhoods are `c`-colorable and whose closed `(l + 1)`-balls are `M`-colorable. -/
def subdividedStarLevelBound (d c M : ℕ) : ℕ :=
  levelColorBound M (ramsey3 d (c + 1) (d + 1))

private lemma levelColorBound_zero_left : ∀ k : ℕ, levelColorBound 0 k = 0
  | 0 => rfl
  | k + 1 => by simp [levelColorBound, levelColorBound_zero_left k]

/-- When closed balls are `0`-colorable (empty graph), the leveling threshold vanishes. -/
@[simp]
theorem subdividedStarLevelBound_zero_right (d c : ℕ) :
    subdividedStarLevelBound d c 0 = 0 :=
  levelColorBound_zero_left _

/-- **Nested Leveling & Small-Ball-to-Subdivided-Star Theorem**: if every open neighborhood in `G`
is `c`-colorable, every closed `(l + 1)`-ball in `G` is `M`-colorable, and `G` is not
`subdividedStarLevelBound d c M`-colorable (with `1 ≤ d` and `2 ≤ l`), then `G` contains an
induced subdivided star with `d` legs of order `l`. -/
theorem hasInducedSubdividedStar_of_not_colorable_of_ball_colorable {V : Type*}
    {G : _root_.SimpleGraph V} {d l c M : ℕ} (hd : 1 ≤ d) (hl : 2 ≤ l)
    (hc : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c)
    (hball : ∀ v : V, (G.induce {x : V | G.edist v x ≤ l + 1}).Colorable M)
    (hcol : ¬ G.Colorable (subdividedStarLevelBound d c M)) :
    ∃ (r : V) (L : Fin d → _root_.SimpleGraph.pathGraph l ↪g G),
      (∀ i j, L i j ≠ r) ∧
      (∀ i (j : Fin l), G.Adj r (L i j) ↔ j.val = 0) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin l,
        L i₁ j₁ ≠ L i₂ j₂ ∧ ¬ G.Adj (L i₁ j₁) (L i₂ j₂)) := by
  classical
  let N : ℕ := ramsey3 d (c + 1) (d + 1)
  have hcol_univ : ¬ (G.induce Set.univ).Colorable (levelColorBound M N) := by
    intro h
    exact hcol (h.of_hom G.induceUnivIso.symm.toHom)
  obtain ⟨C₀, -, hC₀_conn, hC₀_not_col⟩ := exists_connected_induce_not_colorable hcol_univ
  obtain ⟨C, v, t, -, -, hlast, hsub, hv, hedist, hfar⟩ :=
    nested_bfs_chain hball N C₀ hC₀_conn hC₀_not_col
  obtain ⟨r, hr_last⟩ := hlast
  have hr_succ : ∀ i : Fin N, r ∈ C i.succ := fun i ↦
    chain_antitone hsub (Fin.le_last i.succ) hr_last
  have hP_ex : ∀ i : Fin N,
      ∃ p : _root_.SimpleGraph.pathGraph (t i + 1) ↪g G.induce (C i.castSucc),
        p 0 = ⟨r, hsub i (hr_succ i)⟩ ∧
        p ⟨t i, Nat.lt_succ_self (t i)⟩ = ⟨v i, hv i⟩ ∧
        ∀ m : Fin (t i + 1),
          (G.induce (C i.castSucc)).edist ⟨v i, hv i⟩ (p m) = (t i - m.val : ℕ) := fun i ↦
    exists_induced_shortest_path_of_edist (hedist i r (hr_succ i))
  let P_ind : ∀ i : Fin N, _root_.SimpleGraph.pathGraph (t i + 1) ↪g G.induce (C i.castSucc) :=
    fun i ↦ (hP_ex i).choose
  have hP0 : ∀ i : Fin N, P_ind i 0 = ⟨r, hsub i (hr_succ i)⟩ :=
    fun i ↦ (hP_ex i).choose_spec.1
  have hPdist : ∀ (i : Fin N) (m : Fin (t i + 1)),
      (G.induce (C i.castSucc)).edist ⟨v i, hv i⟩ (P_ind i m) = (t i - m.val : ℕ) :=
    fun i ↦ (hP_ex i).choose_spec.2.2
  let P : ∀ i : Fin N, _root_.SimpleGraph.pathGraph (t i + 1) ↪g G :=
    fun i ↦ (Embedding.induce (C i.castSucc)).comp (P_ind i)
  have hP_mem : ∀ (i : Fin N) (m : Fin (t i + 1)), P i m ∈ C i.castSucc :=
    fun i m ↦ (P_ind i m).property
  have hP_zero : ∀ i : Fin N, P i 0 = r := fun i ↦ congrArg Subtype.val (hP0 i)
  have ht_ge : ∀ i : Fin N, l + 2 ≤ t i := by
    intro i
    have h1 : ((l + 1 : ℕ) : ℕ∞) < G.edist (v i) r := hfar i r (hr_succ i)
    have h2 : G.edist (v i) r ≤ (G.induce (C i.castSucc)).edist ⟨v i, hv i⟩
        ⟨r, hsub i (hr_succ i)⟩ :=
      hom_edist_le (Embedding.induce (C i.castSucc)).toHom ⟨v i, hv i⟩ ⟨r, hsub i (hr_succ i)⟩
    rw [hedist i r (hr_succ i)] at h2
    have hlt : ((l + 1 : ℕ) : ℕ∞) < (t i : ℕ∞) := lt_of_lt_of_le h1 h2
    have hlt' : l + 1 < t i := by exact_mod_cast hlt
    omega
  have hsep_ne : ∀ {i j : Fin N}, i < j →
      ∀ (m₁ : Fin (t i + 1)) (m₂ : Fin (t j + 1)), 1 ≤ m₁.val → P i m₁ ≠ P j m₂ := by
    intro i j hij m₁ m₂ hm₁ hEq
    have hle : i.succ ≤ j.castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact Fin.lt_def.mp hij
    have hmem_succ : P j m₂ ∈ C i.succ := chain_antitone hsub hle (hP_mem j m₂)
    have hSubEq : P_ind i m₁ = ⟨P j m₂, hsub i hmem_succ⟩ := Subtype.ext hEq
    have hd1 : (G.induce (C i.castSucc)).edist ⟨v i, hv i⟩ (P_ind i m₁) = (t i - m₁.val : ℕ) :=
      hPdist i m₁
    have hd2 : (G.induce (C i.castSucc)).edist ⟨v i, hv i⟩ ⟨P j m₂, hsub i hmem_succ⟩ = t i :=
      hedist i (P j m₂) hmem_succ
    rw [hSubEq, hd2] at hd1
    have hnat : t i = t i - m₁.val := by exact_mod_cast hd1
    omega
  have hsep_not_adj : ∀ {i j : Fin N}, i < j →
      ∀ (m₁ : Fin (t i + 1)) (m₂ : Fin (t j + 1)), 2 ≤ m₁.val → ¬ G.Adj (P i m₁) (P j m₂) := by
    intro i j hij m₁ m₂ hm₁ hadj
    have hle : i.succ ≤ j.castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact Fin.lt_def.mp hij
    have hmem_succ : P j m₂ ∈ C i.succ := chain_antitone hsub hle (hP_mem j m₂)
    have hadj_ind : (G.induce (C i.castSucc)).Adj (P_ind i m₁) ⟨P j m₂, hsub i hmem_succ⟩ :=
      hadj
    have htri : (t i : ℕ∞) ≤ ((t i - m₁.val : ℕ) : ℕ∞) + 1 := by
      calc
        (t i : ℕ∞) = (G.induce (C i.castSucc)).edist ⟨v i, hv i⟩ ⟨P j m₂, hsub i hmem_succ⟩ :=
          (hedist i (P j m₂) hmem_succ).symm
        _ ≤ (G.induce (C i.castSucc)).edist ⟨v i, hv i⟩ (P_ind i m₁) +
            (G.induce (C i.castSucc)).edist (P_ind i m₁) ⟨P j m₂, hsub i hmem_succ⟩ :=
          (G.induce (C i.castSucc)).edist_triangle
        _ ≤ ((t i - m₁.val : ℕ) : ℕ∞) + 1 :=
          add_le_add (le_of_eq (hPdist i m₁)) (edist_adj_le_one hadj_ind)
    have hnat : t i ≤ (t i - m₁.val) + 1 := by exact_mod_cast htri
    omega
  let idx1 : ∀ i : Fin N, Fin (t i + 1) := fun i ↦ ⟨1, by have := ht_ge i; omega⟩
  let χ : Fin N → Fin N → Fin 3 := fun i j ↦
    if ∀ m : Fin l, ¬ G.Adj (P i (idx1 i)) (P j ⟨m.val + 1, by have := ht_ge j; omega⟩) then 0
    else if G.Adj (P i (idx1 i)) (P j (idx1 j)) then 1
    else 2
  rcases ramsey3_fin hd (Nat.succ_le_succ (Nat.zero_le c)) (Nat.succ_le_succ (Nat.zero_le d)) χ
    with ⟨e, he0⟩ | ⟨e, he1⟩ | ⟨e, he2⟩
  · -- Color 0: legs starting at index 1 of `P (e k)` with center `r`.
    let L : Fin d → _root_.SimpleGraph.pathGraph l ↪g G :=
      fun k ↦ slicePath (P (e k)) 1 l (by have := ht_ge (e k); omega)
    refine ⟨r, L, ?_, ?_, ?_⟩
    · intro k j hEq
      have h0 : P (e k) ⟨1 + j.val, by have := ht_ge (e k); omega⟩ = P (e k) 0 :=
        hEq.trans (hP_zero (e k)).symm
      have := congrArg Fin.val ((P (e k)).injective h0)
      simp at this
    · intro k j
      change G.Adj r (P (e k) ⟨1 + j.val, _⟩) ↔ j.val = 0
      rw [← hP_zero (e k), (P (e k)).map_rel_iff, pathGraph_adj]
      simp only [Fin.val_zero]
      omega
    · intro k₁ k₂ hne j₁ j₂
      have hsymm : ∀ {a b : Fin d}, a < b → ∀ (s₁ s₂ : Fin l),
          L a s₁ ≠ L b s₂ ∧ ¬ G.Adj (L a s₁) (L b s₂) := by
        intro a b hab s₁ s₂
        have he_lt : e a < e b := e.strictMono hab
        have hlt_a : 1 + s₁.val < t (e a) + 1 := by have := ht_ge (e a); omega
        have hlt_b : 1 + s₂.val < t (e b) + 1 := by have := ht_ge (e b); omega
        refine ⟨hsep_ne he_lt ⟨1 + s₁.val, hlt_a⟩ ⟨1 + s₂.val, hlt_b⟩ (by simp), ?_⟩
        by_cases hs₁ : s₁.val = 0
        · have hχ0 : χ (e a) (e b) = 0 := he0 a b hab
          have hcond : ∀ m : Fin l, ¬ G.Adj (P (e a) (idx1 (e a)))
              (P (e b) ⟨m.val + 1, by have := ht_ge (e b); omega⟩) := by
            by_contra hnot
            simp only [χ, hnot, ↓reduceIte] at hχ0
            split_ifs at hχ0 <;> simp at hχ0
          have h1 : (⟨1 + s₁.val, hlt_a⟩ : Fin (t (e a) + 1)) = idx1 (e a) :=
            Fin.ext (by simp [idx1, hs₁])
          have h2 : (⟨1 + s₂.val, hlt_b⟩ : Fin (t (e b) + 1)) =
              ⟨s₂.val + 1, by have := ht_ge (e b); omega⟩ := Fin.ext (by simp; omega)
          change ¬ G.Adj (P (e a) ⟨1 + s₁.val, hlt_a⟩) (P (e b) ⟨1 + s₂.val, hlt_b⟩)
          rw [h1, h2]
          exact hcond s₂
        · exact hsep_not_adj he_lt ⟨1 + s₁.val, hlt_a⟩ ⟨1 + s₂.val, hlt_b⟩
            (by change 2 ≤ 1 + s₁.val; omega)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hsymm hlt j₁ j₂
      · obtain ⟨hne', hnadj'⟩ := hsymm hgt j₂ j₁
        exact ⟨hne'.symm, fun h ↦ hnadj' h.symm⟩
  · -- Color 1: `(c + 1)`-clique inside `G.neighborSet r`, contradicting `hc r`.
    obtain ⟨col⟩ := hc r
    have hmem_nbr : ∀ k : Fin (c + 1), P (e k) (idx1 (e k)) ∈ G.neighborSet r := by
      intro k
      change G.Adj r (P (e k) (idx1 (e k)))
      rw [← hP_zero (e k), (P (e k)).map_rel_iff, pathGraph_adj]
      simp [idx1]
    let f : Fin (c + 1) → Fin c := fun k ↦ col ⟨P (e k) (idx1 (e k)), hmem_nbr k⟩
    have hcard : Fintype.card (Fin c) < Fintype.card (Fin (c + 1)) := by simp
    obtain ⟨k₁, k₂, hne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hadj_color1 : ∀ {a b : Fin (c + 1)}, a < b →
        G.Adj (P (e a) (idx1 (e a))) (P (e b) (idx1 (e b))) := by
      intro a b hab
      have hχ1 : χ (e a) (e b) = 1 := he1 a b hab
      by_contra hnot
      simp only [χ, hnot, ↓reduceIte] at hχ1
      split_ifs at hχ1 <;> simp at hχ1
    have hadj : G.Adj (P (e k₁) (idx1 (e k₁))) (P (e k₂) (idx1 (e k₂))) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hadj_color1 hlt
      · exact (hadj_color1 hgt).symm
    exact absurd hf_eq (col.valid hadj)
  · -- Color 2: center `P (e 0) 1`, legs starting at last neighbor on `P (e (k + 1))`.
    let i₀ : Fin N := e 0
    let x₀ : V := P i₀ (idx1 i₀)
    let j : Fin d → Fin N := fun k ↦ e k.succ
    have hj_gt : ∀ k : Fin d, i₀ < j k := fun k ↦ e.strictMono (Fin.succ_pos k)
    let S : ∀ k : Fin d, Finset (Fin (t (j k) + 1)) := fun k ↦
      Finset.univ.filter (fun m ↦ 1 ≤ m.val ∧ G.Adj x₀ (P (j k) m))
    have hS_ex : ∀ k : Fin d, ∃ m ∈ S k, 2 ≤ m.val := by
      intro k
      have hχ2 : χ i₀ (j k) = 2 := he2 0 k.succ (Fin.succ_pos k)
      have hnot0 : ¬ ∀ m : Fin l,
          ¬ G.Adj x₀ (P (j k) ⟨m.val + 1, by have := ht_ge (j k); omega⟩) := by
        intro h0
        simp only [χ, x₀, h0] at hχ2
        simp at hχ2
      have hnot1 : ¬ G.Adj x₀ (P (j k) (idx1 (j k))) := by
        intro h1
        simp only [χ, x₀, hnot0, h1, ↓reduceIte] at hχ2
        simp at hχ2
      push Not at hnot0
      obtain ⟨m, hm_adj⟩ := hnot0
      have hm_pos : 1 ≤ m.val := by
        by_contra h0
        have hm0 : m.val = 0 := by omega
        have heq : (⟨m.val + 1, by have := ht_ge (j k); omega⟩ : Fin (t (j k) + 1)) =
            idx1 (j k) := Fin.ext (by simp [idx1, hm0])
        rw [heq] at hm_adj
        exact hnot1 hm_adj
      refine ⟨⟨m.val + 1, by have := ht_ge (j k); omega⟩, ?_, by simp; omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hm_adj⟩
    have hS_ne : ∀ k : Fin d, (S k).Nonempty := fun k ↦ by
      obtain ⟨m, hm, -⟩ := hS_ex k
      exact ⟨m, hm⟩
    let p : ∀ k : Fin d, Fin (t (j k) + 1) := fun k ↦ (S k).max' (hS_ne k)
    have hp_mem : ∀ k : Fin d, p k ∈ S k := fun k ↦ Finset.max'_mem (S k) (hS_ne k)
    have hp_adj : ∀ k : Fin d, G.Adj x₀ (P (j k) (p k)) :=
      fun k ↦ (Finset.mem_filter.mp (hp_mem k)).2.2
    have hp_ge2 : ∀ k : Fin d, 2 ≤ (p k).val := fun k ↦ by
      obtain ⟨m, hm, hm2⟩ := hS_ex k
      exact le_trans hm2 (Fin.le_iff_val_le_val.mp (Finset.le_max' (S k) m hm))
    have hp_max : ∀ (k : Fin d) (q : Fin (t (j k) + 1)),
        (p k).val < q.val → ¬ G.Adj x₀ (P (j k) q) := by
      intro k q hlt hadj
      have hqS : q ∈ S k := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by have := hp_ge2 k; omega, hadj⟩
      have hle : q.val ≤ (p k).val := Fin.le_iff_val_le_val.mp (Finset.le_max' (S k) q hqS)
      omega
    have hp_len : ∀ k : Fin d, (p k).val + l ≤ t (j k) + 1 := by
      intro k
      have hr_x₀ : G.Adj r x₀ := by
        change G.Adj r (P i₀ (idx1 i₀))
        rw [← hP_zero i₀, (P i₀).map_rel_iff, pathGraph_adj]
        simp [idx1]
      have hd_rp : G.edist r (P (j k) (p k)) ≤ (2 : ℕ∞) := by
        calc
          G.edist r (P (j k) (p k)) ≤ G.edist r x₀ + G.edist x₀ (P (j k) (p k)) :=
            G.edist_triangle
          _ ≤ 1 + 1 := add_le_add (edist_adj_le_one hr_x₀) (edist_adj_le_one (hp_adj k))
          _ = (2 : ℕ∞) := by norm_cast
      have hd_pv : G.edist (P (j k) (p k)) (v (j k)) ≤ ((t (j k) - (p k).val : ℕ) : ℕ∞) := by
        rw [G.edist_comm]
        calc
          G.edist (v (j k)) (P (j k) (p k)) ≤
              (G.induce (C (j k).castSucc)).edist ⟨v (j k), hv (j k)⟩ (P_ind (j k) (p k)) :=
            hom_edist_le (Embedding.induce (C (j k).castSucc)).toHom ⟨v (j k), hv (j k)⟩
              (P_ind (j k) (p k))
          _ = ((t (j k) - (p k).val : ℕ) : ℕ∞) := hPdist (j k) (p k)
      have hfar_k : ((l + 1 : ℕ) : ℕ∞) < G.edist (v (j k)) r := hfar (j k) r (hr_succ (j k))
      rw [G.edist_comm] at hfar_k
      have htri : G.edist r (v (j k)) ≤ ((2 + (t (j k) - (p k).val) : ℕ) : ℕ∞) := by
        calc
          G.edist r (v (j k)) ≤ G.edist r (P (j k) (p k)) + G.edist (P (j k) (p k)) (v (j k)) :=
            G.edist_triangle
          _ ≤ (2 : ℕ∞) + ((t (j k) - (p k).val : ℕ) : ℕ∞) := add_le_add hd_rp hd_pv
          _ = ((2 + (t (j k) - (p k).val) : ℕ) : ℕ∞) := by norm_cast
      have hlt : ((l + 1 : ℕ) : ℕ∞) < ((2 + (t (j k) - (p k).val) : ℕ) : ℕ∞) :=
        lt_of_lt_of_le hfar_k htri
      have hlt' : l + 1 < 2 + (t (j k) - (p k).val) := by exact_mod_cast hlt
      have hp_le : (p k).val ≤ t (j k) := Nat.lt_succ_iff.mp (p k).isLt
      omega
    let L : Fin d → _root_.SimpleGraph.pathGraph l ↪g G :=
      fun k ↦ slicePath (P (j k)) (p k).val l (hp_len k)
    refine ⟨x₀, L, ?_, ?_, ?_⟩
    · intro k s
      exact (hsep_ne (hj_gt k) (idx1 i₀) ⟨(p k).val + s.val, _⟩ (by simp [idx1])).symm
    · intro k s
      change G.Adj x₀ (P (j k) ⟨(p k).val + s.val, _⟩) ↔ s.val = 0
      constructor
      · intro hadj
        by_contra hs0
        exact hp_max k ⟨(p k).val + s.val, _⟩ (by simp; omega) hadj
      · intro hs0
        have hEq : (⟨(p k).val + s.val, by have := hp_len k; omega⟩ : Fin (t (j k) + 1)) = p k :=
          Fin.ext (by simp [hs0])
        rw [hEq]
        exact hp_adj k
    · intro k₁ k₂ hne s₁ s₂
      have hsymm : ∀ {a b : Fin d}, a < b → ∀ (q₁ q₂ : Fin l),
          L a q₁ ≠ L b q₂ ∧ ¬ G.Adj (L a q₁) (L b q₂) := by
        intro a b hab q₁ q₂
        have hj_lt : j a < j b := e.strictMono (Fin.succ_lt_succ_iff.mpr hab)
        have hlt_a : (p a).val + q₁.val < t (j a) + 1 := by have := hp_len a; omega
        have hlt_b : (p b).val + q₂.val < t (j b) + 1 := by have := hp_len b; omega
        have hge2 : 2 ≤ (p a).val + q₁.val := by have := hp_ge2 a; omega
        exact ⟨hsep_ne hj_lt ⟨(p a).val + q₁.val, hlt_a⟩ ⟨(p b).val + q₂.val, hlt_b⟩
            (by change 1 ≤ (p a).val + q₁.val; omega),
          hsep_not_adj hj_lt ⟨(p a).val + q₁.val, hlt_a⟩ ⟨(p b).val + q₂.val, hlt_b⟩ hge2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hsymm hlt s₁ s₂
      · obtain ⟨hne', hnadj'⟩ := hsymm hgt s₂ s₁
        exact ⟨hne'.symm, fun h ↦ hnadj' h.symm⟩

end SubdividedStarLeveling

end PaperLib.SimpleGraph
