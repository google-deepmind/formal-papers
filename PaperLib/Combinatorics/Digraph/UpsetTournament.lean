module

public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Combinatorics.Digraph.RobustCriteria
public import PaperLib.Combinatorics.Digraph.TriangleSupersaturation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upset Tournaments and Moon's Strong Subtournament Deletion Lemma

This module formalizes path reversal (`Digraph.reversePath`), upset tournaments
(`Digraph.IsUpsetTournament`), their converse and isomorphism invariance, their score sequence
`(1, 1, 2, ..., n - 2, n - 2)`, their cyclic-triangle count `|V| - 2`, strong connectivity,
proper-subset outdegree sum lower bounds, Moon's strong subtournament vertex-deletion lemma, and a
finite non-vacuity witness on `Fin 3`.

## References

* Matt Burnham, *Structure of singular and nonsingular tournament matrices*, arXiv:2210.12371
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace Digraph

/-! ### Section 1: Path Reversal and Upset Tournaments -/

/-- Reverses the directions of all consecutive arcs along a list `P` in a digraph `D`. -/
def reversePath {V : Type*} (D : Digraph V) (P : List V) : Digraph V :=
  (P.zip P.tail).foldl (fun G e ↦ G.reverseArc e.1 e.2) D

/-- Definitional unfolding of `Digraph.reversePath`. -/
theorem reversePath_def {V : Type*} (D : Digraph V) (P : List V) :
    D.reversePath P = (P.zip P.tail).foldl (fun G e ↦ G.reverseArc e.1 e.2) D := by rfl

/-- Reversing arcs along a list `P` preserves the tournament property. -/
theorem IsTournament.reversePath {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    (P : List V) : (D.reversePath P).IsTournament := by
  rw [reversePath_def]
  suffices h : ∀ (es : List (V × V)) (G : Digraph V), G.IsTournament →
      (es.foldl (fun H e ↦ H.reverseArc e.1 e.2) G).IsTournament from h _ D hD
  intro es; induction es with
  | nil => exact fun _ hG ↦ hG
  | cons e es ih => exact fun _ hG ↦ ih _ (isOrientationOf_reverseArc_iff.mpr hG)

private lemma foldl_reverseArc_adj {V : Type*} (u v : V) :
    ∀ (es : List (V × V)) (G : Digraph V), G.IsLoopless →
      (∀ i j (hi : i < es.length) (hj : j < es.length), i ≠ j →
        ¬ ((es[i].1 = es[j].1 ∧ es[i].2 = es[j].2) ∨
          (es[i].1 = es[j].2 ∧ es[i].2 = es[j].1))) →
      ((es.foldl (fun H e ↦ H.reverseArc e.1 e.2) G).Adj u v ↔
        ((∃ p ∈ es, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) ∧ G.Adj v u) ∨
          (¬ (∃ p ∈ es, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) ∧ G.Adj u v))
  | [], G, _, _ => by simp
  | (a, b) :: es, G, hG, hunq => by
    simp only [List.foldl_cons]
    have hnot : ¬ ((∃ p ∈ es, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) ∧
        ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) := by
      rintro ⟨⟨⟨c, d⟩, hp, hpuv⟩, heuv⟩; obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hp
      have h0j := hunq 0 (j + 1) (by simp) (by simp; omega) (by omega)
      rw [List.getElem_cons_zero, List.getElem_cons_succ, hjp] at h0j
      rcases heuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp at h0j
    rw [foldl_reverseArc_adj u v es (G.reverseArc a b) (hG.reverseArc a b)
      (fun i j hi hj hij ↦ hunq (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega))]
    simp only [List.mem_cons, exists_eq_or_imp, reverseArc_adj]
    by_cases h1 : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := h1
      simp [show ¬ ∃ p ∈ es, (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a) from
        fun h ↦ hnot ⟨h, .inl ⟨rfl, rfl⟩⟩]
    · by_cases h2 : a = v ∧ b = u
      · obtain ⟨rfl, rfl⟩ := h2
        simp [show ¬ ∃ p ∈ es, (p.1 = b ∧ p.2 = a) ∨ (p.1 = a ∧ p.2 = b) from
          fun h ↦ hnot ⟨h, .inr ⟨rfl, rfl⟩⟩]
      · have h3 : ¬ (u = a ∧ v = b ∨ u = b ∧ v = a) := by tauto
        have h4 : ¬ (v = a ∧ u = b ∨ v = b ∧ u = a) := by tauto
        simp [h1, h2, h3, h4]

/-- Characterizes adjacency in `D.reversePath P` along any directed path `P` in a tournament `D`. -/
theorem IsTournament.reversePath_adj_iff_of_isDirectedPath {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {P : List V} (hP : D.IsDirectedPath P) (u v : V) :
    (D.reversePath P).Adj u v ↔
      ((∃ p ∈ P.zip P.tail, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) ∧ D.Adj v u) ∨
        (¬ (∃ p ∈ P.zip P.tail, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) ∧ D.Adj u v) := by
  classical
  rw [reversePath_def]
  refine foldl_reverseArc_adj u v (P.zip P.tail) D hD.isLoopless fun i j hi hj hij hpair ↦ ?_
  rw [List.length_zip, List.length_tail] at hi hj
  have hgi : (P.zip P.tail)[i] = (P[i], P[i + 1]) := by simp [List.getElem_zip, List.getElem_tail]
  have hgj : (P.zip P.tail)[j] = (P[j], P[j + 1]) := by simp [List.getElem_zip, List.getElem_tail]
  rw [hgi, hgj] at hpair; rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hij ((List.Nodup.getElem_inj_iff hP.nodup).mp h1)
  · have hpi1 := (List.Nodup.getElem_inj_iff hP.nodup).mp h1
    have hpj1 := (List.Nodup.getElem_inj_iff hP.nodup).mp h2; omega

/-- An *upset tournament* on `V` (`|V| ≥ 3`) is obtained by taking a transitive tournament `T` on
`V`, choosing a directed path `P` in `T` from the vertex `s` of outdegree `|V| - 1` to the vertex
`t` of outdegree `0`, and reversing all arcs along `P`. -/
def IsUpsetTournament {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  3 ≤ Fintype.card V ∧
    ∃ (T : Digraph V) (s t : V) (P : List V),
      T.IsTournament ∧ IsTrans V T.Adj ∧
      T.outDegree s = Fintype.card V - 1 ∧ T.outDegree t = 0 ∧
      T.IsDirectedPathFromTo P s t ∧ D = T.reversePath P

/-- Definitional unfolding of `Digraph.IsUpsetTournament`. -/
theorem isUpsetTournament_def {V : Type*} [Fintype V] (D : Digraph V) :
    D.IsUpsetTournament =
      (3 ≤ Fintype.card V ∧
        ∃ (T : Digraph V) (s t : V) (P : List V),
          T.IsTournament ∧ IsTrans V T.Adj ∧
          T.outDegree s = Fintype.card V - 1 ∧ T.outDegree t = 0 ∧
          T.IsDirectedPathFromTo P s t ∧ D = T.reversePath P) := by rfl

/-- Every upset tournament is a tournament. -/
theorem IsUpsetTournament.isTournament {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsUpsetTournament) : D.IsTournament := by
  obtain ⟨_, T, _, _, P, hT, _, _, _, _, rfl⟩ := h; exact hT.reversePath P

/-- Every upset tournament has at least `3` vertices. -/
theorem IsUpsetTournament.three_le_card {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsUpsetTournament) : 3 ≤ Fintype.card V := h.1

private lemma mem_zip_append_singleton {V : Type*} (a last : V) :
    ∀ {P : List V}, P ≠ [] → P.getLast? = some last →
      ∀ p : V × V, p ∈ (P ++ [a]).zip (P ++ [a]).tail ↔ p ∈ P.zip P.tail ∨ p = (last, a)
  | [], hne, _, _ => absurd rfl hne
  | [x], _, hlast, _ => by
    obtain rfl : x = last := Option.some.inj (by simpa using hlast); simp [or_comm]
  | x :: y :: rest, _, hlast, p => by
    have ih := mem_zip_append_singleton a last (List.cons_ne_nil y rest)
      (by simpa [List.getLast?_cons_cons] using hlast) p
    change p ∈ (x, y) :: ((y :: rest ++ [a]).zip (rest ++ [a])) ↔
      p ∈ (x, y) :: ((y :: rest).zip rest) ∨ p = (last, a)
    simp only [List.mem_cons]; exact (or_congr_right ih).trans or_assoc.symm

private lemma mem_zip_reverse_iff {V : Type*} :
    ∀ (P : List V) (p : V × V), p ∈ P.reverse.zip P.reverse.tail ↔ p.swap ∈ P.zip P.tail
  | [], _ | [_], _ => by simp
  | x :: y :: rest, p => by
    have ih := mem_zip_reverse_iff (y :: rest) p
    rw [show (x :: y :: rest).reverse.zip (x :: y :: rest).reverse.tail =
        ((y :: rest).reverse ++ [x]).zip ((y :: rest).reverse ++ [x]).tail by simp,
      mem_zip_append_singleton x y (by simp) (by simp) p, ih,
      show (x :: y :: rest).zip (x :: y :: rest).tail =
        (x, y) :: (y :: rest).zip (y :: rest).tail by simp, List.mem_cons]
    rcases p with ⟨a, b⟩; simp [Prod.swap, eq_comm, or_comm, and_comm]

/-- The converse `D.reverse` of a digraph `D` is an upset tournament if and only if `D` is an
upset tournament. -/
theorem isUpsetTournament_reverse_iff {V : Type*} [Fintype V] {D : Digraph V} :
    D.reverse.IsUpsetTournament ↔ D.IsUpsetTournament := by
  have hfwd : ∀ E : Digraph V, E.IsUpsetTournament → E.reverse.IsUpsetTournament := fun E hE ↦ by
    rw [isUpsetTournament_def] at hE ⊢
    obtain ⟨hcard, T, s, t, P, hT, htrans, hs, ht, hP, rfl⟩ := hE
    have hPrev : T.reverse.IsDirectedPath P.reverse := isDirectedPath_iff.mpr
      ⟨by simpa using hP.1.ne_nil, List.nodup_reverse.mpr hP.1.nodup,
        List.isChain_reverse.mpr hP.1.isChain⟩
    refine ⟨hcard, T.reverse, t, s, P.reverse, isTournament_reverse_iff.mpr hT,
      ⟨fun a b c hab hbc ↦ htrans.trans c b a hbc hab⟩,
      by have := hT.outDegree_add_inDegree t; rw [outDegree_reverse]; omega,
      by have := hT.outDegree_add_inDegree s; rw [outDegree_reverse]; omega,
      isDirectedPathFromTo_iff.mpr ⟨hPrev, by simpa [List.head?_reverse] using hP.2.2,
        by simpa [List.getLast?_reverse] using hP.2.1⟩, ?_⟩
    ext u v; rw [reverse_adj, hT.reversePath_adj_iff_of_isDirectedPath hP.1,
      (isTournament_reverse_iff.mpr hT).reversePath_adj_iff_of_isDirectedPath hPrev]
    have hex : (∃ p ∈ P.zip P.tail, (p.1 = v ∧ p.2 = u) ∨ (p.1 = u ∧ p.2 = v)) ↔
        (∃ p ∈ P.reverse.zip P.reverse.tail, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) :=
      ⟨fun ⟨p, hp, _⟩ ↦ ⟨p.swap, (mem_zip_reverse_iff P p.swap).mpr (by simpa using hp), by tauto⟩,
        fun ⟨p, hp, _⟩ ↦ ⟨p.swap, (mem_zip_reverse_iff P p).mp hp, by tauto⟩⟩
    simp only [reverse_adj, hex]
  exact ⟨fun h ↦ by simpa using hfwd D.reverse h, hfwd D⟩

private lemma foldl_reverseArc_mapEquiv {V W : Type*} (e : V ≃ W) :
    ∀ (es : List (V × V)) (G : Digraph V),
      (es.foldl (fun H p ↦ H.reverseArc p.1 p.2) G).mapEquiv e =
        (es.map (Prod.map e e)).foldl (fun H p ↦ H.reverseArc p.1 p.2) (G.mapEquiv e)
  | [], _ => rfl
  | p :: es, G => by
    simp only [List.foldl_cons, List.map_cons]
    rw [foldl_reverseArc_mapEquiv e es (G.reverseArc p.1 p.2)]
    congr 1; ext x y; simp only [mapEquiv_adj, reverseArc_adj, e.symm_apply_eq]; tauto

private lemma isUpsetTournament_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (hD : D.IsUpsetTournament) :
    E.IsUpsetTournament := by
  obtain ⟨hcard, T, s, t, P, hT, htrans, hs, ht, hP, rfl⟩ := hD
  refine ⟨by rwa [← Fintype.card_congr φ.toEquiv], T.mapEquiv φ.toEquiv, φ s, φ t, P.map φ,
    (T.isoMapEquiv φ.toEquiv).isTournament_iff.mp hT, ⟨fun u v w huv hvw ↦ by
      simp only [mapEquiv_adj] at huv hvw ⊢; exact htrans.trans _ _ _ huv hvw⟩,
    by simpa [isoMapEquiv_apply, hs, Fintype.card_congr φ.toEquiv] using
      (T.isoMapEquiv φ.toEquiv).outDegree_eq s,
    by simpa [isoMapEquiv_apply, ht] using (T.isoMapEquiv φ.toEquiv).outDegree_eq t, ?_, ?_⟩
  · rw [isDirectedPathFromTo_iff, isDirectedPath_iff] at hP ⊢
    refine ⟨⟨by simpa using hP.1.1, hP.1.2.1.map φ.toEquiv.injective,
      List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩,
      by rw [List.head?_map, hP.2.1]; rfl, by rw [List.getLast?_map, hP.2.2]; rfl⟩
    simp only [List.length_map] at hi; simp only [List.getElem_map, mapEquiv_adj]
    change T.Adj (φ.symm (φ P[i])) (φ.symm (φ P[i + 1]))
    rw [RelIso.symm_apply_apply, RelIso.symm_apply_apply]
    exact List.isChain_iff_getElem.mp hP.1.2.2 i hi
  · have hE : E = (T.reversePath P).mapEquiv φ.toEquiv := by
      ext u v; rw [mapEquiv_adj, ← φ.map_rel_iff]
      change E.Adj u v ↔ E.Adj (φ (φ.symm u)) (φ (φ.symm v))
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
    refine hE.trans (Eq.trans (foldl_reverseArc_mapEquiv φ.toEquiv (P.zip P.tail) T) ?_)
    conv_rhs => rw [reversePath_def, ← List.map_tail, List.zip_map]
    rfl

/-- Digraph isomorphisms preserve `Digraph.IsUpsetTournament`. -/
theorem Iso.isUpsetTournament_iff {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsUpsetTournament ↔ E.IsUpsetTournament :=
  ⟨isUpsetTournament_of_iso φ, isUpsetTournament_of_iso φ.symm⟩

/-! ### Section 2: Structural Properties of Upset Tournaments -/

private lemma reversePath_outDegree_aux {V : Type*} [Fintype V] :
    ∀ (P : List V) {D : Digraph V}, D.IsTournament → D.IsDirectedPath P →
      ∀ (s t : V), P.head? = some s → P.getLast? = some t → s ≠ t →
        (D.reversePath P).outDegree s + 1 = D.outDegree s ∧
        (D.reversePath P).outDegree t = D.outDegree t + 1 ∧
        (∀ v : V, v ≠ s → v ≠ t → (D.reversePath P).outDegree v = D.outDegree v)
  | [], _, _, hP, _, _, _, _, _ => absurd rfl hP.ne_nil
  | [a], _, _, _, _, _, hs, ht, hne =>
    absurd ((by simpa using hs : a = _).symm.trans (by simpa using ht : a = _)) hne
  | a :: b :: rest, D, hD, hP, s, t, hs, ht, hne => by
    obtain rfl : a = s := by simpa using hs
    have hD1 : (D.reverseArc a b).IsTournament := isOrientationOf_reverseArc_iff.mpr hD
    have hab : D.Adj a b := (List.isChain_cons_cons.mp hP.isChain).1
    have hba := hD.isOriented.not_adj_symm hab; have hanot := (List.nodup_cons.mp hP.nodup).1
    have hrp : D.reversePath (a :: b :: rest) = (D.reverseArc a b).reversePath (b :: rest) := rfl
    have hP1 : (D.reverseArc a b).IsDirectedPath (b :: rest) := isDirectedPath_iff.mpr
      ⟨List.cons_ne_nil b rest, (List.nodup_cons.mp hP.nodup).2,
        List.isChain_iff_getElem.mpr fun i hi ↦ (reverseArc_adj_of_ne
          (fun ⟨h, _⟩ ↦ hanot (h ▸ List.getElem_mem _))
          (fun ⟨_, h⟩ ↦ hanot (h ▸ List.getElem_mem _))).mpr
          (List.isChain_iff_getElem.mp (List.isChain_cons_cons.mp hP.isChain).2 i hi)⟩
    have hD1_o := fun v ↦ outDegree_reverseArc_of_ne (D := D) (u := a) (v := b) (w := v)
    cases rest with
    | nil =>
      obtain rfl : b = t := by simpa using ht
      rw [hrp, show (D.reverseArc a b).reversePath [b] = D.reverseArc a b by
        rw [reversePath_def]; simp]
      exact ⟨outDegree_reverseArc_left_add_one hab hba, outDegree_reverseArc_right hab hba, hD1_o⟩
    | cons c rest' =>
      have hl1 : (b :: c :: rest').getLast? = some t := by
        simpa [List.getLast?_cons_cons] using ht
      have hbt : b ≠ t := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hP.nodup).2).1
        (h ▸ List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hl1))
      obtain ⟨_, iht, iho⟩ := reversePath_outDegree_aux (b :: c :: rest') hD1 hP1 b t rfl hl1 hbt
      rw [hrp]; refine ⟨iho a (hD.isLoopless.ne_of_adj hab) hne ▸
          outDegree_reverseArc_left_add_one hab hba,
        iht.trans (congrArg (· + 1) (hD1_o t hne.symm hbt.symm)), fun v hva hvt ↦ ?_⟩
      by_cases hvb : v = b
      · subst hvb; have := outDegree_reverseArc_right hab hba; omega
      · rw [iho v hvb hvt, hD1_o v hva hvb]

private lemma ofLinearOrder_fin_outDegree {n : ℕ} (v : Fin n) :
    (ofLinearOrder (inferInstance : LinearOrder (Fin n))).outDegree v = n - 1 - v.val := by
  classical
  rw [outDegree_eq_card_filter, ← Fintype.card_fin (n - 1 - v.val)]
  symm; refine Finset.card_bij (fun (k : Fin _) _ ↦ (⟨v.val + 1 + k.val, by omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at *; omega)) fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofLinearOrder_adj, Fin.lt_def] at hj
  exact ⟨⟨j.val - v.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private lemma transitive_tournament_equiv_fin {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (htrans : IsTrans V T.Adj) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ u v : V, T.Adj u v ↔ e u < e v := by
  let l : LinearOrder V := hT.toLinearOrder htrans
  let e : V ≃o Fin (Fintype.card V) := (@Fintype.orderIsoFinOfCardEq V l _ _ rfl).symm
  exact ⟨e.toEquiv, fun u v ↦ by
    rw [← hT.toLinearOrder_lt htrans u v]
    exact (@OrderIso.lt_iff_lt V (Fin (Fintype.card V)) l.toPreorder inferInstance e u v).symm⟩

private lemma not_mem_zip_of_notMem {V : Type*} {P : List V} {u v : V} (h : u ∉ P ∨ v ∉ P) :
    ¬ ∃ p ∈ P.zip P.tail, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) := by
  rintro ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [h.elim (· (List.of_mem_zip hp).1) (· (List.mem_of_mem_tail (List.of_mem_zip hp).2)),
    h.elim (· (List.mem_of_mem_tail (List.of_mem_zip hp).2)) (· (List.of_mem_zip hp).1)]

/-- Every upset tournament on `n ≥ 3` vertices admits a vertex enumeration realizing the score
sequence `(1, 1, 2, 3, ..., n - 3, n - 2, n - 2)`. -/
theorem IsUpsetTournament.outDegree_score_seq {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsUpsetTournament) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i : Fin (Fintype.card V),
      D.outDegree (e i) =
        if i.val = 0 then 1
        else if i.val = Fintype.card V - 1 then Fintype.card V - 2 else i.val := by
  have h3 := h.three_le_card; rw [isUpsetTournament_def] at h
  obtain ⟨_, T, s, t, P, hT, htrans, hs, ht, hP, rfl⟩ := h
  obtain ⟨e, he⟩ := transitive_tournament_equiv_fin hT htrans
  have hTeq : T = (ofLinearOrder
      (inferInstance : LinearOrder (Fin (Fintype.card V)))).mapEquiv e.symm := by
    ext a b; simp [he a b]
  have hTout : ∀ v : V, T.outDegree v = Fintype.card V - 1 - (e v).val := fun v ↦ by
    simpa [isoMapEquiv_apply, ← hTeq, ofLinearOrder_fin_outDegree] using
      ((ofLinearOrder (inferInstance : LinearOrder (Fin (Fintype.card V)))).isoMapEquiv
        e.symm).outDegree_eq (e v)
  have hes : (e s).val = 0 := by have := hTout s; rw [hs] at this; omega
  have het : (e t).val = Fintype.card V - 1 := by have := hTout t; rw [ht] at this; omega
  obtain ⟨_, hDt, hDother⟩ :=
    reversePath_outDegree_aux P hT hP.1 s t hP.2.1 hP.2.2 fun h ↦ by subst h; omega
  let rev : Fin (Fintype.card V) ≃ Fin (Fintype.card V) :=
    ⟨fun i ↦ ⟨Fintype.card V - 1 - i.val, by omega⟩, fun i ↦ ⟨Fintype.card V - 1 - i.val, by omega⟩,
      fun i ↦ Fin.ext (by dsimp; omega), fun i ↦ Fin.ext (by dsimp; omega)⟩
  refine ⟨rev.trans e.symm, fun i ↦ ?_⟩
  change (T.reversePath P).outDegree (e.symm (rev i)) = _
  have hi2 := i.isLt; dsimp [rev]; split_ifs with h0 hl
  · rw [show e.symm ⟨Fintype.card V - 1 - i.val, _⟩ = t from
      e.injective (Fin.ext (by simp [h0, het])), hDt, ht]
  · rw [show e.symm ⟨Fintype.card V - 1 - i.val, _⟩ = s from
      e.injective (Fin.ext (by simp [hl, hes]))]; omega
  · have hT' := hTout (e.symm ⟨Fintype.card V - 1 - i.val, by omega⟩)
    rw [e.apply_symm_apply] at hT'
    rw [hDother _
      (fun h ↦ hl (by have := congrArg (fun z ↦ (e z).val) h; simp [hes] at this; omega))
      (fun h ↦ h0 (by have := congrArg (fun z ↦ (e z).val) h; simp [het] at this; omega)), hT']
    dsimp; omega

/-- The sorted outdegree sequence `D.sortedOutDegreeSeq` of an upset tournament of order `n ≥ 3`
equals `(1, 1, 2, 3, ..., n - 3, n - 2, n - 2)`. -/
theorem IsUpsetTournament.sortedOutDegreeSeq {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsUpsetTournament) (i : Fin (Fintype.card V)) :
    D.sortedOutDegreeSeq i =
      if i.val = 0 then 1
      else if i.val = Fintype.card V - 1 then Fintype.card V - 2 else i.val := by
  classical
  have hcard : 3 ≤ Fintype.card V := h.three_le_card
  obtain ⟨e, he⟩ := h.outDegree_score_seq
  let f : Fin (Fintype.card V) → ℕ := fun j ↦
    if j.val = 0 then 1 else if j.val = Fintype.card V - 1 then Fintype.card V - 2 else j.val
  have hf_mono : Monotone f := fun a b hab ↦ by
    change a.val ≤ b.val at hab; dsimp [f]; split_ifs <;> omega
  have hcnt : ∀ k : ℕ, #{v : V | D.outDegree v < k} = #{j : Fin (Fintype.card V) | f j < k} :=
    fun k ↦ Finset.card_equiv e.symm fun v ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hev := he (e.symm v); rw [Equiv.apply_symm_apply] at hev; rw [hev]
  refine le_antisymm ?_ ?_
  · rw [← Nat.lt_succ_iff, sortedOutDegreeSeq_lt_iff, hcnt,
      Tuple.lt_card_lt_iff_apply_lt_of_monotone hf_mono]; exact Nat.lt_succ_self _
  · rw [le_sortedOutDegreeSeq_iff, hcnt, ← not_lt,
      Tuple.lt_card_lt_iff_apply_lt_of_monotone hf_mono]; exact Nat.lt_irrefl _

private lemma sum_range_choose_two (m : ℕ) : ∑ i ∈ Finset.range m, i.choose 2 = m.choose 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- Every upset tournament `D` on `n ≥ 3` vertices has `D.cyclicTriangleCount = n - 2`. -/
theorem IsUpsetTournament.cyclicTriangleCount_eq {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsUpsetTournament) : D.cyclicTriangleCount = Fintype.card V - 2 := by
  have h3 : 3 ≤ Fintype.card V := h.three_le_card
  set n := Fintype.card V; obtain ⟨e, he⟩ := h.outDegree_score_seq
  rw [h.isTournament.cyclicTriangleCount_eq, ← e.sum_comp fun v ↦ (D.outDegree v).choose 2]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h3
  have hsum_val : ∑ i : Fin n, (D.outDegree (e i)).choose 2 =
      (m + 2).choose 3 + (m + 1).choose 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [he i],
      Fin.sum_univ_eq_sum_range (fun i ↦
        (if i = 0 then 1 else if i = n - 1 then n - 2 else i).choose 2) n,
      hm, show 3 + m - 1 = m + 2 by omega, show 3 + m - 2 = m + 1 by omega,
      show 3 + m = (m + 2) + 1 by omega, Finset.sum_range_succ]
    have hhead : ∑ i ∈ Finset.range (m + 2),
        (if i = 0 then 1 else if i = m + 2 then m + 1 else i).choose 2 =
        ∑ i ∈ Finset.range (m + 2), i.choose 2 := Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; by_cases hi0 : i = 0 <;> simp [hi0, show i ≠ m + 2 by omega]
    simp only [show m + 2 ≠ 0 by omega, ↓reduceIte, hhead, sum_range_choose_two]
  have hchoose : n.choose 3 = (m + 2).choose 3 + (m + 1).choose 2 + (m + 1) := by
    rw [hm, show 3 + m = (m + 2) + 1 by omega, Nat.choose_succ_succ (m + 2) 2,
      Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
    change m + 1 + (m + 1).choose 2 + (m + 2).choose 3 = _; omega
  rw [hsum_val, hchoose]; omega

private lemma reversePath_walk_down {V : Type*} {T : Digraph V} (hT : T.IsTournament)
    {P : List V} (hP : T.IsDirectedPath P) : ∀ d i (hi : i + d < P.length),
      Relation.ReflTransGen (T.reversePath P).Adj (P[i + d]'hi) (P[i]'(by omega))
  | 0, _, _ => .refl
  | d + 1, i, hi => .head ((hT.reversePath_adj_iff_of_isDirectedPath hP P[i + d + 1]
      P[i + d]).mpr (.inl ⟨⟨(P[i + d], P[i + d + 1]), List.mem_iff_getElem.mpr ⟨i + d,
        by rw [List.length_zip, List.length_tail]; omega,
        by simp [List.getElem_zip, List.getElem_tail]⟩, .inr ⟨rfl, rfl⟩⟩,
        List.isChain_iff_getElem.mp hP.isChain (i + d) hi⟩))
      (reversePath_walk_down hT hP d i (by omega))

/-- Every upset tournament is strongly connected. -/
theorem IsUpsetTournament.isStronglyConnected {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsUpsetTournament) : D.IsStronglyConnected := by
  classical
  obtain ⟨h3, T, s, t, P, hT, _, hs, ht, hP, rfl⟩ := h; let R := T.reversePath P
  have hst_ne : s ≠ t := fun hst ↦ by subst hst; omega
  have hs_adj : ∀ w : V, w ≠ s → T.Adj s w :=
    hT.inDegree_eq_zero_iff_forall_ne_adj.mp (by have := hT.outDegree_add_inDegree s; omega)
  have ht_adj : ∀ w : V, w ≠ t → T.Adj w t := fun w hw ↦
    (hT.adj_or_adj hw).resolve_right fun htw ↦ by have := T.outDegree_pos_of_adj htw; omega
  have hRadj : ∀ a b : V, T.Adj a b → a ∉ P ∨ b ∉ P → R.Adj a b := fun a b hab hnot ↦
    (hT.reversePath_adj_iff_of_isDirectedPath hP.1 a b).mpr (.inr ⟨not_mem_zip_of_notMem hnot, hab⟩)
  have hP0 : P[0]'(List.length_pos_iff.mpr hP.1.ne_nil) = s := by
    simpa [List.head_eq_getElem_zero] using
      Option.some.inj ((List.head?_eq_some_head hP.1.ne_nil).symm.trans hP.2.1)
  have hPlast :
      P[P.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hP.1.ne_nil) Nat.one_pos) = t := by
    simpa [List.getLast_eq_getElem] using
      Option.some.inj ((List.getLast?_eq_some_getLast hP.1.ne_nil).symm.trans hP.2.2)
  have hsP : s ∈ P := hP0 ▸ List.getElem_mem _; have htP : t ∈ P := hPlast ▸ List.getElem_mem _
  have hts : Relation.ReflTransGen R.Adj t s := by
    simpa [hP0, hPlast] using reversePath_walk_down hT hP.1 (P.length - 1) 0
      (by have := List.length_pos_iff.mpr hP.1.ne_nil; omega)
  have hP2le : 2 ≤ P.length := by
    by_contra! hlt
    have hlen1 : P.length = 1 := by have := List.length_pos_iff.mpr hP.1.ne_nil; omega
    have h01 : (0 : ℕ) = P.length - 1 := by omega
    exact hst_ne (hP0.symm.trans ((by simp only [h01] : P[0] = P[P.length - 1]).trans hPlast))
  have hst : Relation.ReflTransGen R.Adj s t := by
    by_cases h2 : P.length = 2
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        have := card_sdiff_of_subset (subset_univ P.toFinset)
        have : P.toFinset.card ≤ 2 := (List.toFinset_card_le P).trans h2.le
        rw [card_univ] at *; omega : 0 < (univ \ P.toFinset).card)
      have hwP : w ∉ P := by simpa using hw
      exact .head (hRadj s w (hs_adj w fun h ↦ hwP (h ▸ hsP)) (.inr hwP))
        (.single (hRadj w t (ht_adj w fun h ↦ hwP (h ▸ htP)) (.inl hwP)))
    · refine .single ((hT.reversePath_adj_iff_of_isDirectedPath hP.1 s t).mpr
        (.inr ⟨fun ⟨p, hp, hpeq⟩ ↦ ?_, hs_adj t hst_ne.symm⟩))
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
      rw [List.length_zip, List.length_tail] at hi
      have hg : (P[i]'(by omega), P[i + 1]'(by omega)) = p := by
        simpa [List.getElem_zip] using hget
      rcases hpeq with ⟨h1, h2'⟩ | ⟨h1, _⟩
      · have h1' := (List.Nodup.getElem_inj_iff hP.1.nodup).mp
          ((congrArg Prod.fst hg).trans (h1.trans hP0.symm))
        have h2'' := (List.Nodup.getElem_inj_iff hP.1.nodup).mp
          ((congrArg Prod.snd hg).trans (h2'.trans hPlast.symm)); omega
      · have h1' := (List.Nodup.getElem_inj_iff hP.1.nodup).mp
          ((congrArg Prod.fst hg).trans (h1.trans hPlast.symm)); omega
  have hP_reach : ∀ v ∈ P, Relation.ReflTransGen R.Adj t v ∧ Relation.ReflTransGen R.Adj v s :=
    fun v hv ↦ let ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hv; heq ▸
      ⟨by simpa [show i + (P.length - 1 - i) = P.length - 1 by omega, hPlast] using
          reversePath_walk_down hT hP.1 (P.length - 1 - i) i (by omega),
        by simpa [hP0] using reversePath_walk_down hT hP.1 i 0 (by omega)⟩
  exact fun u v ↦ (if hu : u ∈ P then (hP_reach u hu).2.trans hst
    else .single (hRadj u t (ht_adj u fun h ↦ hu (h ▸ htP)) (.inl hu))).trans
    (hts.trans (if hv : v ∈ P then hst.trans (hP_reach v hv).1
      else .single (hRadj s v (hs_adj v fun h ↦ hv (h ▸ hsP)) (.inr hv))))

/-- In an upset tournament `D`, every proper nonempty subset `S` of vertices has outdegree sum
at least `1 + S.card.choose 2`. -/
theorem IsUpsetTournament.sum_outDegree_ge {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsUpsetTournament) {S : Finset V} (hS1 : 1 ≤ S.card)
    (hSn : S.card ≤ Fintype.card V - 1) : 1 + S.card.choose 2 ≤ ∑ u ∈ S, D.outDegree u := by
  classical
  have hn3 := hD.three_le_card; set m := S.card; obtain ⟨e, he⟩ := hD.outDegree_score_seq
  let f : Fin (Fintype.card V) → ℕ := fun i ↦
    if i.val = 0 then 1 else if i.val = Fintype.card V - 1 then Fintype.card V - 2 else i.val
  have hf_mono : Monotone f := fun a b hab ↦ by
    change a.val ≤ b.val at hab; dsimp [f]; split_ifs <;> omega
  let S' := S.map e.symm.toEmbedding
  let g : Fin m ↪o Fin (Fintype.card V) := S'.orderEmbOfFin (by simp [S', m])
  have hid_le : ∀ j : Fin m, j.val ≤ (g j).val := by
    let rec go : ∀ k (hk : k < m), k ≤ (g ⟨k, hk⟩).val
      | 0, _ => Nat.zero_le _
      | k + 1, hk => Nat.succ_le_of_lt
          (lt_of_le_of_lt (go k (by omega)) (g.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self k))))
    exact fun j ↦ go j.val j.isLt
  have hsum_ge : ∑ j : Fin m, f ⟨j.val, by omega⟩ ≤ ∑ u ∈ S, D.outDegree u := by
    rw [show ∑ u ∈ S, D.outDegree u = ∑ i ∈ S', f i from by
      rw [sum_map]; exact sum_congr rfl fun u _ ↦ by simpa using he (e.symm u)]
    rw [show S' = univ.map g.toEmbedding from by
      ext i; simp only [mem_map, mem_univ, true_and]
      exact ⟨fun hi ↦ Set.mem_range.mp ((range_orderEmbOfFin S' _).symm ▸ mem_coe.mpr hi),
        fun ⟨k, hk⟩ ↦ hk ▸ orderEmbOfFin_mem S' _ k⟩, sum_map]
    exact sum_le_sum fun j _ ↦ hf_mono (Fin.le_iff_val_le_val.mpr (hid_le j))
  have hsum_val : ∑ j : Fin m, f ⟨j.val, by omega⟩ = 1 + m.choose 2 := by
    have hpt : ∀ j : Fin m, f ⟨j.val, by omega⟩ = if j.val = 0 then 1 else j.val := fun j ↦ by
      dsimp [f]; by_cases hj0 : j.val = 0 <;> simp [hj0, show j.val ≠ Fintype.card V - 1 by omega]
    simp_rw [hpt, Fin.sum_univ_eq_sum_range (fun j ↦ if j = 0 then 1 else j)]
    obtain ⟨k, hm_eq⟩ := Nat.exists_eq_add_of_le hS1
    have h1 : ∀ k : ℕ, 1 + ∑ j ∈ range (k + 1), j = ∑ j ∈ range (k + 1), if j = 0 then 1 else j :=
      fun k ↦ by induction k with | zero => simp | succ k ih =>
        rw [Nat.add_right_comm, sum_range_succ, sum_range_succ (fun j ↦ if j = 0 then 1 else j),
          ← add_assoc, ih]; simp
    rw [hm_eq, add_comm 1 k, ← h1 k, Nat.choose_two_right, sum_range_id]
  omega

/-! ### Section 3: Moon's Strong Subtournament Vertex-Deletion Lemma -/

private lemma isStronglyConnected_induce_three_cycle {V : Type*} {D : Digraph V} {C : Set V}
    (hC : D.IsCyclicTriangle C) : (D.induce C).IsStronglyConnected := by
  obtain ⟨u, v, w, _, _, _, rfl, huv, hvw, hwu⟩ := isCyclicTriangle_iff.mp hC
  have e1 : (D.induce {u, v, w}).Adj ⟨u, by simp⟩ ⟨v, by simp⟩ := induce_adj.mpr huv
  have e2 : (D.induce {u, v, w}).Adj ⟨v, by simp⟩ ⟨w, by simp⟩ := induce_adj.mpr hvw
  have e3 : (D.induce {u, v, w}).Adj ⟨w, by simp⟩ ⟨u, by simp⟩ := induce_adj.mpr hwu
  rintro ⟨a, ha⟩ ⟨b, hb⟩; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  exacts [.refl, .single e1, .head e1 (.single e2), .head e2 (.single e3), .refl, .single e2,
    .single e3, .head e3 (.single e1), .refl]

/-- **Moon's strong subtournament deletion lemma**: every strongly connected tournament on
`n ≥ 4` vertices contains a vertex `x` whose deletion leaves a strongly connected subtournament.
-/
theorem IsTournament.exists_vertex_delete_isStronglyConnected {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hstrong : D.IsStronglyConnected)
    (hcard : 4 ≤ Fintype.card V) :
    ∃ x : V, (D.induce {w : V | w ≠ x}).IsStronglyConnected := by
  classical
  have hnot_trans : ¬ IsTrans V D.Adj := fun htrans ↦ by
    obtain ⟨v₀, hv₀⟩ := @IsAcyclic.exists_isSink V _
      (Fintype.card_pos_iff.mp (by omega)) D (hD.isTrans_iff_isAcyclic.mp htrans)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [card_erase_of_mem (mem_univ v₀), card_univ]; omega : 0 < (univ.erase v₀).card)
    induction hstrong v₀ w using Relation.ReflTransGen.head_induction_on with
    | refl => exact (mem_erase.mp hw).1 rfl | @head _ b hab _ _ => exact hv₀ b hab
  obtain ⟨C₀, hC₀⟩ := Classical.byContradiction fun hno ↦
    hnot_trans (hD.isTrans_iff_not_exists_isCyclicTriangle.mpr hno)
  let S₀ := hC₀.finite.toFinset
  have hS₀_card : S₀.card = 3 := by
    rw [← Set.ncard_coe_finset, hC₀.finite.coe_toFinset, hC₀.ncard_eq_three]
  let P := univ.filter fun S : Finset V ↦
    S ≠ univ ∧ 3 ≤ S.card ∧ (D.induce (S : Set V)).IsStronglyConnected
  obtain ⟨S, hSP, hSmax⟩ := exists_max_image P card ⟨S₀, mem_filter.mpr ⟨mem_univ _,
    fun h ↦ by have := congrArg card h; rw [card_univ] at this; omega, by omega,
    hC₀.finite.coe_toFinset.symm ▸ isStronglyConnected_induce_three_cycle hC₀⟩⟩
  obtain ⟨_, hSne, hS3, hSsc⟩ := mem_filter.mp hSP
  have hcompl_pos : 0 < (univ \ S).card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ]
    have := lt_of_le_of_ne (card_le_univ S) fun h ↦ hSne (eq_univ_of_card S h); omega
  by_cases hcompl1 : (univ \ S).card = 1
  · obtain ⟨x, hx⟩ := card_eq_one.mp hcompl1
    refine ⟨x, (?_ : (S : Set V) = {w : V | w ≠ x}) ▸ hSsc⟩
    ext w; have hw : w ∉ S ↔ w = x := by simpa [mem_sdiff] using congrArg (w ∈ ·) hx
    exact ⟨fun hwS hwx ↦ hw.mpr hwx hwS, fun hwx ↦ not_not.mp fun hwS ↦ hwx (hw.mp hwS)⟩
  · by_cases hmixed : ∃ w ∉ S, (∃ u ∈ S, D.Adj w u) ∧ (∃ v ∈ S, D.Adj v w)
    · obtain ⟨w, hwS, ⟨u, huS, hwu⟩, ⟨v, hvS, hvw⟩⟩ := hmixed; let T := insert w S
      have hT_ne : T ≠ univ := fun hT ↦ by
        have := (Finset.card_le_card (s := univ \ S) (t := {w}) fun z hz ↦
          (mem_insert.mp (show z ∈ T from hT ▸ mem_univ z)).elim mem_singleton.mpr
            fun hzS ↦ absurd hzS (mem_sdiff.mp hz).2).trans (card_singleton w).le; omega
      have liftS : ∀ x y : (S : Set V), Relation.ReflTransGen (D.induce (T : Set V)).Adj
          ⟨x.val, mem_coe.mpr (mem_insert_of_mem x.property)⟩
          ⟨y.val, mem_coe.mpr (mem_insert_of_mem y.property)⟩ := fun x y ↦ by
        have h := hSsc x y; clear hwS hwu hvw hT_ne; induction h with
        | refl => exact .refl
        | @tail _ _ _ hab ih => exact ih.tail (induce_adj.mpr
            ((induce_adj (D := D) (S := (S : Set V))).mp hab))
      have hT_sc : (D.induce (T : Set V)).IsStronglyConnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rcases mem_insert.mp (mem_coe.mp ha) with hwa | haS <;>
          rcases mem_insert.mp (mem_coe.mp hb) with hwb | hbS
        exacts [(Subtype.ext (hwa.trans hwb.symm) : (⟨a, ha⟩ : T) = ⟨b, hb⟩) ▸ .refl,
          (Subtype.ext hwa : (⟨a, ha⟩ : T) = ⟨w, by simp [T]⟩) ▸
            .head (induce_adj.mpr hwu) (liftS ⟨u, huS⟩ ⟨b, hbS⟩),
          (Subtype.ext hwb : (⟨b, hb⟩ : T) = ⟨w, by simp [T]⟩) ▸
            (liftS ⟨a, haS⟩ ⟨v, hvS⟩).tail (induce_adj.mpr hvw), liftS ⟨a, haS⟩ ⟨b, hbS⟩]
      have := hSmax T (mem_filter.mpr
        ⟨mem_univ _, hT_ne, by rw [card_insert_of_notMem hwS]; omega, hT_sc⟩)
      rw [card_insert_of_notMem hwS] at this; omega
    · have hdich : ∀ w ∉ S, (∀ u ∈ S, D.Adj w u) ∨ (∀ u ∈ S, D.Adj u w) := fun w hwS ↦
        if hex1 : ∃ u ∈ S, D.Adj u w then .inr fun u' hu'S ↦
          (hD.adj_or_adj (fun h ↦ hwS (h ▸ hu'S) : u' ≠ w)).resolve_right
            fun hwu' ↦ hmixed ⟨w, hwS, ⟨u', hu'S, hwu'⟩, hex1⟩
        else .inl fun u huS ↦
          (hD.adj_iff_not_adj (fun h ↦ hwS (h ▸ huS) : w ≠ u)).mpr fun huw ↦ hex1 ⟨u, huS, huw⟩
      let A : Set V := {w | w ∉ S ∧ ∀ u ∈ S, D.Adj w u}
      let B : Set V := {w | w ∉ S ∧ ∀ u ∈ S, D.Adj u w}
      have hSne' : (S : Set V).Nonempty := coe_nonempty.mpr (Finset.card_pos.mp (by omega))
      obtain ⟨a₀, ha₀S, u₂, hu₂, ha₀u₂⟩ := hstrong.exists_adj_mem_notMem
        (Set.nonempty_compl.mpr fun h ↦ hSne (eq_univ_iff_forall.mpr fun z ↦ by
          change z ∈ (S : Set V); rw [h]; exact Set.mem_univ z))
        fun h ↦ let ⟨u, hu⟩ := hSne'; (h ▸ Set.mem_univ u : u ∈ (S : Set V)ᶜ) hu
      have ha₀A : a₀ ∈ A := ⟨ha₀S, (hdich a₀ ha₀S).resolve_right fun h ↦
        hD.isOriented.not_adj_symm ha₀u₂ (h u₂ (Classical.not_not.mp hu₂))⟩
      obtain ⟨b, hbSB, a, haSB, hba⟩ := hstrong.exists_adj_mem_notMem
        (hSne'.mono Set.subset_union_left) fun h ↦
          (h ▸ Set.mem_univ a₀ : a₀ ∈ (S : Set V) ∪ B).elim ha₀A.1 fun ha₀B ↦
            let ⟨u, huS⟩ := hSne'; hD.isOriented.not_adj_symm (ha₀A.2 u huS) (ha₀B.2 u huS)
      have haS : a ∉ S := fun ha ↦ haSB (.inl ha)
      have haA : a ∈ A := ⟨haS, (hdich a haS).resolve_right fun hall ↦ haSB (.inr ⟨haS, hall⟩)⟩
      have hbB : b ∈ B :=
        hbSB.elim (fun hbS ↦ absurd (haA.2 b hbS) (hD.isOriented.not_adj_symm hba)) id
      have sc_blowup : ∀ {S' : Finset V}, S'.Nonempty → (∀ u ∈ S', D.Adj u b) →
          (∀ u ∈ S', D.Adj a u) →
          (D.induce ((insert a (insert b S') : Finset V) : Set V)).IsStronglyConnected :=
        fun {S'} ⟨z, hzS'⟩ hb_beat ha_beat x y ↦ by
          let U := ((insert a (insert b S') : Finset V) : Set V)
          have haU : a ∈ U := by simp [U]
          have hbU : b ∈ U := by simp [U]
          have hzU : z ∈ U := by simp [U, hzS']
          have hbaU : (D.induce U).Adj ⟨b, hbU⟩ ⟨a, haU⟩ := induce_adj.mpr hba
          refine Relation.ReflTransGen.trans (b := ⟨b, hbU⟩) ?_ ?_
          · rcases (by simpa [U] using x.property : x.val = a ∨ x.val = b ∨
              x.val ∈ S') with hxa | hxb | hxS'
            exacts [(Subtype.ext hxa : x = ⟨a, haU⟩) ▸ .head (induce_adj.mpr (ha_beat z hzS'))
                (.single (induce_adj.mpr (hb_beat z hzS') : (D.induce U).Adj ⟨z, hzU⟩ ⟨b, hbU⟩)),
              (Subtype.ext hxb : x = ⟨b, hbU⟩) ▸ .refl,
              .single (induce_adj.mpr (hb_beat x.val hxS'))]
          · rcases (by simpa [U] using y.property : y.val = a ∨ y.val = b ∨
              y.val ∈ S') with hya | hyb | hyS'
            exacts [(Subtype.ext hya : y = ⟨a, haU⟩) ▸ .single hbaU,
              (Subtype.ext hyb : y = ⟨b, hbU⟩) ▸ .refl,
              .head hbaU (.single (induce_adj.mpr (ha_beat y.val hyS')))]
      let T := insert a (insert b S); by_cases hTuniv : T = univ
      · obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hTeq : ((insert a (insert b (S.erase x)) : Finset V) : Set V) = {w : V | w ≠ x} := by
          ext w; simp only [coe_insert, coe_erase, Set.mem_insert_iff,
            Set.mem_sdiff, mem_coe, Set.mem_singleton_iff]
          refine ⟨by rintro (rfl | rfl | ⟨_, hne⟩); exacts
            [fun h ↦ haA.1 (h ▸ hxS), fun h ↦ hbB.1 (h ▸ hxS), hne], fun hne ↦ ?_⟩
          rcases mem_insert.mp (show w ∈ T from hTuniv ▸ mem_univ w) with rfl | hw'
          exacts [.inl rfl, (mem_insert.mp hw').elim (.inr ∘ .inl) fun h ↦ .inr (.inr ⟨h, hne⟩)]
        exact ⟨x, hTeq ▸ sc_blowup (Finset.card_pos.mp (by rw [card_erase_of_mem hxS]; omega))
          (fun u hu ↦ hbB.2 u (mem_of_mem_erase hu)) (fun u hu ↦ haA.2 u (mem_of_mem_erase hu))⟩
      · have hTsc := sc_blowup (Finset.card_pos.mp (by omega : 0 < S.card)) hbB.2 haA.2
        have : T.card = S.card + 2 := by
          rw [card_insert_of_notMem (by simp [haA.1, (hD.isLoopless.ne_of_adj hba).symm]),
            card_insert_of_notMem hbB.1]
        have := hSmax T (mem_filter.mpr ⟨mem_univ _, hTuniv, by omega, hTsc⟩); omega

/-! ### Section 4: Finite Non-Vacuity Witness -/

/-- Non-vacuity witness: there exists a strongly connected upset tournament on `Fin 3` with
exactly one cyclic triangle. -/
theorem exists_fin_three_isUpsetTournament_witness :
    ∃ D : Digraph (Fin 3), D.IsUpsetTournament ∧ D.IsStronglyConnected ∧
      D.cyclicTriangleCount = 1 := by
  let T : Digraph (Fin 3) := ofLinearOrder (inferInstance : LinearOrder (Fin 3))
  let D : Digraph (Fin 3) := T.reversePath [(0 : Fin 3), 2]
  have hD : D.IsUpsetTournament := by
    refine ⟨by simp, T, 0, 2, [0, 2], isTournament_ofLinearOrder _, isTrans_ofLinearOrder _,
      by simpa [T] using ofLinearOrder_fin_outDegree (0 : Fin 3),
      by simpa [T] using ofLinearOrder_fin_outDegree (2 : Fin 3), ?_, rfl⟩
    rw [isDirectedPathFromTo_iff, isDirectedPath_iff]
    refine ⟨⟨by simp, by decide, ?_⟩, rfl, rfl⟩
    simp [T, ofLinearOrder_adj]
  exact ⟨D, hD, hD.isStronglyConnected, by simpa using hD.cyclicTriangleCount_eq⟩

end Digraph
