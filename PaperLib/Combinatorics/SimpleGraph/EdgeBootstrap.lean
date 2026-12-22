module

public import PaperLib.Combinatorics.SimpleGraph.NeighborBootstrap
public import PaperLib.Combinatorics.SimpleGraph.WeakSaturation
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Edge Bootstrap Percolation and Neighbor-Edge Comparison Bounds

This module develops $r$-edge bootstrap percolation ($m_e(G, r) = \mathrm{wsat}(G, S_{r+1})$) on
finite simple graphs, establishes the operational incident-edge characterization of one step of
star activation, proves the Hambardzumyan--Hatami--Qian comparison bounds between $m_e(G, r)$
and $m(G, r)$, and provides exact $K_4$ witnesses.

## Main declarations

- `SimpleGraph.edgeBootstrapNumber`, `SimpleGraph.edgeBootstrapNumber_def`,
  `SimpleGraph.Iso.edgeBootstrapNumber_eq`.
- `SimpleGraph.mem_graphBootstrapStep_starGraph_iff`: operational star-activation
  characterization in terms of endpoints incident to at least $r$ active edges.
- `SimpleGraph.edgeBootstrapNumber_zero`: $m_e(G, 0) = 0$.
- `SimpleGraph.edgeBootstrapNumber_eq_card_edgeSet_of_forall_degree_le`,
  `SimpleGraph.edgeBootstrapNumber_eq_card_edgeFinset_of_forall_degree_le`:
  when every vertex has degree at most $r$, $m_e(G, r) = |E(G)|$.
- `SimpleGraph.edgeBootstrapNumber_le_mul_neighborBootstrapNumber`:
  $m_e(G, r) \le r \cdot m(G, r)$.
- `SimpleGraph.neighborBootstrapNumber_le_edgeBootstrapNumber_add`:
  $m(G, r) \le m_e(G, r) + |\{v \in V(G) : \deg_G(v) < r\}|$.
- `SimpleGraph.edgeBootstrapNumber_top_fin_four_two`,
  `SimpleGraph.neighborBootstrapNumber_top_fin_four_two`: concrete $K_4$ witnesses
  $m_e(K_4, 2) = 3$ and $m(K_4, 2) = 2$.

## References

* Meysam Miralaei, Ali Mohammadian, Behruz Tayfeh-Rezaie, *Bootstrap percolation on the Hamming
  graphs*, arXiv:2403.05927 (2024) (source licensed under CC0 1.0).
-/

public section

open Finset Function

namespace SimpleGraph

section EdgeBootstrap

variable {V W : Type*}

/-- The $r$-edge bootstrap percolation number $m_e(G, r) = \mathrm{wsat}(G, S_{r+1})$ of a
simple graph `G`, where $S_{r+1}$ is the star graph on $r + 1$ edges (`Fin (r + 2)`). -/
noncomputable def edgeBootstrapNumber (G : SimpleGraph V) (r : ℕ) : ℕ :=
  G.weakSaturationNumber (starGraph (0 : Fin (r + 2)))

/-- Definitional expansion of `SimpleGraph.edgeBootstrapNumber`. -/
theorem edgeBootstrapNumber_def (G : SimpleGraph V) (r : ℕ) :
    G.edgeBootstrapNumber r = G.weakSaturationNumber (starGraph (0 : Fin (r + 2))) := by
  rfl

/-- Graph isomorphisms preserve $r$-edge bootstrap percolation numbers. -/
theorem Iso.edgeBootstrapNumber_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') (r : ℕ) :
    G.edgeBootstrapNumber r = G'.edgeBootstrapNumber r := by
  rw [edgeBootstrapNumber_def, edgeBootstrapNumber_def]
  exact Iso.weakSaturationNumber_eq φ Iso.refl

private noncomputable def otherEndpoint {V : Type*} {v : V} {e : Sym2 V} (hv : v ∈ e) : V :=
  Classical.choose (Sym2.mem_iff_exists.mp hv)

private lemma sym2_eq_otherEndpoint {V : Type*} {v : V} {e : Sym2 V} (hv : v ∈ e) :
    e = s(v, otherEndpoint hv) :=
  Classical.choose_spec (Sym2.mem_iff_exists.mp hv)

private lemma sym2_exists_mem {V : Type*} (e : Sym2 V) : ∃ v : V, v ∈ e :=
  Sym2.inductionOn e fun a _ ↦ ⟨a, Sym2.mem_mk_left a _⟩

/-- Operational characterization of one step of $r$-edge bootstrap percolation: an edge `e`
becomes active iff `e ∈ E` or one of its endpoints is incident to at least `r` edges in `E`
distinct from `e`. -/
theorem mem_graphBootstrapStep_starGraph_iff [Finite V] {G : SimpleGraph V} {r : ℕ}
    {E : Set G.edgeSet} {e : G.edgeSet} :
    e ∈ G.graphBootstrapStep (starGraph (0 : Fin (r + 2))) E ↔
      e ∈ E ∨ ∃ v ∈ e.val, r ≤ ({e' : G.edgeSet | e' ∈ E ∧ v ∈ e'.val ∧ e' ≠ e}).ncard := by
  rw [mem_graphBootstrapStep_iff_exists_copy]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨c, he, hmap, hother⟩
    obtain ⟨he_raw, he_adj⟩ := he
    induction he_raw using Sym2.inductionOn with | _ a b =>
    change (starGraph (0 : Fin (r + 2))).Adj a b at he_adj
    wlog ha : a = 0 generalizing a b
    · have hb : b = 0 := (starGraph_adj.mp he_adj).2.resolve_left ha
      have hswap : (⟨s(b, a), he_adj.symm⟩ : (starGraph (0 : Fin (r + 2))).edgeSet) =
          ⟨s(a, b), he_adj⟩ := Subtype.ext Sym2.eq_swap
      exact this b a he_adj.symm (hswap.symm ▸ hmap) (fun he' hne ↦ hother he' (hswap ▸ hne)) hb
    subst ha
    have hb0 : b ≠ 0 := (starGraph_adj.mp he_adj).1.symm
    refine ⟨c 0, ?_, ?_⟩
    · have hmem : (c 0) ∈ (c.mapEdgeSet ⟨s(0, b), he_adj⟩).val := by
        simp [Copy.mapEdgeSet, Hom.mapEdgeSet]
      rwa [hmap] at hmem
    · let S_idx : Finset (Fin (r + 2)) := (Finset.univ.erase 0).erase b
      let f : Fin (r + 2) → G.edgeSet := fun j ↦
        if hj : j = 0 then e else c.mapEdgeSet ⟨s(0, j), starGraph_adj.mpr ⟨Ne.symm hj, Or.inl rfl⟩⟩
      have hcard_idx : S_idx.card = r := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
        omega
      have hinj : Set.InjOn f S_idx := by
        intro j₁ hj₁ j₂ hj₂ hfeq
        have hj₁0 : j₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁).2).1
        have hj₂0 : j₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
        simp only [f, hj₁0, ↓reduceDIte, hj₂0] at hfeq
        have hedge := congrArg Subtype.val (c.mapEdgeSet.injective hfeq)
        change s(0, j₁) = s(0, j₂) at hedge
        rw [Sym2.eq_iff] at hedge
        rcases hedge with ⟨_, h⟩ | ⟨_, h1⟩
        · exact h
        · exact (hj₁0 h1).elim
      have him_sub : (f '' (S_idx : Set (Fin (r + 2)))) ⊆
          {e' : G.edgeSet | e' ∈ E ∧ c 0 ∈ e'.val ∧ e' ≠ e} := by
        rintro _ ⟨j, hj, rfl⟩
        have hj_mem := Finset.mem_coe.mp hj
        have hjb : j ≠ b := (Finset.mem_erase.mp hj_mem).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj_mem).2).1
        simp only [f, hj0, ↓reduceDIte]
        have hne_edge : (⟨s(0, j), starGraph_adj.mpr ⟨Ne.symm hj0, Or.inl rfl⟩⟩ :
            (starGraph (0 : Fin (r + 2))).edgeSet) ≠ ⟨s(0, b), he_adj⟩ := by
          intro h
          have hsym := congrArg Subtype.val h
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h⟩ | ⟨_, h1⟩
          · exact hjb h
          · exact hj0 h1
        refine ⟨hother _ hne_edge, ?_, ?_⟩
        · simp [Copy.mapEdgeSet, Hom.mapEdgeSet]
        · intro heq
          apply hne_edge
          apply c.mapEdgeSet.injective
          rw [heq, hmap]
      have hcard_im : (S_idx : Set (Fin (r + 2))).ncard =
          (f '' (S_idx : Set (Fin (r + 2)))).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr (Equiv.Set.imageOfInjOn f S_idx hinj)
      calc r = S_idx.card := hcard_idx.symm
        _ = (S_idx : Set (Fin (r + 2))).ncard := (Set.ncard_coe_finset S_idx).symm
        _ = (f '' (S_idx : Set (Fin (r + 2)))).ncard := hcard_im
        _ ≤ ({e' : G.edgeSet | e' ∈ E ∧ c 0 ∈ e'.val ∧ e' ≠ e}).ncard :=
            Set.ncard_le_ncard him_sub (Set.toFinite _)
  · rintro ⟨v, hv, hcard⟩
    obtain ⟨T, hTsub, hTcard⟩ :=
      Set.exists_subset_card_eq (s := {e' : G.edgeSet | e' ∈ E ∧ v ∈ e'.val ∧ e' ≠ e}) hcard
    have hTfin : T.Finite := Set.toFinite T
    let _ := hTfin.fintype
    have heqv_T : Fin r ≃ T := by
      refine (Fintype.equivFinOfCardEq ?_).symm
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hTcard]
    let w : V := otherEndpoint hv
    have he_eq : e.val = s(v, w) := sym2_eq_otherEndpoint hv
    have hvw : G.Adj v w := by
      rw [← G.mem_edgeSet, ← he_eq]
      exact e.property
    let wk : Fin r → V := fun k ↦ otherEndpoint (hTsub (heqv_T k).property).2.1
    have hek_eq : ∀ k : Fin r, (heqv_T k).val.val = s(v, wk k) :=
      fun k ↦ sym2_eq_otherEndpoint (hTsub (heqv_T k).property).2.1
    have hwk_adj : ∀ k : Fin r, G.Adj v (wk k) := fun k ↦ by
      rw [← G.mem_edgeSet, ← hek_eq k]
      exact (heqv_T k).val.property
    let g : Fin (r + 2) → V := fun j ↦
      if hj0 : j.val = 0 then v
      else if hj1 : j.val = 1 then w
      else wk ⟨j.val - 2, by omega⟩
    have h1_val : (1 : Fin (r + 2)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hg_zero : g 0 = v := by simp [g]
    have hg_one : g 1 = w := by
      dsimp only [g]
      split_ifs <;> first | rfl | omega
    have hg_ge : ∀ {j : Fin (r + 2)} (_ : j.val ≠ 0) (_ : j.val ≠ 1),
        g j = wk ⟨j.val - 2, by omega⟩ := fun hj0 hj1 ↦ by
      dsimp only [g]
      split_ifs <;> first | rfl | omega
    have hg_01 : ∀ {j : Fin (r + 2)} (_ : j.val = 0), g j = v := fun hj0 ↦ by
      dsimp only [g]
      rw [dite_eq_left_of_eq_true (eq_true hj0)]
    have hg_11 : ∀ {j : Fin (r + 2)} (_ : j.val ≠ 0) (_ : j.val = 1), g j = w :=
      fun hj0 hj1 ↦ by
      dsimp only [g]
      rw [dite_eq_right_of_eq_false (eq_false hj0), dite_eq_left_of_eq_true (eq_true hj1)]
    have hg_inj : Injective g := by
      intro i j hij
      rcases eq_or_ne i.val 0 with hi0 | hi0 <;> rcases eq_or_ne j.val 0 with hj0 | hj0
      · exact Fin.ext (hi0.trans hj0.symm)
      · have hne : g j ≠ v := by
          rcases eq_or_ne j.val 1 with hj1 | hj1
          · rw [hg_11 hj0 hj1]; exact hvw.ne.symm
          · rw [hg_ge hj0 hj1]; exact (hwk_adj _).ne.symm
        exact (hne (hij.symm.trans (hg_01 hi0))).elim
      · have hne : g i ≠ v := by
          rcases eq_or_ne i.val 1 with hi1 | hi1
          · rw [hg_11 hi0 hi1]; exact hvw.ne.symm
          · rw [hg_ge hi0 hi1]; exact (hwk_adj _).ne.symm
        exact (hne (hij.trans (hg_01 hj0))).elim
      · rcases eq_or_ne i.val 1 with hi1 | hi1 <;> rcases eq_or_ne j.val 1 with hj1 | hj1
        · exact Fin.ext (hi1.trans hj1.symm)
        · rw [hg_11 hi0 hi1, hg_ge hj0 hj1] at hij
          have heq_edge : (heqv_T ⟨j.val - 2, by omega⟩).val = e := by
            apply Subtype.ext; rw [hek_eq, he_eq, hij]
          exact ((hTsub (heqv_T ⟨j.val - 2, by omega⟩).property).2.2 heq_edge).elim
        · rw [hg_ge hi0 hi1, hg_11 hj0 hj1] at hij
          have heq_edge : (heqv_T ⟨i.val - 2, by omega⟩).val = e := by
            apply Subtype.ext; rw [hek_eq, he_eq, hij]
          exact ((hTsub (heqv_T ⟨i.val - 2, by omega⟩).property).2.2 heq_edge).elim
        · rw [hg_ge hi0 hi1, hg_ge hj0 hj1] at hij
          have heq_edge : (heqv_T ⟨i.val - 2, by omega⟩).val =
              (heqv_T ⟨j.val - 2, by omega⟩).val := by
            apply Subtype.ext; rw [hek_eq, hek_eq, hij]
          have hidx := Fin.val_eq_of_eq (heqv_T.injective (Subtype.ext heq_edge))
          dsimp at hidx
          exact Fin.ext (by omega)
    have hg_adj : ∀ {i j : Fin (r + 2)}, (starGraph (0 : Fin (r + 2))).Adj i j →
        G.Adj (g i) (g j) := by
      intro i j hij
      wlog hi0 : i = 0 generalizing i j
      · have hj0 : j = 0 := (starGraph_adj.mp hij).2.resolve_left hi0
        exact (this hij.symm hj0).symm
      subst hi0
      have hj0 : j.val ≠ 0 := Fin.val_ne_of_ne (starGraph_adj.mp hij).1.symm
      rw [hg_zero]
      by_cases hj1 : j.val = 1
      · rw [hg_11 hj0 hj1]; exact hvw
      · rw [hg_ge hj0 hj1]; exact hwk_adj _
    let c : (starGraph (0 : Fin (r + 2))).Copy G := ⟨⟨g, @hg_adj⟩, hg_inj⟩
    have h01_ne : (0 : Fin (r + 2)) ≠ 1 := fun h ↦ by
      have := congrArg Fin.val h
      rw [Fin.val_zero, h1_val] at this
      exact Nat.zero_ne_one this
    have h01 : (starGraph (0 : Fin (r + 2))).Adj 0 1 := starGraph_adj.mpr ⟨h01_ne, Or.inl rfl⟩
    refine ⟨c, ⟨s(0, 1), h01⟩, ?_, ?_⟩
    · apply Subtype.ext
      simp [c, Copy.mapEdgeSet, Hom.mapEdgeSet, hg_zero, hg_one, he_eq]
    · intro he' hne
      obtain ⟨e'_raw, he'_adj⟩ := he'
      induction e'_raw using Sym2.inductionOn with | _ a b =>
      change (starGraph (0 : Fin (r + 2))).Adj a b at he'_adj
      wlog ha0 : a = 0 generalizing a b
      · have hb0 : b = 0 := (starGraph_adj.mp he'_adj).2.resolve_left ha0
        have hswap : (⟨s(b, a), he'_adj.symm⟩ : (starGraph (0 : Fin (r + 2))).edgeSet) =
            ⟨s(a, b), he'_adj⟩ := Subtype.ext Sym2.eq_swap
        exact hswap ▸ this b a he'_adj.symm (hswap.symm ▸ hne) hb0
      subst ha0
      have hb0 : b.val ≠ 0 := Fin.val_ne_of_ne (starGraph_adj.mp he'_adj).1.symm
      have hb1 : b.val ≠ 1 := by
        intro hb1
        apply hne
        have hb_eq : b = 1 := Fin.ext (hb1.trans h1_val.symm)
        subst hb_eq
        rfl
      have hmap_k : c.mapEdgeSet ⟨s(0, b), he'_adj⟩ =
          (heqv_T ⟨b.val - 2, by omega⟩).val := by
        apply Subtype.ext
        have h_eq : (c.mapEdgeSet ⟨s(0, b), he'_adj⟩).val = s(g 0, g b) := rfl
        rw [h_eq, hg_zero, hg_ge hb0 hb1, hek_eq]
      rw [hmap_k]
      exact (hTsub (heqv_T ⟨b.val - 2, by omega⟩).property).1

/-- For $r = 0$, the edge bootstrap percolation number of any finite graph is $0$. -/
@[simp]
theorem edgeBootstrapNumber_zero [Finite V] (G : SimpleGraph V) :
    G.edgeBootstrapNumber 0 = 0 := by
  rw [edgeBootstrapNumber_def]
  have hperc : G.IsGraphPercolating (starGraph (0 : Fin 2)) ∅ := by
    refine (isGraphPercolating_iff).mpr ⟨1, Set.eq_univ_iff_forall.mpr fun e ↦ ?_⟩
    rw [graphBootstrapIter_succ, graphBootstrapIter_zero, mem_graphBootstrapStep_starGraph_iff]
    right
    induction e.val using Sym2.inductionOn with | _ u v =>
    exact ⟨u, Sym2.mem_mk_left u v, Nat.zero_le _⟩
  exact Nat.eq_zero_of_le_zero
    ((G.weakSaturationNumber_le_ncard hperc).trans_eq (Set.ncard_empty (α := G.edgeSet)))

/-- If every vertex of `G` has degree at most `r`, then $m_e(G, r) = |E(G)|$. -/
theorem edgeBootstrapNumber_eq_card_edgeSet_of_forall_degree_le [Finite V]
    {G : SimpleGraph V} {r : ℕ} (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ r) :
    G.edgeBootstrapNumber r = Nat.card G.edgeSet := by
  rw [edgeBootstrapNumber_def]
  rcases eq_or_ne r 0 with rfl | hr
  · have h_empty : IsEmpty G.edgeSet := by
      refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hv : v ∈ G.neighborSet u := he
      have hcard : (G.neighborSet u).ncard = 0 := Nat.eq_zero_of_le_zero (hdeg u)
      have hne : (G.neighborSet u).Nonempty := ⟨v, hv⟩
      exact (Set.ncard_pos (Set.toFinite _) |>.mpr hne).ne' hcard
    rw [← edgeBootstrapNumber_def, edgeBootstrapNumber_zero, Nat.card_of_isEmpty]
  have hstep : ∀ E : Set G.edgeSet, G.graphBootstrapStep (starGraph (0 : Fin (r + 2))) E = E := by
    intro E
    refine Set.Subset.antisymm (fun e he ↦ ?_) (subset_graphBootstrapStep _ _ _)
    rw [mem_graphBootstrapStep_starGraph_iff] at he
    rcases he with he | ⟨v, hv, hcard⟩
    · exact he
    exfalso
    let w : V := otherEndpoint hv
    have he_eq : e.val = s(v, w) := sym2_eq_otherEndpoint hv
    have hw : w ∈ G.neighborSet v := by
      change G.Adj v w
      rw [← G.mem_edgeSet, ← he_eq]
      exact e.property
    let phi : {e' : G.edgeSet | e' ∈ E ∧ v ∈ e'.val ∧ e' ≠ e} → ↑(G.neighborSet v \ {w}) :=
      fun e' ↦
      ⟨otherEndpoint e'.property.2.1, by
        have he'_eq : e'.val.val = s(v, otherEndpoint e'.property.2.1) :=
            sym2_eq_otherEndpoint e'.property.2.1
        refine ⟨?_, ?_⟩
        · change G.Adj v (otherEndpoint e'.property.2.1)
          rw [← G.mem_edgeSet, ← he'_eq]
          exact e'.val.property
        · intro heq
          apply e'.property.2.2
          apply Subtype.ext
          rw [he'_eq, he_eq, heq]⟩
    have hphi_inj : Injective phi := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      have ha : a.val.val = s(v, otherEndpoint a.property.2.1) :=
          sym2_eq_otherEndpoint a.property.2.1
      have hb : b.val.val = s(v, otherEndpoint b.property.2.1) :=
          sym2_eq_otherEndpoint b.property.2.1
      have hval : otherEndpoint a.property.2.1 = otherEndpoint b.property.2.1 :=
          congrArg Subtype.val hab
      rw [ha, hb, hval]
    have hle_diff : ({e' : G.edgeSet | e' ∈ E ∧ v ∈ e'.val ∧ e' ≠ e}).ncard ≤
        (G.neighborSet v \ {w}).ncard := by
      have h1 : ({e' : G.edgeSet | e' ∈ E ∧ v ∈ e'.val ∧ e' ≠ e}).ncard =
          Nat.card {e' : G.edgeSet | e' ∈ E ∧ v ∈ e'.val ∧ e' ≠ e} :=
        (Nat.card_coe_set_eq _).symm
      have h2 : (G.neighborSet v \ {w}).ncard = Nat.card ↑(G.neighborSet v \ {w}) :=
        (Nat.card_coe_set_eq _).symm
      rw [h1, h2]
      exact Nat.card_le_card_of_injective phi hphi_inj
    have hdiff_lt : (G.neighborSet v \ {w}).ncard < r := by
      have hsub : (G.neighborSet v \ {w}).ncard + 1 = (G.neighborSet v).ncard :=
        Set.ncard_sdiff_singleton_add_one hw (Set.toFinite _)
      have hle := hdeg v
      omega
    exact (hle_diff.trans_lt hdiff_lt).not_ge hcard
  have hiter : ∀ (E : Set G.edgeSet) (t : ℕ),
      G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E t = E := by
    intro E t
    induction t with
    | zero => rw [graphBootstrapIter_zero]
    | succ t ih => rw [graphBootstrapIter_succ, ih, hstep]
  apply le_antisymm (G.weakSaturationNumber_le_card_edgeSet _)
  rw [le_weakSaturationNumber_iff]
  intro E hE
  rw [isGraphPercolating_iff] at hE
  obtain ⟨t, ht⟩ := hE
  rw [hiter] at ht
  rw [ht, Set.ncard_univ]

/-- Fintype/degree version of `edgeBootstrapNumber_eq_card_edgeSet_of_forall_degree_le`. -/
theorem edgeBootstrapNumber_eq_card_edgeFinset_of_forall_degree_le
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ r) :
    G.edgeBootstrapNumber r = #G.edgeFinset := by
  classical
  have hdeg' : ∀ v : V, (G.neighborSet v).ncard ≤ r := fun v ↦ by
    have h := hdeg v
    rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset] at h
    exact h
  rw [edgeBootstrapNumber_eq_card_edgeSet_of_forall_degree_le hdeg',
    ← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset]
  exact Nat.card_coe_set_eq G.edgeSet

private lemma mem_edgeBootstrap_of_incident_active [Finite V] {G : SimpleGraph V} {r : ℕ}
    {E : Set G.edgeSet} {v : V}
    (hinc : r ≤ ({e' : G.edgeSet | e' ∈ E ∧ v ∈ e'.val}).ncard) :
    ∀ e : G.edgeSet, v ∈ e.val → e ∈ G.graphBootstrapStep (starGraph (0 : Fin (r + 2))) E := by
  intro e hv
  rw [mem_graphBootstrapStep_starGraph_iff]
  by_cases heE : e ∈ E
  · exact Or.inl heE
  · right
    refine ⟨v, hv, hinc.trans (Set.ncard_le_ncard (fun e' he' ↦ ?_) (Set.toFinite _))⟩
    exact ⟨he'.1, he'.2, fun heq ↦ heE (heq ▸ he'.1)⟩

/-- Lower bound comparing $r$-edge and $r$-neighbor bootstrap percolation:
$m_e(G, r) \le r \cdot m(G, r)$. -/
theorem edgeBootstrapNumber_le_mul_neighborBootstrapNumber [Finite V]
    (G : SimpleGraph V) (r : ℕ) :
    G.edgeBootstrapNumber r ≤ r * G.neighborBootstrapNumber r := by
  classical
  rcases eq_or_ne r 0 with rfl | hr_ne
  · simp
  obtain ⟨S₀, hS₀_perc, hS₀_card⟩ := G.exists_isNeighborPercolatingSet_ncard_eq r
  have hEv : ∀ v : V, ∃ Ev : Set G.edgeSet,
      Ev ⊆ {e : G.edgeSet | v ∈ e.val} ∧ Ev.ncard = min r ({e : G.edgeSet | v ∈ e.val}).ncard :=
    fun v ↦ Set.exists_subset_card_eq (min_le_right r _)
  choose Ev hEv_sub hEv_card using hEv
  let E₀ : Set G.edgeSet := ⋃ v ∈ S₀, Ev v
  have hS₀_fin : S₀.Finite := Set.toFinite S₀
  let _ := hS₀_fin.fintype
  have hE₀_card : E₀.ncard ≤ r * G.neighborBootstrapNumber r := by
    have hE₀_eq : E₀ = ⋃ v ∈ hS₀_fin.toFinset, Ev v := by ext e; simp [E₀]
    rw [hE₀_eq]
    calc (⋃ v ∈ hS₀_fin.toFinset, Ev v).ncard
        ≤ ∑ v ∈ hS₀_fin.toFinset, (Ev v).ncard := by
          clear hS₀_card hS₀_perc hEv_sub hEv_card
          induction hS₀_fin.toFinset using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      _ ≤ ∑ _v ∈ hS₀_fin.toFinset, r := Finset.sum_le_sum fun v _ ↦ by
          rw [hEv_card v]; exact min_le_left _ _
      _ = r * S₀.ncard := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ← Set.ncard_coe_finset]
          simp
      _ = r * G.neighborBootstrapNumber r := by rw [hS₀_card]
  have hstep_reach : ∀ i : ℕ, ∀ v ∈ G.neighborBootstrapIter r S₀ i, ∀ e : G.edgeSet, v ∈ e.val →
      e ∈ G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro v hv e hev
      rw [neighborBootstrapIter_zero] at hv
      have hEv_sub_E₀ : Ev v ⊆ E₀ := Set.subset_biUnion_of_mem hv
      by_cases hdeg : ({e' : G.edgeSet | v ∈ e'.val}).ncard ≤ r
      · have hEv_eq : Ev v = {e' : G.edgeSet | v ∈ e'.val} :=
          Set.eq_of_subset_of_ncard_le (hEv_sub v)
            (by rw [hEv_card v, min_eq_right hdeg]) (Set.toFinite _)
        have he_Ev : e ∈ Ev v := by rw [hEv_eq]; exact hev
        exact subset_graphBootstrapIter _ _ _ 1 (hEv_sub_E₀ he_Ev)
      · push Not at hdeg
        have hmin : (Ev v).ncard = r := by rw [hEv_card v, min_eq_left hdeg.le]
        have hinc : r ≤ ({e' : G.edgeSet | e' ∈ E₀ ∧ v ∈ e'.val}).ncard := by
          rw [← hmin]
          exact Set.ncard_le_ncard (fun e' he' ↦ ⟨hEv_sub_E₀ he', hEv_sub v he'⟩)
            (Set.toFinite _)
        rw [graphBootstrapIter_succ, graphBootstrapIter_zero]
        exact mem_edgeBootstrap_of_incident_active hinc e hev
    | succ i ih =>
      intro v hv e hev
      rw [neighborBootstrapIter_succ, mem_neighborBootstrapStepSet] at hv
      rcases hv with hv | hv
      · exact graphBootstrapIter_mono_step _ _ _ (Nat.le_succ _) (ih v hv e hev)
      · let E_act := G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ (i + 1)
        let f : ↑(G.neighborSet v ∩ G.neighborBootstrapIter r S₀ i) →
            {e' : G.edgeSet | e' ∈ E_act ∧ v ∈ e'.val} := fun w ↦
          ⟨⟨s(v, w.val), w.property.1⟩,
            ⟨ih w.val w.property.2 ⟨s(v, w.val), w.property.1⟩ (Sym2.mem_mk_right v w.val),
              Sym2.mem_mk_left v w.val⟩⟩
        have hf_inj : Injective f := by
          intro w₁ w₂ heq
          have hsym := congrArg (fun z ↦ z.val.val) heq
          change s(v, w₁.val) = s(v, w₂.val) at hsym
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h⟩ | ⟨_, h⟩
          · exact Subtype.ext h
          · exact (w₁.property.1.ne h.symm).elim
        have hcard_le : (G.neighborSet v ∩ G.neighborBootstrapIter r S₀ i).ncard ≤
            ({e' : G.edgeSet | e' ∈ E_act ∧ v ∈ e'.val}).ncard := by
          have h1 : (G.neighborSet v ∩ G.neighborBootstrapIter r S₀ i).ncard =
              Nat.card ↑(G.neighborSet v ∩ G.neighborBootstrapIter r S₀ i) :=
            (Nat.card_coe_set_eq _).symm
          have h2 : ({e' : G.edgeSet | e' ∈ E_act ∧ v ∈ e'.val}).ncard =
              Nat.card {e' : G.edgeSet | e' ∈ E_act ∧ v ∈ e'.val} :=
            (Nat.card_coe_set_eq _).symm
          rw [h1, h2]
          exact Nat.card_le_card_of_injective f hf_inj
        rw [graphBootstrapIter_succ]
        exact mem_edgeBootstrap_of_incident_active (hv.trans hcard_le) e hev
  obtain ⟨T, hT⟩ := (isNeighborPercolatingSet_iff).mp hS₀_perc
  rw [edgeBootstrapNumber_def]
  refine (G.weakSaturationNumber_le_ncard
    ((isGraphPercolating_iff).mpr ⟨T + 1, Set.eq_univ_iff_forall.mpr fun e ↦ ?_⟩)).trans
    hE₀_card
  obtain ⟨e_raw, he_mem⟩ := e
  induction e_raw using Sym2.inductionOn with | _ u v =>
  exact hstep_reach T u (hT.symm ▸ Set.mem_univ u) ⟨s(u, v), he_mem⟩ (Sym2.mem_mk_left u v)

/-- Upper bound comparing $r$-neighbor and $r$-edge bootstrap percolation (Hambardzumyan--
Hatami--Qian): $m(G, r) \le m_e(G, r) + |\{v \in V(G) \mid \deg_G(v) < r\}|$. -/
theorem neighborBootstrapNumber_le_edgeBootstrapNumber_add [Finite V]
    (G : SimpleGraph V) (r : ℕ) :
    G.neighborBootstrapNumber r ≤
      G.edgeBootstrapNumber r + ({v : V | (G.neighborSet v).ncard < r}).ncard := by
  obtain ⟨E₀, hE₀_perc, hE₀_card⟩ :=
    G.exists_isGraphPercolating_ncard_eq (starGraph (0 : Fin (r + 2)))
  let pick : G.edgeSet → V := fun e ↦ Classical.choose (sym2_exists_mem e.val)
  have hpick_mem : ∀ e : G.edgeSet, pick e ∈ e.val := fun e ↦
    Classical.choose_spec (sym2_exists_mem e.val)
  let S₀ : Set V := {v : V | (G.neighborSet v).ncard < r} ∪ pick '' E₀
  have hS₀_card : S₀.ncard ≤
      E₀.ncard + ({v : V | (G.neighborSet v).ncard < r}).ncard := by
    calc S₀.ncard
        ≤ ({v : V | (G.neighborSet v).ncard < r}).ncard + (pick '' E₀).ncard :=
          Set.ncard_union_le _ _
      _ ≤ ({v : V | (G.neighborSet v).ncard < r}).ncard + E₀.ncard :=
          Nat.add_le_add_left Set.ncard_image_le _
      _ = E₀.ncard + ({v : V | (G.neighborSet v).ncard < r}).ncard := Nat.add_comm _ _
  let V_inf : Set V := G.neighborBootstrapIter r S₀ (Nat.card V)
  have hV_inf_fixed : G.neighborBootstrapStepSet r V_inf = V_inf :=
    neighborBootstrapStepSet_neighborBootstrapIter_card G r S₀
  have hS₀_sub : S₀ ⊆ V_inf := subset_neighborBootstrapIter G r S₀ (Nat.card V)
  have hedge_endpoint : ∀ t : ℕ, ∀ e ∈ G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ t,
      ∃ v ∈ e.val, v ∈ V_inf := by
    intro t
    induction t with
    | zero =>
      intro e he
      rw [graphBootstrapIter_zero] at he
      exact ⟨pick e, hpick_mem e, hS₀_sub (Or.inr ⟨e, he, rfl⟩)⟩
    | succ t ih =>
      intro e he
      rw [graphBootstrapIter_succ, mem_graphBootstrapStep_starGraph_iff] at he
      rcases he with he | ⟨v, hv, hcard⟩
      · exact ih e he
      · by_cases hv_mem : v ∈ V_inf
        · exact ⟨v, hv, hv_mem⟩
        · let E_t := G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ t
          let psi : {e' : G.edgeSet | e' ∈ E_t ∧ v ∈ e'.val ∧ e' ≠ e} →
              ↑(G.neighborSet v ∩ V_inf) := fun e' ↦
            ⟨otherEndpoint e'.property.2.1, by
              have he'_eq : e'.val.val = s(v, otherEndpoint e'.property.2.1) :=
                sym2_eq_otherEndpoint e'.property.2.1
              refine ⟨?_, ?_⟩
              · change G.Adj v (otherEndpoint e'.property.2.1)
                rw [← G.mem_edgeSet, ← he'_eq]
                exact e'.val.property
              · obtain ⟨u, hu_mem, hu_inf⟩ := ih e'.val e'.property.1
                rw [he'_eq, Sym2.mem_iff] at hu_mem
                rcases hu_mem with rfl | rfl
                · exact (hv_mem hu_inf).elim
                · exact hu_inf⟩
          have hpsi_inj : Injective psi := by
            intro a b hab
            apply Subtype.ext
            apply Subtype.ext
            have ha : a.val.val = s(v, otherEndpoint a.property.2.1) :=
                sym2_eq_otherEndpoint a.property.2.1
            have hb : b.val.val = s(v, otherEndpoint b.property.2.1) :=
                sym2_eq_otherEndpoint b.property.2.1
            have hval : otherEndpoint a.property.2.1 = otherEndpoint b.property.2.1 :=
                congrArg Subtype.val hab
            rw [ha, hb, hval]
          have hcard_le : ({e' : G.edgeSet | e' ∈ E_t ∧ v ∈ e'.val ∧ e' ≠ e}).ncard ≤
              (G.neighborSet v ∩ V_inf).ncard := by
            have h1 : ({e' : G.edgeSet | e' ∈ E_t ∧ v ∈ e'.val ∧ e' ≠ e}).ncard =
                Nat.card {e' : G.edgeSet | e' ∈ E_t ∧ v ∈ e'.val ∧ e' ≠ e} :=
              (Nat.card_coe_set_eq _).symm
            have h2 : (G.neighborSet v ∩ V_inf).ncard = Nat.card ↑(G.neighborSet v ∩ V_inf) :=
              (Nat.card_coe_set_eq _).symm
            rw [h1, h2]
            exact Nat.card_le_card_of_injective psi hpsi_inj
          have hv_step : v ∈ G.neighborBootstrapStepSet r V_inf :=
            mem_neighborBootstrapStepSet.mpr (Or.inr (hcard.trans hcard_le))
          rw [hV_inf_fixed] at hv_step
          exact (hv_mem hv_step).elim
  obtain ⟨T, hT⟩ := (isGraphPercolating_iff).mp hE₀_perc
  have hV_inf_univ : V_inf = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    by_contra hv_not
    have hdeg_ge : r ≤ (G.neighborSet v).ncard := by
      by_contra hlt
      exact hv_not (hS₀_sub (Or.inl (Nat.lt_of_not_ge hlt)))
    have hnbr_sub : G.neighborSet v ⊆ V_inf := by
      intro w hw
      have heT : (⟨s(v, w), hw⟩ : G.edgeSet) ∈
          G.graphBootstrapIter (starGraph (0 : Fin (r + 2))) E₀ T :=
        hT.symm ▸ Set.mem_univ _
      obtain ⟨u, hu_mem, hu_inf⟩ := hedge_endpoint T _ heT
      rw [Sym2.mem_iff] at hu_mem
      rcases hu_mem with rfl | rfl
      · exact (hv_not hu_inf).elim
      · exact hu_inf
    have hv_step : v ∈ G.neighborBootstrapStepSet r V_inf := by
      rw [mem_neighborBootstrapStepSet]
      right
      rw [Set.inter_eq_left.mpr hnbr_sub]
      exact hdeg_ge
    rw [hV_inf_fixed] at hv_step
    exact hv_not hv_step
  have hS₀_perc : G.IsNeighborPercolatingSet r S₀ :=
    (isNeighborPercolatingSet_iff).mpr ⟨Nat.card V, hV_inf_univ⟩
  calc G.neighborBootstrapNumber r
      ≤ S₀.ncard := G.neighborBootstrapNumber_le_ncard hS₀_perc
    _ ≤ E₀.ncard + ({v : V | (G.neighborSet v).ncard < r}).ncard := hS₀_card
    _ = G.edgeBootstrapNumber r + ({v : V | (G.neighborSet v).ncard < r}).ncard := by
        rw [hE₀_card, edgeBootstrapNumber_def]

end EdgeBootstrap

section Witnesses

private lemma edgeBootstrapNumber_top_fin_four_two_le :
    (⊤ : SimpleGraph (Fin 4)).edgeBootstrapNumber 2 ≤ 3 := by
  let E₀ : Set (⊤ : SimpleGraph (Fin 4)).edgeSet :=
    {e | e.val = s(0, 1) ∨ e.val = s(0, 2) ∨ e.val = s(1, 2)}
  have hperc : (⊤ : SimpleGraph (Fin 4)).IsGraphPercolating (starGraph (0 : Fin 4)) E₀ := by
    refine (isGraphPercolating_iff).mpr ⟨1, Set.eq_univ_iff_forall.mpr fun e ↦ ?_⟩
    rw [graphBootstrapIter_succ, graphBootstrapIter_zero, mem_graphBootstrapStep_starGraph_iff]
    by_cases he : e ∈ E₀
    · exact Or.inl he
    · right
      have hcard2 : ∀ {x a : Fin 4} (hx : x ∈ ({0, 1, 2} : Finset (Fin 4))) (ha3 : a ≠ 3),
          2 ≤ ({e' : (⊤ : SimpleGraph (Fin 4)).edgeSet |
            e' ∈ E₀ ∧ x ∈ e'.val ∧ e' ≠ ⟨s(a, 3), ha3⟩}).ncard := by
        intro x a hx ha3
        have hset : ∃ e₁ e₂ : (⊤ : SimpleGraph (Fin 4)).edgeSet,
            e₁ ≠ e₂ ∧
            e₁ ∈ {e' : (⊤ : SimpleGraph (Fin 4)).edgeSet |
              e' ∈ E₀ ∧ x ∈ e'.val ∧ e' ≠ ⟨s(a, 3), ha3⟩} ∧
            e₂ ∈ {e' : (⊤ : SimpleGraph (Fin 4)).edgeSet |
              e' ∈ E₀ ∧ x ∈ e'.val ∧ e' ≠ ⟨s(a, 3), ha3⟩} := by
          fin_cases x
          · refine ⟨⟨s(0, 1), by decide⟩, ⟨s(0, 2), by decide⟩, by decide, ?_, ?_⟩
            · refine ⟨Or.inl rfl, Sym2.mem_mk_left _ _, fun h ↦ ?_⟩
              have := congrArg Subtype.val h
              fin_cases a <;> simp_all
            · refine ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_left _ _, fun h ↦ ?_⟩
              have := congrArg Subtype.val h
              fin_cases a <;> simp_all
          · refine ⟨⟨s(0, 1), by decide⟩, ⟨s(1, 2), by decide⟩, by decide, ?_, ?_⟩
            · refine ⟨Or.inl rfl, Sym2.mem_mk_right _ _, fun h ↦ ?_⟩
              have := congrArg Subtype.val h
              fin_cases a <;> simp_all
            · refine ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_left _ _, fun h ↦ ?_⟩
              have := congrArg Subtype.val h
              fin_cases a <;> simp_all
          · refine ⟨⟨s(0, 2), by decide⟩, ⟨s(1, 2), by decide⟩, by decide, ?_, ?_⟩
            · refine ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _, fun h ↦ ?_⟩
              have := congrArg Subtype.val h
              fin_cases a <;> simp_all
            · refine ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_right _ _, fun h ↦ ?_⟩
              have := congrArg Subtype.val h
              fin_cases a <;> simp_all
          · simp at hx
        obtain ⟨e₁, e₂, hne, he₁, he₂⟩ := hset
        have hsub : ({e₁, e₂} : Set (⊤ : SimpleGraph (Fin 4)).edgeSet) ⊆
            {e' : (⊤ : SimpleGraph (Fin 4)).edgeSet |
              e' ∈ E₀ ∧ x ∈ e'.val ∧ e' ≠ ⟨s(a, 3), ha3⟩} := by
          intro y hy
          rcases hy with rfl | rfl <;> assumption
        have h2 : ({e₁, e₂} : Set (⊤ : SimpleGraph (Fin 4)).edgeSet).ncard = 2 :=
          Set.ncard_pair hne
        exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
      rcases e with ⟨e_raw, he_adj⟩
      induction e_raw using Sym2.inductionOn with | _ a b =>
      have hab : a ≠ b := he_adj
      have ha3 : a = 3 ∨ b = 3 := by
        by_contra hnot
        push Not at hnot
        fin_cases a <;> fin_cases b <;> simp_all [E₀, Sym2.eq_swap]
      rcases ha3 with rfl | rfl
      · have hswap : (⟨s(3, b), hab⟩ : (⊤ : SimpleGraph (Fin 4)).edgeSet) =
            ⟨s(b, 3), hab.symm⟩ := Subtype.ext Sym2.eq_swap
        rw [hswap]
        refine ⟨b, Sym2.mem_mk_left b 3, hcard2 ?_ hab.symm⟩
        fin_cases b <;> simp at hab ⊢
      · refine ⟨a, Sym2.mem_mk_left a 3, hcard2 ?_ hab⟩
        fin_cases a <;> simp at hab ⊢
  have hle_card : E₀.ncard ≤ 3 := by
    let e01 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 1), by decide⟩
    let e02 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 2), by decide⟩
    let e12 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(1, 2), by decide⟩
    have hE₀_eq : E₀ = ({e01, e02, e12} : Set (⊤ : SimpleGraph (Fin 4)).edgeSet) := by
      ext ⟨e, _⟩
      simp [E₀, e01, e02, e12, Subtype.ext_iff]
    rw [hE₀_eq]
    calc ({e01, e02, e12} : Set (⊤ : SimpleGraph (Fin 4)).edgeSet).ncard
        ≤ ({e02, e12} : Set (⊤ : SimpleGraph (Fin 4)).edgeSet).ncard + 1 :=
          Set.ncard_insert_le _ _
      _ ≤ ({e12} : Set (⊤ : SimpleGraph (Fin 4)).edgeSet).ncard + 1 + 1 :=
          Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
      _ = 3 := by simp
  rw [edgeBootstrapNumber_def]
  exact (weakSaturationNumber_le_ncard hperc).trans hle_card

/-- Concrete witness on $K_4$ (`⊤ : SimpleGraph (Fin 4)`): $m_e(K_4, 2) = 3$, proved via a
triangle upper bound and `finrank_span_le_weakSaturationNumber` over `ℚ`. -/
theorem edgeBootstrapNumber_top_fin_four_two :
    (⊤ : SimpleGraph (Fin 4)).edgeBootstrapNumber 2 = 3 := by
  apply le_antisymm edgeBootstrapNumber_top_fin_four_two_le
  rw [edgeBootstrapNumber_def]
  let val : Fin 4 → ℚ := fun i ↦ (i.val : ℚ)
  let w : (⊤ : SimpleGraph (Fin 4)).edgeSet → (Fin 3 → ℚ) := fun e ↦
    Sym2.lift ⟨fun i j ↦ ![1, val i + val j, val i * val j], fun i j ↦ by
      ext k; fin_cases k <;> simp [add_comm, mul_comm]⟩ e.val
  have hw : ∀ (S : (⊤ : SimpleGraph (Fin 4)).Subgraph),
      Nonempty (S.coe ≃g starGraph (0 : Fin 4)) →
      ∃ lam : S.edgeSet → ℚ, (∀ e, lam e ≠ 0) ∧
        ∑ᶠ e : S.edgeSet, lam e • w ⟨e.val, S.edgeSet_subset e.property⟩ = 0 := by
    rintro S ⟨iso⟩
    let _ : Fintype S.edgeSet := Fintype.ofFinite S.edgeSet
    let v : Fin 4 := (iso.symm 0).val
    let u₁ : Fin 4 := (iso.symm 1).val
    let u₂ : Fin 4 := (iso.symm 2).val
    let u₃ : Fin 4 := (iso.symm 3).val
    have hne : v ≠ u₁ ∧ v ≠ u₂ ∧ v ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact fun h ↦ by
          have h' : (iso.symm _ : S.verts) = iso.symm _ := Subtype.ext h
          have := iso.symm.injective h'
          contradiction
    let lam : S.edgeSet → ℚ := fun e ↦
      if s(v, u₁) = e.val then (val u₂ - val u₃)
      else if s(v, u₂) = e.val then (val u₃ - val u₁)
      else (val u₁ - val u₂)
    refine ⟨lam, fun e ↦ ?_, ?_⟩
    · simp only [lam]
      have hinj : Injective val := fun a b h ↦ Fin.ext (by
        have h' : (a.val : ℚ) = (b.val : ℚ) := h
        exact_mod_cast h')
      split_ifs <;> simp [sub_ne_zero, hinj.ne, hne.2.2.2.1, hne.2.2.2.2.1.symm, hne.2.2.2.2.2]
    · have hadj1 : S.Adj v u₁ := by
        exact iso.symm.map_rel_iff.mpr (starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩)
      have hadj2 : S.Adj v u₂ := by
        exact iso.symm.map_rel_iff.mpr (starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩)
      have hadj3 : S.Adj v u₃ := by
        exact iso.symm.map_rel_iff.mpr (starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩)
      let e1 : S.edgeSet := ⟨s(v, u₁), hadj1⟩
      let e2 : S.edgeSet := ⟨s(v, u₂), hadj2⟩
      let e3 : S.edgeSet := ⟨s(v, u₃), hadj3⟩
      have he_ne12 : e1 ≠ e2 := fun h ↦ by
        have := congrArg Subtype.val h; rw [Sym2.eq_iff] at this
        rcases this with ⟨_, h⟩ | ⟨h, _⟩
        · exact hne.2.2.2.1 h
        · exact hne.2.1 h
      have he_ne13 : e1 ≠ e3 := fun h ↦ by
        have := congrArg Subtype.val h; rw [Sym2.eq_iff] at this
        rcases this with ⟨_, h⟩ | ⟨h, _⟩
        · exact hne.2.2.2.2.1 h
        · exact hne.2.2.1 h
      have he_ne23 : e2 ≠ e3 := fun h ↦ by
        have := congrArg Subtype.val h; rw [Sym2.eq_iff] at this
        rcases this with ⟨_, h⟩ | ⟨h, _⟩
        · exact hne.2.2.2.2.2 h
        · exact hne.2.2.1 h
      have huniv : (Finset.univ : Finset S.edgeSet) = {e1, e2, e3} := by
        ext ⟨e_raw, he_mem⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, e1, e2, e3]
        constructor
        · intro _
          induction e_raw using Sym2.inductionOn with | _ a b =>
          have ha : a ∈ S.verts := S.edge_vert he_mem
          have hb : b ∈ S.verts := S.edge_vert he_mem.symm
          have hadj : (starGraph (0 : Fin 4)).Adj (iso ⟨a, ha⟩) (iso ⟨b, hb⟩) :=
            iso.map_rel_iff.mpr he_mem
          rw [starGraph_adj] at hadj
          rcases hadj.2 with h0 | h0
          · have ha0 : a = v := congrArg Subtype.val ((iso.symm_apply_eq).mpr h0.symm).symm
            have hb_ne : iso ⟨b, hb⟩ ≠ 0 := fun h ↦ hadj.1.symm (h.trans h0.symm)
            generalize hxb : iso ⟨b, hb⟩ = xb at hb_ne ⊢
            fin_cases xb
            · exact (hb_ne rfl).elim
            · have hb1 : b = u₁ :=
                congrArg Subtype.val ((iso.symm_apply_eq).mpr hxb.symm).symm
              exact Or.inl (by simp [ha0, hb1])
            · have hb2 : b = u₂ :=
                congrArg Subtype.val ((iso.symm_apply_eq).mpr hxb.symm).symm
              exact Or.inr (Or.inl (by simp [ha0, hb2]))
            · have hb3 : b = u₃ :=
                congrArg Subtype.val ((iso.symm_apply_eq).mpr hxb.symm).symm
              exact Or.inr (Or.inr (by simp [ha0, hb3]))
          · have hb0 : b = v := congrArg Subtype.val ((iso.symm_apply_eq).mpr h0.symm).symm
            have ha_ne : iso ⟨a, ha⟩ ≠ 0 := fun h ↦ hadj.1 (h.trans h0.symm)
            generalize hxa : iso ⟨a, ha⟩ = xa at ha_ne ⊢
            fin_cases xa
            · exact (ha_ne rfl).elim
            · have ha1 : a = u₁ :=
                congrArg Subtype.val ((iso.symm_apply_eq).mpr hxa.symm).symm
              exact Or.inl (by simp [ha1, hb0, Sym2.eq_swap])
            · have ha2 : a = u₂ :=
                congrArg Subtype.val ((iso.symm_apply_eq).mpr hxa.symm).symm
              exact Or.inr (Or.inl (by simp [ha2, hb0, Sym2.eq_swap]))
            · have ha3 : a = u₃ :=
                congrArg Subtype.val ((iso.symm_apply_eq).mpr hxa.symm).symm
              exact Or.inr (Or.inr (by simp [ha3, hb0, Sym2.eq_swap]))
        · intro _; exact Finset.mem_univ _
      rw [finsum_eq_sum_of_fintype, huniv, Finset.sum_insert (by simp [he_ne12, he_ne13]),
        Finset.sum_insert (by simp [he_ne23]), Finset.sum_singleton]
      ext k
      have hlam1 : lam e1 = val u₂ - val u₃ := by simp [lam, e1]
      have hlam2 : lam e2 = val u₃ - val u₁ := by
        simp [lam, e2, show s(v, u₁) ≠ s(v, u₂) from fun h ↦ he_ne12 (Subtype.ext h)]
      have hlam3 : lam e3 = val u₁ - val u₂ := by
        have h13 : s(v, u₁) ≠ s(v, u₃) := fun h ↦ he_ne13 (Subtype.ext h)
        have h23 : s(v, u₂) ≠ s(v, u₃) := fun h ↦ he_ne23 (Subtype.ext h)
        simp [lam, e3, h13, h23]
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlam1, hlam2, hlam3]
      change (val u₂ - val u₃) * ![1, val v + val u₁, val v * val u₁] k +
        ((val u₃ - val u₁) * ![1, val v + val u₂, val v * val u₂] k +
         (val u₁ - val u₂) * ![1, val v + val u₃, val v * val u₃] k) = 0
      fin_cases k <;> dsimp <;> ring
  have hle_rank := finrank_span_le_weakSaturationNumber w hw
  have hdim3 : Module.finrank ℚ (Submodule.span ℚ (Set.range w)) = 3 := by
    apply le_antisymm
    · exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ)
    · have hfull : Submodule.span ℚ (Set.range w) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        let v1 : Fin 3 → ℚ := w ⟨s(0, 1), by decide⟩
        let v2 : Fin 3 → ℚ := w ⟨s(0, 2), by decide⟩
        let v3 : Fin 3 → ℚ := w ⟨s(1, 2), by decide⟩
        have hv1 : v1 ∈ Submodule.span ℚ (Set.range w) := Submodule.subset_span ⟨_, rfl⟩
        have hv2 : v2 ∈ Submodule.span ℚ (Set.range w) := Submodule.subset_span ⟨_, rfl⟩
        have hv3 : v3 ∈ Submodule.span ℚ (Set.range w) := Submodule.subset_span ⟨_, rfl⟩
        have hv1' : v1 = ![1, 1, 0] := by
          ext k; fin_cases k <;> simp [v1, w, val]
        have hv2' : v2 = ![1, 2, 0] := by
          ext k; fin_cases k <;> simp [v2, w, val]
        have hv3' : v3 = ![1, 3, 2] := by
          ext k; fin_cases k <;> simp [v3, w, val]; norm_num
        have hx_eq : x = (2 * x 0 - x 1 + x 2 / 2) • v1 + (-x 0 + x 1 - x 2) • v2 +
            (x 2 / 2) • v3 := by
          ext k; rw [hv1', hv2', hv3']; fin_cases k <;> simp <;> ring
        rw [hx_eq]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2))
          (Submodule.smul_mem _ _ hv3)
      rw [hfull, finrank_top, Module.finrank_fin_fun]
  rw [hdim3] at hle_rank
  exact hle_rank

/-- Concrete witness on $K_4$: $m(K_4, 2) = 2$. -/
theorem neighborBootstrapNumber_top_fin_four_two :
    (⊤ : SimpleGraph (Fin 4)).neighborBootstrapNumber 2 = 2 := by
  have hge : 2 ≤ (⊤ : SimpleGraph (Fin 4)).neighborBootstrapNumber 2 := by
    have hcmp := (⊤ : SimpleGraph (Fin 4)).edgeBootstrapNumber_le_mul_neighborBootstrapNumber 2
    rw [edgeBootstrapNumber_top_fin_four_two] at hcmp
    omega
  exact le_antisymm neighborBootstrapNumber_top_fin_four_two_le hge

end Witnesses

end SimpleGraph
