/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.PDCode.TaitGraph.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Fintype.Perm

/-!
# Matrix Trace Identities and Crossing-Number and Writhe Recovery

This module proves the matrix trace identities at lengths `2` and `3`,
$2 \cdot CB_2(D) = \mathrm{tr}(\overline A_B(D) A_B(D))$ and
$6 \cdot CB_3(D) = \mathrm{tr}(\overline A_B(D)^3)$ (together with their white Tait-graph
analogues), and proves exact crossing-number and writhe recovery from
$(\partial_w \pm \partial_r) CB_2|_{w=r=1}$ and $(\partial_w \pm \partial_r) CW_2|_{w=r=1}$ on
reduced alternating diagrams, all under standard Lean axioms.

## Main declarations

* `KnotTheory.TaitGraph.Oriented.two_mul_cbPoly_two_eq_trace`,
  `KnotTheory.TaitGraph.Oriented.two_mul_cwPoly_two_eq_trace`.
* `KnotTheory.TaitGraph.Oriented.six_mul_cbPoly_three_eq_trace`,
  `KnotTheory.TaitGraph.Oriented.six_mul_cwPoly_three_eq_trace`.
* `KnotTheory.TaitGraph.Oriented.eval_pderiv_add_cbPoly_two`,
  `KnotTheory.TaitGraph.Oriented.eval_pderiv_sub_cbPoly_two`,
  `KnotTheory.TaitGraph.Oriented.eval_pderiv_add_cwPoly_two`,
  `KnotTheory.TaitGraph.Oriented.eval_pderiv_sub_cwPoly_two`.

## References

* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).
-/

public section

open TauCeti KnotTheory

private lemma two_mul_sum_edgeFinset_eq_trace_mul_adj {V R : Type*} [Fintype V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R) :
    (by classical exact 2 * ∑ e ∈ G.edgeFinset, w e) =
      ((Matrix.of fun u v ↦ if G.Adj u v then w s(u, v) else 0) * G.adjMatrix R).trace := by
  classical
  change 2 * ∑ e ∈ G.edgeFinset, w e =
    ∑ u : V, ((Matrix.of fun u v ↦ if G.Adj u v then w s(u, v) else 0) * G.adjMatrix R) u u
  simp_rw [Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
  have hpair :
      (∑ u : V, ∑ v : V,
        (if G.Adj u v then w s(u, v) else 0) * (if G.Adj v u then (1 : R) else 0)) =
      ∑ u : V, ∑ v : V, if G.Adj u v then w s(u, v) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp [huv, huv.symm]
    · simp [huv]
  rw [hpair]
  have hswap :
      (∑ u : V, ∑ v : V, if G.Adj u v then w s(u, v) else 0) =
        ∑ e ∈ G.edgeFinset,
          ∑ u : V, ∑ v : V, if G.Adj u v ∧ s(u, v) = e then w e else 0 := by
    trans ∑ u : V, ∑ v : V, ∑ e ∈ G.edgeFinset, if G.Adj u v ∧ s(u, v) = e then w e else 0
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v
      · have hm : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), Finset.sum_eq_single s(u, v)]
        · simp [hadj]
        · intro e _ hne; simp [hne.symm]
        · intro hnot; exact absurd hm hnot
      · simp [hadj]
    · calc
        (∑ u : V, ∑ v : V, ∑ e ∈ G.edgeFinset, if G.Adj u v ∧ s(u, v) = e then w e else 0)
            = ∑ u : V, ∑ e ∈ G.edgeFinset, ∑ v : V,
                if G.Adj u v ∧ s(u, v) = e then w e else 0 :=
              Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        _ = ∑ e ∈ G.edgeFinset, ∑ u : V, ∑ v : V,
                if G.Adj u v ∧ s(u, v) = e then w e else 0 := Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := G.ne_of_adj he
  have hinner :
      (∑ u : V, ∑ v : V, if G.Adj u v ∧ s(u, v) = s(a, b) then w s(a, b) else 0) =
        2 * w s(a, b) := by
    have hsplit :
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ s(u, v) = s(a, b) then w s(a, b) else 0) =
          (∑ u ∈ ({a, b} : Finset V), ∑ v ∈ ({a, b} : Finset V),
            if u ≠ v then w s(a, b) else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V))]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V))]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · simp
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨he, rfl⟩ h)]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab.symm h),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨he.symm, Sym2.eq_swap⟩ h)]
          · simp
        · intro v _ hv
          have hne : s(u, v) ≠ s(a, b) := fun h ↦ by
            have := h ▸ Sym2.mem_mk_right u v
            simp only [Sym2.mem_iff] at this
            exact hv (by simpa using this)
          simp [hne]
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hne : s(u, v) ≠ s(a, b) := fun h ↦ by
          have := h ▸ Sym2.mem_mk_left u v
          simp only [Sym2.mem_iff] at this
          exact hu (by simpa using this)
        simp [hne]
    rw [hsplit, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
    simp [hab, hab.symm, two_mul]
  exact hinner.symm

private lemma three_cycle_biUnion_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b c : V} {hab : G.Adj a b} {hbc : G.Adj b c} {hca : G.Adj c a}
    (hw : (SimpleGraph.Walk.cons hab
      (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hca .nil))).IsCycle) :
    (SimpleGraph.SimpleCycle.ofWalk
        (SimpleGraph.Walk.cons hab
          (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hca .nil)))
        hw).edges.biUnion Sym2.toFinset = {a, b, c} := by
  ext x
  simp only [Finset.mem_biUnion, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff,
    SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false, Sym2.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, rfl | rfl | rfl, hx⟩ <;> simp only [Sym2.mem_iff] at hx <;> tauto
  · rintro (rfl | rfl | rfl)
    · exact ⟨s(x, b), Or.inl rfl, Sym2.mem_mk_left x b⟩
    · exact ⟨s(x, c), Or.inr (Or.inl rfl), Sym2.mem_mk_left x c⟩
    · exact ⟨s(x, a), Or.inr (Or.inr rfl), Sym2.mem_mk_left x a⟩

private lemma three_cycle_edges_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {γ : G.SimpleCycle} (hγ : γ ∈ G.cyclesOfLength 3) :
    γ.edges = (γ.edges.biUnion Sym2.toFinset).sym2.filter (fun e ↦ ¬ e.IsDiag) := by
  rw [SimpleGraph.mem_cyclesOfLength] at hγ
  obtain ⟨a, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleGraph.SimpleCycle.length_ofWalk] at hγ
  rcases w with _ | ⟨hab, w₁⟩; · simp at hγ
  rcases w₁ with _ | ⟨hbc, w₂⟩; · simp at hγ
  rcases w₂ with _ | ⟨hca, w₃⟩; · simp at hγ
  rcases w₃ with _ | ⟨_, _⟩
  · rename_i b c
    rw [three_cycle_biUnion_eq hw]
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_filter,
      Finset.mem_sym2_iff, Sym2.mem_iff, Sym2.mk_isDiag_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (he | he | he)
      · refine ⟨fun z hz ↦ ?_, fun hxy ↦ ?_⟩
        · have hx := he ▸ Sym2.mem_mk_left x y
          have hy := he ▸ Sym2.mem_mk_right x y
          simp only [Sym2.mem_iff] at hx hy; rcases hz with rfl | rfl <;> tauto
        · subst hxy; rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hab.ne (h1.symm.trans h2)
          · exact hab.ne (h2.symm.trans h1)
      · refine ⟨fun z hz ↦ ?_, fun hxy ↦ ?_⟩
        · have hx := he ▸ Sym2.mem_mk_left x y
          have hy := he ▸ Sym2.mem_mk_right x y
          simp only [Sym2.mem_iff] at hx hy; rcases hz with rfl | rfl <;> tauto
        · subst hxy; rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hbc.ne (h1.symm.trans h2)
          · exact hbc.ne (h2.symm.trans h1)
      · refine ⟨fun z hz ↦ ?_, fun hxy ↦ ?_⟩
        · have hx := he ▸ Sym2.mem_mk_left x y
          have hy := he ▸ Sym2.mem_mk_right x y
          simp only [Sym2.mem_iff] at hx hy; rcases hz with rfl | rfl <;> tauto
        · subst hxy; rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hca.ne (h1.symm.trans h2)
          · exact hca.ne (h2.symm.trans h1)
    · rintro ⟨hmem, hxy⟩
      have hx := hmem x (Or.inl rfl)
      have hy := hmem y (Or.inr rfl)
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl rfl
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact Or.inl Sym2.eq_swap
      · exact absurd rfl hxy
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact absurd rfl hxy
  · simp at hγ

private lemma six_mul_sum_cyclesOfLength_three_eq_trace_pow_three {V R : Type*}
    [Fintype V] [DecidableEq V] [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → R) :
    6 * ∑ γ ∈ G.cyclesOfLength 3, ∏ e ∈ γ.edges, w e =
      ((Matrix.of fun u v ↦ if G.Adj u v then w s(u, v) else 0) ^ 3).trace := by
  let M : Matrix V V R := Matrix.of fun u v ↦ if G.Adj u v then w s(u, v) else 0
  have htrace :
      (M ^ 3).trace =
        ∑ p : V × V × V, if G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1 then
          w s(p.1, p.2.1) * w s(p.2.1, p.2.2) * w s(p.2.2, p.1) else 0 := by
    rw [pow_succ, pow_succ, pow_one]
    change ∑ u : V, ((M * M) * M) u u = _
    simp_rw [Matrix.mul_apply, M, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp_all [mul_assoc]
  rw [htrace, ← Finset.sum_filter]
  let toClique : V × V × V → Finset V := fun p ↦ {p.1, p.2.1, p.2.2}
  have hmaps : ∀ p ∈ Finset.univ.filter (fun p : V × V × V ↦
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1),
      toClique p ∈ G.cliqueFinset 3 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
    exact ⟨p.1, p.2.1, p.2.2, hp.1, hp.2.2.symm, hp.2.1, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hclique :
      (∑ s ∈ G.cliqueFinset 3,
          ∑ p ∈ (Finset.univ.filter (fun p : V × V × V ↦
              G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1)).filter
            (fun p ↦ toClique p = s),
            w s(p.1, p.2.1) * w s(p.2.1, p.2.2) * w s(p.2.2, p.1)) =
        6 * ∑ s ∈ G.cliqueFinset 3, ∏ e ∈ (s.sym2.filter fun e ↦ ¬ e.IsDiag), w e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    have hconst : ∀ p ∈ (Finset.univ.filter (fun p : V × V × V ↦
        G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1)).filter
        (fun p ↦ toClique p = s),
        w s(p.1, p.2.1) * w s(p.2.1, p.2.2) * w s(p.2.2, p.1) =
          ∏ e ∈ (s.sym2.filter fun e ↦ ¬ e.IsDiag), w e := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨h12, h23, h31⟩, rfl⟩
      have hne1 : s(p.1, p.2.1) ≠ s(p.2.1, p.2.2) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact h12.ne h'; exact h31.ne h'.symm]
      have hne2 : s(p.1, p.2.1) ≠ s(p.2.2, p.1) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
          [exact h12.ne h''.symm; exact h23.ne h'']
      have hne3 : s(p.2.1, p.2.2) ≠ s(p.2.2, p.1) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact h23.ne h'; exact h12.ne h'.symm]
      have hset : ((toClique p).sym2.filter fun e ↦ ¬ e.IsDiag) =
          {s(p.1, p.2.1), s(p.2.1, p.2.2), s(p.2.2, p.1)} := by
        ext e
        induction e using Sym2.ind with | _ x y =>
        simp only [toClique, Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_insert,
          Finset.mem_singleton, Sym2.mem_iff, Sym2.mk_isDiag_iff]
        constructor
        · rintro ⟨hmem, hxy⟩
          have hx := hmem x (Or.inl rfl)
          have hy := hmem y (Or.inr rfl)
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
          · exact absurd rfl hxy
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact absurd rfl hxy
        · rintro (he | he | he)
          · refine ⟨fun z hz ↦ ?_, fun hxy ↦ ?_⟩
            · have hx := he ▸ Sym2.mem_mk_left x y
              have hy := he ▸ Sym2.mem_mk_right x y
              simp only [Sym2.mem_iff] at hx hy; rcases hz with rfl | rfl <;> tauto
            · subst hxy; rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h12.ne (h1.symm.trans h2)
              · exact h12.ne (h2.symm.trans h1)
          · refine ⟨fun z hz ↦ ?_, fun hxy ↦ ?_⟩
            · have hx := he ▸ Sym2.mem_mk_left x y
              have hy := he ▸ Sym2.mem_mk_right x y
              simp only [Sym2.mem_iff] at hx hy; rcases hz with rfl | rfl <;> tauto
            · subst hxy; rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h23.ne (h1.symm.trans h2)
              · exact h23.ne (h2.symm.trans h1)
          · refine ⟨fun z hz ↦ ?_, fun hxy ↦ ?_⟩
            · have hx := he ▸ Sym2.mem_mk_left x y
              have hy := he ▸ Sym2.mem_mk_right x y
              simp only [Sym2.mem_iff] at hx hy; rcases hz with rfl | rfl <;> tauto
            · subst hxy; rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h31.ne (h1.symm.trans h2)
              · exact h31.ne (h2.symm.trans h1)
      rw [hset, Finset.prod_insert (by simp [hne1, hne2]), Finset.prod_insert (by simp [hne3]),
        Finset.prod_singleton, mul_assoc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_fib :
        ((Finset.univ.filter (fun p : V × V × V ↦
            G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1)).filter
          (fun p ↦ toClique p = s)).card = 6 := by
      have hcard6 : Fintype.card (Fin 3 ≃ s) = 6 := by
        have e : s ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [hs.card_eq])
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin 3)) e), Fintype.card_perm,
          Fintype.card_fin]
        decide
      rw [← hcard6]
      refine Finset.card_bij (fun p hp ↦
        Equiv.ofBijective (fun i : Fin 3 ↦ ⟨![p.1, p.2.1, p.2.2] i, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [← hp.2]
          fin_cases i <;> simp [toClique]⟩) ?_) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨h12, h23, h31⟩, rfl⟩
        have hinj : Function.Injective (fun i : Fin 3 ↦ (⟨![p.1, p.2.1, p.2.2] i, by
            fin_cases i <;> simp [toClique]⟩ : toClique p)) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [h12.ne, h23.ne, h31.ne, h12.ne.symm,
            h23.ne.symm, h31.ne.symm]
        exact (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hs.card_eq]⟩
      · exact fun _ _ ↦ Finset.mem_univ _
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg (fun f ↦ (f 0).val) heq)
          (Prod.ext (congrArg (fun f ↦ (f 1).val) heq) (congrArg (fun f ↦ (f 2).val) heq))
      · intro σ _
        refine ⟨(σ 0, σ 1, σ 2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h12 : (σ 0 : V) ≠ σ 1 := Subtype.coe_ne_coe.mpr (σ.injective.ne (by decide))
          have h23 : (σ 1 : V) ≠ σ 2 := Subtype.coe_ne_coe.mpr (σ.injective.ne (by decide))
          have h31 : (σ 2 : V) ≠ σ 0 := Subtype.coe_ne_coe.mpr (σ.injective.ne (by decide))
          refine ⟨⟨hs.isClique (σ 0).property (σ 1).property h12, hs.isClique (σ 1).property
              (σ 2).property h23,
            hs.isClique (σ 2).property (σ 0).property h31⟩, ?_⟩
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [toClique, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> simp
          · rw [hs.card_eq]
            simp [toClique, h12, h23, h31.symm, Finset.card_insert_of_notMem]
        · ext i
          fin_cases i <;> rfl
    simp [hcard_fib]
  have hsum :
      ∑ γ ∈ G.cyclesOfLength 3, ∏ e ∈ γ.edges, w e =
        ∑ s ∈ G.cliqueFinset 3, ∏ e ∈ (s.sym2.filter fun e ↦ ¬ e.IsDiag), w e := by
    refine Finset.sum_bij (fun γ _ ↦ γ.edges.biUnion Sym2.toFinset) ?_ ?_ ?_ ?_
    · intro γ hγ
      rw [SimpleGraph.mem_cyclesOfLength] at hγ
      obtain ⟨a, c, hc, rfl⟩ := γ.exists_ofWalk_eq
      rw [SimpleGraph.SimpleCycle.length_ofWalk] at hγ
      rcases c with _ | ⟨hab, c₁⟩; · simp at hγ
      rcases c₁ with _ | ⟨hbc, c₂⟩; · simp at hγ
      rcases c₂ with _ | ⟨hca, c₃⟩; · simp at hγ
      rcases c₃ with _ | ⟨_, _⟩
      · rename_i b c
        rw [three_cycle_biUnion_eq hc, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
        exact ⟨a, b, c, hab, hca.symm, hbc, rfl⟩
      · simp at hγ
    · intro γ₁ hγ₁ γ₂ hγ₂ heq
      apply SimpleGraph.SimpleCycle.ext
      rw [three_cycle_edges_eq hγ₁, three_cycle_edges_eq hγ₂, heq]
    · intro s hs
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
      let cw : G.Walk a a :=
        SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hac.symm .nil))
      have hcw : cw.IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, ?_⟩
        · simp [hbc.ne, hab.ne.symm, hac.ne.symm]
        · simp [SimpleGraph.Walk.edges_cons, hab.ne, hbc.ne, hac.ne]
      refine ⟨SimpleGraph.SimpleCycle.ofWalk cw hcw, ?_, ?_⟩
      · rw [SimpleGraph.mem_cyclesOfLength, SimpleGraph.SimpleCycle.length_ofWalk]
        rfl
      · exact three_cycle_biUnion_eq hcw
    · intro γ hγ
      congr 1
      exact three_cycle_edges_eq hγ
  rw [hclique, hsum]

namespace KnotTheory.TaitGraph.Oriented

open TauCeti KnotTheory KnotTheory.TaitGraph

section TraceFormulas

variable {n : ℕ}

/-- Matrix trace formula at length `2` on the black Tait graph:
`2 * cbPoly D hAlt 2 = (blackWeightedAdjMatrix D hAlt * AB).trace`. -/
theorem two_mul_cbPoly_two_eq_trace (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    2 * cbPoly D hAlt 2 =
      (blackWeightedAdjMatrix D hAlt *
        (blackTaitGraph D.toPDCode hAlt).adjMatrix (MvPolynomial (Fin 2) ℤ)).trace := by
  rw [cbPoly_two, blackWeightedAdjMatrix_def]
  exact two_mul_sum_edgeFinset_eq_trace_mul_adj (blackTaitGraph D.toPDCode hAlt)
    (blackEdgeWeight D hAlt)

/-- Matrix trace formula at length `2` on the white Tait graph:
`2 * cwPoly D hAlt 2 = (whiteWeightedAdjMatrix D hAlt * AW).trace`. -/
theorem two_mul_cwPoly_two_eq_trace (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    2 * cwPoly D hAlt 2 =
      (whiteWeightedAdjMatrix D hAlt *
        (whiteTaitGraph D.toPDCode hAlt).adjMatrix (MvPolynomial (Fin 2) ℤ)).trace := by
  rw [cwPoly_two, whiteWeightedAdjMatrix_def]
  exact two_mul_sum_edgeFinset_eq_trace_mul_adj (whiteTaitGraph D.toPDCode hAlt)
    (whiteEdgeWeight D hAlt)

/-- Matrix trace formula at length `3` on the black Tait graph:
`6 * cbPoly D hAlt 3 = (blackWeightedAdjMatrix D hAlt ^ 3).trace`. -/
theorem six_mul_cbPoly_three_eq_trace (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    6 * cbPoly D hAlt 3 = (blackWeightedAdjMatrix D hAlt ^ 3).trace := by
  rw [cbPoly_of_two_lt D hAlt (by decide), blackWeightedAdjMatrix_def]
  exact six_mul_sum_cyclesOfLength_three_eq_trace_pow_three (blackTaitGraph D.toPDCode hAlt)
    (blackEdgeWeight D hAlt)

/-- Matrix trace formula at length `3` on the white Tait graph:
`6 * cwPoly D hAlt 3 = (whiteWeightedAdjMatrix D hAlt ^ 3).trace`. -/
theorem six_mul_cwPoly_three_eq_trace (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    6 * cwPoly D hAlt 3 = (whiteWeightedAdjMatrix D hAlt ^ 3).trace := by
  rw [cwPoly_of_two_lt D hAlt (by decide), whiteWeightedAdjMatrix_def]
  exact six_mul_sum_cyclesOfLength_three_eq_trace_pow_three (whiteTaitGraph D.toPDCode hAlt)
    (whiteEdgeWeight D hAlt)

private lemma eval_one_pderiv_prod_crossingWeight (D : OrientedPDCode n) (s : Finset (Fin n))
    (k : Fin 2) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv k (∏ i ∈ s, crossingWeight D i)) =
      ∑ i ∈ s, MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv k (crossingWeight D i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, MvPolynomial.pderiv_mul, map_add, map_mul,
      map_mul, eval_one_crossingWeight D,
      show MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (∏ i ∈ s, crossingWeight D i) = 1 from by
        rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ eval_one_crossingWeight D i,
      mul_one, one_mul, ih]

private lemma eval_pderiv_add_edgeSum {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedPDCode n) (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin n → Sym2 V) (hf : ∀ i : Fin n, f i ∈ G.edgeFinset)
    (w : Sym2 V → MvPolynomial (Fin 2) ℤ)
    (hw : ∀ e ∈ G.edgeFinset,
      w e = ∏ i ∈ Finset.univ.filter (fun i ↦ f i = e), crossingWeight D i) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (∑ e ∈ G.edgeFinset, w e) +
          MvPolynomial.pderiv 1 (∑ e ∈ G.edgeFinset, w e)) = n := by
  rw [map_add, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  have hterm :
      (∑ e ∈ G.edgeFinset,
        (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (MvPolynomial.pderiv 0 (w e)) +
          MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (MvPolynomial.pderiv 1 (w e)))) =
        ∑ e ∈ G.edgeFinset, ∑ i ∈ Finset.univ.filter (fun i ↦ f i = e), (1 : ℤ) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hw e he, eval_one_pderiv_prod_crossingWeight, eval_one_pderiv_prod_crossingWeight,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [crossingWeight_def]; split_ifs <;> simp [cwrW_def, cwrR_def]
  rw [hterm, Finset.sum_fiberwise_of_maps_to fun i _ ↦ hf i]
  simp

private lemma eval_pderiv_sub_edgeSum {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedPDCode n) (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin n → Sym2 V) (hf : ∀ i : Fin n, f i ∈ G.edgeFinset)
    (w : Sym2 V → MvPolynomial (Fin 2) ℤ)
    (hw : ∀ e ∈ G.edgeFinset,
      w e = ∏ i ∈ Finset.univ.filter (fun i ↦ f i = e), crossingWeight D i) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (∑ e ∈ G.edgeFinset, w e) -
          MvPolynomial.pderiv 1 (∑ e ∈ G.edgeFinset, w e)) = D.writhe := by
  rw [map_sub, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  have hterm :
      (∑ e ∈ G.edgeFinset,
        (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (MvPolynomial.pderiv 0 (w e)) -
          MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (MvPolynomial.pderiv 1 (w e)))) =
        ∑ e ∈ G.edgeFinset, ∑ i ∈ Finset.univ.filter (fun i ↦ f i = e), D.crossingSign i := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hw e he, eval_one_pderiv_prod_crossingWeight, eval_one_pderiv_prod_crossingWeight,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [crossingWeight_def]
    rcases D.crossingSign_eq_one_or_neg_one i with h | h <;> simp [h, cwrW_def, cwrR_def]
  rw [hterm, Finset.sum_fiberwise_of_maps_to fun i _ ↦ hf i, OrientedPDCode.writhe_def]

/-- Crossing-number recovery from $CB_2$:
$(\partial_w + \partial_r) CB_2(D; w, r)\big|_{w = r = 1} = n$ on any reduced alternating
diagram. -/
theorem eval_pderiv_add_cbPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (hRed : D.toPDCode.IsReduced) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (cbPoly D hAlt 2) + MvPolynomial.pderiv 1 (cbPoly D hAlt 2)) =
      n := by
  rw [cbPoly_two]
  refine eval_pderiv_add_edgeSum D (blackTaitGraph D.toPDCode hAlt)
    (blackCrossingFaces D.toPDCode hAlt) (fun i ↦ ?_) (blackEdgeWeight D hAlt) fun e he ↦ ?_
  · rw [SimpleGraph.mem_edgeFinset]
    have hnd := IsReduced.not_isDiag_blackCrossingFaces hRed hAlt i
    generalize hcf : blackCrossingFaces D.toPDCode hAlt i = cf at hnd ⊢
    induction cf using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet, blackTaitGraph_adj]
    exact ⟨by simpa using hnd, i, hcf⟩
  · rw [SimpleGraph.mem_edgeFinset] at he
    rw [blackEdgeWeight_def, ite_eq_right_iff.mpr fun hd ↦
      absurd hd ((blackTaitGraph D.toPDCode hAlt).not_isDiag_of_mem_edgeSet he)]

/-- Writhe recovery from $CB_2$:
$(\partial_w - \partial_r) CB_2(D; w, r)\big|_{w = r = 1} = w(D)$ on any reduced alternating
diagram. -/
theorem eval_pderiv_sub_cbPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (hRed : D.toPDCode.IsReduced) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (cbPoly D hAlt 2) - MvPolynomial.pderiv 1 (cbPoly D hAlt 2)) =
      D.writhe := by
  rw [cbPoly_two]
  refine eval_pderiv_sub_edgeSum D (blackTaitGraph D.toPDCode hAlt)
    (blackCrossingFaces D.toPDCode hAlt) (fun i ↦ ?_) (blackEdgeWeight D hAlt) fun e he ↦ ?_
  · rw [SimpleGraph.mem_edgeFinset]
    have hnd := IsReduced.not_isDiag_blackCrossingFaces hRed hAlt i
    generalize hcf : blackCrossingFaces D.toPDCode hAlt i = cf at hnd ⊢
    induction cf using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet, blackTaitGraph_adj]
    exact ⟨by simpa using hnd, i, hcf⟩
  · rw [SimpleGraph.mem_edgeFinset] at he
    rw [blackEdgeWeight_def, ite_eq_right_iff.mpr fun hd ↦
      absurd hd ((blackTaitGraph D.toPDCode hAlt).not_isDiag_of_mem_edgeSet he)]

/-- Crossing-number recovery from $CW_2$:
$(\partial_w + \partial_r) CW_2(D; w, r)\big|_{w = r = 1} = n$ on any reduced alternating
diagram. -/
theorem eval_pderiv_add_cwPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (hRed : D.toPDCode.IsReduced) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (cwPoly D hAlt 2) + MvPolynomial.pderiv 1 (cwPoly D hAlt 2)) =
      n := by
  rw [cwPoly_two]
  refine eval_pderiv_add_edgeSum D (whiteTaitGraph D.toPDCode hAlt)
    (whiteCrossingFaces D.toPDCode hAlt) (fun i ↦ ?_) (whiteEdgeWeight D hAlt) fun e he ↦ ?_
  · rw [SimpleGraph.mem_edgeFinset]
    have hnd := IsReduced.not_isDiag_whiteCrossingFaces hRed hAlt i
    generalize hcf : whiteCrossingFaces D.toPDCode hAlt i = cf at hnd ⊢
    induction cf using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet, whiteTaitGraph_adj]
    exact ⟨by simpa using hnd, i, hcf⟩
  · rw [SimpleGraph.mem_edgeFinset] at he
    rw [whiteEdgeWeight_def, ite_eq_right_iff.mpr fun hd ↦
      absurd hd ((whiteTaitGraph D.toPDCode hAlt).not_isDiag_of_mem_edgeSet he)]

/-- Writhe recovery from $CW_2$:
$(\partial_w - \partial_r) CW_2(D; w, r)\big|_{w = r = 1} = w(D)$ on any reduced alternating
diagram. -/
theorem eval_pderiv_sub_cwPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (hRed : D.toPDCode.IsReduced) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (cwPoly D hAlt 2) - MvPolynomial.pderiv 1 (cwPoly D hAlt 2)) =
      D.writhe := by
  rw [cwPoly_two]
  refine eval_pderiv_sub_edgeSum D (whiteTaitGraph D.toPDCode hAlt)
    (whiteCrossingFaces D.toPDCode hAlt) (fun i ↦ ?_) (whiteEdgeWeight D hAlt) fun e he ↦ ?_
  · rw [SimpleGraph.mem_edgeFinset]
    have hnd := IsReduced.not_isDiag_whiteCrossingFaces hRed hAlt i
    generalize hcf : whiteCrossingFaces D.toPDCode hAlt i = cf at hnd ⊢
    induction cf using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet, whiteTaitGraph_adj]
    exact ⟨by simpa using hnd, i, hcf⟩
  · rw [SimpleGraph.mem_edgeFinset] at he
    rw [whiteEdgeWeight_def, ite_eq_right_iff.mpr fun hd ↦
      absurd hd ((whiteTaitGraph D.toPDCode hAlt).not_isDiag_of_mem_edgeSet he)]

end TraceFormulas

end KnotTheory.TaitGraph.Oriented

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.OrientedPDCode

section CompatShims

variable {n : ℕ}

theorem two_mul_cbPoly_two_eq_trace (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    2 * D.cbPoly hAlt 2 =
      (D.blackWeightedAdjMatrix hAlt *
        (D.toPDCode.blackTaitGraph hAlt).adjMatrix (MvPolynomial (Fin 2) ℤ)).trace :=
  KnotTheory.TaitGraph.Oriented.two_mul_cbPoly_two_eq_trace D hAlt

theorem two_mul_cwPoly_two_eq_trace (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    2 * D.cwPoly hAlt 2 =
      (D.whiteWeightedAdjMatrix hAlt *
        (D.toPDCode.whiteTaitGraph hAlt).adjMatrix (MvPolynomial (Fin 2) ℤ)).trace :=
  KnotTheory.TaitGraph.Oriented.two_mul_cwPoly_two_eq_trace D hAlt

theorem six_mul_cbPoly_three_eq_trace (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    6 * D.cbPoly hAlt 3 = (D.blackWeightedAdjMatrix hAlt ^ 3).trace :=
  KnotTheory.TaitGraph.Oriented.six_mul_cbPoly_three_eq_trace D hAlt

theorem six_mul_cwPoly_three_eq_trace (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    6 * D.cwPoly hAlt 3 = (D.whiteWeightedAdjMatrix hAlt ^ 3).trace :=
  KnotTheory.TaitGraph.Oriented.six_mul_cwPoly_three_eq_trace D hAlt

theorem eval_pderiv_add_cbPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (hRed : D.toPDCode.IsReduced) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (D.cbPoly hAlt 2) + MvPolynomial.pderiv 1 (D.cbPoly hAlt 2)) =
      n :=
  KnotTheory.TaitGraph.Oriented.eval_pderiv_add_cbPoly_two D hAlt hRed

theorem eval_pderiv_sub_cbPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (hRed : D.toPDCode.IsReduced) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (D.cbPoly hAlt 2) - MvPolynomial.pderiv 1 (D.cbPoly hAlt 2)) =
      D.writhe :=
  KnotTheory.TaitGraph.Oriented.eval_pderiv_sub_cbPoly_two D hAlt hRed

theorem eval_pderiv_add_cwPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (hRed : D.toPDCode.IsReduced) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (D.cwPoly hAlt 2) + MvPolynomial.pderiv 1 (D.cwPoly hAlt 2)) =
      n :=
  KnotTheory.TaitGraph.Oriented.eval_pderiv_add_cwPoly_two D hAlt hRed

theorem eval_pderiv_sub_cwPoly_two (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating)
    (hRed : D.toPDCode.IsReduced) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.pderiv 0 (D.cwPoly hAlt 2) - MvPolynomial.pderiv 1 (D.cwPoly hAlt 2)) =
      D.writhe :=
  KnotTheory.TaitGraph.Oriented.eval_pderiv_sub_cwPoly_two D hAlt hRed

end CompatShims

end TauCeti.OrientedPDCode
