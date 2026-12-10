/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.OneSix

/-!
# Covering Families with Edge Multiplicities at Most 4

This is the covering step of Lemma 9 in Zhu, *Every nice graph is (1,5)-choosable*,
`arXiv:2104.05410`, stated for abstract vertex data (`algCh_four_of_data`).

For a good subset `J`, the covering family of `OneSix` uses every path `(t, i, σᵢ t)`. Here some
vertices `i ∉ J` (the set `NC`) are *non-cyclic*: they carry two neighbours `x i ≠ y i` in `J`
with `σᵢ (x i) = y i`, and the path starting at `x i` is left out. Then the edges `i x i` and
`i y i` are used once instead of twice, which leaves room for

* the triangle through `i = i_e` for an edge `e = {y i, x i}` inside `J`,
* the edge covering an isolated edge of `G - J` at `i`, placed on `i x i`,
* an extra path `(y i₁, i₁, i₂, y i₂)` through an isolated edge `i₁ i₂` of `G - J`.

The condition on `ψ` in Corollary 1 holds when every vertex of `J` with a private neighbour sees a
neighbour `o` with both paths through it, or ends an extra path (`hwit`).
-/

@[expose] public section

open Finset MvPolynomial

namespace PaperLib.ZhuOneFive

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)} {J : Finset V}

theorem card_filter_eq_zero_of {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p]
    (h : ∀ x ∈ s, ¬ p x) : (s.filter p).card = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr h)

theorem exists_of_card_filter_ne_zero {α : Type*} {s : Finset α} {p : α → Prop}
    [DecidablePred p] (h : (s.filter p).card ≠ 0) : ∃ x ∈ s, p x := by
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

omit [Fintype V] [DecidableEq V] in
theorem sym2_eq_of_notMem_mem {x y x' y' : V} (hx : x ∉ J) (_hy : y ∈ J) (hy' : y' ∈ J)
    (h : s(x, y) = s(x', y')) : x = x' ∧ y = y' := by
  rcases Sym2.eq_iff.mp h with h | ⟨h₁, -⟩
  · exact h
  · exact absurd (h₁ ▸ hy') hx

omit [Fintype V] [DecidableEq V] in
/-- Two isolated edges of `G - J` with a common vertex are equal. -/
theorem edgesJ2_eq_of_mem {e e' : Sym2 V} (he : e ∈ edgesJ2 E J) (he' : e' ∈ edgesJ2 E J)
    {v : V} (hv : v ∈ e) (hv' : v ∈ e') : e = e' := by
  by_contra hne
  exact (mem_edgesJ2.mp he').2 e (mem_edgesJ2.mp he).1 hne v hv' hv

/-- Lemma 9 (Zhu), the covering step: abstract vertex data giving a covering family with edge
multiplicities at most `4`. -/
theorem algCh_four_of_data (hE : Nice E) (hJ : IsGood E J) (h₁ : AlgCh (edgesJ1 E J) 4)
    (ie : Sym2 V → V) (hinj : Set.InjOn ie (edgesJ4 E J))
    (hie : ∀ e ∈ edgesJ4 E J, ie e ∉ J ∧ ∀ w ∈ e, s(ie e, w) ∈ E ∧ privN E J w = ∅)
    (NC : Finset V) (x y : V → V)
    (hNC : ∀ i ∈ NC, i ∉ J ∧ x i ∈ nJ E J i ∧ y i ∈ nJ E J i ∧ x i ≠ y i)
    (hT : ∀ g ∈ edgesJ4 E J,
      ie g ∈ NC ∧ x (ie g) = (Quot.out g).2 ∧ y (ie g) = (Quot.out g).1)
    (iE jE : Sym2 V → V) (hiE : ∀ e ∈ edgesJ2 E J, iE e ∈ e)
    (hjE : ∀ e ∈ edgesJ2 E J, jE e ∈ nJ E J (iE e))
    (hcov : ∀ e ∈ edgesJ2 E J, 2 ≤ (nJ E J (iE e)).card → iE e ∈ NC ∧ jE e = x (iE e))
    (P₂ : Finset (Sym2 V)) (i₁ i₂ : Sym2 V → V)
    (hP₂ : ∀ e ∈ P₂, e ∈ edgesJ2 E J ∧ s(i₁ e, i₂ e) = e ∧ i₁ e ∈ NC ∧ i₂ e ∈ NC ∧
      y (i₁ e) ≠ y (i₂ e) ∧ ∀ g ∈ edgesJ4 E J, ie g ≠ i₁ e ∧ ie g ≠ i₂ e)
    (hwit : ∀ j ∈ J, (privN E J j).Nonempty →
      (∃ o ∈ nOut E J j, 2 ≤ (nJ E J o).card ∧ (o ∉ NC ∨ (j ≠ x o ∧ j ≠ y o))) ∨
      ∃ e ∈ P₂, y (i₁ e) = j ∨ y (i₂ e) = j) :
    AlgCh E 4 := by
  have : Nonempty V := ⟨(Quot.out hJ.touch.choose).1⟩
  set ga : Sym2 V → V := fun e ↦ (Quot.out e).1 with hga
  set gb : Sym2 V → V := fun e ↦ (Quot.out e).2 with hgb
  have hab : ∀ e, s(ga e, gb e) = e := quot_out_eq
  have ha4 : ∀ e ∈ edgesJ4 E J, ga e ∈ J := fun e he ↦
    (mem_edgesJ4.mp he).2 _ (Sym2.out_fst_mem e)
  have hb4 : ∀ e ∈ edgesJ4 E J, gb e ∈ J := fun e he ↦
    (mem_edgesJ4.mp he).2 _ (Sym2.out_snd_mem e)
  have habne : ∀ e ∈ edgesJ4 E J, ga e ≠ gb e := fun e he h ↦
    hE.ne (by rw [hab e]; exact (mem_edgesJ4.mp he).1) h
  have hNC2 : ∀ i ∈ NC, 2 ≤ (nJ E J i).card := fun i hi ↦
    one_lt_card.mpr ⟨x i, (hNC i hi).2.1, y i, (hNC i hi).2.2.1, (hNC i hi).2.2.2⟩
  -- the permutations
  have hσ : ∀ i, ∃ σ : Equiv.Perm V, (∀ t ∈ nJ E J i, σ t ∈ nJ E J i ∧
      σ.symm t ∈ nJ E J i ∧ (2 ≤ (nJ E J i).card → σ t ≠ t)) ∧ (i ∈ NC → σ (x i) = y i) := by
    intro i
    by_cases h : i ∈ NC
    · obtain ⟨-, hx, hy, hxy⟩ := hNC i h
      obtain ⟨σ, hσx, hσT⟩ := exists_perm_fpf hx hy hxy
      exact ⟨σ, fun t ht ↦ ⟨(hσT t ht).1, (hσT t ht).2.1, fun _ ↦ (hσT t ht).2.2⟩,
        fun _ ↦ hσx⟩
    · by_cases h2 : 2 ≤ (nJ E J i).card
      · obtain ⟨x', hx, y', hy, hxy⟩ := one_lt_card.mp h2
        obtain ⟨σ, -, hσT⟩ := exists_perm_fpf hx hy hxy
        exact ⟨σ, fun t ht ↦ ⟨(hσT t ht).1, (hσT t ht).2.1, fun _ ↦ (hσT t ht).2.2⟩,
          fun h' ↦ absurd h' h⟩
      · exact ⟨1, fun t ht ↦ ⟨ht, ht, fun h' ↦ absurd h' h2⟩, fun h' ↦ absurd h' h⟩
  choose σ hσ using hσ
  -- the paths
  set P₁ : Finset (V × V) := univ.filter fun p ↦ p.1 ∉ J ∧ 2 ≤ (nJ E J p.1).card ∧
    p.2 ∈ nJ E J p.1 ∧ ¬ (p.1 ∈ NC ∧ p.2 = x p.1) with hP₁
  have mem_P₁ : ∀ {p : V × V}, p ∈ P₁ ↔ p.1 ∉ J ∧ 2 ≤ (nJ E J p.1).card ∧
      p.2 ∈ nJ E J p.1 ∧ ¬ (p.1 ∈ NC ∧ p.2 = x p.1) := by
    intro p; simp [P₁]
  set P : Finset ((V × V) ⊕ Sym2 V) := P₁.disjSum P₂ with hP
  set st : (V × V) ⊕ Sym2 V → V := Sum.elim Prod.snd fun e ↦ y (i₁ e) with hst
  set l : (V × V) ⊕ Sym2 V → List V :=
    Sum.elim (fun p ↦ [p.1, σ p.1 p.2]) (fun e ↦ [i₁ e, i₂ e, y (i₂ e)]) with hl
  set K₄ : Sym2 V → Sym2 V →₀ ℕ := fun e ↦ walkK [ga e, gb e, ie e, ga e] with hK₄
  have hend₁ : ∀ p : V × V, pathEnd st l (Sum.inl p) = σ p.1 p.2 := fun p ↦ rfl
  have hend₂ : ∀ e : Sym2 V, pathEnd st l (Sum.inr e) = y (i₂ e) := fun e ↦ rfl
  have hσJ : ∀ p ∈ P₁, σ p.1 p.2 ∈ nJ E J p.1 := fun p hp ↦
    ((hσ p.1).1 _ (mem_P₁.mp hp).2.2.1).1
  have hP1 : ∀ p ∈ P₁, p.1 ∉ J := fun p hp ↦ (mem_P₁.mp hp).1
  have hP2 : ∀ p ∈ P₁, p.2 ∈ J := fun p hp ↦ (mem_nJ.mp (mem_P₁.mp hp).2.2.1).1
  have hP3 : ∀ p ∈ P₁, σ p.1 p.2 ∈ J := fun p hp ↦ (mem_nJ.mp (hσJ p hp)).1
  have hie4 : ∀ e ∈ edgesJ4 E J, ie e ∉ J := fun e he ↦ (hie e he).1
  have hNCJ : ∀ i ∈ NC, i ∉ J := fun i hi ↦ (hNC i hi).1
  have hxJ : ∀ i ∈ NC, x i ∈ J := fun i hi ↦ (mem_nJ.mp (hNC i hi).2.1).1
  have hyJ : ∀ i ∈ NC, y i ∈ J := fun i hi ↦ (mem_nJ.mp (hNC i hi).2.2.1).1
  have hiE2 : ∀ e ∈ edgesJ2 E J, iE e ∉ J := fun e he ↦
    (mem_outEdges.mp (mem_edgesJ2.mp he).1).2 _ (hiE e he)
  have hjEJ : ∀ e ∈ edgesJ2 E J, jE e ∈ J := fun e he ↦ (mem_nJ.mp (hjE e he)).1
  have hP₂E : ∀ e ∈ P₂, e ∈ E := fun e he ↦
    (mem_outEdges.mp (mem_edgesJ2.mp (hP₂ e he).1).1).1
  -- the edge multiplicities of the covering family
  set C : Sym2 V → ℕ := fun f ↦
    ((edgesJ2 E J).filter fun e ↦ s(iE e, jE e) = f).card +
      2 * ((P₁.filter fun p ↦ s(p.2, p.1) = f).card +
        (P₁.filter fun p ↦ s(p.1, σ p.1 p.2) = f).card +
        (P₂.filter fun e ↦ s(y (i₁ e), i₁ e) = f).card +
        (P₂.filter fun e ↦ s(i₁ e, i₂ e) = f).card +
        (P₂.filter fun e ↦ s(i₂ e, y (i₂ e)) = f).card) +
      (((edgesJ4 E J).filter fun e ↦ s(ga e, gb e) = f).card +
        ((edgesJ4 E J).filter fun e ↦ s(gb e, ie e) = f).card +
        ((edgesJ4 E J).filter fun e ↦ s(ie e, ga e) = f).card) with hC
  have hcovK : ∀ f, coverK J E iE jE P st l K₄ f = C f := by
    intro f
    simp only [coverK, K₄, l, st, P, C, walkK, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, sum_add_distrib, sum_boole,
      Nat.cast_id, add_zero, sum_disjSum, Sum.elim_inl, Sum.elim_inr]
    ring
  -- the bound at an edge with exactly one end in `J`
  have hmix : ∀ p q, p ∉ J → q ∈ J → C s(p, q) ≤ 4 := by
    intro p q hp hq
    simp only [C]
    set c₁ := ((edgesJ2 E J).filter fun e ↦ s(iE e, jE e) = s(p, q)).card
    set c₂ := (P₁.filter fun r ↦ s(r.2, r.1) = s(p, q)).card
    set c₃ := (P₁.filter fun r ↦ s(r.1, σ r.1 r.2) = s(p, q)).card
    set c₄ := (P₂.filter fun e ↦ s(y (i₁ e), i₁ e) = s(p, q)).card
    set c₅ := (P₂.filter fun e ↦ s(i₁ e, i₂ e) = s(p, q)).card
    set c₆ := (P₂.filter fun e ↦ s(i₂ e, y (i₂ e)) = s(p, q)).card
    set c₇ := ((edgesJ4 E J).filter fun e ↦ s(ga e, gb e) = s(p, q)).card
    set c₈ := ((edgesJ4 E J).filter fun e ↦ s(gb e, ie e) = s(p, q)).card
    set c₉ := ((edgesJ4 E J).filter fun e ↦ s(ie e, ga e) = s(p, q)).card
    have h₁ : c₁ ≤ 1 := by
      refine card_le_one.mpr fun e he e' he' ↦ ?_
      rw [mem_filter] at he he'
      have h := (sym2_eq_of_notMem_mem (hiE2 e he.1) (hjEJ e he.1) hq he.2).1
      have h' := (sym2_eq_of_notMem_mem (hiE2 e' he'.1) (hjEJ e' he'.1) hq he'.2).1
      exact edgesJ2_eq_of_mem he.1 he'.1 (hiE e he.1) (h'.trans h.symm ▸ hiE e' he'.1)
    have h₁z : c₁ ≠ 0 → 2 ≤ (nJ E J p).card → p ∈ NC ∧ q = x p := by
      intro h hn
      obtain ⟨e, he, hef⟩ := exists_of_card_filter_ne_zero h
      obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hiE2 e he) (hjEJ e he) hq hef
      exact hcov e he hn
    have h₂ : c₂ ≤ 1 := by
      refine card_le_one.mpr fun r hr r' hr' ↦ ?_
      rw [mem_filter, Sym2.eq_swap] at hr hr'
      obtain ⟨h₁, h₂⟩ := sym2_eq_of_notMem_mem (hP1 r hr.1) (hP2 r hr.1) hq hr.2
      obtain ⟨h₁', h₂'⟩ := sym2_eq_of_notMem_mem (hP1 r' hr'.1) (hP2 r' hr'.1) hq hr'.2
      exact Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
    have h₂z : c₂ ≠ 0 → 2 ≤ (nJ E J p).card ∧ ¬ (p ∈ NC ∧ q = x p) := by
      intro h
      obtain ⟨r, hr, hrf⟩ := exists_of_card_filter_ne_zero h
      rw [Sym2.eq_swap] at hrf
      obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hP1 r hr) (hP2 r hr) hq hrf
      exact ⟨(mem_P₁.mp hr).2.1, (mem_P₁.mp hr).2.2.2⟩
    have h₃ : c₃ ≤ 1 := by
      refine card_le_one.mpr fun r hr r' hr' ↦ ?_
      rw [mem_filter] at hr hr'
      obtain ⟨h₁, h₂⟩ := sym2_eq_of_notMem_mem (hP1 r hr.1) (hP3 r hr.1) hq hr.2
      obtain ⟨h₁', h₂'⟩ := sym2_eq_of_notMem_mem (hP1 r' hr'.1) (hP3 r' hr'.1) hq hr'.2
      have e₁ := h₁.trans h₁'.symm
      rw [e₁] at h₂
      exact Prod.ext e₁ ((σ r'.1).injective (h₂.trans h₂'.symm))
    have h₃z : c₃ ≠ 0 → 2 ≤ (nJ E J p).card ∧ ¬ (p ∈ NC ∧ q = y p) := by
      intro h
      obtain ⟨r, hr, hrf⟩ := exists_of_card_filter_ne_zero h
      obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hP1 r hr) (hP3 r hr) hq hrf
      refine ⟨(mem_P₁.mp hr).2.1, fun ⟨hNCr, hy⟩ ↦ (mem_P₁.mp hr).2.2.2 ⟨hNCr, ?_⟩⟩
      rw [← (hσ r.1).2 hNCr] at hy
      exact (σ r.1).injective hy
    have h₄z : c₄ ≠ 0 → p ∈ NC ∧ q = y p ∧ ∀ g ∈ edgesJ4 E J, ie g ≠ p := by
      intro h
      obtain ⟨e, he, hef⟩ := exists_of_card_filter_ne_zero h
      rw [Sym2.eq_swap] at hef
      have hNC1 := (hP₂ e he).2.2.1
      obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hNCJ _ hNC1) (hyJ _ hNC1) hq hef
      exact ⟨hNC1, rfl, fun g hg ↦ ((hP₂ e he).2.2.2.2.2 g hg).1⟩
    have h₆z : c₆ ≠ 0 → p ∈ NC ∧ q = y p ∧ ∀ g ∈ edgesJ4 E J, ie g ≠ p := by
      intro h
      obtain ⟨e, he, hef⟩ := exists_of_card_filter_ne_zero h
      have hNC2' := (hP₂ e he).2.2.2.1
      obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hNCJ _ hNC2') (hyJ _ hNC2') hq hef
      exact ⟨hNC2', rfl, fun g hg ↦ ((hP₂ e he).2.2.2.2.2 g hg).2⟩
    have h₄₆ : c₄ + c₆ ≤ 1 := by
      have hu : ∀ e ∈ P₂, ∀ e' ∈ P₂, p ∈ e → p ∈ e' → e = e' := fun e he e' he' h h' ↦
        edgesJ2_eq_of_mem (hP₂ e he).1 (hP₂ e' he').1 h h'
      have k₄ : c₄ ≤ 1 := by
        refine card_le_one.mpr fun e he e' he' ↦ ?_
        rw [mem_filter, Sym2.eq_swap] at he he'
        have h := (sym2_eq_of_notMem_mem (hNCJ _ (hP₂ e he.1).2.2.1)
          (hyJ _ (hP₂ e he.1).2.2.1) hq he.2).1
        have h' := (sym2_eq_of_notMem_mem (hNCJ _ (hP₂ e' he'.1).2.2.1)
          (hyJ _ (hP₂ e' he'.1).2.2.1) hq he'.2).1
        refine hu e he.1 e' he'.1 ?_ ?_
        · rw [← (hP₂ e he.1).2.1, ← h]; exact Sym2.mem_mk_left _ _
        · rw [← (hP₂ e' he'.1).2.1, ← h']; exact Sym2.mem_mk_left _ _
      have k₆ : c₆ ≤ 1 := by
        refine card_le_one.mpr fun e he e' he' ↦ ?_
        rw [mem_filter] at he he'
        have h := (sym2_eq_of_notMem_mem (hNCJ _ (hP₂ e he.1).2.2.2.1)
          (hyJ _ (hP₂ e he.1).2.2.2.1) hq he.2).1
        have h' := (sym2_eq_of_notMem_mem (hNCJ _ (hP₂ e' he'.1).2.2.2.1)
          (hyJ _ (hP₂ e' he'.1).2.2.2.1) hq he'.2).1
        refine hu e he.1 e' he'.1 ?_ ?_
        · rw [← (hP₂ e he.1).2.1, ← h]; exact Sym2.mem_mk_right _ _
        · rw [← (hP₂ e' he'.1).2.1, ← h']; exact Sym2.mem_mk_right _ _
      by_contra hc
      have hc₄ : c₄ ≠ 0 := by omega
      have hc₆ : c₆ ≠ 0 := by omega
      obtain ⟨e, he, hef⟩ := exists_of_card_filter_ne_zero hc₄
      obtain ⟨e', he', hef'⟩ := exists_of_card_filter_ne_zero hc₆
      rw [Sym2.eq_swap] at hef
      have h := (sym2_eq_of_notMem_mem (hNCJ _ (hP₂ e he).2.2.1)
        (hyJ _ (hP₂ e he).2.2.1) hq hef).1
      have h' := (sym2_eq_of_notMem_mem (hNCJ _ (hP₂ e' he').2.2.2.1)
        (hyJ _ (hP₂ e' he').2.2.2.1) hq hef').1
      have hee : e = e' := hu e he e' he'
        (by rw [← (hP₂ e he).2.1, ← h]; exact Sym2.mem_mk_left _ _)
        (by rw [← (hP₂ e' he').2.1, ← h']; exact Sym2.mem_mk_right _ _)
      subst hee
      refine hE.1 e (hP₂E e he) ?_
      rw [← (hP₂ e he).2.1, h, h']
      exact Sym2.mk_isDiag_iff.mpr rfl
    have h₅ : c₅ = 0 := card_filter_eq_zero_of fun e he h ↦
      hNCJ _ (hP₂ e he).2.2.2.1 (by
        rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
        · exact h ▸ hq
        · exact absurd (h ▸ hq) (hNCJ _ (hP₂ e he).2.2.1))
    have h₇ : c₇ = 0 := card_filter_eq_zero_of fun e he h ↦
      hp ((mem_edgesJ4.mp he).2 p (by rw [← hab e, h]; exact Sym2.mem_mk_left _ _))
    have h₈ : c₈ ≤ 1 := by
      refine card_le_one.mpr fun e he e' he' ↦ ?_
      rw [mem_filter, Sym2.eq_swap] at he he'
      exact hinj he.1 he'.1 ((sym2_eq_of_notMem_mem (hie4 e he.1) (hb4 e he.1) hq he.2).1.trans
        (sym2_eq_of_notMem_mem (hie4 e' he'.1) (hb4 e' he'.1) hq he'.2).1.symm)
    have h₈z : c₈ ≠ 0 → p ∈ NC ∧ q = x p := by
      intro h
      obtain ⟨e, he, hef⟩ := exists_of_card_filter_ne_zero h
      rw [Sym2.eq_swap] at hef
      obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hie4 e he) (hb4 e he) hq hef
      exact ⟨(hT e he).1, (hT e he).2.1.symm⟩
    have h₉ : c₉ ≤ 1 := by
      refine card_le_one.mpr fun e he e' he' ↦ ?_
      rw [mem_filter] at he he'
      exact hinj he.1 he'.1 ((sym2_eq_of_notMem_mem (hie4 e he.1) (ha4 e he.1) hq he.2).1.trans
        (sym2_eq_of_notMem_mem (hie4 e' he'.1) (ha4 e' he'.1) hq he'.2).1.symm)
    have h₉z : c₉ ≠ 0 → p ∈ NC ∧ q = y p ∧ ∃ g ∈ edgesJ4 E J, ie g = p := by
      intro h
      obtain ⟨e, he, hef⟩ := exists_of_card_filter_ne_zero h
      obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hie4 e he) (ha4 e he) hq hef
      exact ⟨(hT e he).1, (hT e he).2.2.symm, e, he, rfl⟩
    have zero_of : ∀ {c : ℕ} {P : Prop}, (c ≠ 0 → P) → ¬ P → c = 0 := fun h hn ↦
      by_contra fun hc ↦ hn (h hc)
    by_cases hn : 2 ≤ (nJ E J p).card
    · by_cases hpNC : p ∈ NC
      · have hxy := (hNC p hpNC).2.2.2
        by_cases hqx : q = x p
        · have z₂ := zero_of h₂z fun h ↦ h.2 ⟨hpNC, hqx⟩
          have z₄ := zero_of h₄z fun h ↦ hxy (hqx.symm.trans h.2.1)
          have z₆ := zero_of h₆z fun h ↦ hxy (hqx.symm.trans h.2.1)
          have z₉ := zero_of h₉z fun h ↦ hxy (hqx.symm.trans h.2.1)
          omega
        by_cases hqy : q = y p
        · have z₁ := zero_of h₁z fun h ↦ hqx (h hn).2
          have z₃ := zero_of h₃z fun h ↦ h.2 ⟨hpNC, hqy⟩
          have z₈ := zero_of h₈z fun h ↦ hqx h.2
          by_cases h46 : c₄ + c₆ = 0
          · omega
          · have z₉ : c₉ = 0 := zero_of h₉z fun ⟨_, _, g, hg, hgp⟩ ↦ by
              by_cases hc₄ : c₄ = 0
              · exact (h₆z (by omega)).2.2 g hg hgp
              · exact (h₄z hc₄).2.2 g hg hgp
            omega
        · have z₁ := zero_of h₁z fun h ↦ hqx (h hn).2
          have z₄ := zero_of h₄z fun h ↦ hqy h.2.1
          have z₆ := zero_of h₆z fun h ↦ hqy h.2.1
          have z₈ := zero_of h₈z fun h ↦ hqx h.2
          have z₉ := zero_of h₉z fun h ↦ hqy h.2.1
          omega
      · have z₁ := zero_of h₁z fun h ↦ hpNC (h hn).1
        have z₄ := zero_of h₄z fun h ↦ hpNC h.1
        have z₆ := zero_of h₆z fun h ↦ hpNC h.1
        have z₈ := zero_of h₈z fun h ↦ hpNC h.1
        have z₉ := zero_of h₉z fun h ↦ hpNC h.1
        omega
    · have z₂ := zero_of h₂z fun h ↦ hn h.1
      have z₃ := zero_of h₃z fun h ↦ hn h.1
      have z₄ := zero_of h₄z fun h ↦ hn (hNC2 p h.1)
      have z₆ := zero_of h₆z fun h ↦ hn (hNC2 p h.1)
      have z₈ := zero_of h₈z fun h ↦ hn (hNC2 p h.1)
      have z₉ := zero_of h₉z fun h ↦ hn (hNC2 p h.1)
      omega
  have hbound : ∀ f, C f ≤ 4 := by
    intro f
    induction f using Sym2.ind with
    | h p q =>
    by_cases hp : p ∈ J
    · by_cases hq : q ∈ J
      · -- both ends in `J`: only the edge of a triangle inside `J`
        have hin : ∀ {u w : V}, s(u, w) = s(p, q) → u ∈ J ∧ w ∈ J := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hp, hq⟩
          · exact ⟨hq, hp⟩
        have h₇ : ((edgesJ4 E J).filter fun e ↦ s(ga e, gb e) = s(p, q)).card ≤ 1 := by
          refine card_le_one.mpr fun e he e' he' ↦ ?_
          rw [mem_filter, hab] at he he'
          exact he.2.trans he'.2.symm
        simp only [C, card_filter_eq_zero_of fun e he h ↦ hiE2 e he (hin h).1,
          card_filter_eq_zero_of fun r hr h ↦ hP1 r hr (hin h).2,
          card_filter_eq_zero_of fun r hr h ↦ hP1 r hr (hin h).1,
          card_filter_eq_zero_of fun e he h ↦ hNCJ _ (hP₂ e he).2.2.1 (hin h).2,
          card_filter_eq_zero_of fun e he h ↦ hNCJ _ (hP₂ e he).2.2.1 (hin h).1,
          card_filter_eq_zero_of fun e he h ↦ hNCJ _ (hP₂ e he).2.2.2.1 (hin h).1,
          card_filter_eq_zero_of fun e he h ↦ hie4 e he (hin h).2,
          card_filter_eq_zero_of fun e he h ↦ hie4 e he (hin h).1]
        omega
      · rw [Sym2.eq_swap]; exact hmix q p hq hp
    · by_cases hq : q ∈ J
      · exact hmix p q hp hq
      · -- both ends outside `J`: only the middle edge of an extra path
        have hout : ∀ {u w : V}, s(u, w) = s(p, q) → u ∉ J ∧ w ∉ J := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hp, hq⟩
          · exact ⟨hq, hp⟩
        have h₅ : (P₂.filter fun e ↦ s(i₁ e, i₂ e) = s(p, q)).card ≤ 1 := by
          refine card_le_one.mpr fun e he e' he' ↦ ?_
          obtain ⟨he1, he2⟩ := mem_filter.mp he
          obtain ⟨he1', he2'⟩ := mem_filter.mp he'
          rw [(hP₂ _ he1).2.1] at he2
          rw [(hP₂ _ he1').2.1] at he2'
          exact he2.trans he2'.symm
        simp only [C, card_filter_eq_zero_of fun e he h ↦ (hout h).2 (hjEJ e he),
          card_filter_eq_zero_of fun r hr h ↦ (hout h).1 (hP2 r hr),
          card_filter_eq_zero_of fun r hr h ↦ (hout h).2 (hP3 r hr),
          card_filter_eq_zero_of fun e he h ↦ (hout h).1 (hyJ _ (hP₂ e he).2.2.1),
          card_filter_eq_zero_of fun e he h ↦ (hout h).2 (hyJ _ (hP₂ e he).2.2.2.1),
          card_filter_eq_zero_of fun e he h ↦ (hout h).1 (ha4 e he),
          card_filter_eq_zero_of fun e he h ↦ (hout h).1 (hb4 e he),
          card_filter_eq_zero_of fun e he h ↦ (hout h).2 (ha4 e he)]
        omega
  refine algCh_of_cover hE.1 h₁ iE jE hiE hjEJ (fun e he ↦ (mem_nJ.mp (hjE e he)).2) P st l
    ?_ ?_ ?_ ?_ ?_ K₄ (fun e _ w hw ↦ ?_) (fun e he f hf ↦ ?_) (fun f ↦ (hcovK f).trans_le
    (hbound f)) ?_
  · rintro (r | e) hr
    · exact hP2 r (inl_mem_disjSum.mp hr)
    · exact hyJ _ (hP₂ e (inr_mem_disjSum.mp hr)).2.2.1
  · rintro (r | e) hr
    · rw [hend₁]; exact hP3 r (inl_mem_disjSum.mp hr)
    · rw [hend₂]; exact hyJ _ (hP₂ e (inr_mem_disjSum.mp hr)).2.2.2.1
  · rintro (r | e) hr
    · have hr := inl_mem_disjSum.mp hr
      rw [hend₁]
      exact (((hσ r.1).1 _ (mem_P₁.mp hr).2.2.1).2.2 (mem_P₁.mp hr).2.1).symm
    · rw [hend₂]; exact (hP₂ e (inr_mem_disjSum.mp hr)).2.2.2.2.1
  · rintro (r | e) hr
    · have hr := inl_mem_disjSum.mp hr
      simp only [st, l, Sum.elim_inl, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨by rw [Sym2.eq_swap]; exact (mem_nJ.mp (mem_P₁.mp hr).2.2.1).2,
        (mem_nJ.mp (hσJ r hr)).2⟩
    · have he := hP₂ e (inr_mem_disjSum.mp hr)
      simp only [st, l, Sum.elim_inr, List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨?_, by rw [he.2.1]; exact hP₂E e (inr_mem_disjSum.mp hr),
        (mem_nJ.mp (hNC _ he.2.2.2.1).2.2.1).2⟩
      rw [Sym2.eq_swap]; exact (mem_nJ.mp (hNC _ he.2.2.1).2.2.1).2
  · -- the condition on `ψ`
    rw [Finsupp.le_def]
    intro j
    simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
      sum_add_distrib, sum_boole, Nat.cast_id, P, sum_disjSum, hend₁, hend₂, st,
      Sum.elim_inl, Sum.elim_inr]
    change ((edgesJ3 E J).filter fun e ↦ jEnd J e = j).card ≤
      (P₁.filter fun p ↦ p.2 = j).card + (P₂.filter fun e ↦ y (i₁ e) = j).card +
        ((P₁.filter fun p ↦ σ p.1 p.2 = j).card + (P₂.filter fun e ↦ y (i₂ e) = j).card)
    by_cases hjJ : j ∉ J
    · rw [card_filter_eq_zero_of (p := fun e ↦ jEnd J e = j)
        fun e he h ↦ hjJ (h ▸ (jEnd_spec he).1)]
      exact Nat.zero_le _
    push Not at hjJ
    have h₁ : ((edgesJ3 E J).filter fun e ↦ jEnd J e = j).card ≤ (nOut E J j).card := by
      refine (card_le_card fun e he ↦ ?_).trans (card_image_le (f := fun o ↦ s(j, o)))
      obtain ⟨he, hje⟩ := mem_filter.mp he
      obtain ⟨-, o, ho, hoe⟩ := jEnd_spec he
      rw [hje] at hoe
      exact mem_image.mpr ⟨o, mem_nOut.mpr ⟨ho, hoe ▸ (mem_edgesJ3.mp he).1⟩, hoe.symm⟩
    set F₁ := (nOut E J j).filter fun o ↦ 2 ≤ (nJ E J o).card with hF₁
    set F₂ := (nOut E J j).filter fun o ↦ ¬ 2 ≤ (nJ E J o).card with hF₂
    have hsplit : F₁.card + F₂.card = (nOut E J j).card :=
      card_filter_add_card_filter_not _
    have hjo : ∀ o ∈ nOut E J j, j ∈ nJ E J o := fun o ho ↦
      mem_nJ.mpr ⟨hjJ, by rw [Sym2.eq_swap]; exact (mem_nOut.mp ho).2⟩
    have hF₂priv : F₂ ⊆ privN E J j := by
      intro o ho
      obtain ⟨ho, hc⟩ := mem_filter.mp ho
      refine mem_privN.mpr ⟨(mem_nOut.mp ho).1, (mem_nOut.mp ho).2,
        eq_singleton_iff_unique_mem.mpr ⟨hjo o ho, fun x hx ↦ ?_⟩⟩
      exact card_le_one.mp (by omega) x hx j (hjo o ho)
    have hF₂le : F₂.card ≤ 1 := (card_le_card hF₂priv).trans (hJ.priv j hjJ)
    set FA := F₁.filter fun o ↦ (o, j) ∈ P₁
    set FB := F₁.filter fun o ↦ (o, (σ o).symm j) ∈ P₁
    have hA : FA.card ≤ (P₁.filter fun p ↦ p.2 = j).card :=
      card_le_card_of_injOn (fun o ↦ (o, j)) (by
        intro o ho; exact mem_filter.mpr ⟨(mem_filter.mp ho).2, rfl⟩)
        (fun o _ o' _ h ↦ (Prod.mk.inj h).1)
    have hB : FB.card ≤ (P₁.filter fun p ↦ σ p.1 p.2 = j).card :=
      card_le_card_of_injOn (fun o ↦ (o, (σ o).symm j)) (by
        intro o ho; exact mem_filter.mpr ⟨(mem_filter.mp ho).2, Equiv.apply_symm_apply _ _⟩)
        (fun o _ o' _ h ↦ (Prod.mk.inj h).1)
    have hbase : ∀ o ∈ F₁, ∀ t ∈ nJ E J o, ((o, t) ∈ P₁ ↔ ¬ (o ∈ NC ∧ t = x o)) := by
      intro o ho t ht
      obtain ⟨ho, hc⟩ := mem_filter.mp ho
      simp only [mem_P₁]
      exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨(mem_nOut.mp ho).1, hc, ht, h⟩⟩
    have hsymm : ∀ o ∈ F₁, (σ o).symm j ∈ nJ E J o := fun o ho ↦
      ((hσ o).1 j (hjo o (mem_filter.mp ho).1)).2.1
    have hcovAB : F₁ ⊆ FA ∪ FB := by
      intro o ho
      suffices h' : (o, j) ∈ P₁ ∨ (o, (σ o).symm j) ∈ P₁ by
        rcases h' with h' | h'
        · exact mem_union_left _ (mem_filter.mpr ⟨ho, h'⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨ho, h'⟩)
      rw [hbase o ho j (hjo o (mem_filter.mp ho).1), hbase o ho _ (hsymm o ho)]
      by_contra h
      push Not at h
      obtain ⟨⟨-, hjx⟩, -, hjx'⟩ := h
      have hfix := ((hσ o).1 j (hjo o (mem_filter.mp ho).1)).2.2 (mem_filter.mp ho).2
      apply hfix
      rw [← hjx] at hjx'
      rw [Equiv.symm_apply_eq] at hjx'
      exact hjx'.symm
    have hAB := (card_le_card hcovAB).trans (card_union_le _ _)
    by_cases hF₂0 : F₂.card = 0
    · omega
    · have hpriv : (privN E J j).Nonempty := by
        obtain ⟨o, ho⟩ := card_pos.mp (Nat.pos_of_ne_zero hF₂0)
        exact ⟨o, hF₂priv ho⟩
      rcases hwit j hjJ hpriv with ⟨o, ho, ho2, hoc⟩ | ⟨e, he, hej⟩
      · have hoF : o ∈ F₁ := mem_filter.mpr ⟨ho, ho2⟩
        have hoA : o ∈ FA := mem_filter.mpr ⟨hoF, (hbase o hoF j (hjo o ho)).mpr fun h ↦ by
          rcases hoc with h' | h'
          · exact h' h.1
          · exact h'.1 h.2⟩
        have hoB : o ∈ FB := mem_filter.mpr ⟨hoF, (hbase o hoF _ (hsymm o hoF)).mpr fun h ↦ by
          rcases hoc with h' | h'
          · exact h' h.1
          · apply h'.2
            rw [← (hσ o).2 h.1, ← h.2, Equiv.apply_symm_apply]⟩
        have hI : 1 ≤ (FA ∩ FB).card := card_pos.mpr ⟨o, mem_inter.mpr ⟨hoA, hoB⟩⟩
        have hU := card_union_add_card_inter FA FB
        have hcU := card_le_card hcovAB
        omega
      · have hC : 1 ≤ (P₂.filter fun e ↦ y (i₁ e) = j).card +
            (P₂.filter fun e ↦ y (i₂ e) = j).card := by
          rcases hej with h | h
          · have := (card_pos (s := P₂.filter fun e ↦ y (i₁ e) = j)).mpr
              ⟨e, mem_filter.mpr ⟨he, h⟩⟩
            omega
          · have := (card_pos (s := P₂.filter fun e ↦ y (i₂ e) = j)).mpr
              ⟨e, mem_filter.mpr ⟨he, h⟩⟩
            omega
        omega
  · rcases Sym2.mem_iff.mp (show w ∈ s(ga e, gb e) by rwa [hab e]) with rfl | rfl
    · exact (X_mem_edgeW_triangle _ _ _).1
    · exact (X_mem_edgeW_triangle _ _ _).2
  · have heE := (mem_edgesJ4.mp he).1
    have n₁ : s(ga e, gb e) ≠ f := fun h ↦ hf (by rw [← h, hab]; exact heE)
    have n₂ : s(gb e, ie e) ≠ f := fun h ↦ hf (by
      rw [← h, Sym2.eq_swap]; exact ((hie e he).2 _ (Sym2.out_snd_mem e)).1)
    have n₃ : s(ie e, ga e) ≠ f := fun h ↦ hf (by
      rw [← h]; exact ((hie e he).2 _ (Sym2.out_fst_mem e)).1)
    simp [K₄, walkK_triangle, n₁, n₂, n₃]
  · intro f hf
    rw [hcovK f]
    have hout : ∀ w ∈ f, w ∉ J := (mem_outEdges.mp (mem_edgesJ1.mp hf).1).2
    have hin : ∀ {u w : V}, s(u, w) = f → u ∉ J ∧ w ∉ J := fun h ↦
      ⟨hout _ (h ▸ Sym2.mem_mk_left _ _), hout _ (h ▸ Sym2.mem_mk_right _ _)⟩
    have hmid : ∀ e ∈ P₂, s(i₁ e, i₂ e) ≠ f := fun e he h ↦ by
      rw [(hP₂ e he).2.1] at h
      subst h
      exact (mem_edgesJ1.mp hf).2 (mem_edgesJ2.mp (hP₂ e he).1).2
    simp only [C, card_filter_eq_zero_of fun e he h ↦ (hin h).2 (hjEJ e he),
      card_filter_eq_zero_of fun r hr h ↦ (hin h).1 (hP2 r hr),
      card_filter_eq_zero_of fun r hr h ↦ (hin h).2 (hP3 r hr),
      card_filter_eq_zero_of fun e he h ↦ (hin h).1 (hyJ _ (hP₂ e he).2.2.1),
      card_filter_eq_zero_of fun e he h ↦ hmid e he h,
      card_filter_eq_zero_of fun e he h ↦ (hin h).2 (hyJ _ (hP₂ e he).2.2.2.1),
      card_filter_eq_zero_of fun e he h ↦ (hin h).1 (ha4 e he),
      card_filter_eq_zero_of fun e he h ↦ (hin h).1 (hb4 e he),
      card_filter_eq_zero_of fun e he h ↦ (hin h).2 (ha4 e he)]

end PaperLib.ZhuOneFive
