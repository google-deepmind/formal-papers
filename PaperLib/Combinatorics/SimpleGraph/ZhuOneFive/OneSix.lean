/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.GoodSubset
import Mathlib.GroupTheory.Perm.List

/-!
# Every Nice Graph is Algebraically (1,6)-Choosable

This is Lemma 4 and Theorem 2 of Zhu, *Every nice graph is (1,5)-choosable*, `arXiv:2104.05410`.

For a good subset `J` (`IsGood`), the covering family is built as in the paper. For every vertex
`i ∉ J` with at least two neighbours in `J` we fix a fixed-point-free permutation `σ i` of those
neighbours and take the paths `(j, i, σ i j)`. When `i = i_e` for an edge `e = {a, b}` inside `J`,
`σ i b = a` and the path starting at `b` is left out. Each edge inside `J` is covered by the
triangle through `i_e`, and each isolated edge of `G - J` by one edge to `J`. The edge
multiplicities of the doubled family are at most `5` (Lemma 4), so Corollary 1 (`algCh_of_cover`)
and induction on the number of edges give `algCh_five` (Theorem 2).
-/

@[expose] public section

open Finset MvPolynomial

namespace PaperLib.ZhuOneFive

variable {V : Type*}

/-! ### 1. Fixed-Point-Free Permutations and Triangles -/

theorem exists_perm_fpf {T : Finset V} {x y : V} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) :
    ∃ σ : Equiv.Perm V, σ x = y ∧ ∀ t ∈ T, σ t ∈ T ∧ σ.symm t ∈ T ∧ σ t ≠ t := by
  classical
  set l := x :: y :: ((T.erase x).erase y).toList
  have hl : l.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_toList _⟩⟩
    · simp [hxy]
    · simp
  have hmem : ∀ t, t ∈ l ↔ t ∈ T := by
    intro t
    simp only [l, List.mem_cons, mem_toList, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨-, -, h⟩) <;> assumption
    · intro ht
      by_cases h₁ : t = x
      · exact Or.inl h₁
      by_cases h₂ : t = y
      · exact Or.inr (Or.inl h₂)
      exact Or.inr (Or.inr ⟨h₂, h₁, ht⟩)
  refine ⟨l.formPerm, List.formPerm_apply_head x y _ hl, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (hmem _).mp (List.formPerm_apply_mem_of_mem ((hmem t).mpr ht))
  · rw [← hmem, ← List.formPerm_mem_iff_mem, Equiv.apply_symm_apply]
    exact (hmem t).mpr ht
  · exact (List.formPerm_apply_mem_ne_self_iff _ hl t ((hmem t).mpr ht)).mpr (by simp [l])

theorem walkK_triangle (a b i : V) :
    walkK [a, b, i, a] =
      Finsupp.single s(a, b) 1 + Finsupp.single s(b, i) 1 + Finsupp.single s(i, a) 1 := by
  simp only [walkK, add_zero, add_assoc]

theorem X_mem_edgeW_triangle (a b i : V) :
    X a ∈ edgeW (walkK [a, b, i, a]) ∧ X b ∈ edgeW (walkK [a, b, i, a]) := by
  have half : ∀ (v : V) (K : Sym2 V →₀ ℕ),
      X v - (-1) ^ 3 * X v ∈ edgeW K → (X v : MvPolynomial V ℝ) ∈ edgeW K := fun v K h ↦ by
    have e : X v - (-1) ^ 3 * X v = (2 : ℝ) • (X v : MvPolynomial V ℝ) := by
      rw [two_smul]; ring
    rw [e] at h
    have := Submodule.smul_mem _ (1 / 2 : ℝ) h
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
  refine ⟨half a _ (walk_mem_edgeW a [b, i, a]), half b _ ?_⟩
  have h := walk_mem_edgeW b [i, a, b]
  have e : walkK [b, i, a, b] = walkK [a, b, i, a] := by
    simp only [walkK]; abel
  rwa [e] at h

/-! ### 2. Lemma 4 -/

variable [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)} {J : Finset V}

/-- **Lemma 4** (Zhu) together with Corollary 1: if `J` is good and `G_{J,1}` is algebraically
`(1,6)`-choosable, then so is `G`. -/
theorem algCh_five_of_isGood (hE : Nice E) (hJ : IsGood E J) (h₁ : AlgCh (edgesJ1 E J) 5) :
    AlgCh E 5 := by
  obtain ⟨ie, hinj, hie⟩ := hJ.tri
  have : Nonempty V := ⟨(Quot.out hJ.touch.choose).1⟩
  set a : Sym2 V → V := fun e ↦ (Quot.out e).1 with ha_def
  set b : Sym2 V → V := fun e ↦ (Quot.out e).2 with hb_def
  have hab : ∀ e, s(a e, b e) = e := quot_out_eq
  have ha4 : ∀ e ∈ edgesJ4 E J, a e ∈ J := fun e he ↦
    (mem_edgesJ4.mp he).2 _ (Sym2.out_fst_mem e)
  have hb4 : ∀ e ∈ edgesJ4 E J, b e ∈ J := fun e he ↦
    (mem_edgesJ4.mp he).2 _ (Sym2.out_snd_mem e)
  have habne : ∀ e ∈ edgesJ4 E J, a e ≠ b e := fun e he h ↦
    hE.ne (by rw [hab e]; exact (mem_edgesJ4.mp he).1) h
  have hia : ∀ e ∈ edgesJ4 E J, a e ∈ nJ E J (ie e) := fun e he ↦
    mem_nJ.mpr ⟨ha4 e he, ((hie e he).2 _ (Sym2.out_fst_mem e)).1⟩
  have hib : ∀ e ∈ edgesJ4 E J, b e ∈ nJ E J (ie e) := fun e he ↦
    mem_nJ.mpr ⟨hb4 e he, ((hie e he).2 _ (Sym2.out_snd_mem e)).1⟩
  -- the permutations
  have hσ : ∀ i, ∃ σ : Equiv.Perm V, (∀ t ∈ nJ E J i, σ t ∈ nJ E J i ∧
      σ.symm t ∈ nJ E J i ∧ (2 ≤ (nJ E J i).card → σ t ≠ t)) ∧
      ∀ e ∈ edgesJ4 E J, ie e = i → σ (b e) = a e := by
    intro i
    by_cases h : ∃ e ∈ edgesJ4 E J, ie e = i
    · obtain ⟨e, he, rfl⟩ := h
      obtain ⟨σ, hσb, hσT⟩ := exists_perm_fpf (hib e he) (hia e he) (habne e he).symm
      refine ⟨σ, fun t ht ↦ ⟨(hσT t ht).1, (hσT t ht).2.1, fun _ ↦ (hσT t ht).2.2⟩,
        fun e' he' hie' ↦ ?_⟩
      rw [hinj he' he hie']; exact hσb
    · push Not at h
      by_cases h2 : 2 ≤ (nJ E J i).card
      · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h2
        obtain ⟨σ, -, hσT⟩ := exists_perm_fpf hx hy hxy
        exact ⟨σ, fun t ht ↦ ⟨(hσT t ht).1, (hσT t ht).2.1, fun _ ↦ (hσT t ht).2.2⟩,
          fun e he hie' ↦ absurd hie' (h e he)⟩
      · exact ⟨1, fun t ht ↦ ⟨ht, ht, fun h' ↦ absurd h' h2⟩,
          fun e he hie' ↦ absurd hie' (h e he)⟩
  choose σ hσ using hσ
  -- the edges covering `E_{J,2}`
  have hj2 : ∀ e ∈ edgesJ2 E J, ∃ j, j ∈ nJ E J (a e) := fun e he ↦
    hJ.cover₂ e he _ (Sym2.out_fst_mem e)
  choose! jE hjE using hj2
  -- the paths
  set P : Finset (V × V) := univ.filter fun p ↦ p.1 ∉ J ∧ 2 ≤ (nJ E J p.1).card ∧
    p.2 ∈ nJ E J p.1 ∧ ∀ e ∈ edgesJ4 E J, ie e = p.1 → p.2 ≠ b e with hP
  have mem_P : ∀ {p : V × V}, p ∈ P ↔ p.1 ∉ J ∧ 2 ≤ (nJ E J p.1).card ∧
      p.2 ∈ nJ E J p.1 ∧ ∀ e ∈ edgesJ4 E J, ie e = p.1 → p.2 ≠ b e := by
    intro p; simp [P]
  set l : V × V → List V := fun p ↦ [p.1, σ p.1 p.2] with hl
  set K₄ : Sym2 V → Sym2 V →₀ ℕ := fun e ↦ walkK [a e, b e, ie e, a e] with hK₄
  have hσJ : ∀ p ∈ P, σ p.1 p.2 ∈ nJ E J p.1 := fun p hp ↦
    ((hσ p.1).1 _ (mem_P.mp hp).2.2.1).1
  -- the edge multiplicities of the covering family
  have hcov : ∀ f, coverK J E a jE P Prod.snd l K₄ f =
      ((edgesJ2 E J).filter fun e ↦ s(a e, jE e) = f).card +
      2 * ((P.filter fun p ↦ s(p.2, p.1) = f).card +
        (P.filter fun p ↦ s(p.1, σ p.1 p.2) = f).card) +
      (((edgesJ4 E J).filter fun e ↦ s(a e, b e) = f).card +
        ((edgesJ4 E J).filter fun e ↦ s(b e, ie e) = f).card +
        ((edgesJ4 E J).filter fun e ↦ s(ie e, a e) = f).card) := by
    intro f
    simp only [coverK, K₄, l, walkK, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, sum_add_distrib, sum_boole,
      Nat.cast_id, add_zero]
    ring
  have oneJ : ∀ {x y x' y' : V}, x ∉ J → y ∈ J → x' ∉ J → y' ∈ J → s(x, y) = s(x', y') →
      x = x' ∧ y = y' := by
    intro x y x' y' hx hy hx' hy' h
    rcases Sym2.eq_iff.mp h with h | ⟨h₁, -⟩
    · exact h
    · exact absurd (h₁ ▸ hy') hx
  have ha2 : ∀ e ∈ edgesJ2 E J, a e ∉ J := fun e he ↦
    (mem_outEdges.mp (mem_edgesJ2.mp he).1).2 _ (Sym2.out_fst_mem e)
  have hjJ : ∀ e ∈ edgesJ2 E J, jE e ∈ J := fun e he ↦ (mem_nJ.mp (hjE e he)).1
  have hP1 : ∀ p ∈ P, p.1 ∉ J := fun p hp ↦ (mem_P.mp hp).1
  have hP2 : ∀ p ∈ P, p.2 ∈ J := fun p hp ↦ (mem_nJ.mp (mem_P.mp hp).2.2.1).1
  have hP3 : ∀ p ∈ P, σ p.1 p.2 ∈ J := fun p hp ↦ (mem_nJ.mp (hσJ p hp)).1
  have hie4 : ∀ e ∈ edgesJ4 E J, ie e ∉ J := fun e he ↦ (hie e he).1
  have hbound : ∀ f,
      ((edgesJ2 E J).filter fun e ↦ s(a e, jE e) = f).card +
      2 * ((P.filter fun p ↦ s(p.2, p.1) = f).card +
        (P.filter fun p ↦ s(p.1, σ p.1 p.2) = f).card) +
      (((edgesJ4 E J).filter fun e ↦ s(a e, b e) = f).card +
        ((edgesJ4 E J).filter fun e ↦ s(b e, ie e) = f).card +
        ((edgesJ4 E J).filter fun e ↦ s(ie e, a e) = f).card) ≤ 5 := by
    intro f
    have hA : ((edgesJ2 E J).filter fun e ↦ s(a e, jE e) = f).card ≤ 1 := by
      refine card_le_one.mpr fun e he e' he' ↦ ?_
      rw [mem_filter] at he he'
      have h₁ := (oneJ (ha2 e he.1) (hjJ e he.1) (ha2 e' he'.1) (hjJ e' he'.1)
        (he.2.trans he'.2.symm)).1
      by_contra hne
      exact (mem_edgesJ2.mp he'.1).2 e (mem_edgesJ2.mp he.1).1 hne (a e')
        (Sym2.out_fst_mem e') (h₁ ▸ Sym2.out_fst_mem e)
    have hB1 : (P.filter fun p ↦ s(p.2, p.1) = f).card ≤ 1 := by
      refine card_le_one.mpr fun p hp q hq ↦ ?_
      rw [mem_filter] at hp hq
      have h := hp.2.trans hq.2.symm
      rw [Sym2.eq_swap, Sym2.eq_swap (a := q.2)] at h
      obtain ⟨h₁, h₂⟩ := oneJ (hP1 p hp.1) (hP2 p hp.1) (hP1 q hq.1) (hP2 q hq.1) h
      exact Prod.ext h₁ h₂
    have hB2 : (P.filter fun p ↦ s(p.1, σ p.1 p.2) = f).card ≤ 1 := by
      refine card_le_one.mpr fun p hp q hq ↦ ?_
      rw [mem_filter] at hp hq
      obtain ⟨h₁, h₂⟩ := oneJ (hP1 p hp.1) (hP3 p hp.1) (hP1 q hq.1) (hP3 q hq.1)
        (hp.2.trans hq.2.symm)
      rw [h₁] at h₂
      exact Prod.ext h₁ ((σ q.1).injective h₂)
    have hC1 : ((edgesJ4 E J).filter fun e ↦ s(a e, b e) = f).card ≤ 1 := by
      refine card_le_one.mpr fun e he e' he' ↦ ?_
      rw [mem_filter, hab] at he he'
      exact he.2.trans he'.2.symm
    have hC2 : ((edgesJ4 E J).filter fun e ↦ s(b e, ie e) = f).card ≤ 1 := by
      refine card_le_one.mpr fun e he e' he' ↦ ?_
      rw [mem_filter, Sym2.eq_swap] at he he'
      exact hinj he.1 he'.1 (oneJ (hie4 e he.1) (hb4 e he.1) (hie4 e' he'.1) (hb4 e' he'.1)
        (he.2.trans he'.2.symm)).1
    have hC3 : ((edgesJ4 E J).filter fun e ↦ s(ie e, a e) = f).card ≤ 1 := by
      refine card_le_one.mpr fun e he e' he' ↦ ?_
      rw [mem_filter] at he he'
      exact hinj he.1 he'.1 (oneJ (hie4 e he.1) (ha4 e he.1) (hie4 e' he'.1) (ha4 e' he'.1)
        (he.2.trans he'.2.symm)).1
    have hC23 : ((edgesJ4 E J).filter fun e ↦ s(b e, ie e) = f).card = 0 ∨
        ((edgesJ4 E J).filter fun e ↦ s(ie e, a e) = f).card = 0 := by
      by_contra h
      push Not at h
      obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h.1)
      obtain ⟨e', he'⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
      rw [mem_filter, Sym2.eq_swap] at he
      rw [mem_filter] at he'
      obtain ⟨h₁, h₂⟩ := oneJ (hie4 e he.1) (hb4 e he.1) (hie4 e' he'.1) (ha4 e' he'.1)
        (he.2.trans he'.2.symm)
      have := hinj he.1 he'.1 h₁
      subst this
      exact habne e he.1 h₂.symm
    have hC1z : ((edgesJ4 E J).filter fun e ↦ s(a e, b e) = f).card = 0 ∨
        (((edgesJ2 E J).filter fun e ↦ s(a e, jE e) = f).card = 0 ∧
        (P.filter fun p ↦ s(p.2, p.1) = f).card = 0 ∧
        (P.filter fun p ↦ s(p.1, σ p.1 p.2) = f).card = 0 ∧
        ((edgesJ4 E J).filter fun e ↦ s(b e, ie e) = f).card = 0 ∧
        ((edgesJ4 E J).filter fun e ↦ s(ie e, a e) = f).card = 0) := by
      by_cases h : ((edgesJ4 E J).filter fun e ↦ s(a e, b e) = f).card = 0
      · exact Or.inl h
      right
      obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      rw [mem_filter, hab] at he
      obtain ⟨he, rfl⟩ := he
      have hin := (mem_edgesJ4.mp he).2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx h ↦ ?_)
      · exact ha2 x hx (hin _ (h ▸ Sym2.mem_mk_left _ _))
      · exact hP1 x hx (hin _ (h ▸ Sym2.mem_mk_right _ _))
      · exact hP1 x hx (hin _ (h ▸ Sym2.mem_mk_left _ _))
      · exact hie4 x hx (hin _ (h ▸ Sym2.mem_mk_right _ _))
      · exact hie4 x hx (hin _ (h ▸ Sym2.mem_mk_left _ _))
    have hC2B : ((edgesJ4 E J).filter fun e ↦ s(b e, ie e) = f).card = 0 ∨
        (P.filter fun p ↦ s(p.2, p.1) = f).card = 0 := by
      by_cases h : ((edgesJ4 E J).filter fun e ↦ s(b e, ie e) = f).card = 0
      · exact Or.inl h
      right
      obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      rw [mem_filter] at he
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp hpf ↦ ?_)
      have h' := hpf.trans he.2.symm
      rw [Sym2.eq_swap, Sym2.eq_swap (a := b e)] at h'
      obtain ⟨h₁, h₂⟩ := oneJ (hP1 p hp) (hP2 p hp) (hie4 e he.1) (hb4 e he.1) h'
      exact (mem_P.mp hp).2.2.2 e he.1 h₁.symm h₂
    have hC3B : ((edgesJ4 E J).filter fun e ↦ s(ie e, a e) = f).card = 0 ∨
        (P.filter fun p ↦ s(p.1, σ p.1 p.2) = f).card = 0 := by
      by_cases h : ((edgesJ4 E J).filter fun e ↦ s(ie e, a e) = f).card = 0
      · exact Or.inl h
      right
      obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      rw [mem_filter] at he
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp hpf ↦ ?_)
      obtain ⟨h₁, h₂⟩ := oneJ (hP1 p hp) (hP3 p hp) (hie4 e he.1) (ha4 e he.1)
        (hpf.trans he.2.symm)
      rw [← (hσ (ie e)).2 e he.1 rfl, h₁] at h₂
      exact (mem_P.mp hp).2.2.2 e he.1 h₁.symm ((σ (ie e)).injective h₂)
    omega
  refine algCh_of_cover hE.1 h₁ a jE (fun e _ ↦ Sym2.out_fst_mem e)
    (fun e he ↦ (mem_nJ.mp (hjE e he)).1) (fun e he ↦ (mem_nJ.mp (hjE e he)).2) P Prod.snd l
    (fun p hp ↦ (mem_nJ.mp (mem_P.mp hp).2.2.1).1) (fun p hp ↦ (mem_nJ.mp (hσJ p hp)).1)
    (fun p hp ↦ (((hσ p.1).1 _ (mem_P.mp hp).2.2.1).2.2 (mem_P.mp hp).2.1).symm)
    (fun p hp ↦ ?_) ?_ K₄ (fun e _ w hw ↦ ?_) (fun e he f hf ↦ ?_) ?_ ?_
  · -- chains
    simp only [l, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨by rw [Sym2.eq_swap]; exact (mem_nJ.mp (mem_P.mp hp).2.2.1).2,
      (mem_nJ.mp (hσJ p hp)).2⟩
  · -- the condition on `ψ`
    rw [Finsupp.le_def]
    intro j
    simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
      sum_add_distrib, sum_boole, Nat.cast_id]
    change ((edgesJ3 E J).filter fun e ↦ jEnd J e = j).card ≤
      (P.filter fun p ↦ p.2 = j).card + (P.filter fun p ↦ σ p.1 p.2 = j).card
    by_cases hjJ : j ∉ J
    · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr (by
        intro e he h; exact hjJ (h ▸ (jEnd_spec he).1)))]
      exact Nat.zero_le _
    push Not at hjJ
    -- at most the number of neighbours of `j` outside `J`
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
    have hF₂two : 1 ≤ F₂.card → 2 ≤ (nOut E J j).card := by
      intro h
      obtain ⟨o, ho⟩ := card_pos.mp h
      obtain ⟨ho, hc⟩ := mem_filter.mp ho
      rcases hJ.noIso j hjJ o (mem_nOut.mp ho).1 (by rw [Sym2.eq_swap]; exact (mem_nOut.mp ho).2)
        with h' | h'
      · exact absurd h' hc
      · exact h'
    -- the two injections into the path ends
    set FA := F₁.filter fun o ↦ (o, j) ∈ P
    set FB := F₁.filter fun o ↦ (o, (σ o).symm j) ∈ P
    have hA : FA.card ≤ (P.filter fun p ↦ p.2 = j).card :=
      card_le_card_of_injOn (fun o ↦ (o, j)) (by
        intro o ho; exact mem_filter.mpr ⟨(mem_filter.mp ho).2, rfl⟩)
        (fun o _ o' _ h ↦ (Prod.mk.inj h).1)
    have hB : FB.card ≤ (P.filter fun p ↦ σ p.1 p.2 = j).card :=
      card_le_card_of_injOn (fun o ↦ (o, (σ o).symm j)) (by
        intro o ho; exact mem_filter.mpr ⟨(mem_filter.mp ho).2, Equiv.apply_symm_apply _ _⟩)
        (fun o _ o' _ h ↦ (Prod.mk.inj h).1)
    have hbase : ∀ o ∈ F₁, ∀ x ∈ nJ E J o, ((o, x) ∈ P ↔
        ∀ e ∈ edgesJ4 E J, ie e = o → x ≠ b e) := by
      intro o ho x hx
      obtain ⟨ho, hc⟩ := mem_filter.mp ho
      simp only [mem_P]
      exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨(mem_nOut.mp ho).1, hc, hx, h⟩⟩
    have hsymm : ∀ o ∈ F₁, (σ o).symm j ∈ nJ E J o := fun o ho ↦
      ((hσ o).1 j (hjo o (mem_filter.mp ho).1)).2.1
    by_cases hF₂0 : F₂.card = 0
    · have hcov : F₁ ⊆ FA ∪ FB := by
        intro o ho
        suffices h' : (o, j) ∈ P ∨ (o, (σ o).symm j) ∈ P by
          rcases h' with h' | h'
          · exact mem_union_left _ (mem_filter.mpr ⟨ho, h'⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨ho, h'⟩)
        rw [hbase o ho j (hjo o (mem_filter.mp ho).1), hbase o ho _ (hsymm o ho)]
        by_contra h
        push Not at h
        obtain ⟨⟨e, he, hoe, hje⟩, e', he', hoe', hje'⟩ := h
        have hee : e = e' := hinj he he' (hoe.trans hoe'.symm)
        subst hee
        have hfix := ((hσ o).1 j (hjo o (mem_filter.mp ho).1)).2.2 (mem_filter.mp ho).2
        apply hfix
        rw [← hje] at hje'
        rw [Equiv.symm_apply_eq] at hje'
        exact hje'.symm
      have := (card_le_card hcov).trans (card_union_le _ _)
      omega
    · have hnoE : ∀ e ∈ edgesJ4 E J, j ∉ e := by
        intro e he hje
        have h0 := ((hie e he).2 j hje).2
        obtain ⟨o, ho⟩ := card_pos.mp (Nat.pos_of_ne_zero hF₂0)
        rw [h0] at hF₂priv
        exact absurd (hF₂priv ho) (notMem_empty o)
      have hFA : FA = F₁ := filter_true_of_mem fun o ho ↦ by
        rw [hbase o ho j (hjo o (mem_filter.mp ho).1)]
        rintro e he rfl rfl
        exact hnoE e he (Sym2.out_snd_mem e)
      have hFB : FB = F₁ := filter_true_of_mem fun o ho ↦ by
        rw [hbase o ho _ (hsymm o ho)]
        rintro e he rfl h
        apply hnoE e he
        have : j = a e := by
          rw [← (hσ (ie e)).2 e he rfl, ← h, Equiv.apply_symm_apply]
        rw [this]; exact Sym2.out_fst_mem e
      have := hF₂two
      rw [hFA] at hA; rw [hFB] at hB
      omega
  · rcases Sym2.mem_iff.mp (show w ∈ s(a e, b e) by rwa [hab e]) with rfl | rfl
    · exact (X_mem_edgeW_triangle _ _ _).1
    · exact (X_mem_edgeW_triangle _ _ _).2
  · have heE := (mem_edgesJ4.mp he).1
    have n₁ : s(a e, b e) ≠ f := fun h ↦ hf (by rw [← h, hab]; exact heE)
    have n₂ : s(b e, ie e) ≠ f := fun h ↦ hf (by
      rw [← h, Sym2.eq_swap]; exact ((hie e he).2 _ (Sym2.out_snd_mem e)).1)
    have n₃ : s(ie e, a e) ≠ f := fun h ↦ hf (by
      rw [← h]; exact ((hie e he).2 _ (Sym2.out_fst_mem e)).1)
    simp [K₄, walkK_triangle, n₁, n₂, n₃]
  · intro f
    rw [hcov f]
    exact hbound f
  · intro f hf
    rw [hcov f]
    have hout : ∀ w ∈ f, w ∉ J := (mem_outEdges.mp (mem_edgesJ1.mp hf).1).2
    have hin : ∀ {x y : V}, s(x, y) = f → x ∉ J ∧ y ∉ J := fun h ↦
      ⟨hout _ (h ▸ Sym2.mem_mk_left _ _), hout _ (h ▸ Sym2.mem_mk_right _ _)⟩
    simp only [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he h ↦ (hin h).2 (hjJ e he)),
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp h ↦ (hin h).1 (hP2 p hp)),
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp h ↦ (hin h).2 (hP3 p hp)),
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he h ↦ (hin h).1 (ha4 e he)),
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he h ↦ (hin h).1 (hb4 e he)),
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he h ↦ (hin h).2 (ha4 e he))]

/-! ### 3. Theorem 2 -/

omit [Fintype V] [DecidableEq V] in
theorem algCh_empty (b : ℕ) : AlgCh (∅ : Finset (Sym2 V)) b :=
  ⟨0, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, 1, one_mem_edgeW 0, by
    simp [edgeQ, factorialPair_one_one]⟩

omit [Fintype V] [DecidableEq V] in
theorem Nice.edgesJ1 (hE : Nice E) (J : Finset V) : Nice (edgesJ1 E J) := by
  refine ⟨fun e he ↦ hE.1 e (edgesJ1_subset he), fun e he hiso ↦ ?_⟩
  obtain ⟨heo, hni⟩ := mem_edgesJ1.mp he
  simp only [IsIsolatedIn, not_forall, not_not] at hni
  obtain ⟨f, hf, hfe, w, hw, hwf⟩ := hni
  refine hiso f (mem_edgesJ1.mpr ⟨hf, fun hfi ↦ hfi e heo (Ne.symm hfe) w hwf hw⟩) hfe w hw hwf

theorem card_edgesJ1_lt (hJ : IsGood E J) : (edgesJ1 E J).card < E.card := by
  obtain ⟨e, he, w, hw, hwJ⟩ := hJ.touch
  refine card_lt_card ⟨edgesJ1_subset, fun h ↦ ?_⟩
  exact (mem_outEdges.mp (mem_edgesJ1.mp (h he)).1).2 w hw hwJ

omit [Fintype V] [DecidableEq V] in
/-- **Theorem 2** (Zhu): every nice graph is algebraically `(1,6)`-choosable. -/
theorem algCh_five [Finite V] (hE : Nice E) : AlgCh E 5 := by
  classical
  have := Fintype.ofFinite V
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact algCh_empty 5
  obtain ⟨J, hJ⟩ := exists_isGood hE hne
  exact algCh_five_of_isGood hE hJ
    (ih _ (hn ▸ card_edgesJ1_lt hJ) (hE.edgesJ1 J) rfl)

end PaperLib.ZhuOneFive
