/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.GoodSubset

/-!
# Covering Families With Edge Multiplicities at Most Four

For a good subset `J` the basic covering family uses every path `(t, i, σᵢ t)`, where `σᵢ` is a
fixed-point-free permutation of the neighbours of `i ∉ J` in `J`. Here some vertices `i ∉ J` (the
set `NC`) are *non-cyclic*: they carry two neighbours `x i ≠ y i` in `J` with `σᵢ (x i) = y i`, and
the path starting at `x i` is left out. Then the edges `i x i` and `i y i` are used once instead of
twice, which leaves room for

* the triangle through `i = i_e` for an edge `e = {y i, x i}` inside `J`,
* the edge covering an isolated edge of `G - J` at `i`, placed on `i x i`,
* an extra path `(y i₁, i₁, i₂, y i₂)` through an isolated edge `i₁ i₂` of `G - J`.

The condition on `ψ` in `algCh_of_cover` holds when every vertex of `J` with a private neighbour
sees a neighbour `o` with both paths through it, or ends an extra path.

## Main results

* `edgesJ2_eq_of_mem`: two isolated edges of `G - J` with a common vertex are equal.
* `algCh_four_of_data`: abstract vertex data on a good subset give a covering family with edge
  multiplicities at most `4`, so algebraic `(1,5)`-choosability lifts from `edgesJ1 E J` to `E`.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Section 5
  (the covering step in the proof of Lemma 9).
-/

public section

open Finset MvPolynomial

namespace PaperLib.ZhuOneFive

variable {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)} {J : Finset V}

omit [DecidableEq V] in
private theorem sym2_eq_of_notMem_mem {x y x' y' : V} (hx : x ∉ J) (hy' : y' ∈ J)
    (h : s(x, y) = s(x', y')) : x = x' ∧ y = y' := by
  rcases Sym2.eq_iff.mp h with h | ⟨h₁, -⟩
  · exact h
  · exact absurd (h₁ ▸ hy') hx

omit [DecidableEq V] in
/-- Two isolated edges of `G - J` with a common vertex are equal. -/
theorem edgesJ2_eq_of_mem {e e' : Sym2 V} (he : e ∈ edgesJ2 E J) (he' : e' ∈ edgesJ2 E J)
    {v : V} (hv : v ∈ e) (hv' : v ∈ e') : e = e' := by
  by_contra hne
  exact (mem_edgesJ2.mp he').right e (mem_edgesJ2.mp he).left hne v hv' hv

/-- The two `P₁` counts at an edge `s(p, q)` with `q ∈ J` are at most `1`, and each is nonzero
only at a vertex `p` with two `J`-neighbours whose chosen cover pair avoids `q`. -/
private theorem cover_P₁_counts {x y : V → V} {NC : Finset V} {σ : V → Equiv.Perm V}
    {P₁ : Finset (V × V)} (hP1 : ∀ p ∈ P₁, p.fst ∉ J)
    (hP₁c : ∀ r ∈ P₁, 2 ≤ (nJ E J r.fst).card ∧ ¬ (r.fst ∈ NC ∧ r.snd = x r.fst))
    (hσx : ∀ i ∈ NC, σ i (x i) = y i) {p q : V} (hq : q ∈ J) :
    (P₁.filter fun r ↦ s(r.snd, r.fst) = s(p, q)).card ≤ 1 ∧
      ((P₁.filter fun r ↦ s(r.snd, r.fst) = s(p, q)).card ≠ 0 →
        2 ≤ (nJ E J p).card ∧ ¬ (p ∈ NC ∧ q = x p)) ∧
      (P₁.filter fun r ↦ s(r.fst, σ r.fst r.snd) = s(p, q)).card ≤ 1 ∧
      ((P₁.filter fun r ↦ s(r.fst, σ r.fst r.snd) = s(p, q)).card ≠ 0 →
        2 ≤ (nJ E J p).card ∧ ¬ (p ∈ NC ∧ q = y p)) := by
  refine ⟨?_, fun h ↦ ?_, ?_, fun h ↦ ?_⟩
  · refine card_le_one.mpr fun r hr r' hr' ↦ ?_
    rw [mem_filter, Sym2.eq_swap] at hr hr'
    obtain ⟨h₁, h₂⟩ := sym2_eq_of_notMem_mem (hP1 r hr.left) hq hr.right
    obtain ⟨h₁', h₂'⟩ := sym2_eq_of_notMem_mem (hP1 r' hr'.left) hq hr'.right
    exact Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
  · obtain ⟨r, hr, hrf⟩ := filter_nonempty_iff.mp (card_ne_zero.mp h)
    rw [Sym2.eq_swap] at hrf
    obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hP1 r hr) hq hrf
    exact ⟨(hP₁c r hr).left, (hP₁c r hr).right⟩
  · refine card_le_one.mpr fun r hr r' hr' ↦ ?_
    rw [mem_filter] at hr hr'
    obtain ⟨h₁, h₂⟩ := sym2_eq_of_notMem_mem (hP1 r hr.left) hq hr.right
    obtain ⟨h₁', h₂'⟩ := sym2_eq_of_notMem_mem (hP1 r' hr'.left) hq hr'.right
    have e₁ := h₁.trans h₁'.symm
    rw [e₁] at h₂
    exact Prod.ext e₁ ((σ r'.fst).injective (h₂.trans h₂'.symm))
  · obtain ⟨r, hr, hrf⟩ := filter_nonempty_iff.mp (card_ne_zero.mp h)
    obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hP1 r hr) hq hrf
    refine ⟨(hP₁c r hr).left, fun ⟨hNCr, hy⟩ ↦ (hP₁c r hr).right
        ⟨hNCr, ?_⟩⟩
    rw [← hσx r.fst hNCr] at hy
    exact (σ r.fst).injective hy

/-- At an edge `s(p, q)` with `q ∈ J`, the two `y`-end counts of `P₂` add up to at most `1`:
two such ends at `p` lie on one isolated edge of `G - J`, and that edge is not a loop. -/
private theorem cover_P₂_yEnds_le_one {i₁ i₂ : Sym2 V → V} {y : V → V} {P₂ : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hP₂ : ∀ e ∈ P₂, e ∈ edgesJ2 E J ∧ s(i₁ e, i₂ e) = e ∧ i₁ e ∉ J ∧ i₂ e ∉ J)
    {p q : V} (hq : q ∈ J) :
    (P₂.filter fun e ↦ s(y (i₁ e), i₁ e) = s(p, q)).card +
      (P₂.filter fun e ↦ s(i₂ e, y (i₂ e)) = s(p, q)).card ≤ 1 := by
  have hP₂E : ∀ e ∈ P₂, e ∈ E := fun e he ↦
    (mem_outEdges.mp (mem_edgesJ2.mp (hP₂ e he).left).left).left
  set c₄ := (P₂.filter fun e ↦ s(y (i₁ e), i₁ e) = s(p, q)).card
  set c₆ := (P₂.filter fun e ↦ s(i₂ e, y (i₂ e)) = s(p, q)).card
  have hu : ∀ e ∈ P₂, ∀ e' ∈ P₂, p ∈ e → p ∈ e' → e = e' := fun e he e' he' h h' ↦
    edgesJ2_eq_of_mem (hP₂ e he).left (hP₂ e' he').left h h'
  have k₄ : c₄ ≤ 1 := by
    refine card_le_one.mpr fun e he e' he' ↦ ?_
    rw [mem_filter, Sym2.eq_swap] at he he'
    have h := (sym2_eq_of_notMem_mem (hP₂ e he.left).right.right.left hq he.right).left
    have h' := (sym2_eq_of_notMem_mem (hP₂ e' he'.left).right.right.left hq he'.right).left
    refine hu e he.left e' he'.left ?_ ?_
    · rw [← (hP₂ e he.left).right.left, ← h]; exact Sym2.mem_mk_left _ _
    · rw [← (hP₂ e' he'.left).right.left, ← h']; exact Sym2.mem_mk_left _ _
  have k₆ : c₆ ≤ 1 := by
    refine card_le_one.mpr fun e he e' he' ↦ ?_
    rw [mem_filter] at he he'
    have h := (sym2_eq_of_notMem_mem (hP₂ e he.left).right.right.right hq he.right).left
    have h' := (sym2_eq_of_notMem_mem (hP₂ e' he'.left).right.right.right hq he'.right).left
    refine hu e he.left e' he'.left ?_ ?_
    · rw [← (hP₂ e he.left).right.left, ← h]; exact Sym2.mem_mk_right _ _
    · rw [← (hP₂ e' he'.left).right.left, ← h']; exact Sym2.mem_mk_right _ _
  by_contra hc
  have hc₄ : c₄ ≠ 0 := by omega
  have hc₆ : c₆ ≠ 0 := by omega
  obtain ⟨e, he, hef⟩ := filter_nonempty_iff.mp (card_ne_zero.mp hc₄)
  obtain ⟨e', he', hef'⟩ := filter_nonempty_iff.mp (card_ne_zero.mp hc₆)
  rw [Sym2.eq_swap] at hef
  have h := (sym2_eq_of_notMem_mem ((hP₂ e he).right.right.left) hq hef).left
  have h' := (sym2_eq_of_notMem_mem ((hP₂ e' he').right.right.right) hq hef').left
  have hee : e = e' := hu e he e' he'
    (by rw [← (hP₂ e he).right.left, ← h]; exact Sym2.mem_mk_left _ _)
    (by rw [← (hP₂ e' he').right.left, ← h']; exact Sym2.mem_mk_right _ _)
  subst hee
  refine hE e (hP₂E e he) ?_
  rw [← (hP₂ e he).right.left, h, h']
  exact Sym2.mk_isDiag_iff.mpr rfl

/-- The three `edgesJ4` counts at an edge `s(p, q)` with `p ∉ J` and `q ∈ J`: the count of
`J`-edges is `0`, the other two are at most `1`, and a nonzero one makes `p` a cover vertex. -/
private theorem cover_J4_counts {ie ga gb : Sym2 V → V} {x y : V → V} {NC : Finset V}
    (hinj : Set.InjOn ie (edgesJ4 E J)) (hab : ∀ e, s(ga e, gb e) = e)
    (hT : ∀ g ∈ edgesJ4 E J, ie g ∈ NC ∧ x (ie g) = gb g ∧ y (ie g) = ga g)
    (hie4 : ∀ e ∈ edgesJ4 E J, ie e ∉ J) {p q : V} (hp : p ∉ J) (hq : q ∈ J) :
    ((edgesJ4 E J).filter fun e ↦ s(ga e, gb e) = s(p, q)).card = 0 ∧
      ((edgesJ4 E J).filter fun e ↦ s(gb e, ie e) = s(p, q)).card ≤ 1 ∧
      (((edgesJ4 E J).filter fun e ↦ s(gb e, ie e) = s(p, q)).card ≠ 0 →
        p ∈ NC ∧ q = x p) ∧
      ((edgesJ4 E J).filter fun e ↦ s(ie e, ga e) = s(p, q)).card ≤ 1 ∧
      (((edgesJ4 E J).filter fun e ↦ s(ie e, ga e) = s(p, q)).card ≠ 0 →
        p ∈ NC ∧ q = y p ∧ ∃ g ∈ edgesJ4 E J, ie g = p) := by
  refine ⟨?_, ?_, fun h ↦ ?_, ?_, fun h ↦ ?_⟩
  · exact card_filter_eq_zero_iff.mpr fun e he h ↦
    hp ((mem_edgesJ4.mp he).right p (by rw [← hab e, h]; exact Sym2.mem_mk_left _ _))
  · refine card_le_one.mpr fun e he e' he' ↦ ?_
    rw [mem_filter, Sym2.eq_swap] at he he'
    exact hinj he.left he'.left
        ((sym2_eq_of_notMem_mem (hie4 e he.left) hq he.right).left.trans
      (sym2_eq_of_notMem_mem (hie4 e' he'.left) hq he'.right).left.symm)
  · obtain ⟨e, he, hef⟩ := filter_nonempty_iff.mp (card_ne_zero.mp h)
    rw [Sym2.eq_swap] at hef
    obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hie4 e he) hq hef
    exact ⟨(hT e he).left, (hT e he).right.left.symm⟩
  · refine card_le_one.mpr fun e he e' he' ↦ ?_
    rw [mem_filter] at he he'
    exact hinj he.left he'.left
        ((sym2_eq_of_notMem_mem (hie4 e he.left) hq he.right).left.trans
      (sym2_eq_of_notMem_mem (hie4 e' he'.left) hq he'.right).left.symm)
  · obtain ⟨e, he, hef⟩ := filter_nonempty_iff.mp (card_ne_zero.mp h)
    obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hie4 e he) hq hef
    exact ⟨(hT e he).left, (hT e he).right.right.symm, e, he, rfl⟩

/-- The bound at an edge with exactly one end in `J`, for the covering family of
`algCh_four_of_data`. -/
private theorem cover_mix_le_four {ie iE jE ga gb i₁ i₂ : Sym2 V → V} {x y : V → V} {NC : Finset V}
    {σ : V → Equiv.Perm V} {P₁ : Finset (V × V)} {P₂ : Finset (Sym2 V)} (C : Sym2 V → ℕ)
    (hC : ∀ f, C f =
      ((edgesJ2 E J).filter fun e ↦ s(iE e, jE e) = f).card +
        2 * ((P₁.filter fun p ↦ s(p.snd, p.fst) = f).card +
          (P₁.filter fun p ↦ s(p.fst, σ p.fst p.snd) = f).card +
          (P₂.filter fun e ↦ s(y (i₁ e), i₁ e) = f).card +
          (P₂.filter fun e ↦ s(i₁ e, i₂ e) = f).card +
          (P₂.filter fun e ↦ s(i₂ e, y (i₂ e)) = f).card) +
        (((edgesJ4 E J).filter fun e ↦ s(ga e, gb e) = f).card +
          ((edgesJ4 E J).filter fun e ↦ s(gb e, ie e) = f).card +
          ((edgesJ4 E J).filter fun e ↦ s(ie e, ga e) = f).card))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hinj : Set.InjOn ie (edgesJ4 E J))
    (hab : ∀ e, s(ga e, gb e) = e)
    (hT : ∀ g ∈ edgesJ4 E J, ie g ∈ NC ∧ x (ie g) = gb g ∧ y (ie g) = ga g)
    (hNC : ∀ i ∈ NC, i ∉ J ∧ x i ∈ nJ E J i ∧ y i ∈ nJ E J i ∧ x i ≠ y i)
    (hiE : ∀ e ∈ edgesJ2 E J, iE e ∈ e)
    (hcov : ∀ e ∈ edgesJ2 E J, 2 ≤ (nJ E J (iE e)).card → iE e ∈ NC ∧ jE e = x (iE e))
    (hP₂ : ∀ e ∈ P₂, e ∈ edgesJ2 E J ∧ s(i₁ e, i₂ e) = e ∧ i₁ e ∈ NC ∧ i₂ e ∈ NC ∧
      y (i₁ e) ≠ y (i₂ e) ∧ ∀ g ∈ edgesJ4 E J, ie g ≠ i₁ e ∧ ie g ≠ i₂ e)
    (hP1 : ∀ p ∈ P₁, p.fst ∉ J)
    (hP₁c : ∀ r ∈ P₁, 2 ≤ (nJ E J r.fst).card ∧ ¬ (r.fst ∈ NC ∧ r.snd = x r.fst))
    (hσx : ∀ i ∈ NC, σ i (x i) = y i) :
    ∀ p q, p ∉ J → q ∈ J → C s(p, q) ≤ 4 := by
  have hie4 : ∀ e ∈ edgesJ4 E J, ie e ∉ J := fun e he ↦ (hNC _ (hT e he).left).left
  have hNC2 : ∀ i ∈ NC, 2 ≤ (nJ E J i).card := fun i hi ↦ one_lt_card.mpr
    ⟨x i, (hNC i hi).right.left, y i, (hNC i hi).right.right.left, (hNC i hi).right.right.right⟩
  have hNCJ : ∀ i ∈ NC, i ∉ J := fun i hi ↦ (hNC i hi).left
  have hyJ : ∀ i ∈ NC, y i ∈ J := fun i hi ↦ (mem_nJ.mp (hNC i hi).right.right.left).left
  have hiE2 : ∀ e ∈ edgesJ2 E J, iE e ∉ J := fun e he ↦
    (mem_outEdges.mp (mem_edgesJ2.mp he).left).right _ (hiE e he)
  intro p q hp hq
  rw [hC]
  obtain ⟨h₂, h₂z, h₃, h₃z⟩ := cover_P₁_counts (E := E) hP1 hP₁c hσx hq
  have h₄₆ := cover_P₂_yEnds_le_one (y := y) (p := p) hE (fun e he ↦ ⟨(hP₂ e he).left,
    (hP₂ e he).right.left, hNCJ _ (hP₂ e he).right.right.left,
    hNCJ _ (hP₂ e he).right.right.right.left⟩) hq
  obtain ⟨h₇, h₈, h₈z, h₉, h₉z⟩ := cover_J4_counts hinj hab hT hie4 hp hq
  set c₁ := ((edgesJ2 E J).filter fun e ↦ s(iE e, jE e) = s(p, q)).card
  set c₂ := (P₁.filter fun r ↦ s(r.snd, r.fst) = s(p, q)).card
  set c₃ := (P₁.filter fun r ↦ s(r.fst, σ r.fst r.snd) = s(p, q)).card
  set c₄ := (P₂.filter fun e ↦ s(y (i₁ e), i₁ e) = s(p, q)).card
  set c₅ := (P₂.filter fun e ↦ s(i₁ e, i₂ e) = s(p, q)).card
  set c₆ := (P₂.filter fun e ↦ s(i₂ e, y (i₂ e)) = s(p, q)).card
  set c₇ := ((edgesJ4 E J).filter fun e ↦ s(ga e, gb e) = s(p, q)).card
  set c₈ := ((edgesJ4 E J).filter fun e ↦ s(gb e, ie e) = s(p, q)).card
  set c₉ := ((edgesJ4 E J).filter fun e ↦ s(ie e, ga e) = s(p, q)).card
  have h₁ : c₁ ≤ 1 := by
    refine card_le_one.mpr fun e he e' he' ↦ ?_
    rw [mem_filter] at he he'
    have h := (sym2_eq_of_notMem_mem (hiE2 e he.left) hq he.right).left
    have h' := (sym2_eq_of_notMem_mem (hiE2 e' he'.left) hq he'.right).left
    exact edgesJ2_eq_of_mem he.left he'.left (hiE e he.left) (h'.trans h.symm ▸ hiE e' he'.left)
  have h₁z : c₁ ≠ 0 → 2 ≤ (nJ E J p).card → p ∈ NC ∧ q = x p := by
    intro h hn
    obtain ⟨e, he, hef⟩ := filter_nonempty_iff.mp (card_ne_zero.mp h)
    obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hiE2 e he) hq hef
    exact hcov e he hn
  have h₄z : c₄ ≠ 0 → p ∈ NC ∧ q = y p ∧ ∀ g ∈ edgesJ4 E J, ie g ≠ p := by
    intro h
    obtain ⟨e, he, hef⟩ := filter_nonempty_iff.mp (card_ne_zero.mp h)
    rw [Sym2.eq_swap] at hef
    have hNC1 := (hP₂ e he).right.right.left
    obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hNCJ _ hNC1) hq hef
    exact ⟨hNC1, rfl, fun g hg ↦ ((hP₂ e he).right.right.right.right.right g hg).left⟩
  have h₆z : c₆ ≠ 0 → p ∈ NC ∧ q = y p ∧ ∀ g ∈ edgesJ4 E J, ie g ≠ p := by
    intro h
    obtain ⟨e, he, hef⟩ := filter_nonempty_iff.mp (card_ne_zero.mp h)
    have hNC2' := (hP₂ e he).right.right.right.left
    obtain ⟨rfl, rfl⟩ := sym2_eq_of_notMem_mem (hNCJ _ hNC2') hq hef
    exact ⟨hNC2', rfl, fun g hg ↦ ((hP₂ e he).right.right.right.right.right g hg).right⟩
  have h₅ : c₅ = 0 := card_filter_eq_zero_iff.mpr fun e he h ↦
    hNCJ _ (hP₂ e he).right.right.right.left (by
      rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h ▸ hq
      · exact absurd (h ▸ hq) (hNCJ _ (hP₂ e he).right.right.left))
  have zero_of : ∀ {c : ℕ} {P : Prop}, (c ≠ 0 → P) → ¬ P → c = 0 := fun h hn ↦
    by_contra fun hc ↦ hn (h hc)
  by_cases hn : 2 ≤ (nJ E J p).card
  · by_cases hpNC : p ∈ NC
    · have hxy := (hNC p hpNC).right.right.right
      by_cases hqx : q = x p
      · have z₂ := zero_of h₂z fun h ↦ h.right ⟨hpNC, hqx⟩
        have z₄ := zero_of h₄z fun h ↦ hxy (hqx.symm.trans h.right.left)
        have z₆ := zero_of h₆z fun h ↦ hxy (hqx.symm.trans h.right.left)
        have z₉ := zero_of h₉z fun h ↦ hxy (hqx.symm.trans h.right.left)
        omega
      by_cases hqy : q = y p
      · have z₁ := zero_of h₁z fun h ↦ hqx (h hn).right
        have z₃ := zero_of h₃z fun h ↦ h.right ⟨hpNC, hqy⟩
        have z₈ := zero_of h₈z fun h ↦ hqx h.right
        by_cases h46 : c₄ + c₆ = 0
        · omega
        · have z₉ : c₉ = 0 := zero_of h₉z fun ⟨_, _, g, hg, hgp⟩ ↦ by
            by_cases hc₄ : c₄ = 0
            · exact (h₆z (by omega)).right.right g hg hgp
            · exact (h₄z hc₄).right.right g hg hgp
          omega
      · have z₁ := zero_of h₁z fun h ↦ hqx (h hn).right
        have z₄ := zero_of h₄z fun h ↦ hqy h.right.left
        have z₆ := zero_of h₆z fun h ↦ hqy h.right.left
        have z₈ := zero_of h₈z fun h ↦ hqx h.right
        have z₉ := zero_of h₉z fun h ↦ hqy h.right.left
        omega
    · have z₁ := zero_of h₁z fun h ↦ hpNC (h hn).left
      have z₄ := zero_of h₄z fun h ↦ hpNC h.left
      have z₆ := zero_of h₆z fun h ↦ hpNC h.left
      have z₈ := zero_of h₈z fun h ↦ hpNC h.left
      have z₉ := zero_of h₉z fun h ↦ hpNC h.left
      omega
  · have z₂ := zero_of h₂z fun h ↦ hn h.left
    have z₃ := zero_of h₃z fun h ↦ hn h.left
    have z₄ := zero_of h₄z fun h ↦ hn (hNC2 p h.left)
    have z₆ := zero_of h₆z fun h ↦ hn (hNC2 p h.left)
    have z₈ := zero_of h₈z fun h ↦ hn (hNC2 p h.left)
    have z₉ := zero_of h₉z fun h ↦ hn (hNC2 p h.left)
    omega

/-- The edge multiplicities of the covering family of `algCh_four_of_data` are at most `4`. -/
private theorem cover_card_le_four {ie iE jE ga gb i₁ i₂ : Sym2 V → V} {x y : V → V} {NC : Finset V}
    {σ : V → Equiv.Perm V} {P₁ : Finset (V × V)} {P₂ : Finset (Sym2 V)} (C : Sym2 V → ℕ)
    (hC : ∀ f, C f =
      ((edgesJ2 E J).filter fun e ↦ s(iE e, jE e) = f).card +
        2 * ((P₁.filter fun p ↦ s(p.snd, p.fst) = f).card +
          (P₁.filter fun p ↦ s(p.fst, σ p.fst p.snd) = f).card +
          (P₂.filter fun e ↦ s(y (i₁ e), i₁ e) = f).card +
          (P₂.filter fun e ↦ s(i₁ e, i₂ e) = f).card +
          (P₂.filter fun e ↦ s(i₂ e, y (i₂ e)) = f).card) +
        (((edgesJ4 E J).filter fun e ↦ s(ga e, gb e) = f).card +
          ((edgesJ4 E J).filter fun e ↦ s(gb e, ie e) = f).card +
          ((edgesJ4 E J).filter fun e ↦ s(ie e, ga e) = f).card))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hinj : Set.InjOn ie (edgesJ4 E J))
    (hab : ∀ e, s(ga e, gb e) = e)
    (hT : ∀ g ∈ edgesJ4 E J, ie g ∈ NC ∧ x (ie g) = gb g ∧ y (ie g) = ga g)
    (hNC : ∀ i ∈ NC, i ∉ J ∧ x i ∈ nJ E J i ∧ y i ∈ nJ E J i ∧ x i ≠ y i)
    (hiE : ∀ e ∈ edgesJ2 E J, iE e ∈ e)
    (hjEJ : ∀ e ∈ edgesJ2 E J, jE e ∈ J)
    (hcov : ∀ e ∈ edgesJ2 E J, 2 ≤ (nJ E J (iE e)).card → iE e ∈ NC ∧ jE e = x (iE e))
    (hP₂ : ∀ e ∈ P₂, e ∈ edgesJ2 E J ∧ s(i₁ e, i₂ e) = e ∧ i₁ e ∈ NC ∧ i₂ e ∈ NC ∧
      y (i₁ e) ≠ y (i₂ e) ∧ ∀ g ∈ edgesJ4 E J, ie g ≠ i₁ e ∧ ie g ≠ i₂ e)
    (hP1 : ∀ p ∈ P₁, p.fst ∉ J) (hP2 : ∀ p ∈ P₁, p.snd ∈ J)
    (hP3 : ∀ p ∈ P₁, σ p.fst p.snd ∈ J)
    (hP₁c : ∀ r ∈ P₁, 2 ≤ (nJ E J r.fst).card ∧ ¬ (r.fst ∈ NC ∧ r.snd = x r.fst))
    (hσx : ∀ i ∈ NC, σ i (x i) = y i) :
    ∀ f, C f ≤ 4:= by
  have ha4 : ∀ e ∈ edgesJ4 E J, ga e ∈ J := fun e he ↦ (mem_edgesJ4.mp he).right _ (by
    have h := Sym2.mem_mk_left (ga e) (gb e); rwa [hab e] at h)
  have hb4 : ∀ e ∈ edgesJ4 E J, gb e ∈ J := fun e he ↦ (mem_edgesJ4.mp he).right _ (by
    have h := Sym2.mem_mk_right (ga e) (gb e); rwa [hab e] at h)
  have hie4 : ∀ e ∈ edgesJ4 E J, ie e ∉ J := fun e he ↦ (hNC _ (hT e he).left).left
  have hNC2 : ∀ i ∈ NC, 2 ≤ (nJ E J i).card := fun i hi ↦ one_lt_card.mpr
    ⟨x i, (hNC i hi).right.left, y i, (hNC i hi).right.right.left, (hNC i hi).right.right.right⟩
  have hNCJ : ∀ i ∈ NC, i ∉ J := fun i hi ↦ (hNC i hi).left
  have hyJ : ∀ i ∈ NC, y i ∈ J := fun i hi ↦ (mem_nJ.mp (hNC i hi).right.right.left).left
  have hiE2 : ∀ e ∈ edgesJ2 E J, iE e ∉ J := fun e he ↦
    (mem_outEdges.mp (mem_edgesJ2.mp he).left).right _ (hiE e he)
  have hP₂E : ∀ e ∈ P₂, e ∈ E := fun e he ↦
    (mem_outEdges.mp (mem_edgesJ2.mp (hP₂ e he).left).left).left
  have hmix := cover_mix_le_four C hC hE hinj hab hT hNC hiE
    hcov hP₂ hP1 hP₁c hσx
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
        exact he.right.trans he'.right.symm
      simp only [hC, card_filter_eq_zero_iff.mpr fun e he h ↦ hiE2 e he (hin h).left,
        card_filter_eq_zero_iff.mpr fun r hr h ↦ hP1 r hr (hin h).right,
        card_filter_eq_zero_iff.mpr fun r hr h ↦ hP1 r hr (hin h).left,
        card_filter_eq_zero_iff.mpr fun e he h ↦ hNCJ _ (hP₂ e he).right.right.left (hin h).right,
        card_filter_eq_zero_iff.mpr fun e he h ↦ hNCJ _ (hP₂ e he).right.right.left (hin h).left,
        card_filter_eq_zero_iff.mpr fun e he h ↦
          hNCJ _ (hP₂ e he).right.right.right.left (hin h).left,
        card_filter_eq_zero_iff.mpr fun e he h ↦ hie4 e he (hin h).right,
        card_filter_eq_zero_iff.mpr fun e he h ↦ hie4 e he (hin h).left]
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
        rw [(hP₂ _ he1).right.left] at he2
        rw [(hP₂ _ he1').right.left] at he2'
        exact he2.trans he2'.symm
      simp only [hC, card_filter_eq_zero_iff.mpr fun e he h ↦ (hout h).right (hjEJ e he),
        card_filter_eq_zero_iff.mpr fun r hr h ↦ (hout h).left (hP2 r hr),
        card_filter_eq_zero_iff.mpr fun r hr h ↦ (hout h).right (hP3 r hr),
        card_filter_eq_zero_iff.mpr fun e he h ↦ (hout h).left (hyJ _ (hP₂ e he).right.right.left),
        card_filter_eq_zero_iff.mpr fun e he h ↦ (hout h).right
            (hyJ _ (hP₂ e he).right.right.right.left),
        card_filter_eq_zero_iff.mpr fun e he h ↦ (hout h).left (ha4 e he),
        card_filter_eq_zero_iff.mpr fun e he h ↦ (hout h).left (hb4 e he),
        card_filter_eq_zero_iff.mpr fun e he h ↦ (hout h).right (ha4 e he)]
      omega

/-- At each vertex `i` there is a permutation that maps the `J`-neighbours of `i` to themselves,
moves each of them when `i` has at least two, and sends `x i` to `y i` at a cover vertex. -/
private theorem exists_cover_perm {x y : V → V} {NC : Finset V}
    (hNC : ∀ i ∈ NC, i ∉ J ∧ x i ∈ nJ E J i ∧ y i ∈ nJ E J i ∧ x i ≠ y i) (i : V) :
    ∃ σ : Equiv.Perm V, (∀ t ∈ nJ E J i, σ t ∈ nJ E J i ∧
      σ.symm t ∈ nJ E J i ∧ (2 ≤ (nJ E J i).card → σ t ≠ t)) ∧ (i ∈ NC → σ (x i) = y i) := by
  by_cases h : i ∈ NC
  · obtain ⟨-, hx, hy, hxy⟩ := hNC i h
    obtain ⟨σ, hσx, hσT⟩ := exists_perm_fpf hx hy hxy
    exact ⟨σ, fun t ht ↦ ⟨(hσT t ht).left, (hσT t ht).right.left, fun _ ↦ (hσT t ht).right.right⟩,
      fun _ ↦ hσx⟩
  · by_cases h2 : 2 ≤ (nJ E J i).card
    · obtain ⟨x', hx, y', hy, hxy⟩ := one_lt_card.mp h2
      obtain ⟨σ, -, hσT⟩ := exists_perm_fpf hx hy hxy
      exact ⟨σ, fun t ht ↦
          ⟨(hσT t ht).left, (hσT t ht).right.left, fun _ ↦ (hσT t ht).right.right⟩,
        fun h' ↦ absurd h' h⟩
    · exact ⟨1, fun t ht ↦ ⟨ht, ht, fun h' ↦ absurd h' h2⟩, fun h' ↦ absurd h' h⟩

/-- The condition on `ψ` in the covering step: at each `j ∈ J`, the `edgesJ3` edges ending at
`j` are at most the paths of the covering family that start or end at `j`. -/
private theorem cover_jEnd_card_le {x y : V → V} {NC : Finset V} {σ : V → Equiv.Perm V}
    {P₁ : Finset (V × V)} {P₂ : Finset (Sym2 V)} {i₁ i₂ : Sym2 V → V} (hJ : IsGood E J)
    (hσ : ∀ i, (∀ t ∈ nJ E J i, σ i t ∈ nJ E J i ∧ (σ i).symm t ∈ nJ E J i ∧
      (2 ≤ (nJ E J i).card → σ i t ≠ t)) ∧ (i ∈ NC → σ i (x i) = y i))
    (mem_P₁ : ∀ {p : V × V}, p ∈ P₁ ↔ p.fst ∉ J ∧ 2 ≤ (nJ E J p.fst).card ∧
      p.snd ∈ nJ E J p.fst ∧ ¬ (p.fst ∈ NC ∧ p.snd = x p.fst))
    (hwit : ∀ j ∈ J, (privN E J j).Nonempty →
      (∃ o ∈ nOut E J j, 2 ≤ (nJ E J o).card ∧ (o ∉ NC ∨ (j ≠ x o ∧ j ≠ y o))) ∨
      ∃ e ∈ P₂, y (i₁ e) = j ∨ y (i₂ e) = j) (j : V) :
    ((edgesJ3 E J).filter fun e ↦ jEnd J e = j).card ≤
      (P₁.filter fun p ↦ p.snd = j).card + (P₂.filter fun e ↦ y (i₁ e) = j).card +
        ((P₁.filter fun p ↦ σ p.fst p.snd = j).card + (P₂.filter fun e ↦ y (i₂ e) = j).card) := by
  by_cases hjJ : j ∉ J
  · rw [(card_filter_eq_zero_iff (p := fun e ↦ jEnd J e = j)).mpr
      fun e he h ↦ hjJ (h ▸ (jEnd_spec he).left)]
    exact Nat.zero_le _
  push Not at hjJ
  have h₁ : ((edgesJ3 E J).filter fun e ↦ jEnd J e = j).card ≤ (nOut E J j).card := by
    refine (card_le_card fun e he ↦ ?_).trans (card_image_le (f := fun o ↦ s(j, o)))
    obtain ⟨he, hje⟩ := mem_filter.mp he
    obtain ⟨-, o, ho, hoe⟩ := jEnd_spec he
    rw [hje] at hoe
    exact mem_image.mpr ⟨o, mem_nOut.mpr ⟨ho, hoe ▸ (mem_edgesJ3.mp he).left⟩, hoe.symm⟩
  set F₁ := (nOut E J j).filter fun o ↦ 2 ≤ (nJ E J o).card with hF₁
  set F₂ := (nOut E J j).filter fun o ↦ ¬ 2 ≤ (nJ E J o).card with hF₂
  have hsplit : F₁.card + F₂.card = (nOut E J j).card :=
    card_filter_add_card_filter_not _
  have hjo : ∀ o ∈ nOut E J j, j ∈ nJ E J o := fun o ho ↦
    mem_nJ.mpr ⟨hjJ, by rw [Sym2.eq_swap]; exact (mem_nOut.mp ho).right⟩
  have hF₂priv : F₂ ⊆ privN E J j := by
    intro o ho
    obtain ⟨ho, hc⟩ := mem_filter.mp ho
    refine mem_privN.mpr ⟨(mem_nOut.mp ho).left, (mem_nOut.mp ho).right,
      eq_singleton_iff_unique_mem.mpr ⟨hjo o ho, fun x hx ↦ ?_⟩⟩
    exact card_le_one.mp (by omega) x hx j (hjo o ho)
  have hF₂le : F₂.card ≤ 1 := (card_le_card hF₂priv).trans (hJ.priv j hjJ)
  set FA := F₁.filter fun o ↦ (o, j) ∈ P₁
  set FB := F₁.filter fun o ↦ (o, (σ o).symm j) ∈ P₁
  have hA : FA.card ≤ (P₁.filter fun p ↦ p.snd = j).card :=
    card_le_card_of_injOn (fun o ↦ (o, j)) (by
      intro o ho; exact mem_filter.mpr ⟨(mem_filter.mp ho).right, rfl⟩)
      (fun o _ o' _ h ↦ (Prod.mk.inj h).left)
  have hB : FB.card ≤ (P₁.filter fun p ↦ σ p.fst p.snd = j).card :=
    card_le_card_of_injOn (fun o ↦ (o, (σ o).symm j)) (by
      intro o ho; exact mem_filter.mpr ⟨(mem_filter.mp ho).right, Equiv.apply_symm_apply _ _⟩)
      (fun o _ o' _ h ↦ (Prod.mk.inj h).left)
  have hbase : ∀ o ∈ F₁, ∀ t ∈ nJ E J o, ((o, t) ∈ P₁ ↔ ¬ (o ∈ NC ∧ t = x o)) := by
    intro o ho t ht
    obtain ⟨ho, hc⟩ := mem_filter.mp ho
    simp only [mem_P₁]
    exact ⟨fun h ↦ h.right.right.right, fun h ↦ ⟨(mem_nOut.mp ho).left, hc, ht, h⟩⟩
  have hsymm : ∀ o ∈ F₁, (σ o).symm j ∈ nJ E J o := fun o ho ↦
    ((hσ o).left j (hjo o (mem_filter.mp ho).left)).right.left
  have hcovAB : F₁ ⊆ FA ∪ FB := by
    intro o ho
    suffices h' : (o, j) ∈ P₁ ∨ (o, (σ o).symm j) ∈ P₁ by
      rcases h' with h' | h'
      · exact mem_union_left _ (mem_filter.mpr ⟨ho, h'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ho, h'⟩)
    rw [hbase o ho j (hjo o (mem_filter.mp ho).left), hbase o ho _ (hsymm o ho)]
    by_contra h
    push Not at h
    obtain ⟨⟨-, hjx⟩, -, hjx'⟩ := h
    have hfix := ((hσ o).left j (hjo o (mem_filter.mp ho).left)).right.right
        (mem_filter.mp ho).right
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
        · exact h' h.left
        · exact h'.left h.right⟩
      have hoB : o ∈ FB := mem_filter.mpr ⟨hoF, (hbase o hoF _ (hsymm o hoF)).mpr fun h ↦ by
        rcases hoc with h' | h'
        · exact h' h.left
        · apply h'.right
          rw [← (hσ o).right h.left, ← h.right, Equiv.apply_symm_apply]⟩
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

/-- An edge of `edgesJ1 E J` gets multiplicity `0` in the covering family of `algCh_four_of_data`:
each path and triangle of the family meets `J` or runs along an isolated edge of `G - J`. -/
private theorem cover_count_edgesJ1_eq_zero {ie iE jE ga gb i₁ i₂ : Sym2 V → V} {y : V → V}
    {NC : Finset V} {σ : V → Equiv.Perm V} {P₁ : Finset (V × V)} {P₂ : Finset (Sym2 V)}
    (C : Sym2 V → ℕ)
    (hC : ∀ f, C f =
      ((edgesJ2 E J).filter fun e ↦ s(iE e, jE e) = f).card +
        2 * ((P₁.filter fun p ↦ s(p.snd, p.fst) = f).card +
          (P₁.filter fun p ↦ s(p.fst, σ p.fst p.snd) = f).card +
          (P₂.filter fun e ↦ s(y (i₁ e), i₁ e) = f).card +
          (P₂.filter fun e ↦ s(i₁ e, i₂ e) = f).card +
          (P₂.filter fun e ↦ s(i₂ e, y (i₂ e)) = f).card) +
        (((edgesJ4 E J).filter fun e ↦ s(ga e, gb e) = f).card +
          ((edgesJ4 E J).filter fun e ↦ s(gb e, ie e) = f).card +
          ((edgesJ4 E J).filter fun e ↦ s(ie e, ga e) = f).card))
    (hab : ∀ e, s(ga e, gb e) = e) (hyJ : ∀ i ∈ NC, y i ∈ J)
    (hjEJ : ∀ e ∈ edgesJ2 E J, jE e ∈ J)
    (hP₂ : ∀ e ∈ P₂, e ∈ edgesJ2 E J ∧ s(i₁ e, i₂ e) = e ∧ i₁ e ∈ NC ∧ i₂ e ∈ NC ∧
      y (i₁ e) ≠ y (i₂ e) ∧ ∀ g ∈ edgesJ4 E J, ie g ≠ i₁ e ∧ ie g ≠ i₂ e)
    (hP2 : ∀ p ∈ P₁, p.snd ∈ J) (hP3 : ∀ p ∈ P₁, σ p.fst p.snd ∈ J) {f : Sym2 V}
    (hf : f ∈ edgesJ1 E J) : C f = 0 := by
  have ha4 : ∀ e ∈ edgesJ4 E J, ga e ∈ J := fun e he ↦ (mem_edgesJ4.mp he).right _ (by
    have h := Sym2.mem_mk_left (ga e) (gb e); rwa [hab e] at h)
  have hb4 : ∀ e ∈ edgesJ4 E J, gb e ∈ J := fun e he ↦ (mem_edgesJ4.mp he).right _ (by
    have h := Sym2.mem_mk_right (ga e) (gb e); rwa [hab e] at h)
  have hout : ∀ w ∈ f, w ∉ J := (mem_outEdges.mp (mem_edgesJ1.mp hf).left).right
  have hin : ∀ {u w : V}, s(u, w) = f → u ∉ J ∧ w ∉ J := fun h ↦
    ⟨hout _ (h ▸ Sym2.mem_mk_left _ _), hout _ (h ▸ Sym2.mem_mk_right _ _)⟩
  have hmid : ∀ e ∈ P₂, s(i₁ e, i₂ e) ≠ f := fun e he h ↦ by
    rw [(hP₂ e he).right.left] at h
    subst h
    exact (mem_edgesJ1.mp hf).right (mem_edgesJ2.mp (hP₂ e he).left).right
  simp only [hC, card_filter_eq_zero_iff.mpr fun e he h ↦ (hin h).right (hjEJ e he),
    card_filter_eq_zero_iff.mpr fun r hr h ↦ (hin h).left (hP2 r hr),
    card_filter_eq_zero_iff.mpr fun r hr h ↦ (hin h).right (hP3 r hr),
    card_filter_eq_zero_iff.mpr fun e he h ↦ (hin h).left (hyJ _ (hP₂ e he).right.right.left),
    card_filter_eq_zero_iff.mpr fun e he h ↦ hmid e he h,
    card_filter_eq_zero_iff.mpr fun e he h ↦
      (hin h).right (hyJ _ (hP₂ e he).right.right.right.left),
    card_filter_eq_zero_iff.mpr fun e he h ↦ (hin h).left (ha4 e he),
    card_filter_eq_zero_iff.mpr fun e he h ↦ (hin h).left (hb4 e he),
    card_filter_eq_zero_iff.mpr fun e he h ↦ (hin h).right (ha4 e he)]

/-- The covering step of [Zhu2022, Lemma 9]: abstract vertex data giving a covering family with edge
multiplicities at most `4`. -/
theorem algCh_four_of_data (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : IsGood E J) (h₁ : AlgCh (edgesJ1 E J) 4)
    (ie : Sym2 V → V) (hinj : Set.InjOn ie (edgesJ4 E J))
    (hie : ∀ e ∈ edgesJ4 E J, ie e ∉ J ∧ ∀ w ∈ e, s(ie e, w) ∈ E ∧ privN E J w = ∅)
    (NC : Finset V) (x y : V → V)
    (hNC : ∀ i ∈ NC, i ∉ J ∧ x i ∈ nJ E J i ∧ y i ∈ nJ E J i ∧ x i ≠ y i)
    (hT : ∀ g ∈ edgesJ4 E J,
      ie g ∈ NC ∧ x (ie g) = (Quot.out g).snd ∧ y (ie g) = (Quot.out g).fst)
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
  have : Nonempty V := ⟨(Quot.out hJ.touch.choose).fst⟩
  set ga : Sym2 V → V := fun e ↦ (Quot.out e).fst with hga
  set gb : Sym2 V → V := fun e ↦ (Quot.out e).snd with hgb
  have hab : ∀ e, s(ga e, gb e) = e := Sym2.mk_fst_out_snd_out
  -- the permutations
  choose σ hσ using exists_cover_perm (J := J) hNC
  -- the paths
  set P₁ : Finset (V × V) := ((E.biUnion Sym2.toFinset) ×ˢ J).filter fun p ↦
    p.fst ∉ J ∧ 2 ≤ (nJ E J p.fst).card ∧
    p.snd ∈ nJ E J p.fst ∧ ¬ (p.fst ∈ NC ∧ p.snd = x p.fst) with hP₁
  have mem_P₁ : ∀ {p : V × V}, p ∈ P₁ ↔ p.fst ∉ J ∧ 2 ≤ (nJ E J p.fst).card ∧
      p.snd ∈ nJ E J p.fst ∧ ¬ (p.fst ∈ NC ∧ p.snd = x p.fst) := by
    intro p
    simp only [P₁, mem_filter, mem_product, and_iff_right_iff_imp]
    rintro ⟨-, -, h, -⟩
    exact ⟨mem_biUnion.mpr ⟨_, (mem_nJ.mp h).right, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩,
      (mem_nJ.mp h).left⟩
  set P : Finset ((V × V) ⊕ Sym2 V) := P₁.disjSum P₂ with hP
  set st : (V × V) ⊕ Sym2 V → V := Sum.elim Prod.snd fun e ↦ y (i₁ e) with hst
  set l : (V × V) ⊕ Sym2 V → List V :=
    Sum.elim (fun p ↦ [p.fst, σ p.fst p.snd]) (fun e ↦ [i₁ e, i₂ e, y (i₂ e)]) with hl
  set K₄ : Sym2 V → Sym2 V →₀ ℕ := fun e ↦ walkK [ga e, gb e, ie e, ga e] with hK₄
  have hend₁ : ∀ p : V × V, pathEnd st l (Sum.inl p) = σ p.fst p.snd := fun p ↦ rfl
  have hend₂ : ∀ e : Sym2 V, pathEnd st l (Sum.inr e) = y (i₂ e) := fun e ↦ rfl
  have hσJ : ∀ p ∈ P₁, σ p.fst p.snd ∈ nJ E J p.fst := fun p hp ↦
    ((hσ p.fst).left _ (mem_P₁.mp hp).right.right.left).left
  have hP1 : ∀ p ∈ P₁, p.fst ∉ J := fun p hp ↦ (mem_P₁.mp hp).left
  have hP2 : ∀ p ∈ P₁, p.snd ∈ J := fun p hp ↦ (mem_nJ.mp (mem_P₁.mp hp).right.right.left).left
  have hP3 : ∀ p ∈ P₁, σ p.fst p.snd ∈ J := fun p hp ↦ (mem_nJ.mp (hσJ p hp)).left
  have hyJ : ∀ i ∈ NC, y i ∈ J := fun i hi ↦ (mem_nJ.mp (hNC i hi).right.right.left).left
  have hjEJ : ∀ e ∈ edgesJ2 E J, jE e ∈ J := fun e he ↦ (mem_nJ.mp (hjE e he)).left
  have hP₂E : ∀ e ∈ P₂, e ∈ E := fun e he ↦
    (mem_outEdges.mp (mem_edgesJ2.mp (hP₂ e he).left).left).left
  -- the edge multiplicities of the covering family
  set C : Sym2 V → ℕ := fun f ↦
    ((edgesJ2 E J).filter fun e ↦ s(iE e, jE e) = f).card +
      2 * ((P₁.filter fun p ↦ s(p.snd, p.fst) = f).card +
        (P₁.filter fun p ↦ s(p.fst, σ p.fst p.snd) = f).card +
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
  have hbound : ∀ f, C f ≤ 4 := cover_card_le_four C (fun _ ↦ rfl) hE hinj hab
    hT hNC hiE hjEJ hcov hP₂ hP1 hP2 hP3
    (fun r hr ↦ ⟨(mem_P₁.mp hr).right.left, (mem_P₁.mp hr).right.right.right⟩)
    (fun i hi ↦ (hσ i).right hi)
  refine algCh_of_cover hE h₁ iE jE hiE hjEJ (fun e he ↦ (mem_nJ.mp (hjE e he)).right) P st l
    ?_ ?_ ?_ ?_ ?_ K₄ (fun e _ w hw ↦ ?_) (fun e he f hf ↦ ?_) (fun f ↦ (hcovK f).trans_le
    (hbound f)) ?_
  · rintro (r | e) hr
    · exact hP2 r (inl_mem_disjSum.mp hr)
    · exact hyJ _ (hP₂ e (inr_mem_disjSum.mp hr)).right.right.left
  · rintro (r | e) hr
    · rw [hend₁]; exact hP3 r (inl_mem_disjSum.mp hr)
    · rw [hend₂]; exact hyJ _ (hP₂ e (inr_mem_disjSum.mp hr)).right.right.right.left
  · rintro (r | e) hr
    · have hr := inl_mem_disjSum.mp hr
      rw [hend₁]
      exact (((hσ r.fst).left _ (mem_P₁.mp hr).right.right.left).right.right
          (mem_P₁.mp hr).right.left).symm
    · rw [hend₂]; exact (hP₂ e (inr_mem_disjSum.mp hr)).right.right.right.right.left
  · rintro (r | e) hr
    · have hr := inl_mem_disjSum.mp hr
      simp only [st, l, Sum.elim_inl, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨by rw [Sym2.eq_swap]; exact (mem_nJ.mp (mem_P₁.mp hr).right.right.left).right,
        (mem_nJ.mp (hσJ r hr)).right⟩
    · have he := hP₂ e (inr_mem_disjSum.mp hr)
      simp only [st, l, Sum.elim_inr, List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨?_, by rw [he.right.left]; exact hP₂E e (inr_mem_disjSum.mp hr),
        (mem_nJ.mp (hNC _ he.right.right.right.left).right.right.left).right⟩
      rw [Sym2.eq_swap]; exact (mem_nJ.mp (hNC _ he.right.right.left).right.right.left).right
  · -- the condition on `ψ`
    rw [Finsupp.le_def]
    intro j
    simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
      sum_add_distrib, sum_boole, Nat.cast_id, P, sum_disjSum, hend₁, hend₂, st,
      Sum.elim_inl, Sum.elim_inr]
    exact cover_jEnd_card_le hJ hσ mem_P₁ hwit j
  · rcases Sym2.mem_iff.mp (show w ∈ s(ga e, gb e) by rwa [hab e]) with rfl | rfl
    · exact (X_mem_edgeW_triangle _ _ _).left
    · exact (X_mem_edgeW_triangle _ _ _).right
  · have heE := (mem_edgesJ4.mp he).left
    have n₁ : s(ga e, gb e) ≠ f := fun h ↦ hf (by rw [← h, hab]; exact heE)
    have n₂ : s(gb e, ie e) ≠ f := fun h ↦ hf (by
      rw [← h, Sym2.eq_swap]; exact ((hie e he).right _ (Sym2.out_snd_mem e)).left)
    have n₃ : s(ie e, ga e) ≠ f := fun h ↦ hf (by
      rw [← h]; exact ((hie e he).right _ (Sym2.out_fst_mem e)).left)
    simp [K₄, walkK_triangle, n₁, n₂, n₃]
  · intro f hf
    rw [hcovK f]
    exact cover_count_edgesJ1_eq_zero C (fun _ ↦ rfl) hab hyJ hjEJ hP₂ hP2 hP3 hf

end PaperLib.ZhuOneFive
