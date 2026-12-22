/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.GoodSubset
import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.CoverAssignment
import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.LightEdgeReduction

/-!
# Every Nice Graph Is Algebraically (1,5)-Choosable

The proof is by induction on the number of edges.

* If an edge `uv` meets at most `5` edges (itself included), has a further edge `uw` at `u`, and
  removing all edges at `u` or `v` leaves a nice graph, then `algCh_of_light_edge` reduces to the
  smaller graph.
* Otherwise take a good subset `J` of minimum size. Removing a vertex of `J` keeps `J` good under
  suitable conditions, and the obstruction to the reduction shows that `J` satisfies the extra
  hypothesis of `algCh_four_of_isGood`.

## Main results

* `algCh_four`: every nice graph is algebraically `(1,5)`-choosable.
* `algCh_five`: every nice graph is algebraically `(1,6)`-choosable, a weakening of `algCh_four`.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Section 5
  (Theorem 3; Lemma 5 for removing a vertex from a good subset; Theorem 2 for the weaker bound).
-/

public section

open Finset

namespace PaperLib.ZhuOneFive

variable {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)} {J : Finset V}

/-! ### 1. Small Facts About Edges -/

omit [DecidableEq V] in
private theorem eq_mk_of_mem_of_mem {f : Sym2 V} {x y : V} (hx : x ∈ f) (hy : y ∈ f) (hxy : x ≠ y) :
    f = s(x, y) := by
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hx
  rcases Sym2.mem_iff.mp hy with h | h
  · exact absurd h.symm hxy
  · rw [h]

omit [DecidableEq V] in
private theorem exists_of_not_isolated {S : Finset (Sym2 V)} {e : Sym2 V} (h : ¬ IsIsolatedIn S e) :
    ∃ f ∈ S, f ≠ e ∧ ∃ w ∈ e, w ∈ f := by
  simp only [IsIsolatedIn, not_forall, not_not] at h
  obtain ⟨f, hf, hfe, w, hw, hwf⟩ := h
  exact ⟨f, hf, hfe, w, hw, hwf⟩

omit [DecidableEq V] in
private theorem exists_isolated_of_not_nice (hE : Nice E) {S : Finset (Sym2 V)} (hS : S ⊆ E)
    (h : ¬ Nice S) : ∃ e ∈ S, IsIsolatedIn S e := by
  by_contra hc
  push Not at hc
  exact h ⟨fun e he ↦ hE.left e (hS he), hc⟩

/-! ### 2. Light Edges -/

/-- The edges meeting neither `u` nor `v`. -/
private def rest (E : Finset (Sym2 V)) (u v : V) : Finset (Sym2 V) :=
  E.filter fun e ↦ ¬ (u ∈ e ∨ v ∈ e)

private theorem mem_rest {u v : V} {e : Sym2 V} : e ∈ rest E u v ↔ e ∈ E ∧ u ∉ e ∧ v ∉ e := by
  simp [rest, not_or]

private theorem rest_subset (u v : V) : rest E u v ⊆ E := filter_subset _ _

/-- `uv` is a light edge with a further edge `uw`: at most `5` edges meet `u` or `v`. -/
private def Light (E : Finset (Sym2 V)) (u v w : V) : Prop :=
  s(u, v) ∈ E ∧ s(u, w) ∈ E ∧ w ≠ v ∧ (E.filter fun e ↦ u ∈ e ∨ v ∈ e).card ≤ 5

private theorem card_rest_lt {u v : V} (h : s(u, v) ∈ E) : (rest E u v).card < E.card :=
  card_lt_card (filter_ssubset.mpr ⟨_, h, fun h' ↦ h' (Or.inl (Sym2.mem_mk_left u v))⟩)

/-- Removing a light edge with a nice remainder. -/
private theorem algCh_of_light (hE : Nice E) {u v w : V} (hl : Light E u v w)
    (h' : AlgCh (rest E u v) 4) : AlgCh E 4 :=
  algCh_of_light_edge hE.left hl.left hl.right.left hl.right.right.left hl.right.right.right h'

/-! ### 3. The Obstruction to Removing a Light Edge -/

private theorem obstruction_aux (hE : Nice E) (hirr : ∀ a b t, Light E a b t → ¬ Nice (rest E a b))
    {u v : V} (huv : s(u, v) ∈ E) {a b t : V} (hab : s(a, b) ∈ E) (hau : a ≠ u)
    (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (hiso : IsIsolatedIn (rest E u v) s(a, b))
    (ht : t = u ∨ t = v) (hat : s(a, t) ∈ E) :
    ∃ a b, s(a, b) ∈ E ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧
      (∀ z, s(u, z) ∈ E → z = v ∨ z = a ∨ z = b) ∧
      (∀ z, s(v, z) ∈ E → z = u ∨ z = a ∨ z = b) := by
  -- `(a, b, t)` is light
  have hsub : (E.filter fun e ↦ a ∈ e ∨ b ∈ e) ⊆
      [s(a, b), s(a, u), s(a, v), s(b, u), s(b, v)].toFinset := by
    intro e he
    obtain ⟨heE, hd⟩ := mem_filter.mp he
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    by_cases heq : e = s(a, b)
    · exact Or.inl heq
    have hnr : e ∉ rest E u v := fun hr ↦ by
      rcases hd with h | h
      · exact hiso e hr heq a (Sym2.mem_mk_left a b) h
      · exact hiso e hr heq b (Sym2.mem_mk_right a b) h
    have huv : u ∈ e ∨ v ∈ e := by
      by_contra h
      push Not at h
      exact hnr (mem_rest.mpr ⟨heE, h⟩)
    right
    rcases hd with h | h <;> rcases huv with h' | h'
    · exact Or.inl (eq_mk_of_mem_of_mem h h' hau)
    · exact Or.inr (Or.inl (eq_mk_of_mem_of_mem h h' hav))
    · exact Or.inr (Or.inr (Or.inl (eq_mk_of_mem_of_mem h h' hbu)))
    · exact Or.inr (Or.inr (Or.inr (eq_mk_of_mem_of_mem h h' hbv)))
  have htb : t ≠ b := by rcases ht with rfl | rfl <;> exact fun h ↦ by simp_all
  have hlight : Light E a b t :=
    ⟨hab, hat, htb, (card_le_card hsub).trans (List.toFinset_card_le _)⟩
  -- the isolated edge left after removing `a` and `b` is `uv`
  obtain ⟨e₁, he₁, hiso₁⟩ := exists_isolated_of_not_nice hE (rest_subset a b) (hirr a b t hlight)
  induction e₁ using Sym2.ind with | mk c d =>
  obtain ⟨hcdE, hac, hbc⟩ := mem_rest.mp he₁
  obtain ⟨f, hf, hfne, z, hz, hzf⟩ := exists_of_not_isolated (hE.right _ hcdE)
  have hza : z ≠ a := fun h ↦ hac (h ▸ hz)
  have hzb : z ≠ b := fun h ↦ hbc (h ▸ hz)
  have hfr : f ∉ rest E a b := fun hr ↦ hiso₁ f hr hfne z hz hzf
  obtain ⟨a', ha'f, ha'⟩ : ∃ a' ∈ f, a' = a ∨ a' = b := by
    by_contra h
    push Not at h
    exact hfr (mem_rest.mpr ⟨hf, fun h' ↦ (h a h').left rfl, fun h' ↦ (h b h').right rfl⟩)
  have hza' : z ≠ a' := by rcases ha' with rfl | rfl <;> assumption
  have hf' : f = s(z, a') := eq_mk_of_mem_of_mem hzf ha'f hza'
  have ha'ab : a' ∈ s(a, b) := by rcases ha' with rfl | rfl <;> simp
  have hfab : f ≠ s(a, b) := fun h ↦ by
    rw [h] at hzf
    rcases Sym2.mem_iff.mp hzf with h | h
    · exact hza h
    · exact hzb h
  have hfr' : f ∉ rest E u v := fun hr ↦ hiso f hr hfab a' ha'ab ha'f
  have ha'u : a' ≠ u := by rcases ha' with rfl | rfl <;> assumption
  have ha'v : a' ≠ v := by rcases ha' with rfl | rfl <;> assumption
  have hzuv : z = u ∨ z = v := by
    by_contra h
    push Not at h
    refine hfr' (mem_rest.mpr ⟨hf, fun hu ↦ ?_, fun hv ↦ ?_⟩)
    · rw [hf'] at hu
      rcases Sym2.mem_iff.mp hu with h' | h'
      · exact h.left h'.symm
      · exact ha'u h'.symm
    · rw [hf'] at hv
      rcases Sym2.mem_iff.mp hv with h' | h'
      · exact h.right h'.symm
      · exact ha'v h'.symm
  have huvr : s(u, v) ∈ rest E a b := by
    refine mem_rest.mpr ⟨huv, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.mem_iff.mp h with h | h
      · exact hau h
      · exact hav h
    · rcases Sym2.mem_iff.mp h with h | h
      · exact hbu h
      · exact hbv h
  have hcd : s(c, d) = s(u, v) := by
    by_contra hne
    refine hiso₁ _ huvr (Ne.symm hne) z hz ?_
    rcases hzuv with rfl | rfl <;> simp
  rw [hcd] at hiso₁
  refine ⟨a, b, hab, hau, hav, hbu, hbv, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · by_contra h
    push Not at h
    have hr : s(u, y) ∈ rest E a b := by
      refine mem_rest.mpr ⟨hy, fun h' ↦ ?_, fun h' ↦ ?_⟩
      · rcases Sym2.mem_iff.mp h' with h' | h'
        · exact hau h'
        · exact h.right.left h'.symm
      · rcases Sym2.mem_iff.mp h' with h' | h'
        · exact hbu h'
        · exact h.right.right h'.symm
    exact hiso₁ _ hr (fun h' ↦ h.left (Sym2.congr_right.mp h')) u (Sym2.mem_mk_left u v)
      (Sym2.mem_mk_left u y)
  · by_contra h
    push Not at h
    have hr : s(v, y) ∈ rest E a b := by
      refine mem_rest.mpr ⟨hy, fun h' ↦ ?_, fun h' ↦ ?_⟩
      · rcases Sym2.mem_iff.mp h' with h' | h'
        · exact hav h'
        · exact h.right.left h'.symm
      · rcases Sym2.mem_iff.mp h' with h' | h'
        · exact hbv h'
        · exact h.right.right h'.symm
    refine hiso₁ _ hr (fun h' ↦ ?_) v (Sym2.mem_mk_right u v) (Sym2.mem_mk_left v y)
    rcases Sym2.eq_iff.mp h' with ⟨hvu, -⟩ | ⟨-, hyu⟩
    · exact hE.ne huv hvu.symm
    · exact h.left hyu

/-- If no light edge can be removed, then the edges at the ends of a light edge `uv`, other than
`uv`, end in two adjacent vertices `a`, `b`. -/
private theorem obstruction (hE : Nice E) (hirr : ∀ a b t, Light E a b t → ¬ Nice (rest E a b))
    {u v w : V} (hl : Light E u v w) :
    ∃ a b, s(a, b) ∈ E ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧
      (∀ z, s(u, z) ∈ E → z = v ∨ z = a ∨ z = b) ∧
      (∀ z, s(v, z) ∈ E → z = u ∨ z = a ∨ z = b) := by
  obtain ⟨e₀, he₀, hiso⟩ := exists_isolated_of_not_nice hE (rest_subset u v) (hirr u v w hl)
  induction e₀ using Sym2.ind with | mk a b =>
  obtain ⟨habE, hu, hv⟩ := mem_rest.mp he₀
  have hau : a ≠ u := fun h ↦ hu (h ▸ Sym2.mem_mk_left a b)
  have hav : a ≠ v := fun h ↦ hv (h ▸ Sym2.mem_mk_left a b)
  have hbu : b ≠ u := fun h ↦ hu (h ▸ Sym2.mem_mk_right a b)
  have hbv : b ≠ v := fun h ↦ hv (h ▸ Sym2.mem_mk_right a b)
  obtain ⟨f, hf, hfne, z, hz, hzf⟩ := exists_of_not_isolated (hE.right _ habE)
  have hfr : f ∉ rest E u v := fun hr ↦ hiso f hr hfne z hz hzf
  obtain ⟨t, htf, ht⟩ : ∃ t ∈ f, t = u ∨ t = v := by
    by_contra h
    push Not at h
    exact hfr (mem_rest.mpr ⟨hf, fun h' ↦ (h u h').left rfl, fun h' ↦ (h v h').right rfl⟩)
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · have hzt : z ≠ t := by rcases ht with rfl | rfl <;> assumption
    rw [eq_mk_of_mem_of_mem hzf htf hzt] at hf
    exact obstruction_aux hE hirr hl.left habE hau hav hbu hbv hiso ht hf
  · have hzt : z ≠ t := by rcases ht with rfl | rfl <;> assumption
    rw [eq_mk_of_mem_of_mem hzf htf hzt] at hf
    rw [Sym2.eq_swap] at habE hiso
    exact obstruction_aux hE hirr hl.left habE hbu hbv hau hav hiso ht hf

/-! ### 4. Removing a Vertex From a Good Subset -/

/-- (J5) for `J \ {q}` in [Zhu2022, Lemma 5]: an isolated edge of `G - (J \ {q})` avoids `q`, so it
is an isolated edge of `G - J`, and its ends keep a neighbour in `J \ {q}`. -/
private theorem isGood_erase_cover₂ (hJ : IsGood E J) {q : V} (hpr : (privN E J q).Nonempty)
    (hbig : (bigOut E J q).Nonempty) :
    ∀ e ∈ edgesJ2 E (J.erase q), ∀ w ∈ e, (nJ E (J.erase q) w).Nonempty := by
  intro e he w hw
  obtain ⟨heo, hiso⟩ := mem_edgesJ2.mp he
  obtain ⟨heE, hout⟩ := mem_outEdges.mp heo
  obtain ⟨i, hi⟩ := hpr
  obtain ⟨o, ho⟩ := hbig
  obtain ⟨hiJ, hqi, hiN⟩ := mem_privN.mp hi
  obtain ⟨hon, ho2⟩ := mem_bigOut.mp ho
  obtain ⟨hoJ, hqo⟩ := mem_nOut.mp hon
  have hout' : ∀ z, z ∉ J → z ∉ J.erase q := fun z hz h ↦ hz (mem_of_mem_erase h)
  have hqe : q ∉ e := by
    intro hqe
    have hi_out : s(q, i) ∈ outEdges E (J.erase q) := mem_outEdges.mpr ⟨hqi, fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact notMem_erase _ _
      · exact hout' _ hiJ⟩
    have ho_out : s(q, o) ∈ outEdges E (J.erase q) := mem_outEdges.mpr ⟨hqo, fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact notMem_erase _ _
      · exact hout' _ hoJ⟩
    have hio : i ≠ o := fun h ↦ by
      rw [← h, hiN, card_singleton] at ho2; omega
    by_cases hei : s(q, i) = e
    · refine hiso _ ho_out (fun h ↦ hio ?_) q hqe (Sym2.mem_mk_left q o)
      exact Sym2.congr_right.mp (hei.trans h.symm)
    · exact hiso _ hi_out hei q hqe (Sym2.mem_mk_left q i)
  have hJe : ∀ z ∈ e, z ∉ J := fun z hz h ↦
    hout z hz (mem_erase.mpr ⟨fun h' ↦ hqe (h' ▸ hz), h⟩)
  have he2 : e ∈ edgesJ2 E J := mem_edgesJ2.mpr ⟨mem_outEdges.mpr ⟨heE, hJe⟩,
    fun f hf hfe z hz hzf ↦ hiso f (mem_outEdges.mpr ⟨(mem_outEdges.mp hf).left,
      fun y hy ↦ hout' y ((mem_outEdges.mp hf).right y hy)⟩) hfe z hz hzf⟩
  rw [show nJ E (J.erase q) w = (nJ E J w).erase q by
    ext z; simp only [mem_nJ, mem_erase]; tauto]
  have hqw : q ∉ nJ E J w := by
    intro hqw
    have hwq : s(w, q) ∈ outEdges E (J.erase q) := mem_outEdges.mpr ⟨(mem_nJ.mp hqw).right,
      fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hout z hw
        · exact notMem_erase _ _⟩
    exact hiso _ hwq (fun h ↦ hqe (h ▸ Sym2.mem_mk_right w q)) w hw (Sym2.mem_mk_left w q)
  rw [erase_eq_of_notMem hqw]
  exact hJ.cover₂ e he2 w hw

/-- [Zhu2022, Lemma 5]: if `q ∈ J` has a private neighbour, and its other neighbours outside `J` (of
which there is one) have at least three neighbours in `J`, then `J \ {q}` is good. -/
private theorem isGood_erase (hJ : IsGood E J) {q : V} (hq : q ∈ J) (hpr : (privN E J q).Nonempty)
    (hbig : (bigOut E J q).Nonempty) (h3 : ∀ o ∈ bigOut E J q, 3 ≤ (nJ E J o).card) :
    IsGood E (J.erase q) := by
  obtain ⟨ie, hinj, hie⟩ := hJ.tri
  -- `q` has no neighbour in `J`
  have hqJ : ∀ j ∈ J, s(q, j) ∉ E := fun j hj h ↦ by
    have h4 : s(q, j) ∈ edgesJ4 E J := mem_edgesJ4.mpr ⟨h, fun w hw ↦ by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
    exact hpr.ne_empty ((hie _ h4).right q (Sym2.mem_mk_left q j)).right
  have hnJ : ∀ v, nJ E (J.erase q) v = (nJ E J v).erase q := fun v ↦ by
    ext z; simp only [mem_nJ, mem_erase]; tauto
  have hnOut : ∀ j ∈ J, nOut E (J.erase q) j = nOut E J j := fun j hj ↦ by
    ext z
    simp only [mem_nOut, mem_erase, not_and_or, not_not]
    constructor
    · rintro ⟨h | h, hjz⟩
      · subst h; exact absurd (by rw [Sym2.eq_swap]; exact hjz) (hqJ j hj)
      · exact ⟨h, hjz⟩
    · rintro ⟨h, hjz⟩; exact ⟨Or.inr h, hjz⟩
  have hz : ∀ z ∈ nOut E J q, nJ E J z = {q} ∨ 3 ≤ (nJ E J z).card := by
    intro z hz
    have hqz : q ∈ nJ E J z := mem_nJ.mpr ⟨hq, by rw [Sym2.eq_swap]; exact (mem_nOut.mp hz).right⟩
    by_cases h2 : 2 ≤ (nJ E J z).card
    · exact Or.inr (h3 z (mem_bigOut.mpr ⟨hz, h2⟩))
    · exact Or.inl (eq_singleton_iff_unique_mem.mpr
        ⟨hqz, fun y hy ↦ card_le_one.mp (by omega) y hy q hqz⟩)
  have hnotq : ∀ j ∈ J, ∀ z, s(j, z) ∈ E → z ∉ J → j ≠ q → q ∈ nJ E J z →
      2 ≤ ((nJ E J z).erase q).card := by
    intro j hj z hjz hzJ hjq hqz
    have hzq : z ∈ nOut E J q := mem_nOut.mpr
        ⟨hzJ, by rw [Sym2.eq_swap]; exact (mem_nJ.mp hqz).right⟩
    have hjz' : j ∈ nJ E J z := mem_nJ.mpr ⟨hj, by rw [Sym2.eq_swap]; exact hjz⟩
    rcases hz z hzq with h | h
    · rw [h] at hjz'; exact absurd (mem_singleton.mp hjz') hjq
    · rw [card_erase_of_mem hqz]; omega
  have hpriv : ∀ j ∈ J, j ≠ q → privN E (J.erase q) j = privN E J j := by
    intro j hj hjq
    ext z
    simp only [mem_privN, mem_erase, not_and_or, not_not, hnJ]
    constructor
    · rintro ⟨h | h, hjz, hz'⟩
      · subst h; exact absurd (by rw [Sym2.eq_swap]; exact hjz) (hqJ j hj)
      · by_cases hqz : q ∈ nJ E J z
        · have := hnotq j hj z hjz h hjq hqz
          rw [hz', card_singleton] at this; omega
        · rw [erase_eq_of_notMem hqz] at hz'; exact ⟨h, hjz, hz'⟩
    · rintro ⟨h, hjz, hz'⟩
      have hqz : q ∉ nJ E J z := by rw [hz']; exact fun h' ↦ hjq (mem_singleton.mp h').symm
      exact ⟨Or.inr h, hjz, by rw [erase_eq_of_notMem hqz]; exact hz'⟩
  have h4 : edgesJ4 E (J.erase q) ⊆ edgesJ4 E J := fun e he ↦ by
    obtain ⟨heE, hw⟩ := mem_edgesJ4.mp he
    exact mem_edgesJ4.mpr ⟨heE, fun w h ↦ mem_of_mem_erase (hw w h)⟩
  refine ⟨?_, fun e he f hf hef ↦ hJ.matching e (h4 he) f (h4 hf) hef, ?_, ?_, ?_, ?_⟩
  · -- touch
    obtain ⟨o, ho⟩ := hbig
    obtain ⟨j, hj, hjq⟩ := exists_mem_ne (by have := h3 o ho; omega : 1 < (nJ E J o).card) q
    exact ⟨s(o, j), (mem_nJ.mp hj).right, j, Sym2.mem_mk_right o j,
      mem_erase.mpr ⟨hjq, (mem_nJ.mp hj).left⟩⟩
  · -- no_iso
    intro j hj i hi hij
    obtain ⟨hjq, hjJ⟩ := mem_erase.mp hj
    have hiJ : i ∉ J := fun h ↦ by
      by_cases hiq : i = q
      · subst hiq; exact hqJ j hjJ hij
      · exact hi (mem_erase.mpr ⟨hiq, h⟩)
    rw [hnJ, hnOut j hjJ]
    rcases hJ.no_iso j hjJ i hiJ hij with h | h
    · left
      by_cases hqi : q ∈ nJ E J i
      · exact hnotq j hjJ i (by rw [Sym2.eq_swap]; exact hij) hiJ hjq hqi
      · rwa [erase_eq_of_notMem hqi]
    · exact Or.inr h
  · -- priv
    intro j hj
    obtain ⟨hjq, hjJ⟩ := mem_erase.mp hj
    rw [hpriv j hjJ hjq]; exact hJ.priv j hjJ
  · -- tri
    refine ⟨ie, hinj.mono fun e he ↦ h4 he, fun e he ↦ ⟨fun h ↦ (hie e (h4 he)).left
      (mem_of_mem_erase h), fun w hw ↦ ⟨((hie e (h4 he)).right w hw).left, ?_⟩⟩⟩
    obtain ⟨hwq, hwJ⟩ := mem_erase.mp ((mem_edgesJ4.mp he).right w hw)
    rw [hpriv w hwJ hwq]; exact ((hie e (h4 he)).right w hw).right
  · exact isGood_erase_cover₂ hJ hpr hbig

/-! ### 5. The Extra Hypothesis for a Minimum Good Subset -/

/-- For a nice graph `E` without removable light edges and a good subset `J` of minimum size, no
vertex of `J` with a private neighbour has an end of an isolated edge of `G - J` as its only
neighbour outside `J` with at least two neighbours in `J`. -/
private theorem no_special (hE : Nice E) (hJ : IsGood E J)
    (hmin : ∀ J', IsGood E J' → J.card ≤ J'.card)
    (hirr : ∀ a b t, Light E a b t → ¬ Nice (rest E a b)) :
    ∀ j ∈ J, (privN E J j).Nonempty → ∀ p, bigOut E J j = {p} →
      ∀ e ∈ edgesJ2 E J, p ∉ e := by
  intro j hj hpr p hp e he hpe
  obtain ⟨ie, -, hie⟩ := hJ.tri
  obtain ⟨q, hq⟩ := hpr
  obtain ⟨hqJ, hjq, hqN⟩ := mem_privN.mp hq
  have hpb : p ∈ bigOut E J j := hp ▸ mem_singleton_self p
  obtain ⟨hpo, hp2⟩ := mem_bigOut.mp hpb
  obtain ⟨hpJ, hjp⟩ := mem_nOut.mp hpo
  -- `p` has exactly two neighbours in `J`
  have hp3 : ¬ 3 ≤ (nJ E J p).card := fun h3 ↦ by
    have hgood := isGood_erase hJ hj ⟨q, hq⟩ ⟨p, hpb⟩ fun o ho ↦ by
      rw [hp] at ho; rw [mem_singleton.mp ho]; exact h3
    have := hmin _ hgood
    have := card_erase_lt_of_mem hj
    omega
  have hjpN : j ∈ nJ E J p := mem_nJ.mpr ⟨hj, by rw [Sym2.eq_swap]; exact hjp⟩
  obtain ⟨j₂, hj₂, hj₂j⟩ := exists_mem_ne (by omega : 1 < (nJ E J p).card) j
  have hNp : nJ E J p = {j, j₂} :=
    (eq_of_subset_of_card_le (insert_subset hjpN (singleton_subset_iff.mpr hj₂))
      (by rw [card_pair (Ne.symm hj₂j)]; omega)).symm
  -- the neighbours of `j` and of `p`
  have hNj : ∀ z, s(j, z) ∈ E → z = p ∨ z = q := by
    intro z hz
    by_cases hzJ : z ∈ J
    · have h4 : s(j, z) ∈ edgesJ4 E J := mem_edgesJ4.mpr ⟨hz, fun w hw ↦ by
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
      exact absurd ((hie _ h4).right j (Sym2.mem_mk_left j z)).right (ne_empty_of_mem hq)
    have hzo : z ∈ nOut E J j := mem_nOut.mpr ⟨hzJ, hz⟩
    have hjz : j ∈ nJ E J z := mem_nJ.mpr ⟨hj, by rw [Sym2.eq_swap]; exact hz⟩
    by_cases h2 : 2 ≤ (nJ E J z).card
    · left
      have := mem_bigOut.mpr ⟨hzo, h2⟩
      rw [hp] at this; exact mem_singleton.mp this
    · right
      have hzp : z ∈ privN E J j := mem_privN.mpr ⟨hzJ, hz, eq_singleton_iff_unique_mem.mpr
        ⟨hjz, fun y hy ↦ card_le_one.mp (by omega) y hy j hjz⟩⟩
      exact card_le_one.mp (hJ.priv j hj) z hzp q hq
  obtain ⟨heo, hiso⟩ := mem_edgesJ2.mp he
  obtain ⟨p', rfl⟩ := Sym2.mem_iff_exists.mp hpe
  have hNp' : ∀ z, s(p, z) ∈ E → z = j ∨ z = j₂ ∨ z = p' := by
    intro z hz
    by_cases hzJ : z ∈ J
    · have : z ∈ nJ E J p := mem_nJ.mpr ⟨hzJ, hz⟩
      rw [hNp, mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · right; right
      by_contra hne
      have hzo : s(p, z) ∈ outEdges E J := mem_outEdges.mpr ⟨hz, fun y hy ↦ by
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact hpJ
        · exact hzJ⟩
      exact hiso _ hzo (fun h ↦ hne (Sym2.congr_right.mp h)) p (Sym2.mem_mk_left p p')
        (Sym2.mem_mk_left p z)
  -- `(j, p, q)` is light
  have hqp : q ≠ p := fun h ↦ by
    rw [h, hNp] at hqN
    exact hj₂j (mem_singleton.mp
      (hqN ▸ mem_insert_of_mem (mem_singleton_self _) : j₂ ∈ ({j} : Finset V)))
  have hlight : Light E j p q := by
    refine ⟨hjp, hjq, hqp, (card_le_card fun f hf ↦ ?_).trans
      ((List.toFinset_card_le [s(j, p), s(j, q), s(p, j₂), s(p, p')]).trans (by simp))⟩
    obtain ⟨hfE, hd⟩ := mem_filter.mp hf
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    rcases hd with h | h
    · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp h
      rcases hNj z hfE with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp h
      rcases hNp' z hfE with rfl | rfl | rfl
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  -- the obstruction forces `j₂ q` to be an edge
  obtain ⟨a, b, hab, -, -, -, -, hNa, hNb⟩ := obstruction hE hirr hlight
  have hq' : q = a ∨ q = b := (hNa q hjq).resolve_left hqp
  have hj₂' : j₂ = a ∨ j₂ = b := by
    rcases hNb j₂ ((mem_nJ.mp hj₂).right) with h | h
    · exact absurd h hj₂j
    · exact h
  have hj₂J : j₂ ∈ J := (mem_nJ.mp hj₂).left
  have hj₂q : j₂ ≠ q := fun h ↦ hqJ (h ▸ hj₂J)
  have hqj₂ : s(q, j₂) ∈ E := by
    rcases hq' with rfl | rfl <;> rcases hj₂' with rfl | rfl
    · exact absurd rfl hj₂q
    · exact hab
    · rw [Sym2.eq_swap]; exact hab
    · exact absurd rfl hj₂q
  have : j₂ ∈ nJ E J q := mem_nJ.mpr ⟨hj₂J, hqj₂⟩
  rw [hqN] at this
  exact hj₂j (mem_singleton.mp this)

/-! ### 6. Induction on the Number of Edges -/

private theorem exists_isGood_min (hE : Nice E) (hne : E.Nonempty) :
    ∃ J, IsGood E J ∧ ∀ J', IsGood E J' → J.card ≤ J'.card := by
  classical
  obtain ⟨J₀, hJ₀⟩ := exists_isGood hE hne
  have hP : ∃ n, ∃ J, IsGood E J ∧ J.card = n := ⟨_, J₀, hJ₀, rfl⟩
  obtain ⟨J, hJ, hc⟩ := Nat.find_spec hP
  exact ⟨J, hJ, fun J' hJ' ↦ hc.le.trans (Nat.find_min' hP ⟨J', hJ', rfl⟩)⟩

omit [DecidableEq V] in
/-- [Zhu2022, Theorem 3]: every nice graph is algebraically `(1,5)`-choosable. -/
theorem algCh_four (hE : Nice E) : AlgCh E 4 := by
  classical
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact algCh_empty 4
  by_cases hred : ∃ u v w, Light E u v w ∧ Nice (rest E u v)
  · obtain ⟨u, v, w, hl, hnice⟩ := hred
    exact algCh_of_light hE hl (ih _ (hn ▸ card_rest_lt hl.left) hnice rfl)
  push Not at hred
  obtain ⟨J, hJ, hmin⟩ := exists_isGood_min hE hne
  exact algCh_four_of_isGood hE.left hJ (ih _ (hn ▸ card_edgesJ1_lt hJ) (hE.edgesJ1 J) rfl)
    (no_special hE hJ hmin hred)

omit [DecidableEq V] in
/-- Every nice graph is algebraically `(1,6)`-choosable; a weakening of `algCh_four`. -/
theorem algCh_five (hE : Nice E) : AlgCh E 5 :=
  (algCh_four hE).mono (by norm_num)

/-! ### Non-vacuity

The path `0 - 1 - 2` is nice, so the predicates of this development are all met by one
concrete graph. -/

/-- The path `0 - 1 - 2`. -/
private abbrev path3 : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2)}

private theorem nice_path3 : Nice path3 := by
  refine ⟨by decide, fun e he hiso ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact hiso s(1, 2) (by simp) (by decide) 1 (by simp) (by simp)
  · exact hiso s(0, 1) (by simp) (by decide) 1 (by simp) (by simp)

example : ∃ J, IsGood path3 J := exists_isGood nice_path3 ⟨s(0, 1), by simp⟩

example : IsIndep path3 {0, 2} := by
  unfold IsIndep
  decide

example : AlgCh path3 4 := algCh_four nice_path3

example : ∃ K, IsSufficient path3 K := by
  obtain ⟨K, -, -, hK⟩ := algCh_four nice_path3
  exact ⟨K, hK⟩

example : IsIsolatedIn ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) s(0, 1) := by
  intro f hf hne w hw hwf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · exact hne rfl
  · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> rcases Sym2.mem_iff.mp hwf with h | h <;>
      simp at h

end PaperLib.ZhuOneFive
