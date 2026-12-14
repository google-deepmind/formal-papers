/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# Complete vertices see the interior

Let `P` be an odd path off an anticonnected set `X`, with `X`-complete ends and no `X`-complete
edge. Then every `X`-complete vertex has a neighbour in the interior of `P`. This follows from the
Roussel–Rubio lemma.

## Main results

* `exists_interior_adj_of_vertexComplete`: every complete vertex sees the interior

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.2)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Generic helpers -/

section Helpers

variable {V : Type*}

/-- A list of at least four distinct vertices whose adjacencies are the cyclically
consecutive pairs *for indices `i ≤ j`* is a hole: the remaining pairs follow by
symmetry of adjacency. -/
private theorem isHoleList_of_le' {G : SimpleGraph V} {l : List V}
    (h4 : 4 ≤ l.length) (hnd : l.Nodup)
    (hadj : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i ≤ j →
      (G.Adj (l[i]'hi) (l[j]'hj) ↔ (j = (i + 1) % l.length ∨ i = (j + 1) % l.length))) :
    IsHoleList G l := by
  refine ⟨h4, hnd, ?_⟩
  intro i j hi hj
  rcases le_total i j with h | h
  · exact hadj i j hi hj h
  · rw [SimpleGraph.adj_comm, hadj j i hj hi h]
    tauto

/-- On a cycle of length `n + 1`, for indices `i ≤ j ≤ n`, being cyclically
consecutive means `j = i + 1` or (the wrap-around) `i = 0` and `j = n`. -/
private theorem cyc_rhs {n i j : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≤ j) :
    (j = (i + 1) % (n + 1) ∨ i = (j + 1) % (n + 1)) ↔ (j = i + 1 ∨ (i = 0 ∧ j = n)) := by
  have h1 : (i + 1) % (n + 1) = if i = n then 0 else i + 1 := by
    by_cases h : i = n
    · simp [h]
    · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
  have h2 : (j + 1) % (n + 1) = if j = n then 0 else j + 1 := by
    by_cases h : j = n
    · simp [h]
    · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  split_ifs <;> omega

/-- A list of length four is a four-element literal. -/
private theorem length_eq_four' {α : Type*} {l : List α} (h : l.length = 4) :
    ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- If `a, b` is a leap for an odd path `p` of length at least five, then a vertex adjacent to both
`a` and `b` and having no neighbour in `interior p` cannot lie on `p` and closes the leap into an
odd hole. -/
private theorem false_of_leap_no_interior_adj {G : SimpleGraph V} (hG : IsBerge G)
    {p : List V} {p₁ pn v a b : V} (hp : IsPathFrom G p p₁ pn) (hodd : Odd (pathLength p))
    (h5 : 5 ≤ pathLength p) (hanp : a ∉ p) (hbnp : b ∉ p)
    (hvna : v ≠ a) (hvnb : v ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hleap : IsLeapForPath G p a b) (hcon : ∀ w ∈ interior p, ¬ G.Adj v w) : False := by
  obtain ⟨-, -, hab, hnab, hadja, hadjb⟩ := hleap
  have hpl := hp.isPathList
  have hn6 : 6 ≤ p.length := by have := pathLength.eq_1 p; omega
  have hmemint : ∀ (k : ℕ) (hk : k < p.length), 1 ≤ k → k ≤ p.length - 2 → p[k]'hk ∈ interior p :=
    fun k hk h1 h2 => getElem_mem_interior hpl hk h1 (by omega)
  have hvnp : v ∉ p := by
    intro hvp
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hvp
    have hka := (hadja k hk).mp (by rw [hkv]; exact hva.symm)
    have hkb := (hadjb k hk).mp (by rw [hkv]; exact hvb.symm)
    rcases (by omega : k = 0 ∨ k = p.length - 1) with rfl | rfl
    · exact hcon _ (hmemint 1 (by omega) (by omega) (by omega))
        (by rw [← hkv]; exact (hp.adj_iff (i := 0) (j := 1) hk (by omega)).mpr (Or.inl rfl))
    · exact hcon _ (hmemint (p.length - 2) (by omega) (by omega) (by omega)) (by
        rw [← hkv]
        exact (hp.adj_iff (i := p.length - 1)
            (j := p.length - 2) hk (by omega)).mpr (Or.inr (by omega)))
  let f : ℕ → V := fun j =>
    if j = 0 then v else if j = 1 then a else if j = p.length then b else p.getD (j - 1) v
  have hfcases : ∀ j ≤ p.length, (j = 0 ∧ f j = v) ∨ (j = 1 ∧ f j = a) ∨
      (j = p.length ∧ f j = b) ∨
      (∃ hj : j - 1 < p.length, 2 ≤ j ∧ j ≤ p.length - 1 ∧ f j = p[j - 1]'hj) := by
    intro j hj
    by_cases h0 : j = 0
    · exact Or.inl ⟨h0, by simp [f, h0]⟩
    by_cases h1 : j = 1
    · exact Or.inr (Or.inl ⟨h1, by simp [f, h1]⟩)
    by_cases hn : j = p.length
    · exact Or.inr (Or.inr (Or.inl ⟨hn, by
        dsimp only [f]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left hn]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by
        simp only [f, ite_eq_right h0, ite_eq_right h1, ite_eq_right hn]
        exact List.getD_eq_getElem p v (by omega)⟩))
  have hLp : ((List.range (p.length + 1)).map f).length = p.length + 1 := by simp
  have hhole : IsHoleList G ((List.range (p.length + 1)).map f) := by
    refine isHoleList_of_le' (by rw [hLp]; omega) ?_ ?_
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      rcases hfcases x (by omega) with ⟨rfl, hex⟩ | ⟨rfl, hex⟩ | ⟨rfl, hex⟩ | ⟨hkx, _, _, hex⟩ <;>
        rcases hfcases y (by omega) with ⟨rfl, hey⟩ | ⟨rfl, hey⟩ | ⟨rfl, hey⟩ | ⟨hky, _, _, hey⟩
      · rfl
      · exact absurd (hex.symm.trans (hxy.trans hey)) hvna
      · exact absurd (hex.symm.trans (hxy.trans hey)) hvnb
      · exact absurd (hex.symm.trans (hxy.trans hey) ▸ List.getElem_mem hky) hvnp
      · exact absurd (hey.symm.trans (hxy.symm.trans hex)) hvna
      · rfl
      · exact absurd (hex.symm.trans (hxy.trans hey)) hab
      · exact absurd (hex.symm.trans (hxy.trans hey) ▸ List.getElem_mem hky) hanp
      · exact absurd (hey.symm.trans (hxy.symm.trans hex)) hvnb
      · exact absurd (hey.symm.trans (hxy.symm.trans hex)) hab
      · rfl
      · exact absurd (hex.symm.trans (hxy.trans hey) ▸ List.getElem_mem hky) hbnp
      · exact absurd (hey.symm.trans (hxy.symm.trans hex) ▸ List.getElem_mem hkx) hvnp
      · exact absurd (hey.symm.trans (hxy.symm.trans hex) ▸ List.getElem_mem hkx) hanp
      · exact absurd (hey.symm.trans (hxy.symm.trans hex) ▸ List.getElem_mem hkx) hbnp
      · have := hpl.nodup.getElem_inj_iff.mp (hex.symm.trans (hxy.trans hey)); omega
    · intro i j hi hj hle
      have hi' : i ≤ p.length := by rw [hLp] at hi; omega
      have hj' : j ≤ p.length := by rw [hLp] at hj; omega
      simp only [List.getElem_map, List.getElem_range]
      rw [hLp, cyc_rhs (by omega) hi' hj' hle]
      rcases hfcases i hi' with ⟨hi0, hfi⟩ | ⟨hi1, hfi⟩ | ⟨hin, hfi⟩ | ⟨hki, hi2, hi3, hfi⟩ <;>
        rcases hfcases j hj' with ⟨hj0, hfj⟩ | ⟨hj1, hfj⟩ | ⟨hjn, hfj⟩ | ⟨hkj, hj2, hj3, hfj⟩
      · rw [hfi, hfj]; exact iff_of_false G.irrefl (by omega)
      · rw [hfi, hfj]; exact iff_of_true hva (Or.inl (by omega))
      · rw [hfi, hfj]; exact iff_of_true hvb (Or.inr ⟨by omega, by omega⟩)
      · rw [hfi, hfj]
        exact iff_of_false (hcon _ (hmemint (j - 1) hkj (by omega) (by omega))) (by omega)
      · omega
      · rw [hfi, hfj]; exact iff_of_false G.irrefl (by omega)
      · rw [hfi, hfj]; exact iff_of_false hnab (by omega)
      · rw [hfi, hfj, hadja (j - 1) hkj]; omega
      · omega
      · omega
      · rw [hfi, hfj]; exact iff_of_false G.irrefl (by omega)
      · omega
      · omega
      · omega
      · rw [hfi, hfj, G.adj_comm, hadjb (i - 1) hki]; omega
      · rw [hfi, hfj, hp.adj_iff hki hkj]; omega
  have hfin := hG.even_of_isHoleList hhole
  simp only [holeLength, List.length_map, List.length_range] at hfin
  obtain ⟨r, hr⟩ := hfin; obtain ⟨k, hk⟩ := hodd; have := pathLength.eq_1 p; omega

/-- If `p` has length three and `q` is an odd antipath between its two interior vertices with
interior in `X`, then an `X`-complete vertex `v` missing `interior p` closes `q` into an odd
antihole. -/
private theorem false_of_short_antipath_no_interior_adj {G : SimpleGraph V} (hG : IsBerge G)
    {X : Set V} {p q : List V} {p₁ pn cc dd v : V} (hp : IsPathFrom G p p₁ pn)
    (h3 : pathLength p = 3) (hint : interior p = [cc, dd])
    (hq : IsAntipathFrom G q cc dd) (hqodd : Odd (pathLength q))
    (hqint : ∀ x ∈ interior q, x ∈ X)
    (hvX : VertexComplete G v X) (hvnX : v ∉ X) (hcon : ∀ w ∈ interior p, ¬ G.Adj v w) : False := by
  have hpl := hp.isPathList
  have hlen4 : p.length = 4 := by have := pathLength.eq_1 p; omega
  obtain ⟨x0, x1, x2, x3, rfl⟩ := length_eq_four' hlen4
  have hintv : interior [x0, x1, x2, x3] = [x1, x2] := rfl
  rw [hintv] at hint
  obtain ⟨rfl, rfl⟩ : cc = x1 ∧ dd = x2 := by simpa using hint.symm
  have hadjcd : G.Adj cc dd := (hp.adj_iff (i := 1) (j := 2) (by simp) (by simp)).mpr (Or.inl rfl)
  have hnvc : ¬ G.Adj v cc := hcon cc (by rw [hintv]; simp)
  have hnvd : ¬ G.Adj v dd := hcon dd (by rw [hintv]; simp)
  have hvnc : v ≠ cc := by rintro rfl; exact hnvd hadjcd
  have hvnd : v ≠ dd := by rintro rfl; exact hnvc hadjcd.symm
  have hcv : Gᶜ.Adj v cc := (G.compl_adj v cc).mpr ⟨hvnc, hnvc⟩
  have hdv : Gᶜ.Adj v dd := (G.compl_adj v dd).mpr ⟨hvnd, hnvd⟩
  have hqlen1 : pathLength q ≠ 1 := fun h1 =>
    ((G.compl_adj cc dd).mp (isPathFrom_ends_adj_of_length_one hq h1)).2 hadjcd
  have hqpos : 0 < q.length := path_length_pos hq.isPathList
  have hm4 : 4 ≤ q.length := by obtain ⟨k, hk⟩ := hqodd; have := pathLength.eq_1 q; omega
  have hq0 : q[0]'(by omega) = cc := getElem_zero_of_head? hq.head?_eq (by omega)
  have hqlast : q[q.length - 1]'(by omega) = dd :=
    getElem_last_of_getLast? hq.getLast?_eq (by omega)
  have hvnq : v ∉ q := fun hvq =>
    hvnX (hqint v ((mem_interior_iff_of_pathFrom hq).mpr ⟨hvq, hvnc, hvnd⟩))
  let g : ℕ → V := fun k => if k = q.length then v else q.getD k v
  have hgcases : ∀ k ≤ q.length,
      (k = q.length ∧ g k = v) ∨ (∃ hk : k < q.length, g k = q[k]'hk) := fun k hk => by
    by_cases h : k = q.length
    · exact Or.inl ⟨h, by simp [g, h]⟩
    · exact Or.inr ⟨by omega, by
        simp only [g, ite_eq_right h]; exact List.getD_eq_getElem q v (by omega)⟩
  have hLq : ((List.range (q.length + 1)).map g).length = q.length + 1 := by simp
  have hhole : IsHoleList Gᶜ ((List.range (q.length + 1)).map g) := by
    refine isHoleList_of_le' (by rw [hLq]; omega) ?_ ?_
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro x hx y hy hxy; rw [List.mem_range] at hx hy
      rcases hgcases x (by omega) with ⟨rfl, hex⟩ | ⟨hkx, hex⟩ <;>
        rcases hgcases y (by omega) with ⟨rfl, hey⟩ | ⟨hky, hey⟩
      · rfl
      · exact absurd (hex.symm.trans (hxy.trans hey) ▸ List.getElem_mem hky) hvnq
      · exact absurd (hey.symm.trans (hxy.symm.trans hex) ▸ List.getElem_mem hkx) hvnq
      · exact hq.nodup.getElem_inj_iff.mp (hex.symm.trans (hxy.trans hey))
    · intro i j hi hj hle
      have hi' : i ≤ q.length := by rw [hLq] at hi; omega
      have hj' : j ≤ q.length := by rw [hLq] at hj; omega
      simp only [List.getElem_map, List.getElem_range]
      rw [hLq, cyc_rhs (by omega) hi' hj' hle]
      rcases hgcases i hi' with ⟨hi1, hei⟩ | ⟨hki, hei⟩ <;>
        rcases hgcases j hj' with ⟨hj1, hej⟩ | ⟨hkj, hej⟩
      · rw [hei, hej]; exact iff_of_false (SimpleGraph.irrefl _) (by omega)
      · omega
      · rw [hei, hej]
        refine ⟨fun hadj => by
          by_contra hne
          have hmem := getElem_mem_interior hq.isPathList hki (by omega) (by omega)
          exact ((G.compl_adj _ _).mp hadj).2 (hvX _ (hqint _ hmem)).symm, fun h => by
          rcases (by omega : i = 0 ∨ i = q.length - 1) with rfl | rfl
          · rw [hq0]; exact hcv.symm
          · rw [hqlast]; exact hdv.symm⟩
      · rw [hei, hej, hq.adj_iff hki hkj]; omega
  have hfin := hG.even_of_isHoleList_compl hhole
  simp only [holeLength, List.length_map, List.length_range] at hfin
  obtain ⟨r, hr⟩ := hfin; obtain ⟨k, hk⟩ := hqodd; have := pathLength.eq_1 q; omega

end Helpers

variable {V : Type*}
/-- Let `G` be Berge, let `X` be anticonnected, and let `P` be a path from `p₁` to `pₙ` off `X` with
odd length, such that `p₁` and `pₙ` are `X`-complete, and no edge of `P` is `X`-complete. Then every
`X`-complete vertex of `G` has a neighbour in the interior of `P`. This is statement 2.2 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_interior_adj_of_vertexComplete [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (X :
    Set V)
    (hX : AnticonnectedSet G X) (p : List V) (p₁ pn : V)
    (hp : IsPathFrom G p p₁ pn) (hpX : ∀ w ∈ p, w ∉ X)
    (hodd : Odd (pathLength p))
    (hp₁ : VertexComplete G p₁ X) (hpn : VertexComplete G pn X)
    (hnoedge : ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G X u v) :
    ∀ v : V, VertexComplete G v X → ∃ w ∈ interior p, G.Adj v w := by
  classical
  intro v hvX
  have hvnX : v ∉ X := fun hv => G.irrefl (hvX v hv)
  have hlen1 : pathLength p ≠ 1 := fun h1 =>
    hnoedge ⟨p₁, (isPathFrom_ends_mem hp).1, pn, (isPathFrom_ends_mem hp).2,
      isPathFrom_ends_adj_of_length_one hp h1, hp₁, hpn⟩
  by_contra hcon; push Not at hcon
  rcases completeEdge_or_leap_or_short_antipath G hG X hX p p₁ pn hp hpX hodd hp₁ hpn with
    hedge | ⟨h5, a, ha, b, hb, hleap⟩ | ⟨h3, cc, dd, hint, q, hq, hqodd, hqint⟩
  · exact hnoedge hedge
  · exact false_of_leap_no_interior_adj hG hp hodd h5 (fun h => hpX a h ha) (fun h => hpX b h hb)
      (fun h => hvnX (by rw [h]; exact ha)) (fun h => hvnX (by rw [h]; exact hb))
      (hvX a ha) (hvX b hb) hleap hcon
  · exact false_of_short_antipath_no_interior_adj hG hp h3 hint hq hqodd hqint hvX hvnX hcon

end PaperLib.PerfectGraph
