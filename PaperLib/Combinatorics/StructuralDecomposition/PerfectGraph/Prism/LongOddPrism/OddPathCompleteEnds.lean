/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# Odd paths with complete ends

For graphs in the class `F₅`, the Roussel–Rubio lemma has a stronger form. If an odd path has both
ends complete to an anticonnected set `X` off the path, then some edge of the path is complete to
`X`, or the path has length three with an odd antipath through `X` joining its internal vertices.

## Main results

* `complete_edge_or_short_of_odd_path`: a complete edge or the short case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.6)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

-- `[Fintype V]` and `[DecidableEq V]` come from the `variable` line below
-- and are not used by the statement or the proof; the linter would flag them.

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Build a long prism from two triangles `{a0, a1, a2}` and `{b0, b1, b2}`, three disjoint
induced paths `P₁, P₂, P₃` between them, cross-edge specifications, and a witness that some path
has length greater than one. -/
private theorem formPrism_mk {W : Type*} {G : SimpleGraph W}
    {a0 a1 a2 b0 b1 b2 : W} {P₁ P₂ P₃ : List W}
    (ha01 : G.Adj a0 a1) (ha02 : G.Adj a0 a2) (ha12 : G.Adj a1 a2)
    (hb01 : G.Adj b0 b1) (hb02 : G.Adj b0 b2) (hb12 : G.Adj b1 b2)
    (h00 : a0 ≠ b0) (h01 : a0 ≠ b1) (h02 : a0 ≠ b2)
    (h10 : a1 ≠ b0) (h11 : a1 ≠ b1) (h12 : a1 ≠ b2)
    (h20 : a2 ≠ b0) (h21 : a2 ≠ b1) (h22 : a2 ≠ b2)
    (hq1 : IsPathFrom G P₁ a0 b0) (hq2 : IsPathFrom G P₂ a1 b1)
    (hq3 : IsPathFrom G P₃ a2 b2)
    (e12 : ∀ u ∈ P₁, ∀ v ∈ P₂, (G.Adj u v ↔ (u = a0 ∧ v = a1) ∨ (u = b0 ∧ v = b1)))
    (e13 : ∀ u ∈ P₁, ∀ v ∈ P₃, (G.Adj u v ↔ (u = a0 ∧ v = a2) ∨ (u = b0 ∧ v = b2)))
    (e23 : ∀ u ∈ P₂, ∀ v ∈ P₃, (G.Adj u v ↔ (u = a1 ∧ v = a2) ∨ (u = b1 ∧ v = b2)))
    (hlong : 1 < pathLength P₁ ∨ 1 < pathLength P₂ ∨ 1 < pathLength P₃) :
    ∃ (α β : Fin 3 → W) (Q₁ Q₂ Q₃ : List W), IsLongPrism G α β Q₁ Q₂ Q₃ := by
  refine ⟨![a0, a1, a2], ![b0, b1, b2], P₁, P₂, P₃,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hlong⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact ha01 | exact ha01.symm | exact ha02 | exact ha02.symm | exact ha12 | exact ha12.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact hb01 | exact hb01.symm | exact hb02 | exact hb02.symm | exact hb12 | exact hb12.symm
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      assumption
  · exact hq1
  · exact hq2
  · exact hq3
  · exact e12
  · exact e13
  · exact e23

/-- Removing both endpoints of an induced path `p` of length at least five yields an induced path
`q` of length greater than one whose vertices are `p[1]` through `p[p.length - 2]`. -/
private theorem interior_slice_of_path {W : Type*} {G : SimpleGraph W}
    {p : List W} (hpl : IsPathList G p) (hlen : 6 ≤ p.length) :
    let q := List.take (p.length - 2) (List.drop 1 p)
    IsPathFrom G q (p[1]'(by omega)) (p[p.length - 2]'(by omega)) ∧
      1 < pathLength q ∧
      ∀ w ∈ q, ∃ (i : ℕ) (hi : i < p.length), 1 ≤ i ∧ i ≤ p.length - 2 ∧ w = p[i]'hi := by
  intro q
  have h1lt : 1 < p.length := by omega
  have hmlt : p.length - 2 < p.length := by omega
  have hslice : IsPathList G q := by
    have h := isPathList_slice hpl (i := 1) (j := p.length - 2) (by omega) hmlt
    have he : p.length - 2 - 1 + 1 = p.length - 2 := by omega
    rwa [he] at h
  have hQlen : q.length = p.length - 2 := by
    simp only [q, List.length_take, List.length_drop]
    omega
  have hQget : ∀ (k i : ℕ) (hk : k < q.length) (hi : i < p.length),
      i = 1 + k → q[k]'hk = p[i]'hi := by
    rintro k i hk hi rfl
    simp only [q, List.getElem_take, List.getElem_drop]
  have hQ0lt : 0 < q.length := by omega
  have hQLlt : q.length - 1 < q.length := by omega
  have hQhead : q.head? = some (p[1]'h1lt) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hQ0lt, hQget 0 1 hQ0lt h1lt (by omega)]
  have hQlast : q.getLast? = some (p[p.length - 2]'hmlt) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hQLlt,
      hQget _ (p.length - 2) hQLlt hmlt (by omega)]
  have hQmem : ∀ w ∈ q, ∃ (i : ℕ) (hi : i < p.length),
      1 ≤ i ∧ i ≤ p.length - 2 ∧ w = p[i]'hi := by
    intro w hw
    obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hw
    refine ⟨1 + k, by omega, by omega, by omega, ?_⟩
    rw [← hkw]
    exact hQget k (1 + k) hk (by omega) rfl
  have hlongQ : 1 < pathLength q := by
    have := pathLength.eq_1 q
    omega
  exact ⟨⟨hslice, hQhead, hQlast⟩, hlongQ, hQmem⟩

/-- A leap `(a, b)` for an induced path `p` of length at least five produces a long prism formed by
`[p₁, b]`, `[a, pn]`, and the interior of `p`. -/
private theorem exists_longPrism_of_leap {W : Type*} {G : SimpleGraph W}
    {p : List W} {p₁ pn a b : W} (hp : IsPathFrom G p p₁ pn) (h5 : 5 ≤ pathLength p)
    (hap : a ∉ p) (hbp : b ∉ p) (hleap : IsLeapForPath G p a b) :
    ∃ (α β : Fin 3 → W) (Q₁ Q₂ Q₃ : List W), IsLongPrism G α β Q₁ Q₂ Q₃ := by
  obtain ⟨hpl, -, hab, hnab, hA, hB⟩ := hleap
  have hlen : 6 ≤ p.length := by
    have := pathLength.eq_1 p
    omega
  have h0lt : 0 < p.length := by omega
  have h1lt : 1 < p.length := by omega
  have hmlt : p.length - 2 < p.length := by omega
  have hnlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hp.2.1 h0lt
  have hpe : p[p.length - 1]'hnlt = pn := getElem_last_of_getLast? hp.2.2 h0lt
  have hadj (i j : ℕ) (hi : i < p.length) (hj : j < p.length) :
      G.Adj (p[i]'hi) (p[j]'hj) ↔ (i + 1 = j ∨ j + 1 = i) := path_adj_iff hpl hi hj
  have hinj (i j : ℕ) (hi : i < p.length) (hj : j < p.length) :
      p[i]'hi = p[j]'hj ↔ i = j :=
    ⟨fun h => by_contra fun hne => path_ne_of_ne_index hpl hi hj hne h, fun h => by subst h; rfl⟩
  have hne_p₁_b : p₁ ≠ b := fun h => hbp (h ▸ mem_of_head?_eq_some hp.2.1)
  have hne_pn_a : pn ≠ a := fun h => hap (h ▸ mem_of_getLast?_eq_some hp.2.2)
  have hne_x1_b : p[1]'h1lt ≠ b := fun h => hbp (h ▸ List.getElem_mem h1lt)
  have hne_xm_a : p[p.length - 2]'hmlt ≠ a := fun h => hap (h ▸ List.getElem_mem hmlt)
  have hne_p₁_pn : p₁ ≠ pn := by
    rw [← hp0, ← hpe, ne_eq, hinj 0 (p.length - 1) h0lt hnlt]; omega
  have hne_p₁_xm : p₁ ≠ p[p.length - 2]'hmlt := by
    rw [← hp0, ne_eq, hinj 0 (p.length - 2) h0lt hmlt]; omega
  have hne_x1_pn : p[1]'h1lt ≠ pn := by
    rw [← hpe, ne_eq, hinj 1 (p.length - 1) h1lt hnlt]; omega
  have hne_x1_xm : p[1]'h1lt ≠ p[p.length - 2]'hmlt := by
    rw [ne_eq, hinj 1 (p.length - 2) h1lt hmlt]; omega
  have hA0 : G.Adj a p₁ := hp0 ▸ (hA 0 h0lt).mpr (Or.inl rfl)
  have hA1 : G.Adj a (p[1]'h1lt) := (hA 1 h1lt).mpr (Or.inr (Or.inl rfl))
  have hAn : G.Adj a pn := hpe ▸ (hA (p.length - 1) hnlt).mpr (Or.inr (Or.inr rfl))
  have hB0 : G.Adj b p₁ := hp0 ▸ (hB 0 h0lt).mpr (Or.inl rfl)
  have hBm : G.Adj b (p[p.length - 2]'hmlt) := (hB (p.length - 2) hmlt).mpr (Or.inr (Or.inl rfl))
  have hBn : G.Adj b pn := hpe ▸ (hB (p.length - 1) hnlt).mpr (Or.inr (Or.inr rfl))
  have hE01 : G.Adj p₁ (p[1]'h1lt) := hp0 ▸ (hadj 0 1 h0lt h1lt).mpr (Or.inl rfl)
  have hEmn : G.Adj (p[p.length - 2]'hmlt) pn :=
    hpe ▸ (hadj (p.length - 2) (p.length - 1) hmlt hnlt).mpr (Or.inl (by omega))
  have hEends : ¬ G.Adj p₁ pn := by
    rw [← hp0, ← hpe, hadj 0 (p.length - 1) h0lt hnlt]; omega
  obtain ⟨hQpath, hlongQ, hQmem⟩ := interior_slice_of_path hpl hlen
  let q := List.take (p.length - 2) (List.drop 1 p)
  have e12 : ∀ u ∈ [p₁, b], ∀ v ∈ [a, pn],
      (G.Adj u v ↔ (u = p₁ ∧ v = a) ∨ (u = b ∧ v = pn)) := by
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact iff_of_true hA0.symm (Or.inl ⟨rfl, rfl⟩)
    · exact iff_of_false hEends (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [hne_pn_a h, hne_p₁_b h])
    · exact iff_of_false (fun h => hnab h.symm)
        (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [hne_p₁_b h.symm, hne_pn_a h.symm])
    · exact iff_of_true hBn (Or.inr ⟨rfl, rfl⟩)
  have hb0 : ¬ ((p[0]'h0lt) = b) := by rw [hp0]; exact hne_p₁_b
  have hna : ¬ ((p[p.length - 1]'hnlt) = a) := by rw [hpe]; exact hne_pn_a
  have hbp₁ : ¬ (b = p₁) := hne_p₁_b.symm
  have hapn : ¬ (a = pn) := hne_pn_a.symm
  have e13 : ∀ u ∈ [p₁, b], ∀ v ∈ q,
      (G.Adj u v ↔ (u = p₁ ∧ v = p[1]'h1lt) ∨ (u = b ∧ v = p[p.length - 2]'hmlt)) := by
    intro u hu v hv
    obtain ⟨i, hi, hi1, hi2, rfl⟩ := hQmem v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rw [← hp0, hadj 0 i h0lt hi, hinj i 1 hi h1lt, hinj i (p.length - 2) hi hmlt]
      simp only [true_and, hb0, false_and, or_false]
      omega
    · rw [hB i hi, hinj i 1 hi h1lt, hinj i (p.length - 2) hi hmlt]
      simp only [hbp₁, false_and, false_or, true_and]
      omega
  have e23 : ∀ u ∈ [a, pn], ∀ v ∈ q,
      (G.Adj u v ↔ (u = a ∧ v = p[1]'h1lt) ∨ (u = pn ∧ v = p[p.length - 2]'hmlt)) := by
    intro u hu v hv
    obtain ⟨i, hi, hi1, hi2, rfl⟩ := hQmem v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rw [hA i hi, hinj i 1 hi h1lt, hinj i (p.length - 2) hi hmlt]
      simp only [true_and, hapn, false_and, or_false]
      omega
    · rw [← hpe, hadj (p.length - 1) i hnlt hi, hinj i 1 hi h1lt, hinj i (p.length - 2) hi hmlt]
      simp only [hna, false_and, false_or, true_and]
      omega
  exact formPrism_mk hA0.symm hE01 hA1 hBn hBm hEmn.symm
    hne_p₁_b hne_p₁_pn hne_p₁_xm hab hne_pn_a.symm hne_xm_a.symm
    hne_x1_b hne_x1_pn hne_x1_xm
    ⟨isPathList_pair hB0.symm, rfl, rfl⟩
    ⟨isPathList_pair hAn, rfl, rfl⟩
    hQpath e12 e13 e23 (Or.inr (Or.inr hlongQ))

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₅`, let `p` be an induced path of odd length, and let `X` be an anticonnected
set off `p` such that both ends of `p` are `X`-complete. Then some edge of `p` is `X`-complete, or
`p` has length three and there is an odd antipath joining its two internal vertices with interior in
`X`. This is statement 13.6 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem complete_edge_or_short_of_odd_path [Finite V] (G : SimpleGraph V) (hG : InF5 G)
    (p : List V) (p₁ pn : V) (hp : IsPathFrom G p p₁ pn) (hodd : Odd (pathLength p))
    (X : Set V) (hXP : X ⊆ {v : V | v ∈ p}ᶜ) (hX : AnticonnectedSet G X)
    (hp₁ : VertexComplete G p₁ X) (hpn : VertexComplete G pn X) :
    (∃ u ∈ p, ∃ v ∈ p, EdgeComplete G X u v) ∨
    (pathLength p = 3 ∧ ∃ c d : V, interior p = [c, d] ∧
      ∃ q : List V, IsAntipathFrom G q c d ∧ Odd (pathLength q) ∧
        ∀ u ∈ interior q, u ∈ X) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨⟨hBerge, -⟩, -⟩, hnoLong, -⟩ := hG
  have hpX : ∀ w ∈ p, w ∉ X := fun w hw hwX => hXP hwX hw
  rcases completeEdge_or_leap_or_short_antipath G hBerge X hX p p₁ pn hp hpX hodd
      hp₁ hpn with h1 | ⟨h5, a, haX, b, hbX, hleap⟩ | h3
  · exact Or.inl h1
  · exact False.elim (hnoLong
      (exists_longPrism_of_leap hp h5 (fun h => hXP haX h) (fun h => hXP hbX h) hleap))
  · exact Or.inr h3

end PaperLib.PerfectGraph
