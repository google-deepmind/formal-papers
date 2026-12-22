/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# Linking a vertex onto a triangle

If a vertex of a Berge graph can be linked onto a triangle, then it is adjacent to at least two
vertices of the triangle.

## Main results

* `adj_two_of_linked_onto_triangle`: the vertex sees two triangle vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Helper facts about lists and paths -/

section Helpers

variable {V : Type*}

/-- Greatest element of a nonempty set of naturals bounded by `n`. -/
private theorem exists_greatest {Q : ℕ → Prop} : ∀ (n : ℕ), (∃ k, k < n ∧ Q k) →
    ∃ k, k < n ∧ Q k ∧ ∀ m, m < n → Q m → m ≤ k := by
  intro n
  induction n with
  | zero => rintro ⟨k, hk, -⟩; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro hex
    by_cases hQ : Q n
    · exact ⟨n, by omega, hQ, fun m hm _ => by omega⟩
    · have hex' : ∃ k, k < n ∧ Q k := by
        obtain ⟨k, hk, hQk⟩ := hex
        refine ⟨k, ?_, hQk⟩
        rcases (by omega : k < n ∨ k = n) with h | h
        · exact h
        · exact absurd (h ▸ hQk) hQ
      obtain ⟨k, hk, hQk, hmax⟩ := ih hex'
      refine ⟨k, by omega, hQk, ?_⟩
      intro m hm hQm
      rcases (by omega : m < n ∨ m = n) with h | h
      · exact hmax m h hQm
      · exact absurd (h ▸ hQm) hQ

/-- Prefixing a path `r` by a vertex `v` whose only neighbour on `r` is its first
vertex again gives a path. -/
private theorem isPathList_cons {G : SimpleGraph V} {r : List V} {v x : V}
    (hr : IsPathList G r) (hhead : r.head? = some x) (hv : v ∉ r)
    (hadj : ∀ y ∈ r, (G.Adj v y ↔ y = x)) :
    IsPathList G (v :: r) := by
  have hrlen : 0 < r.length := path_length_pos hr
  have hr0 : r[0]'hrlen = x :=
    getElem_zero_of_head? hhead hrlen
  refine ⟨by simp, List.nodup_cons.mpr ⟨hv, hr.nodup⟩, ?_⟩
  intro i j hi hj
  rcases i with _ | s <;> rcases j with _ | t
  · simp
  · have ht : t < r.length := by simpa using hj
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hadj (r[t]'ht) (List.getElem_mem ht), ← hr0, hr.nodup.getElem_inj_iff]
    omega
  · have hs : s < r.length := by simpa using hi
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [SimpleGraph.adj_comm, hadj (r[s]'hs) (List.getElem_mem hs), ← hr0,
      hr.nodup.getElem_inj_iff]
    omega
  · have hs : s < r.length := by simpa using hi
    have ht : t < r.length := by simpa using hj
    simp only [List.getElem_cons_succ]
    rw [hr.adj_iff hs ht]
    omega

/-- Given a path `p` ending at `a` and a vertex `v ∉ p` with a neighbour on `p`, taking the suffix
from the last neighbour gives a path `v :: r` from `v` to `a` whose only `v`-neighbour on `r` is
the first vertex of `r`. -/
private theorem link_core {G : SimpleGraph V} {p : List V} {a v : V}
    (hp : IsPathList G p) (hlast : p.getLast? = some a) (hv : v ∉ p)
    (hex : ∃ x ∈ p, G.Adj v x) :
    ∃ (r : List V) (x : V), IsPathFrom G r x a ∧ IsPathFrom G (v :: r) v a ∧
      1 ≤ r.length ∧ (∀ y ∈ r, y ∈ p) ∧ (∀ y ∈ r, (G.Adj v y ↔ y = x)) := by
  obtain ⟨k, hk, hkadj, hkmax⟩ :
      ∃ k, ∃ hk : k < p.length, G.Adj v (p[k]'hk) ∧
        ∀ m, ∀ hm : m < p.length, G.Adj v (p[m]'hm) → m ≤ k := by
    have hQ : ∃ k, k < p.length ∧ (∃ h : k < p.length, G.Adj v (p[k]'h)) := by
      obtain ⟨x, hxp, hadjx⟩ := hex
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxp
      exact ⟨j, hj, hj, hadjx⟩
    obtain ⟨k, hk, ⟨hk', hadj⟩, hmax⟩ := exists_greatest p.length hQ
    exact ⟨k, hk, hadj, fun m hm hadjm => hmax m hm ⟨hm, hadjm⟩⟩
  have hdlen : (p.drop k).length = p.length - k := List.length_drop
  have hd1 : 1 ≤ (p.drop k).length := by omega
  have hdpath : IsPathList G (p.drop k) :=
    isPathList_drop hp hk
  have hdsub : ∀ y ∈ p.drop k, y ∈ p := fun _ hy => List.mem_of_mem_drop hy
  have hdhead : (p.drop k).head? = some (p[k]'hk) := by
    rw [List.head?_drop, List.getElem?_eq_getElem hk]
  have hdlast : (p.drop k).getLast? = some a := by
    rw [List.getLast?_drop, ite_eq_right (by omega)]
    exact hlast
  have hvd : v ∉ p.drop k := fun hc => hv (hdsub v hc)
  have hdnbr : ∀ y ∈ p.drop k, (G.Adj v y ↔ y = p[k]'hk) := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hy
    have htp : k + t < p.length := by omega
    have hval : (p.drop k)[t]'ht = p[k + t]'htp := List.getElem_drop
    rw [hval]
    constructor
    · intro hadj
      have hle := hkmax (k + t) htp hadj
      have ht0 : t = 0 := by omega
      subst ht0
      simp
    · intro heq
      have hkt : k + t = k := hp.nodup.getElem_inj_iff.mp heq
      have ht0 : t = 0 := by omega
      subst ht0
      simpa using hkadj
  refine ⟨p.drop k, p[k]'hk, ⟨hdpath, hdhead, hdlast⟩, ⟨?_, by simp, ?_⟩, hd1, hdsub, hdnbr⟩
  · exact isPathList_cons hdpath hdhead hvd hdnbr
  · rw [List.getLast?_cons_of_ne_nil (by intro hc; rw [hc] at hd1; simp at hd1)]
    exact hdlast

/-- `link_core` with the orientation of `p` left free: `a` is an *end* of `p`. -/
private theorem link_data {G : SimpleGraph V} {p : List V} {a v : V}
    (hp : IsPathList G p) (hend : p.head? = some a ∨ p.getLast? = some a) (hv : v ∉ p)
    (hex : ∃ x ∈ p, G.Adj v x) :
    ∃ (r : List V) (x : V), IsPathFrom G r x a ∧ IsPathFrom G (v :: r) v a ∧
      1 ≤ r.length ∧ (∀ y ∈ r, y ∈ p) ∧ (∀ y ∈ r, (G.Adj v y ↔ y = x)) := by
  rcases hend with h | h
  · have hp' : IsPathList G p.reverse :=
      isPathList_reverse hp
    have h' : p.reverse.getLast? = some a := by rw [List.getLast?_reverse]; exact h
    have hv' : v ∉ p.reverse := by rwa [List.mem_reverse]
    have hex' : ∃ x ∈ p.reverse, G.Adj v x := by
      obtain ⟨x, hx, hadjx⟩ := hex
      exact ⟨x, List.mem_reverse.mpr hx, hadjx⟩
    obtain ⟨r, x, h1, h2, h3, h4, h5⟩ := link_core hp' h' hv' hex'
    exact ⟨r, x, h1, h2, h3, fun y hy => List.mem_reverse.mp (h4 y hy), h5⟩
  · exact link_core hp h hv hex

/-- Two same-parity links from `v` to adjacent triangle vertices `ai, aj` in a Berge graph must
both have length one, forcing `v` to be adjacent to both `ai` and `aj`. -/
private theorem adj_pair_of_equal_parity_links {G : SimpleGraph V} (hG : IsBerge G)
    {v ai aj xj : V} {pi pj ri rj : List V}
    (hvi : v ∉ pi) (hvj : v ∉ pj) (hai : ai ∈ pi)
    (hdij : ∀ z ∈ pi, z ∉ pj)
    (hcij : ∀ x ∈ pi, ∀ y ∈ pj, (G.Adj x y ↔ (x = ai ∧ y = aj)))
    (hsi : ∀ y ∈ ri, y ∈ pi) (hsj : ∀ y ∈ rj, y ∈ pj)
    (hqi : IsPathFrom G (v :: ri) v ai) (hrj : IsPathFrom G rj xj aj)
    (h1i : 1 ≤ ri.length) (h1j : 1 ≤ rj.length)
    (hbj : ∀ y ∈ rj, (G.Adj v y ↔ y = xj))
    (hpar : ri.length % 2 = rj.length % 2) :
    G.Adj v ai ∧ G.Adj v aj := by
  have hvne : v ≠ ai := by rintro rfl; exact hvi hai
  by_cases hbig : 4 ≤ (v :: ri).reverse.length + rj.length
  · exfalso
    have hhole : IsHoleList G ((v :: ri).reverse ++ rj) := by
      refine glue_hole (isPathFrom_reverse hqi) hrj ?_ ?_ hbig
      · intro z hz hz'
        rw [List.mem_reverse] at hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hvj (hsj _ hz')
        · exact hdij _ (hsi _ hz) (hsj _ hz')
      · intro z hz y hy
        rw [List.mem_reverse] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · rw [hbj y hy]
          exact ⟨fun h => Or.inl ⟨rfl, h⟩,
            fun h => h.elim (fun h => h.2) (fun h => absurd h.1 hvne)⟩
        · have hzne : z ≠ v := by rintro rfl; exact hvi (hsi _ hz')
          rw [hcij z (hsi _ hz') y (hsj _ hy)]
          exact ⟨Or.inr, fun h => h.elim (fun h => absurd h.1 hzne) id⟩
    have hev : Even (((v :: ri).reverse ++ rj).length) := hG.even_of_isHoleList hhole
    simp only [List.length_append, List.length_reverse, List.length_cons] at hev
    rw [Nat.even_iff] at hev
    omega
  · simp only [List.length_reverse, List.length_cons] at hbig
    have hri1 : ri.length = 1 := by omega
    have hrj1 : rj.length = 1 := by omega
    constructor
    · exact isPathFrom_ends_adj_of_length_one hqi (by simp [pathLength_cons, hri1])
    · have haj : aj ∈ rj := (isPathFrom_ends_mem hrj).2
      have hxj : xj = aj := by
        obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hrj1
        rw [hc] at hrj
        have e1 : c = xj := by simpa using hrj.head?_eq
        have e2 : c = aj := by simpa using hrj.getLast?_eq
        exact e1.symm.trans e2
      exact (hbj aj haj).mpr hxj.symm

end Helpers

variable {V : Type*}
/-- Let `G` be Berge, and let `v` be linkable onto the triangle `{a₁, a₂, a₃}`. Then `v` is adjacent
to at least two of `a₁, a₂, a₃`. This is statement 2.4 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem adj_two_of_linked_onto_triangle (G : SimpleGraph V) (hG : IsBerge G) (v a₁ a₂ a₃ : V)
    (hlink : VertexCanBeLinkedOntoTriangle G v a₁ a₂ a₃) :
    (G.Adj v a₁ ∧ G.Adj v a₂) ∨ (G.Adj v a₁ ∧ G.Adj v a₃) ∨ (G.Adj v a₂ ∧ G.Adj v a₃) := by
  classical
  obtain ⟨p₁, p₂, p₃, ⟨hp₁, hp₂, hp₃⟩, ⟨hd12, hd13, hd23⟩, ⟨he₁, he₂, he₃⟩,
    ⟨hc12, hc13, hc23⟩, ⟨hn₁, hn₂, hn₃⟩⟩ := hlink
  have hmem : ∀ (p : List V) (a : V), (p.head? = some a ∨ p.getLast? = some a) → a ∈ p :=
    fun _ _ h => h.elim List.mem_of_mem_head? List.mem_of_mem_getLast?
  have ha₁ : a₁ ∈ p₁ := hmem p₁ a₁ he₁
  have ha₂ : a₂ ∈ p₂ := hmem p₂ a₂ he₂
  by_cases hv₁ : v ∈ p₁
  · obtain ⟨y, hy, hadjy⟩ := hn₂
    obtain ⟨z, hz, hadjz⟩ := hn₃
    exact Or.inr (Or.inr
      ⟨(hc12 v hv₁ y hy).mp hadjy |>.2 ▸ hadjy, (hc13 v hv₁ z hz).mp hadjz |>.2 ▸ hadjz⟩)
  by_cases hv₂ : v ∈ p₂
  · obtain ⟨y, hy, hadjy⟩ := hn₁
    obtain ⟨z, hz, hadjz⟩ := hn₃
    exact Or.inr (Or.inl
      ⟨(hc12 y hy v hv₂).mp hadjy.symm |>.1 ▸ hadjy, (hc23 v hv₂ z hz).mp hadjz |>.2 ▸ hadjz⟩)
  by_cases hv₃ : v ∈ p₃
  · obtain ⟨y, hy, hadjy⟩ := hn₁
    obtain ⟨z, hz, hadjz⟩ := hn₂
    exact Or.inl
      ⟨(hc13 y hy v hv₃).mp hadjy.symm |>.1 ▸ hadjy, (hc23 z hz v hv₃).mp hadjz.symm |>.1 ▸ hadjz⟩
  obtain ⟨r₁, x₁, hr₁, hq₁, hl₁, hs₁, hb₁⟩ := link_data hp₁ he₁ hv₁ hn₁
  obtain ⟨r₂, x₂, hr₂, hq₂, hl₂, hs₂, hb₂⟩ := link_data hp₂ he₂ hv₂ hn₂
  obtain ⟨r₃, x₃, hr₃, hq₃, hl₃, hs₃, hb₃⟩ := link_data hp₃ he₃ hv₃ hn₃
  by_cases h12 : r₁.length % 2 = r₂.length % 2
  · exact Or.inl (adj_pair_of_equal_parity_links hG hv₁ hv₂ ha₁ hd12 hc12 hs₁ hs₂ hq₁ hr₂
      hl₁ hl₂ hb₂ h12)
  by_cases h13 : r₁.length % 2 = r₃.length % 2
  · exact Or.inr (Or.inl (adj_pair_of_equal_parity_links hG hv₁ hv₃ ha₁ hd13 hc13 hs₁ hs₃ hq₁ hr₃
      hl₁ hl₃ hb₃ h13))
  · exact Or.inr (Or.inr (adj_pair_of_equal_parity_links hG hv₂ hv₃ ha₂ hd23 hc23 hs₂ hs₃ hq₂ hr₃
      hl₂ hl₃ hb₃ (by omega)))

end PaperLib.PerfectGraph
