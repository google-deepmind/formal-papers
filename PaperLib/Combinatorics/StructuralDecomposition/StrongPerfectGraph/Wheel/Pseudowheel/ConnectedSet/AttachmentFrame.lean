/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.EdgeParity.EdgeIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.NotBothMixed
import Mathlib.Tactic.TypeStar
import Aesop.Frontend.Tactic
import Aesop.Main
import Cslib.Tactic.Membership

/-!
# The frame of attachments

This file collects tools for the step on attachments before a complete vertex. It has facts about
slices and edge counts, two contradictions from holes, and a structure that packages the subpaths
covering the attachments of `F \ {f_k}` and `F \ {f₁}`.

## Main definitions

* `AttachmentFrame`: the paths and positions of the attachments

## Main results

* `false_of_leap_common_neighbour`: a leap with a common neighbour
* `false_of_two_caps`: two capped edges give a long prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- If some index below `n` satisfies `Q`, then there is a greatest one. -/
theorem exists_greatest_index_below {Q : ℕ → Prop} : ∀ n : ℕ, (∃ k, k < n ∧ Q k) →
    ∃ k, k < n ∧ Q k ∧ ∀ m, m < n → Q m → m ≤ k := by
  classical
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

/-- Equal indices give equal list entries. -/
theorem getElem_index_congr {W : Type*} (q : List W) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h
  rfl

/-- Counting the positions of `Y`-complete edges commutes with taking an initial segment. -/
theorem ncard_completeEdgeIndices_take (G : SimpleGraph V) (Y : Set V) (p : List V)
    {a : ℕ} (ha : a < p.length) :
    (completeEdgeIndices G Y (p.take (a + 1))).ncard =
      {k : ℕ | k ∈ completeEdgeIndices G Y p ∧ k <
          a}.ncard := by
  classical
  have htake : (p.take (a + 1)).length = a + 1 := by rw [List.length_take]; omega
  refine Set.ncard_congr (fun k _ => k) ?_ (fun _ _ _ _ he => he) ?_
  · rintro k ⟨hk, hkY, hk1Y⟩
    refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
    · simpa only [List.getElem_take] using hkY
    · simpa only [List.getElem_take] using hk1Y
  · rintro k ⟨⟨hk, hkY, hk1Y⟩, hka⟩
    refine ⟨k, ⟨by omega, ?_, ?_⟩, rfl⟩
    · simpa only [List.getElem_take] using hkY
    · simpa only [List.getElem_take] using hk1Y

/-- Counting the positions of `Y`-complete edges commutes with dropping an initial segment, after
shifting the positions. -/
theorem ncard_completeEdgeIndices_drop (G : SimpleGraph V) (Y : Set V) (p : List V)
    {b : ℕ} (hb : b < p.length) :
    (completeEdgeIndices G Y (p.drop b)).ncard =
      {k : ℕ | k ∈ completeEdgeIndices G Y p ∧ b ≤
          k}.ncard := by
  classical
  refine Set.ncard_congr (fun k _ => b + k) ?_ (fun _ _ _ _ he => by omega) ?_
  · rintro k ⟨hk, hkY, hk1Y⟩
    have hkP : b + k + 1 < p.length := by simp only [List.length_drop] at hk; omega
    refine ⟨⟨hkP, ?_, ?_⟩, by omega⟩
    · simpa only [List.getElem_drop] using hkY
    · simpa only [List.getElem_drop, Nat.add_assoc] using hk1Y
  · rintro j ⟨⟨hj, hjY, hj1Y⟩, hbj⟩
    refine ⟨j - b, ⟨by simp only [List.length_drop]; omega, ?_, ?_⟩, by omega⟩
    · simpa only [List.getElem_drop, show b + (j - b) = j by omega] using hjY
    · simpa only [List.getElem_drop, show b + (j - b + 1) = j + 1 by omega] using hj1Y

/-- The second entry of a list, read off its tail. -/
theorem tail_head?_getElem {W : Type*} {l : List W} (h : 1 < l.length) :
    l.tail.head? = some (l[1]'h) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_tail]; omega)]
  simp

/-- The slice of a path from position `i` to position `j ≥ i` is a path between the vertices at
these positions. -/
theorem isPathFrom_drop_take_of_le {G : SimpleGraph V} {p : List V} (h : IsPathList G p)
    {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    IsPathFrom G ((p.drop i).take (j - i + 1)) (p[i]'(by omega)) (p[j]'hj) := by
  refine ⟨?_, head?_slice p hij hj, getLast?_slice p hij hj⟩
  rcases eq_or_lt_of_le hij with he | hlt
  · have hlen : ((p.drop i).take (j - i + 1)).length = 1 := by
      rw [length_slice p hij hj]
      omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    rw [hx]
    exact isPathList_singleton G x
  · exact isPathList_slice h hlt hj

/-- Removing the first and last vertices from a hole leaves the long arc between their
neighbours. -/
private theorem isPathList_hole_interior {G : SimpleGraph V} {q : List V}
    (hq : IsHoleList G q) :
    IsPathList G ((q.drop 1).take (q.length - 2)) := by
  have hn : 4 ≤ q.length := hq.1
  have hMlen : ((q.drop 1).take (q.length - 2)).length = q.length - 2 := by
    simp only [List.length_take, List.length_drop]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    rw [hnil] at hMlen
    simp at hMlen
    omega
  · exact List.Nodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)) hq.2.1
  · intro s t hs ht
    have hs2 : s < q.length - 2 := by omega
    have ht2 : t < q.length - 2 := by omega
    have es : ((q.drop 1).take (q.length - 2))[s]'hs = q[1 + s]'(by omega) := by
      simp only [List.getElem_take, List.getElem_drop]
    have et : ((q.drop 1).take (q.length - 2))[t]'ht = q[1 + t]'(by omega) := by
      simp only [List.getElem_take, List.getElem_drop]
    rw [es, et, hq.2.2 (1 + s) (1 + t) (by omega) (by omega),
      Nat.mod_eq_of_lt (show 1 + s + 1 < q.length by omega),
      Nat.mod_eq_of_lt (show 1 + t + 1 < q.length by omega)]
    omega

/-- In a leap `(a, b)` for a rotated hole `p` from `v` to `u`, both `a` and `b` lie outside `p`,
are nonadjacent in `G`, and keep their exact adjacency patterns to `p` in `G`. -/
private theorem leap_vertices_outside_and_adj {G : SimpleGraph V} {p : List V} {u v a b : V}
    (hp : IsHoleList G p) (hhead : p.head? = some v) (hlast : p.getLast? = some u)
    (hdelPath : IsPathList (G.deleteEdges {s(u, v)}) p)
    (hab_nadj' : ¬ (G.deleteEdges {s(u, v)}).Adj a b)
    (hAdp : ∀ (k : ℕ) (hk : k < p.length),
      (G.deleteEdges {s(u, v)}).Adj a (p[k]'hk) ↔ k = 0 ∨ k = 1 ∨ k = p.length - 1)
    (hBdp : ∀ (k : ℕ) (hk : k < p.length),
      (G.deleteEdges {s(u, v)}).Adj b (p[k]'hk) ↔ k = 0 ∨ k = p.length - 2 ∨ k = p.length - 1) :
    a ∉ p ∧ b ∉ p ∧ ¬ G.Adj a b ∧
      (∀ (k : ℕ) (hk : k < p.length), G.Adj a (p[k]'hk) ↔ k = 0 ∨ k = 1 ∨ k = p.length - 1) ∧
      (∀ (k : ℕ) (hk : k < p.length),
        G.Adj b (p[k]'hk) ↔ k = 0 ∨ k = p.length - 2 ∨ k = p.length - 1) := by
  have hn4p : 4 ≤ p.length := hp.1
  have hpos : 0 < p.length := by omega
  have huP : u ∈ p := mem_of_getLast?_eq_some hlast
  have hvP : v ∈ p := mem_of_head?_eq_some hhead
  have hanot : a ∉ p := fun haP => by
    obtain ⟨k, hk, hka⟩ := List.getElem_of_mem haP
    have h0 : (G.deleteEdges {s(u, v)}).Adj (p[k]'hk) (p[0]'hpos) :=
      hka.symm ▸ (hAdp 0 hpos).mpr (Or.inl rfl)
    have hk1 : k = 1 := by rcases (hdelPath.adj_iff hk hpos).mp h0 with h | h <;> omega
    exact (G.deleteEdges {s(u, v)}).irrefl (hka ▸ (hAdp k hk).mpr (Or.inr (Or.inl hk1)))
  have hbnot : b ∉ p := fun hbP => by
    obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hbP
    have h0 : (G.deleteEdges {s(u, v)}).Adj (p[k]'hk) (p[0]'hpos) :=
      hkb.symm ▸ (hBdp 0 hpos).mpr (Or.inl rfl)
    have hk1 : k = 1 := by rcases (hdelPath.adj_iff hk hpos).mp h0 with h | h <;> omega
    have hlastAdj : (G.deleteEdges {s(u, v)}).Adj (p[k]'hk) (p[p.length - 1]'(by omega)) :=
      hkb.symm ▸ (hBdp (p.length - 1) (by omega)).mpr (Or.inr (Or.inr rfl))
    rcases (hdelPath.adj_iff hk (by omega)).mp hlastAdj with h | h <;> omega
  have htrans : ∀ z ∈ p, ∀ w : V, w ∉ p → ((G.deleteEdges {s(u, v)}).Adj w z ↔ G.Adj w z) := by
    intro z _ w hw
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hw (h1 ▸ huP)
    · exact hw (h1 ▸ hvP)
  have hab_nadj : ¬ G.Adj a b := fun hab => hab_nadj' <| by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hab, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hanot (h1 ▸ huP)
    · exact hanot (h1 ▸ hvP)
  exact ⟨hanot, hbnot, hab_nadj,
    fun k hk => (htrans _ (List.getElem_mem hk) a hanot).symm.trans (hAdp k hk),
    fun k hk => (htrans _ (List.getElem_mem hk) b hbnot).symm.trans (hBdp k hk)⟩

/-- Let `G` be Berge and `c` a hole. A leap `a, b` for `c` at an edge `uv` cannot have a common
neighbour `x` off `c` with no neighbour on `c`. The long arc between the two leap vertices, closed
through `x`, would be an odd hole. -/
theorem false_of_leap_common_neighbour {G : SimpleGraph V} (hBerge : IsBerge G)
    {c : List V} (hc : IsHoleList G c) {u v a b x : V}
    (hleap : IsLeapForHole G c u v a b) (hxC : x ∉ c)
    (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hxanti : ∀ z ∈ c, ¬ G.Adj x z) : False := by
  obtain ⟨-, i, hhead, hlast, hdelPath0, -, hab_ne, hab_nadj', hAd, hBd⟩ := hleap
  let p : List V := c.rotate i
  have hp : IsHoleList G p := isHoleList_rotate hc i
  have hpEven : Even p.length := by rw [List.length_rotate]; exact hBerge.even_of_isHoleList hc
  have hpc : ∀ z : V, z ∈ p ↔ z ∈ c := fun _ => List.mem_rotate
  obtain ⟨hanot, hbnot, hab_nadj, hAg, hBg⟩ :=
    leap_vertices_outside_and_adj hp hhead hlast hdelPath0 hab_nadj' hAd hBd
  let M : List V := (p.drop 1).take (p.length - 2)
  have hn4 : 4 ≤ p.length := hp.1
  have hMlen : M.length = p.length - 2 := by
    simp only [M, List.length_take, List.length_drop]; omega
  have hidx : p.length - 2 - 1 + 1 = p.length - 2 := by omega
  have hMfrom : IsPathFrom G M (p[1]'(by omega)) (p[p.length - 2]'(by omega)) :=
    ⟨isPathList_hole_interior hp,
      by simpa [M, hidx] using head?_slice p (i := 1) (j := p.length - 2) (by omega) (by omega),
      by simpa [M, hidx] using getLast?_slice p (i := 1) (j := p.length - 2) (by omega) (by omega)⟩
  have hMmem : ∀ z : V, z ∈ M ↔
      ∃ (k : ℕ) (hk : k < p.length), 1 ≤ k ∧ k ≤ p.length - 2 ∧ p[k]'hk = z := fun z => by
    simpa [M, hidx] using
      mem_slice_iff p (i := 1) (j := p.length - 2) (x := z) (by omega) (by omega)
  have hMC : ∀ z ∈ M, z ∈ c := fun z hz => by
    obtain ⟨k, hk, -, -, rfl⟩ := (hMmem z).mp hz
    exact (hpc _).mp (List.getElem_mem hk)
  let L : List V := a :: (M ++ [b])
  have hL : IsPathFrom G L a b :=
    isPathFrom_cons_concat hMfrom ((hAg 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
      ((hBg (p.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl))) hab_nadj hab_ne
      (fun h => hanot ((hpc a).mpr (hMC a h))) (fun h => hbnot ((hpc b).mpr (hMC b h)))
      (fun z hz hz1 haz => by
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hMmem z).mp hz
        have := (hAg k hk).mp haz
        exact hz1 (hp.2.1.getElem_inj_iff.mpr (by omega)))
      (fun z hz hz1 hbz => by
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hMmem z).mp hz
        have := (hBg k hk).mp hbz
        exact hz1 (hp.2.1.getElem_inj_iff.mpr (by omega)))
  have hLlen : L.length = p.length := by
    have hplen : pathLength L = p.length - 1 := by
      simp only [L, pathLength_cons_append_singleton, hMlen]; omega
    have := length_eq_pathLength_add_one hL.1; omega
  have hxL : x ∉ L := fun hx => by
    rcases mem_cons_append_singleton.mp hx with h | h | h
    · exact hxa.ne h
    · exact hxC (hMC x h)
    · exact hxb.ne h
  have hHole : IsHoleList G (L ++ [x]) := by
    refine glue_hole hL ⟨isPathList_singleton G x, rfl, rfl⟩
      (fun z hz hzx => hxL (List.mem_singleton.mp hzx ▸ hz)) ?_
      (by simp only [List.length_singleton, hLlen]; omega)
    intro z hz y hy
    have hyx : y = x := List.mem_singleton.mp hy
    subst hyx
    refine ⟨fun hzx => ?_, by rintro (⟨rfl, -⟩ | ⟨rfl, -⟩); exacts [hxb.symm, hxa.symm]⟩
    rcases mem_cons_append_singleton.mp hz with h | h | h
    · exact Or.inr ⟨h, rfl⟩
    · exact absurd hzx (fun hadj => hxanti z (hMC z h) hadj.symm)
    · exact Or.inl ⟨h, rfl⟩
  obtain ⟨r, hr⟩ := hpEven
  obtain ⟨s, hs⟩ := hBerge.even_of_isHoleList hHole
  simp only [holeLength, List.length_append, List.length_singleton, hLlen] at hs
  omega

/-- Let `G` be in `F₇` and `C` a hole of length at least six with disjoint edges `uv` and `cd`. A
path `S` off `C` from `g₁` to `g₂ ≠ g₁`, where `g₁` sees exactly `u, v` on `C`, `g₂` sees exactly
`c, d`, and no other vertex of `S` has neighbours on `C`, gives a long prism. So this cannot happen.
-/
theorem false_of_two_caps {G : SimpleGraph V} (hG : InF7 G)
    {C : List V} (hC : IsHoleList G C) (hC6 : 6 ≤ C.length)
    {u v c d g₁ g₂ : V} {S : List V}
    (huC : u ∈ C) (hvC : v ∈ C) (huv : G.Adj u v)
    (hcC : c ∈ C) (hdC : d ∈ C) (hcd : G.Adj c d)
    (huc : u ≠ c) (hud : u ≠ d) (hvc : v ≠ c) (hvd : v ≠ d)
    (hS : IsPathFrom G S g₁ g₂) (hg : g₁ ≠ g₂)
    (hSC : ∀ z ∈ S, z ∉ C)
    (hcross : ∀ z ∈ S, ∀ w ∈ C, G.Adj z w ↔
      ((z = g₁ ∧ (w = u ∨ w = v)) ∨ (z = g₂ ∧ (w = c ∨ w = d)))) : False := by
  have ⟨⟨⟨_, hnoLP, _⟩, _⟩, _⟩ := hG
  obtain ⟨D, hD, hDlen, hDmem, hpos, hone, hD0, hD1⟩ := exists_reorient hC huC hvC huv
  have hcyc0 : cyc D hpos 0 = u := by rw [cyc_eq hpos hpos]; exact hD0
  have hcyc1 : cyc D hpos 1 = v := by rw [cyc_eq hpos hone]; exact hD1
  have hD6 : 6 ≤ D.length := by omega
  obtain ⟨sc, hsc, hscc⟩ := cyc_surj hpos ((hDmem c).mpr hcC)
  obtain ⟨sd, hsd, hsdd⟩ := cyc_surj hpos ((hDmem d).mpr hdC)
  have hsc0 : sc ≠ 0 := fun he => huc (by rw [← hscc, he, hcyc0])
  have hsc1 : sc ≠ 1 := fun he => hvc (by rw [← hscc, he, hcyc1])
  have hsd0 : sd ≠ 0 := fun he => hud (by rw [← hsdd, he, hcyc0])
  have hsd1 : sd ≠ 1 := fun he => hvd (by rw [← hsdd, he, hcyc1])
  have hidx := cyc_adj_index hD hpos hsc hsd (by rw [hscc, hsdd]; exact hcd)
  have hkey : ∀ (c' d' : V) (s t : ℕ), s < D.length → t < D.length →
      cyc D hpos s = c' → cyc D hpos t = d' →
      t = s + 1 → 2 ≤ s → s + 2 ≤ D.length →
      (c' = c ∨ c' = d) → (d' = c ∨ d' = d) → c' ≠ d' → False := by
    intro c' d' s t hs ht hc' hd' hst hs2 hslen hc'cd hd'cd hc'd'
    obtain ⟨A, B, P₁, P₂, P₃, hprism'⟩ := exists_longPrism_of_rim_triangles
      hD hpos hD6 hs2 hslen hS hg (fun z hz hzD => hSC z hz ((hDmem z).mp hzD))
      (fun z hz w hw => by
        have hwC : w ∈ C := (hDmem w).mp hw
        rw [hcyc0, hcyc1, hc', show cyc D hpos (s + 1) = d' from hst ▸ hd']
        refine ⟨fun hzw => ?_, fun h => ?_⟩
        · rcases (hcross z hz w hwC).mp hzw with h | h
          · exact Or.inl h
          · refine Or.inr ⟨h.1, ?_⟩; rcases h.2 with hwc | hwd <;> aesop
        · rcases h with h | h
          · exact (hcross z hz w hwC).mpr (Or.inl h)
          · refine (hcross z hz w hwC).mpr (Or.inr ⟨h.1, ?_⟩)
            rcases h.2 with hwc' | hwd' <;> aesop)
    exact hnoLP ⟨A, B, P₁, P₂, P₃, hprism'⟩
  rcases hidx with e | e | ⟨e1, _⟩ | ⟨e1, _⟩
  · exact hkey c d sc sd hsc hsd hscc hsdd e (by omega) (by omega) (Or.inl rfl) (Or.inr rfl) hcd.ne
  · exact hkey d c sd sc hsd hsc hsdd hscc e (by omega) (by omega)
      (Or.inr rfl) (Or.inl rfl) hcd.ne.symm
  · exact hsc0 e1
  · exact hsd0 e1

/-- The data built in the first half of the step on attachments before a complete vertex. It holds a
path `Q` from the vertex at position `a` through `F` to the unique `X`-complete vertex `f_k` of `F`,
and the first and last positions of the subpaths of `P` that cover the attachments of `F \ {f_k}`
and of `F \ {f₁}`. -/
@[ext]
structure AttachmentFrame (G : SimpleGraph V) (X Y : Set V) (P : List V) (F : Set V)
    (a b : ℕ) (halen : a < P.length) where
  /-- The path `p_a-f₁-⋯-f_k` from `P[a]` through `F` ending at the unique `X`-complete vertex
  in `F`. -/
  Q : List V
  /-- `Q` is a path. -/
  isPathList : IsPathList G Q
  /-- `Q` has at least three vertices. -/
  three_le_length : 3 ≤ Q.length
  /-- `Q` runs from `P[a]` to its last vertex `f_k`. -/
  isPathFrom : IsPathFrom G Q (P[a]'halen) (Q[Q.length - 1]'(by omega))
  /-- The vertices of `Q` after the first are exactly those of `F`. -/
  mem_tail_iff : ∀ z : V, z ∈ Q.tail ↔ z ∈ F
  /-- The vertices of `F` are the vertices of `Q` at positions at least `1`. -/
  mem_F_iff : ∀ z : V, z ∈ F ↔
    ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z
  /-- The last vertex `f_k` of `Q` is `X`-complete. -/
  vertexComplete_last : VertexComplete G (Q[Q.length - 1]'(by omega)) X
  /-- `f_k` is the only `X`-complete vertex of `F`. -/
  eq_last_of_vertexComplete : ∀ z ∈ F, VertexComplete G z X → z = Q[Q.length - 1]'(by omega)
  /-- The first index on `P` of the subpath `P₁` covering the attachments of `F \ {f_k}`. -/
  α : ℕ
  /-- The last index on `P` of the subpath `P₁` covering the attachments of `F \ {f_k}`. -/
  β : ℕ
  /-- The first index (0-indexed) on `P` of the subpath `P₂` covering the attachments of
  `F \ {f₁}`. -/
  a₂ : ℕ
  /-- The last index (0-indexed) on `P` of the subpath `P₂` covering the attachments of
  `F \ {f₁}`. -/
  b₂ : ℕ
  /-- `α` is a position of `P`. -/
  α_lt_length : α < P.length
  /-- `β` is a position of `P`. -/
  β_lt_length : β < P.length
  /-- `a₂` is a position of `P`. -/
  a₂_lt_length : a₂ < P.length
  /-- `b₂` is a position of `P`. -/
  b₂_lt_length : b₂ < P.length
  /-- `α` is at most `a`. -/
  α_le_a : α ≤ a
  /-- `a` is at most `β`. -/
  a_le_β : a ≤ β
  /-- `β` is at most `b`. -/
  β_le_b : β ≤ b
  /-- The vertex of `P` at position `α` is an attachment of the interior of `Q`. -/
  getElem_α_mem_attachments : P[α]'α_lt_length ∈
    attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P}
  /-- The vertex of `P` at position `β` is an attachment of the interior of `Q`. -/
  getElem_β_mem_attachments : P[β]'β_lt_length ∈
    attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P}
  /-- Every attachment of the interior of `Q` on `P` lies between positions `α` and `β`. -/
  α_le_and_le_β_of_mem_attachments : ∀ (j : ℕ) (hj : j < P.length),
    P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} →
      α ≤ j ∧ j ≤ β
  /-- No vertex of `P` strictly between positions `α` and `β` is `Y`-complete. -/
  not_vertexComplete_of_α_lt_of_lt_β : ∀ (j : ℕ) (hj : j < P.length), α < j → j < β →
    ¬ VertexComplete G (P[j]'hj) Y
  /-- No vertex of `P` strictly between positions `a₂` and `b₂` is `Y`-complete. -/
  not_vertexComplete_of_a₂_lt_of_lt_b₂ : ∀ (j : ℕ) (hj : j < P.length), a₂ < j → j < b₂ →
    ¬ VertexComplete G (P[j]'hj) Y
  /-- Either `P₂` is the first vertex of `P`, or it ends at the last vertex of `P`. -/
  a₂_eq_zero_and_b₂_eq_zero_or_b₂_eq : (a₂ = 0 ∧ b₂ = 0) ∨ b₂ = P.length - 1
  /-- Every attachment on `P` of `Q` without its first two vertices lies between positions `a₂`
  and `b₂`. -/
  a₂_le_and_le_b₂_of_mem_attachments : ∀ (j : ℕ) (hj : j < P.length),
    P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} →
      a₂ ≤ j ∧ j ≤ b₂

end PaperLib.PerfectGraph
end
