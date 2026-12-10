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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.K33MinusEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A hole of length six with two antipaths

Let `G` be in `F₆`, and let `p 0, …, p 5` be a hole of length six. Let `X` be an anticonnected set
off the hole such that `p 0` and `p 3` are `X`-complete, and suppose antipaths with interior in `X`
join `p 1` to `p 2` and `p 4` to `p 5`. This file shows that this cannot happen. Take a shortest
such antipath. Each of the two opposite hole vertices has exactly one nonneighbour in its interior,
at the two ends of the interior. If the interior has more than two vertices, three antipaths form a
long prism in the complement. Otherwise the eight vertices induce the line graph of `K₃,₃` minus an
edge or a double diamond. None of these can occur in `F₆`.

## Main results

* `false_of_six_hole_antipaths`: the configuration cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

private theorem eq_cons_interior_append_of_isPathFrom {G : SimpleGraph V} {P : List V}
    {a b : V} (hP : IsPathFrom G P a b) (hab : a ≠ b) :
    P = a :: (interior P ++ [b]) := by
  rcases P with _ | ⟨x, l⟩
  · simp [IsPathFrom, IsPathList] at hP
  · have hxa : x = a := by simpa using hP.2.1
    subst x
    have hl : l ≠ [] := by
      intro he
      subst l
      have : a = b := by simpa using hP.2.2
      exact hab this
    have hlast : l.getLast? = some b := by
      have h := hP.2.2
      rwa [List.getLast?_cons_of_ne_nil hl] at h
    simp only [interior, List.tail_cons]
    rw [List.dropLast_append_getLast? b hlast]

private theorem adj_head_interior {H : SimpleGraph V} {P : List V} {a b x : V}
    (hP : IsPathFrom H P a b) (h3 : 3 ≤ P.length) (hx : x ∈ interior P) :
    (H.Adj a x ↔ x = P[1]'(by omega)) := by
  have hpos : 0 < P.length := by omega
  have ⟨hPpath, hPhead, _⟩ := hP
  have ⟨_, hPnodup, _⟩ := hPpath
  have h0 : P[0]'hpos = a := getElem_zero_of_head? hPhead hpos
  obtain ⟨i, hi, hi1, hi2, rfl⟩ := exists_getElem_of_mem_interior hPpath hx
  constructor
  · intro hadj
    rw [← h0] at hadj
    exact hPnodup.getElem_inj_iff.mpr (by
      rcases (path_adj_iff hPpath hpos hi).mp hadj with h | h <;> omega)
  · intro he
    have hi' : i = 1 := hPnodup.getElem_inj_iff.mp he
    rw [← h0]
    exact (path_adj_iff hPpath hpos hi).mpr (by omega)

private theorem adj_last_interior {H : SimpleGraph V} {P : List V} {a b x : V}
    (hP : IsPathFrom H P a b) (h3 : 3 ≤ P.length) (hx : x ∈ interior P) :
    (H.Adj b x ↔ x = P[P.length - 2]'(by omega)) := by
  have hpos : 0 < P.length := by omega
  have ⟨hPpath, _, hPlast⟩ := hP
  have ⟨_, hPnodup, _⟩ := hPpath
  have hlast : P[P.length - 1]'(by omega) = b :=
    getElem_last_of_getLast? hPlast hpos
  obtain ⟨i, hi, hi1, hi2, rfl⟩ := exists_getElem_of_mem_interior hPpath hx
  constructor
  · intro hadj
    rw [← hlast] at hadj
    exact hPnodup.getElem_inj_iff.mpr (by
      rcases (path_adj_iff hPpath (by omega) hi).mp hadj with h | h <;> omega)
  · intro he
    have hi' : i = P.length - 2 := hPnodup.getElem_inj_iff.mp he
    rw [← hlast]
    exact (path_adj_iff hPpath (by omega) hi).mpr (by omega)

/-- Given a minimum-span pair `(i, j)` of attachments of `c₀` and `d₀` to a shortest interior `q`,
the attachments must be the unique endpoints `q[0]` and `q[q.length - 1]`. -/
private theorem cross_attachments_of_min_span
    {H : SimpleGraph V} {q : List V} (hq : IsPathList H q) (hqpos : 0 < q.length)
    {W : Set V} (hqW : ∀ z ∈ q, z ∈ W)
    {c d c₀ d₀ : V} (hcd : ¬ H.Adj c d) (hcne : c ≠ d) (hcq : c ∉ q) (hdq : d ∉ q)
    (hpair : (c₀ = c ∧ d₀ = d) ∨ (c₀ = d ∧ d₀ = c))
    {i j : ℕ} (hi : i < q.length) (hj : j < q.length) (hij : i ≤ j)
    (hci : H.Adj c₀ (q[i]'hi)) (hdj : H.Adj d₀ (q[j]'hj))
    (hspan_min : ∀ i' : ℕ, ∀ hi' : i' < q.length,
      ∀ j' : ℕ, ∀ hj' : j' < q.length, i' ≤ j' →
      ((H.Adj c (q[i']'hi') ∧ H.Adj d (q[j']'hj')) ∨
        (H.Adj d (q[i']'hi') ∧ H.Adj c (q[j']'hj'))) → j - i ≤ j' - i')
    (hmin : ∀ S : List V, IsPathFrom H S c d →
      (∀ z ∈ interior S, z ∈ W) → q.length + 1 ≤ pathLength S) :
    (H.Adj c₀ (q[0]'hqpos) ∧
        ∀ r : ℕ, ∀ hr : r < q.length, 0 < r → ¬ H.Adj c₀ (q[r]'hr)) ∧
      (H.Adj d₀ (q[q.length - 1]'(by omega)) ∧
        ∀ r : ℕ, ∀ hr : r < q.length, r + 1 < q.length → ¬ H.Adj d₀ (q[r]'hr)) := by
  have orient (r : ℕ) (hr : r < q.length) (s : ℕ) (hs : s < q.length)
      (hcr : H.Adj c₀ (q[r]'hr)) (hds : H.Adj d₀ (q[s]'hs)) :
      (H.Adj c (q[r]'hr) ∧ H.Adj d (q[s]'hs)) ∨
        (H.Adj d (q[r]'hr) ∧ H.Adj c (q[s]'hs)) := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hcr, hds⟩
    · exact Or.inr ⟨hcr, hds⟩
  let R := (q.drop i).take (j - i + 1)
  have hRlen : R.length = j - i + 1 := length_slice q hij hj
  have hR : IsPathFrom H R (q[i]'hi) (q[j]'hj) :=
    ⟨isPathList_take (isPathList_drop hq hi) (by omega), head?_slice q hij hj,
      getLast?_slice q hij hj⟩
  have hcR : c₀ ∉ R := fun hm => by
    have hmq : c₀ ∈ q := List.mem_of_mem_drop (List.mem_of_mem_take hm)
    rcases hpair with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hcq hmq
    · exact hdq hmq
  have hdR : d₀ ∉ R := fun hm => by
    have hmq : d₀ ∈ q := List.mem_of_mem_drop (List.mem_of_mem_take hm)
    rcases hpair with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hdq hmq
    · exact hcq hmq
  have hcother : ∀ z ∈ R, z ≠ q[i]'hi → ¬ H.Adj c₀ z := by
    intro z hz hzi hcz
    obtain ⟨r, hr, hir, hrj, hrz⟩ := (mem_slice_iff q hij hj).mp hz
    have hir' : i < r := by
      by_contra hnri
      have hre : r = i := by omega
      subst r
      exact hzi hrz.symm
    have hm := hspan_min r hr j hj (by omega)
      (orient r hr j hj (by simpa only [hrz] using hcz) hdj)
    omega
  have hdother : ∀ z ∈ R, z ≠ q[j]'hj → ¬ H.Adj d₀ z := by
    intro z hz hzj hdz
    obtain ⟨r, hr, hir, hrj, hrz⟩ := (mem_slice_iff q hij hj).mp hz
    have hrj' : r < j := by
      by_contra hnrj
      have hre : r = j := by omega
      subst r
      exact hzj hrz.symm
    have hm := hspan_min i hi r hr (by omega)
      (orient i hi r hr hci (by simpa only [hrz] using hdz))
    omega
  have hcd₀ : ¬ H.Adj c₀ d₀ := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcd
    · exact fun hh => hcd hh.symm
  have hcne₀ : c₀ ≠ d₀ := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcne
    · exact hcne.symm
  have hS : IsPathFrom H (c₀ :: (R ++ [d₀])) c₀ d₀ :=
    isPathFrom_cons_concat hR hci hdj hcd₀ hcne₀ hcR hdR hcother hdother
  have hSint : ∀ z ∈ interior (c₀ :: (R ++ [d₀])), z ∈ W := fun z hz => by
    have hzR : z ∈ R := by simpa [R, interior] using hz
    exact hqW z (List.mem_of_mem_drop (List.mem_of_mem_take hzR))
  have hSlength : pathLength (c₀ :: (R ++ [d₀])) = j - i + 2 := by
    rw [pathLength_cons_append_singleton, hRlen]
  have hlower : q.length + 1 ≤ pathLength (c₀ :: (R ++ [d₀])) := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmin _ hS hSint
    · have hm := hmin _ (isPathFrom_reverse hS) fun z hz => hSint z (mem_interior_reverse.mp hz)
      simpa only [pathLength_reverse] using hm
  have hspan : j - i = q.length - 1 := by
    rw [hSlength] at hlower
    omega
  have hi0 : i = 0 := by omega
  have hjlast : j + 1 = q.length := by omega
  have hcfirst : H.Adj c₀ (q[0]'hqpos) := by
    have he : q[i]'hi = q[0]'hqpos := hq.2.1.getElem_inj_iff.mpr hi0
    rwa [← he]
  have hdlast : H.Adj d₀ (q[q.length - 1]'(by omega)) := by
    have he : q[j]'hj = q[q.length - 1]'(by omega) := hq.2.1.getElem_inj_iff.mpr (by omega)
    rwa [← he]
  refine ⟨⟨hcfirst, ?_⟩, hdlast, ?_⟩
  · intro r hr hrpos hcr
    have hm := hspan_min r hr j hj (by omega) (orient r hr j hj hcr hdj)
    omega
  · intro r hr hrlast hdr
    have hm := hspan_min i hi r hr (by omega) (orient i hi r hr hci hdr)
    omega

/-- A shortest path between either of two pairs, when both vertices of the other pair attach
somewhere to its interior, forces the two attachments to be the two opposite ends. -/
private theorem shortest_cross_attachments
    {H : SimpleGraph V} {q : List V} (hq : IsPathList H q) (hqpos : 0 < q.length)
    {W : Set V} (hqW : ∀ z ∈ q, z ∈ W)
    {c d : V} (hcd : ¬ H.Adj c d) (hcne : c ≠ d) (hcq : c ∉ q) (hdq : d ∉ q)
    (hcn : ∃ i : ℕ, ∃ hi : i < q.length, H.Adj c (q[i]'hi))
    (hdn : ∃ i : ℕ, ∃ hi : i < q.length, H.Adj d (q[i]'hi))
    (hmin : ∀ S : List V, IsPathFrom H S c d →
      (∀ z ∈ interior S, z ∈ W) → q.length + 1 ≤ pathLength S) :
    ((H.Adj c (q[0]'hqpos) ∧
        (∀ i : ℕ, ∀ hi : i < q.length, 0 < i → ¬ H.Adj c (q[i]'hi))) ∧
      (H.Adj d (q[q.length - 1]'(by omega)) ∧
        (∀ i : ℕ, ∀ hi : i < q.length, i + 1 < q.length → ¬ H.Adj d (q[i]'hi)))) ∨
    ((H.Adj d (q[0]'hqpos) ∧
        (∀ i : ℕ, ∀ hi : i < q.length, 0 < i → ¬ H.Adj d (q[i]'hi))) ∧
      (H.Adj c (q[q.length - 1]'(by omega)) ∧
        (∀ i : ℕ, ∀ hi : i < q.length, i + 1 < q.length → ¬ H.Adj c (q[i]'hi)))) := by
  classical
  let Cross := fun n : ℕ => ∃ i : ℕ, ∃ hi : i < q.length,
    ∃ j : ℕ, ∃ hj : j < q.length, i ≤ j ∧
      ((H.Adj c (q[i]'hi) ∧ H.Adj d (q[j]'hj)) ∨
        (H.Adj d (q[i]'hi) ∧ H.Adj c (q[j]'hj))) ∧ j - i = n
  have hex : ∃ n, Cross n := by
    obtain ⟨i, hi, hci⟩ := hcn
    obtain ⟨j, hj, hdj⟩ := hdn
    rcases le_total i j with hij | hji
    · exact ⟨j - i, i, hi, j, hj, hij, Or.inl ⟨hci, hdj⟩, rfl⟩
    · exact ⟨i - j, j, hj, i, hi, hji, Or.inr ⟨hdj, hci⟩, rfl⟩
  obtain ⟨i, hi, j, hj, hij, horient, hn⟩ := Nat.find_spec hex
  have hspan_min : ∀ i' : ℕ, ∀ hi' : i' < q.length,
      ∀ j' : ℕ, ∀ hj' : j' < q.length, i' ≤ j' →
      ((H.Adj c (q[i']'hi') ∧ H.Adj d (q[j']'hj')) ∨
        (H.Adj d (q[i']'hi') ∧ H.Adj c (q[j']'hj'))) → j - i ≤ j' - i' := by
    intro i' hi' j' hj' hij' ho'
    rw [hn]
    exact Nat.find_min' hex ⟨i', hi', j', hj', hij', ho', rfl⟩
  rcases horient with ho | ho
  · exact Or.inl (cross_attachments_of_min_span hq hqpos hqW hcd hcne hcq hdq
      (Or.inl ⟨rfl, rfl⟩) hi hj hij ho.1 ho.2 hspan_min hmin)
  · exact Or.inr (cross_attachments_of_min_span hq hqpos hqW hcd hcne hcq hdq
      (Or.inr ⟨rfl, rfl⟩) hi hj hij ho.1 ho.2 hspan_min hmin)

/-- Any antipath from `p 1` to `p 2` with interior in `X` has odd length, because `[p 1, p 3, p 0,
p 2]` is an antipath of length three whose interior is complete to `X`. -/
private theorem odd_pathLength_of_six_hole_antipath {G : SimpleGraph V}
    (hBerge : IsBerge G) (p : Fin 6 → V) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i j, G.Adj (p i) (p j) ↔
      (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6))
    {X : Set V} (hpX : ∀ i, p i ∉ X)
    (hp0X : VertexComplete G (p 0) X) (hp3X : VertexComplete G (p 3) X)
    {Q : List V} (hQ : IsAntipathFrom G Q (p 1) (p 2))
    (hQint : ∀ z ∈ interior Q, z ∈ X) :
    Odd (pathLength Q) := by
  have pne (i j : Fin 6) (hij : i ≠ j) : p i ≠ p j := hp_inj.ne hij
  have padj (i j : Fin 6)
      (h : j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6) : G.Adj (p i) (p j) :=
    (hp_adj i j).mpr h
  have cp (i j : Fin 6) (hne : i ≠ j)
      (hn : ¬ (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6)) :
      Gᶜ.Adj (p i) (p j) := ⟨pne i j hne, fun ha => hn ((hp_adj i j).mp ha)⟩
  have h12 : G.Adj (p 1) (p 2) := padj 1 2 (by decide)
  let R : List V := [p 1, p 3, p 0, p 2]
  have hR : IsAntipathFrom G R (p 1) (p 2) := by
    refine ⟨isPathList_four ?_ (cp 1 3 (by decide) (by decide))
      (cp 3 0 (by decide) (by decide)) (cp 0 2 (by decide) (by decide)) ?_ ?_ ?_, rfl,
      by simp [R]⟩
    · simp [pne 1 3 (by decide), pne 1 0 (by decide), pne 1 2 (by decide),
        pne 3 0 (by decide), pne 3 2 (by decide), pne 0 2 (by decide)]
    · exact fun h => h.2 (padj 1 0 (by decide))
    · exact fun h => h.2 h12
    · exact fun h => h.2 (padj 3 2 (by decide))
  have hRX : Disjoint ({p 3, p 0} : Set V) X := Set.disjoint_left.mpr fun z hz hzx => by
    rcases hz with rfl | rfl
    · exact hpX 3 hzx
    · exact hpX 0 hzx
  have hRXcomp : G.IsCompleteBetween ({p 3, p 0} : Set V) X := fun z hz => by
    rcases hz with rfl | rfl
    · exact hp3X
    · exact hp0X
  have hRint : ∀ z ∈ interior R, z ∈ ({p 3, p 0} : Set V) := fun z hz => by
    simpa [R, interior] using hz
  have he := even_add_pathLength_of_two_antipaths hBerge hRX hRXcomp h12
    (by simp [pne 1 3 (by decide), pne 1 0 (by decide)])
    (by simp [pne 2 3 (by decide), pne 2 0 (by decide)])
    hQ hQint hR hRint
  have hRl : pathLength R = 3 := rfl
  rw [hRl, Nat.even_iff] at he
  rw [Nat.odd_iff]
  omega

/-- The short-antipath pairing with `(c, d) = (p 4, p 5)` induces `L(K₃,₃ \ e)`, contradicting
`InF3 G`. -/
private theorem false_of_six_hole_lk33e [Finite V] {G : SimpleGraph V}
    (hF3 : InF3 G) (p : Fin 6 → V) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i j, G.Adj (p i) (p j) ↔
      (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6))
    {r s : V} (hrne : r ≠ s) (prne : ∀ i : Fin 6, p i ≠ r) (psne : ∀ i : Fin 6, p i ≠ s)
    (hp1rC : Gᶜ.Adj (p 1) r) (hrsC : Gᶜ.Adj r s) (hsp2C : Gᶜ.Adj s (p 2))
    (hp1s : G.Adj (p 1) s) (hrp2 : G.Adj r (p 2))
    (h4rC : Gᶜ.Adj (p 4) r) (h4s : G.Adj (p 4) s) (h5r : G.Adj (p 5) r) (h5sC : Gᶜ.Adj (p 5) s)
    (hp0r : G.Adj (p 0) r) (hp0s : G.Adj (p 0) s)
    (hp3r : G.Adj (p 3) r) (hp3s : G.Adj (p 3) s) : False := by
  have padj (i j : Fin 6)
      (h : j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6) : G.Adj (p i) (p j) :=
    (hp_adj i j).mpr h
  have pnadj (i j : Fin 6)
      (h : ¬ (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6)) :
      ¬ G.Adj (p i) (p j) := fun ha => h ((hp_adj i j).mp ha)
  have contra := not_inF3_of_LK33e
    (G := G)
    (fun a => (![![p 0, r, p 5], ![s, p 3, p 4], ![p 1, p 2, p 0]] :
      Fin 3 → Fin 3 → V) a.1 a.2)
    (by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ha hb hab
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first
          | exact absurd rfl ha
          | exact absurd rfl hb
          | exact absurd rfl hab
          | (simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.isValue];
             first
               | exact hp_inj.ne (by decide)
               | exact prne _
               | exact (prne _).symm
               | exact psne _
               | exact (psne _).symm
               | exact hrne
               | exact hrne.symm))
    (by
      have a01 := padj 0 1 (by decide); have a05 := padj 0 5 (by decide)
      have a12 := padj 1 2 (by decide); have a23 := padj 2 3 (by decide)
      have a34 := padj 3 4 (by decide); have a45 := padj 4 5 (by decide)
      have n02 := pnadj 0 2 (by decide); have n03 := pnadj 0 3 (by decide)
      have n04 := pnadj 0 4 (by decide); have n13 := pnadj 1 3 (by decide)
      have n14 := pnadj 1 4 (by decide); have n15 := pnadj 1 5 (by decide)
      have n24 := pnadj 2 4 (by decide); have n25 := pnadj 2 5 (by decide)
      have n35 := pnadj 3 5 (by decide)
      have nrp1 : ¬ G.Adj r (p 1) := fun h => hp1rC.2 h.symm
      have nrp4 : ¬ G.Adj r (p 4) := fun h => h4rC.2 h.symm
      have nsp2 : ¬ G.Adj s (p 2) := hsp2C.2
      have nsp5 : ¬ G.Adj s (p 5) := fun h => h5sC.2 h.symm
      have nrs : ¬ G.Adj r s := hrsC.2
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ha hb hab
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first
          | exact absurd rfl ha
          | exact absurd rfl hb
          | exact absurd rfl hab
          | (simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.isValue];
             first
               | exact iff_of_true (by assumption) (by decide)
               | exact iff_of_true (G.adj_symm (by assumption)) (by decide)
               | exact iff_of_false (by assumption) (by decide)
               | exact iff_of_false (fun h => by have := G.adj_symm h; contradiction) (by decide)))
  exact contra hF3

/-- The short-antipath pairing with `(c, d) = (p 5, p 4)` induces a double diamond, contradicting
`InF6 G`. -/
private theorem false_of_six_hole_double_diamond {G : SimpleGraph V}
    (hnoDD : ¬ ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V,
      IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄)
    (p : Fin 6 → V) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i j, G.Adj (p i) (p j) ↔
      (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6))
    {r s : V} (hrne : r ≠ s) (prne : ∀ i : Fin 6, p i ≠ r) (psne : ∀ i : Fin 6, p i ≠ s)
    (hp1rC : Gᶜ.Adj (p 1) r) (hrsC : Gᶜ.Adj r s) (hsp2C : Gᶜ.Adj s (p 2))
    (hp1s : G.Adj (p 1) s) (hrp2 : G.Adj r (p 2))
    (h5rC : Gᶜ.Adj (p 5) r) (h5s : G.Adj (p 5) s) (h4r : G.Adj (p 4) r) (h4sC : Gᶜ.Adj (p 4) s)
    (hp0r : G.Adj (p 0) r) (hp0s : G.Adj (p 0) s)
    (hp3r : G.Adj (p 3) r) (hp3s : G.Adj (p 3) s) : False := by
  have padj (i j : Fin 6)
      (h : j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6) : G.Adj (p i) (p j) :=
    (hp_adj i j).mpr h
  have pnadj (i j : Fin 6)
      (h : ¬ (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6)) :
      ¬ G.Adj (p i) (p j) := fun ha => h ((hp_adj i j).mp ha)
  apply hnoDD
  refine ⟨p 0, s, p 1, p 5, r, p 3, p 2, p 4, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    repeat
      first
        | constructor
        | exact hp_inj.ne (by decide)
        | exact prne _
        | exact (prne _).symm
        | exact psne _
        | exact (psne _).symm
        | exact hrne.symm
  · exact ⟨hp0s, padj 0 1 (by decide), padj 0 5 (by decide), hp1s.symm,
      h5s.symm, pnadj 1 5 (by decide)⟩
  · exact ⟨hp3r.symm, hrp2, h4r.symm, padj 3 2 (by decide), padj 3 4 (by decide),
      pnadj 2 4 (by decide)⟩
  · exact ⟨hp0r, hp3s.symm, padj 1 2 (by decide), (padj 4 5 (by decide)).symm⟩
  · exact ⟨pnadj 0 3 (by decide), pnadj 0 2 (by decide), pnadj 0 4 (by decide),
      fun hh => hrsC.2 hh.symm, hsp2C.2, fun hh => h4sC.2 hh.symm,
      hp1rC.2, pnadj 1 3 (by decide), pnadj 1 4 (by decide),
      h5rC.2, pnadj 5 3 (by decide), pnadj 5 2 (by decide)⟩

/-- An antipath `p 1 :: (q ++ [p 2])` induces an antipath `q` between its first and last vertices,
whose only neighbours among `p 1` and `p 2` are those respective endpoints. -/
private theorem antipath_interior_ends {G : SimpleGraph V} {p₁ p₂ : V} {q : List V}
    (hqpath : IsPathList Gᶜ q) (hqpos : 0 < q.length)
    (hQe : IsAntipathFrom G (p₁ :: (q ++ [p₂])) p₁ p₂) :
    IsPathFrom Gᶜ q (q[0]'hqpos) (q[q.length - 1]'(by omega)) ∧
      (∀ z ∈ q, Gᶜ.Adj p₁ z ↔ z = q[0]'hqpos) ∧
      (∀ z ∈ q, Gᶜ.Adj p₂ z ↔ z = q[q.length - 1]'(by omega)) := by
  let r := q[0]'hqpos
  let s := q[q.length - 1]'(by omega)
  have hQeint : interior (p₁ :: (q ++ [p₂])) = q := by simp [interior]
  have hQe3 : 3 ≤ (p₁ :: (q ++ [p₂])).length := by
    simp only [List.length_cons, List.length_append]
    omega
  have hQefirst : (p₁ :: (q ++ [p₂]))[1]'(by simp) = r := by
    simp [r, List.getElem_append_left hqpos]
  have hQelast : (p₁ :: (q ++ [p₂]))[(p₁ :: (q ++ [p₂])).length - 2]'(by simp) = s := by
    have hidx : (p₁ :: (q ++ [p₂])).length - 2 = (q.length - 1) + 1 := by
      simp only [List.length_cons, List.length_append, List.length_nil]
      omega
    have hc' := List.getElem_cons_succ p₁ (q ++ [p₂]) (q.length - 1) (by simp)
    have ha : (q ++ [p₂])[q.length - 1]'(by simp) = s :=
      List.getElem_append_left (bs := [p₂]) (by omega : q.length - 1 < q.length)
    exact (getElem_congr rfl hidx (by simp)).trans (hc'.trans ha)
  refine ⟨⟨hqpath, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hqpos]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  · intro z hz
    rw [adj_head_interior hQe hQe3 (by rw [hQeint]; exact hz), hQefirst]
  · intro z hz
    rw [adj_last_interior hQe hQe3 (by rw [hQeint]; exact hz), hQelast]

/-- When the shortest antipath has at least three interior vertices, the interior together with
`[c, p 2]` and `[p 1, d]` forms a long prism in `Gᶜ`. -/
private theorem false_of_long_antipath_cross {G : SimpleGraph V}
    (hnoLongPrismC : ¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V), IsLongPrism Gᶜ a b P₁ P₂ P₃)
    (p : Fin 6 → V) (hp_inj : Function.Injective p)
    (h12 : G.Adj (p 1) (p 2)) {X : Set V} (hpX : ∀ i, p i ∉ X)
    {q : List V} (hqpath : IsPathList Gᶜ q) (hq3 : 3 ≤ q.length) (hqX : ∀ z ∈ q, z ∈ X)
    (hQe : IsAntipathFrom G (p 1 :: (q ++ [p 2])) (p 1) (p 2))
    {c d : V} (hpair : (c = p 4 ∧ d = p 5) ∨ (c = p 5 ∧ d = p 4))
    (hc1 : Gᶜ.Adj c (p 1)) (hc2 : Gᶜ.Adj c (p 2))
    (hd1 : Gᶜ.Adj d (p 1)) (hd2 : Gᶜ.Adj d (p 2)) (hcdG : G.Adj c d)
    (hc : Gᶜ.Adj c (q[0]'(by omega)) ∧
      ∀ i : ℕ, ∀ hi : i < q.length, 0 < i → ¬ Gᶜ.Adj c (q[i]'hi))
    (hd : Gᶜ.Adj d (q[q.length - 1]'(by omega)) ∧
      ∀ i : ℕ, ∀ hi : i < q.length, i + 1 < q.length → ¬ Gᶜ.Adj d (q[i]'hi)) : False := by
  have hqpos : 0 < q.length := by omega
  let r := q[0]'hqpos
  let s := q[q.length - 1]'(by omega)
  have hrX : r ∈ X := by simpa [r] using hqX _ (List.getElem_mem hqpos)
  have hsX : s ∈ X := by simpa [s] using hqX _ (List.getElem_mem (by omega))
  have hrsne : r ≠ s := by
    simpa [r, s] using path_ne_of_ne_index hqpath hqpos (by omega) (by omega)
  have prne (i : Fin 6) : p i ≠ r := fun he => hpX i (he ▸ hrX)
  have psne (i : Fin 6) : p i ≠ s := fun he => hpX i (he ▸ hsX)
  obtain ⟨hqfrom, hp1iff, hp2iff⟩ := antipath_interior_ends hqpath hqpos hQe
  have hrp1 : Gᶜ.Adj r (p 1) := ((hp1iff r (List.getElem_mem hqpos)).mpr rfl).symm
  have hsp2 : Gᶜ.Adj s (p 2) :=
    ((hp2iff s (List.getElem_mem (by omega : q.length - 1 < q.length))).mpr rfl).symm
  have hP2 : IsPathFrom Gᶜ [c, p 2] c (p 2) := ⟨isPathList_pair hc2, rfl, by simp⟩
  have hP3 : IsPathFrom Gᶜ [p 1, d] (p 1) d := ⟨isPathList_pair hd1.symm, rfl, by simp⟩
  have hc2ne : c ≠ p 2 := hc2.ne
  have hd1ne : d ≠ p 1 := hd1.ne
  have e12 : ∀ z ∈ q, ∀ w ∈ [c, p 2],
      (Gᶜ.Adj z w ↔ (z = r ∧ w = c) ∨ (z = s ∧ w = p 2)) := by
    intro z hz w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      by_cases hi0 : i = 0
      · subst i; exact iff_of_true hc.1.symm (Or.inl ⟨rfl, rfl⟩)
      · exact iff_of_false (fun hh => hc.2 i hi (by omega) hh.symm) (by
          rintro (⟨he, -⟩ | ⟨-, hh⟩)
          · exact hi0 (hqpath.2.1.getElem_inj_iff.mp he)
          · exact hc2ne hh)
    · constructor
      · intro hh; exact Or.inr ⟨(hp2iff z hz).mp hh.symm, rfl⟩
      · rintro (⟨-, he⟩ | ⟨rfl, -⟩)
        · exact absurd he.symm hc2ne
        · exact hsp2
  have e13 : ∀ z ∈ q, ∀ w ∈ [p 1, d],
      (Gᶜ.Adj z w ↔ (z = r ∧ w = p 1) ∨ (z = s ∧ w = d)) := by
    intro z hz w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · constructor
      · intro hh; exact Or.inl ⟨(hp1iff z hz).mp hh.symm, rfl⟩
      · rintro (⟨rfl, -⟩ | ⟨-, he⟩)
        · exact hrp1
        · exact absurd he.symm hd1ne
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      by_cases hil : i + 1 = q.length
      · have he : q[i]'hi = s := hqpath.2.1.getElem_inj_iff.mpr (by omega)
        exact iff_of_true (by rw [he]; exact hd.1.symm) (Or.inr ⟨he, rfl⟩)
      · exact iff_of_false (fun hh => hd.2 i hi (by omega) hh.symm) (by
          rintro (⟨-, hh⟩ | ⟨he, -⟩)
          · exact hd1ne hh
          · exact hil (by have := hqpath.2.1.getElem_inj_iff.mp he; omega))
  have e23 : ∀ z ∈ [c, p 2], ∀ w ∈ [p 1, d],
      (Gᶜ.Adj z w ↔ (z = c ∧ w = p 1) ∨ (z = p 2 ∧ w = d)) := by
    intro z hz w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hw
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
    · exact iff_of_true hc1 (Or.inl ⟨rfl, rfl⟩)
    · exact iff_of_false (fun hh => hh.2 hcdG) (by
        rintro (⟨-, he⟩ | ⟨he, -⟩)
        · exact hd1ne he
        · exact hc2ne he)
    · exact iff_of_false (fun hh => hh.2 h12.symm) (by
        rintro (⟨he, -⟩ | ⟨-, he⟩)
        · exact hc2ne he.symm
        · exact hd1ne he.symm)
    · exact iff_of_true hd2.symm (Or.inr ⟨rfl, rfl⟩)
  have hlong := exists_isLongPrism_of_data
    (G := Gᶜ) (P₁ := q) (P₂ := [c, p 2]) (P₃ := [p 1, d])
    hc.1.symm hrp1 hc1 hsp2 hd.1.symm hd2.symm
    hrsne (prne 2).symm
    (by rcases hpair with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact (prne _).symm)
    (by rcases hpair with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact psne _)
    (by rcases hpair with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hp_inj.ne (by decide))
    hcdG.ne (psne 1) (hp_inj.ne (by decide))
    (by rcases hpair with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hp_inj.ne (by decide))
    hqfrom hP2 hP3 e12 e13 e23 (Or.inl (by rw [pathLength.eq_1]; omega))
  exact hnoLongPrismC hlong

/-- When the shortest antipath has two interior vertices, attaching `p 4` and `p 5` yields a
forbidden `L(K_{3,3} \ e)` or double diamond. -/
private theorem false_of_short_antipath_cross [Finite V] {G : SimpleGraph V}
    (hF3 : InF3 G)
    (hnoDD : ¬ ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V, IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄)
    (p : Fin 6 → V) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i j, G.Adj (p i) (p j) ↔
      (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6))
    {X : Set V} (hpX : ∀ i, p i ∉ X)
    (hp0X : VertexComplete G (p 0) X) (hp3X : VertexComplete G (p 3) X)
    {q : List V} (hqpath : IsPathList Gᶜ q) (hq2 : q.length = 2) (hqX : ∀ z ∈ q, z ∈ X)
    (hQe : IsAntipathFrom G (p 1 :: (q ++ [p 2])) (p 1) (p 2))
    {c d : V} (hpair : (c = p 4 ∧ d = p 5) ∨ (c = p 5 ∧ d = p 4))
    (hc : Gᶜ.Adj c (q[0]'(by omega)) ∧
      ∀ i : ℕ, ∀ hi : i < q.length, 0 < i → ¬ Gᶜ.Adj c (q[i]'hi))
    (hd : Gᶜ.Adj d (q[q.length - 1]'(by omega)) ∧
      ∀ i : ℕ, ∀ hi : i < q.length, i + 1 < q.length → ¬ Gᶜ.Adj d (q[i]'hi)) : False := by
  obtain ⟨r, s, hqrs⟩ := length_eq_two hq2
  have hrX : r ∈ X := hqX r (by simp [hqrs])
  have hsX : s ∈ X := hqX s (by simp [hqrs])
  have hrsC : Gᶜ.Adj r s := by simpa [hqrs] using path_adj_succ hqpath (i := 0) (by simp [hqrs])
  have prne (i : Fin 6) : p i ≠ r := fun he => hpX i (he ▸ hrX)
  have psne (i : Fin 6) : p i ≠ s := fun he => hpX i (he ▸ hsX)
  have hQliteral : IsPathFrom Gᶜ [p 1, r, s, p 2] (p 1) (p 2) := by
    simpa [hqrs, IsAntipathFrom] using hQe
  have hp1rC : Gᶜ.Adj (p 1) r := path_adj_succ hQliteral.1 (i := 0) (by simp)
  have hsp2C : Gᶜ.Adj s (p 2) := path_adj_succ hQliteral.1 (i := 2) (by simp)
  have hp1s : G.Adj (p 1) s := by
    by_contra hn
    exact path_not_adj_of_gap hQliteral.1 (i := 0) (j := 2)
      (by simp) (by simp) (by omega) (by omega) ⟨psne 1, hn⟩
  have hrp2 : G.Adj r (p 2) := by
    by_contra hn
    exact path_not_adj_of_gap hQliteral.1 (i := 1) (j := 3)
      (by simp) (by simp) (by omega) (by omega) ⟨(prne 2).symm, hn⟩
  have hcrC : Gᶜ.Adj c r := by simpa [hqrs] using hc.1
  have hdsC : Gᶜ.Adj d s := by simpa [hqrs] using hd.1
  have hcX : c ∉ X := by rcases hpair with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hpX _
  have hdX : d ∉ X := by rcases hpair with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hpX _
  have hcs : G.Adj c s := by
    by_contra hn
    exact hc.2 1 (by simp [hqrs]) (by omega)
      (by simpa [hqrs] using (⟨fun he => hcX (he ▸ hsX), hn⟩ : Gᶜ.Adj c s))
  have hdr : G.Adj d r := by
    by_contra hn
    exact hd.2 0 (by simp [hqrs]) (by simp [hqrs])
      (by simpa [hqrs] using (⟨fun he => hdX (he ▸ hrX), hn⟩ : Gᶜ.Adj d r))
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact false_of_six_hole_lk33e hF3 p hp_inj hp_adj hrsC.1 prne psne
      hp1rC hrsC hsp2C hp1s hrp2 hcrC hcs hdr hdsC
      (hp0X r hrX) (hp0X s hsX) (hp3X r hrX) (hp3X s hsX)
  · exact false_of_six_hole_double_diamond hnoDD p hp_inj hp_adj hrsC.1 prne psne
      hp1rC hrsC hsp2C hp1s hrp2 hcrC hcs hdr hdsC
      (hp0X r hrX) (hp0X s hsX) (hp3X r hrX) (hp3X s hsX)

/-- A shortest antipath between `(p 1, p 2)` and `(p 4, p 5)` through `X` cannot exist in `F₆`. -/
private theorem minimal_gap_absurd [Finite V] {G : SimpleGraph V}
    (hG : InF6 G) (p : Fin 6 → V) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i j, G.Adj (p i) (p j) ↔
      (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6))
    (X : Set V) (hpX : ∀ i, p i ∉ X)
    (hp0X : VertexComplete G (p 0) X) (hp3X : VertexComplete G (p 3) X)
    (Q : List V) (hQ : IsAntipathFrom G Q (p 1) (p 2))
    (hQint : ∀ z ∈ interior Q, z ∈ X)
    (hmin : ∀ S : List V,
      ((IsAntipathFrom G S (p 1) (p 2) ∨ IsAntipathFrom G S (p 4) (p 5)) ∧
        (∀ z ∈ interior S, z ∈ X)) → pathLength Q ≤ pathLength S) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨hF3, _⟩, _, hnoLongPrismC⟩, hnoDD⟩ := hG
  have hBerge : IsBerge G := hF3.1
  have pne (i j : Fin 6) (hij : i ≠ j) : p i ≠ p j := hp_inj.ne hij
  have padj (i j : Fin 6)
      (h : j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6) : G.Adj (p i) (p j) :=
    (hp_adj i j).mpr h
  have pnadj (i j : Fin 6)
      (h : ¬ (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6)) :
      ¬ G.Adj (p i) (p j) := fun ha => h ((hp_adj i j).mp ha)
  have cp (i j : Fin 6) (hne : i ≠ j)
      (hn : ¬ (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6)) :
      Gᶜ.Adj (p i) (p j) := ⟨pne i j hne, pnadj i j hn⟩
  have h12 : G.Adj (p 1) (p 2) := padj 1 2 (by decide)
  have h45 : G.Adj (p 4) (p 5) := padj 4 5 (by decide)
  have hQ3 : 3 ≤ Q.length := three_le_length_of_antipath hQ h12
  let q := interior Q
  have hshape : Q = p 1 :: (q ++ [p 2]) :=
    eq_cons_interior_append_of_isPathFrom hQ (pne 1 2 (by decide))
  have hQe : IsAntipathFrom G (p 1 :: (q ++ [p 2])) (p 1) (p 2) := hshape ▸ hQ
  have hQlen : Q.length = q.length + 2 := by rw [hshape]; simp
  have hqpos : 0 < q.length := by omega
  have hqpath : IsPathList Gᶜ q := (isPathFrom_interior hQ.1 hQ3).1
  have hqX : ∀ z ∈ q, z ∈ X := by simpa [q] using hQint
  have hQL : pathLength Q = q.length + 1 := by rw [hshape, pathLength_cons_append_singleton]
  have hQodd : Odd (pathLength Q) :=
    odd_pathLength_of_six_hole_antipath hBerge p hp_inj hp_adj hpX hp0X hp3X hQ hQint
  have miss (r : Fin 6) (hr1 : r ≠ 1) (hr2 : r ≠ 2)
      (hn1 : ¬ G.Adj (p r) (p 1)) (hn2 : ¬ G.Adj (p r) (p 2)) :
      ∃ i : ℕ, ∃ hi : i < q.length, Gᶜ.Adj (p r) (q[i]'hi) := by
    have hex : ∃ z ∈ q, ¬ G.Adj (p r) z := by
      by_contra hn
      push Not at hn
      have heven := even_pathLength_of_witness hBerge h12
        (X := {z : V | z ∈ q}) (z := p r) (fun z hz => hn z hz)
        hn1 hn2 (pne r 1 hr1) (pne r 2 hr2) hQ (by simp [q])
      exact Nat.not_even_iff_odd.mpr hQodd heven
    obtain ⟨z, hz, hnz⟩ := hex
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨i, hi, fun he => hpX r (hqX _ (he ▸ List.getElem_mem hi)), hnz⟩
  have hcn := miss 4 (by decide) (by decide) (pnadj 4 1 (by decide)) (pnadj 4 2 (by decide))
  have hdn := miss 5 (by decide) (by decide) (pnadj 5 1 (by decide)) (pnadj 5 2 (by decide))
  have hattach := shortest_cross_attachments hqpath hqpos hqX
    (fun hc => hc.2 h45) (pne 4 5 (by decide))
    (fun hm => hpX 4 (hqX _ hm)) (fun hm => hpX 5 (hqX _ hm)) hcn hdn
    (fun S hS hSint => by rw [← hQL]; exact hmin S ⟨Or.inr hS, hSint⟩)
  have finish (c d : V)
      (hpair : (c = p 4 ∧ d = p 5) ∨ (c = p 5 ∧ d = p 4))
      (hc : Gᶜ.Adj c (q[0]'hqpos) ∧
        ∀ i : ℕ, ∀ hi : i < q.length, 0 < i → ¬ Gᶜ.Adj c (q[i]'hi))
      (hd : Gᶜ.Adj d (q[q.length - 1]'(by omega)) ∧
        ∀ i : ℕ, ∀ hi : i < q.length, i + 1 < q.length → ¬ Gᶜ.Adj d (q[i]'hi)) : False := by
    by_cases hqle : q.length ≤ 2
    · have hqoddlen : Odd (q.length + 1) := by rw [← hQL]; exact hQodd
      have hq2 : q.length = 2 := by rw [Nat.odd_iff] at hqoddlen; omega
      exact false_of_short_antipath_cross hF3 hnoDD p hp_inj hp_adj hpX hp0X hp3X
        hqpath hq2 hqX hQe hpair hc hd
    · have hc1 : Gᶜ.Adj c (p 1) := by
        rcases hpair with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact cp _ 1 (by decide) (by decide)
      have hc2 : Gᶜ.Adj c (p 2) := by
        rcases hpair with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact cp _ 2 (by decide) (by decide)
      have hd1 : Gᶜ.Adj d (p 1) := by
        rcases hpair with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact cp _ 1 (by decide) (by decide)
      have hd2 : Gᶜ.Adj d (p 2) := by
        rcases hpair with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact cp _ 2 (by decide) (by decide)
      have hcdG : G.Adj c d := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h45
        · exact h45.symm
      exact false_of_long_antipath_cross hnoLongPrismC p hp_inj h12 hpX
        hqpath (by omega) hqX hQe hpair hc1 hc2 hd1 hd2 hcdG hc hd
  rcases hattach with h | h
  · exact finish (p 4) (p 5) (Or.inl ⟨rfl, rfl⟩) h.1 h.2
  · exact finish (p 5) (p 4) (Or.inr ⟨rfl, rfl⟩) h.1 h.2

/-- Let `G` be in `F₆`, let `p 0, …, p 5` be a hole of length six, and let `X` be disjoint from it,
with `p 0` and `p 3` both `X`-complete. If an antipath with interior in `X` joins `p 1` to `p 2`,
then we get a contradiction. -/
theorem false_of_six_hole_antipaths [Finite V] {G : SimpleGraph V}
    (hG : InF6 G) (p : Fin 6 → V) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i j, G.Adj (p i) (p j) ↔
      (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6))
    (X : Set V) (hpX : ∀ i, p i ∉ X)
    (hp0X : VertexComplete G (p 0) X) (hp3X : VertexComplete G (p 3) X)
    (hA : ∃ Q : List V, IsAntipathFrom G Q (p 1) (p 2) ∧
      ∀ z ∈ interior Q, z ∈ X) : False := by
  have := Fintype.ofFinite V
  classical
  let Good := fun Q : List V =>
    (IsAntipathFrom G Q (p 1) (p 2) ∨ IsAntipathFrom G Q (p 4) (p 5)) ∧
      ∀ z ∈ interior Q, z ∈ X
  have hex : ∃ n : ℕ, ∃ Q : List V, Good Q ∧ pathLength Q = n := by
    obtain ⟨Q, hQ, hi⟩ := hA
    exact ⟨pathLength Q, Q, ⟨Or.inl hQ, hi⟩, rfl⟩
  obtain ⟨Q, hQ, hQlen⟩ := Nat.find_spec hex
  have hmin : ∀ S : List V, Good S → pathLength Q ≤ pathLength S := by
    intro S hS
    rw [hQlen]
    exact Nat.find_min' hex ⟨S, hS, rfl⟩
  rcases hQ with ⟨hQ | hQ, hQint⟩
  · exact minimal_gap_absurd hG p hp_inj hp_adj X hpX hp0X hp3X Q hQ hQint hmin
  · let p' : Fin 6 → V := ![p 3, p 4, p 5, p 0, p 1, p 2]
    have hp'_val : ∀ k : Fin 6, p' k = p (k + 3) := by
      intro k
      fin_cases k <;> rfl
    have hp'_inj : Function.Injective p' := by
      intro i j hij
      rw [hp'_val i, hp'_val j] at hij
      exact add_right_cancel (hp_inj hij)
    have hp'_adj : ∀ i j, G.Adj (p' i) (p' j) ↔
        (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6) := by
      intro i j
      rw [hp'_val i, hp'_val j, hp_adj]
      fin_cases i <;> fin_cases j <;> decide
    have hp'X : ∀ i, p' i ∉ X := by
      intro i; fin_cases i <;> simp [p', hpX]
    have hmin' : ∀ S : List V,
        ((IsAntipathFrom G S (p' 1) (p' 2) ∨ IsAntipathFrom G S (p' 4) (p' 5)) ∧
          (∀ z ∈ interior S, z ∈ X)) →
        pathLength Q ≤ pathLength S := by
      intro S hS
      apply hmin S
      rcases hS with ⟨h | h, hi⟩
      · exact ⟨Or.inr (by simpa [p'] using h), hi⟩
      · exact ⟨Or.inl (by simpa [p'] using h), hi⟩
    exact minimal_gap_absurd hG p' hp'_inj hp'_adj X hp'X
      (by simpa [p'] using hp3X) (by simpa [p'] using hp0X)
      Q (by simpa [p'] using hQ) hQint hmin'

end PaperLib.PerfectGraph
