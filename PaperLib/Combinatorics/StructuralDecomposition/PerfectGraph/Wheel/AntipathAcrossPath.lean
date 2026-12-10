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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# An antipath across an edge of a path

Let `G` be in `F₆`, and let `p₁-⋯-pₘ` be a path. Let `Q` be an antipath from `p_s` to `p_{s+1}`,
where `2 ≤ s ≤ m - 2`, with `n ≥ 2` internal vertices, all adjacent to both `p₁` and `pₘ`. This file
shows that `n` is even and `m = 4`. If `n` is odd, then `Q` has even length. The parts of the path
before and after the edge `p_s p_{s+1}` are connected, and the result on even paths with complete
ends, applied in the complement, shows that `Q` has length two, which is false. If `n` is even, an
end of the path that is nonadjacent to both `p_s` and `p_{s+1}` would close `Q` into an odd
antihole. So `p₁` and `pₘ` are each adjacent to `p_s` or `p_{s+1}`, which forces `s = 2` and `m =
4`.

## Main results

* `even_and_eq_four_of_antipath_across_path`: `n` is even and `m = 4`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- A cyclically-free block of consecutive vertices of a path is a connected set. -/
private theorem block_connected {G : SimpleGraph V} {P : List V}
    (hP : IsPathList G P) (a b : ℕ) (S : Set V)
    (hSmem : ∀ w : V, w ∈ S ↔ ∃ k : ℕ, ∃ h : k < P.length, a ≤ k ∧ k ≤ b ∧ w = P[k]'h) :
    ConnectedSet G S := by
  have hmem : ∀ (k : ℕ) (hk : k < P.length), a ≤ k → k ≤ b → (P[k]'hk) ∈ S :=
    fun k hk h1 h2 => (hSmem _).mpr ⟨k, hk, h1, h2, rfl⟩
  have step : ∀ (d i : ℕ) (hi : i < P.length) (hid : i + d < P.length)
      (h1 : a ≤ i) (h2 : i + d ≤ b),
      (G.induce S).Reachable ⟨P[i]'hi, hmem i hi h1 (by omega)⟩
        ⟨P[i + d]'hid, hmem (i + d) hid (by omega) h2⟩ := by
    intro d
    induction d with
    | zero =>
        intro i hi hid h1 h2
        exact SimpleGraph.Reachable.refl _
    | succ d ih =>
        intro i hi hid h1 h2
        have hid' : i + d < P.length := by omega
        refine (ih i hi hid' h1 (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        exact path_adj_succ hP hid
  intro x y
  obtain ⟨i, hi, hai, hib, hxi⟩ := (hSmem _).mp x.2
  obtain ⟨j, hj, haj, hjb, hyj⟩ := (hSmem _).mp y.2
  have hx : x = ⟨P[i]'hi, hmem i hi hai hib⟩ := Subtype.ext hxi
  have hy : y = ⟨P[j]'hj, hmem j hj haj hjb⟩ := Subtype.ext hyj
  rw [hx, hy]
  rcases le_total i j with hle | hle
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    exact step d i hi hj hai hjb
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    exact (step d j hj hi haj hib).symm

/-- When `n` is even, the path `P` has length four because each end of `P` must be adjacent to
`P[s - 1]` or `P[s]` to avoid closing `Q` into an odd antihole. -/
private theorem eq_four_of_antipath_across_path_even [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {P : List V} {m : ℕ} (hP : IsPathList G P) (hPlen : P.length = m)
    {s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ m - 2)
    {Q : List V} {n : ℕ} (hQlen : Q.length = n + 2) (hn : 2 ≤ n) (hnE : Even n)
    (hQ : IsAntipathFrom G Q P[s - 1] P[s])
    (hends : ∀ q ∈ interior Q, G.Adj P[0] q ∧ G.Adj P[m - 1] q) : m = 4 := by
  classical
  have := Fintype.ofFinite V
  have hb0 : 0 < P.length := by omega
  have hbm : m - 1 < P.length := by omega
  have hbs1 : s - 1 < P.length := by omega
  have hbs : s < P.length := by omega
  have hadjP := hP.2.2
  have hneP : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length),
      i ≠ j → (P[i]'hi) ≠ (P[j]'hj) :=
    fun i j hi hj hij => path_ne_of_ne_index hP hi hj hij
  have hQmem : ∀ u ∈ Q, u = (P[s - 1]'hbs1) ∨ u = (P[s]'hbs) ∨ u ∈ interior Q := by
    intro u hu
    by_cases e1 : u = (P[s - 1]'hbs1)
    · exact Or.inl e1
    by_cases e2 : u = (P[s]'hbs)
    · exact Or.inr (Or.inl e2)
    · exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hu, e1, e2⟩))
  have key : ∀ v : V, v ≠ (P[s - 1]'hbs1) → v ≠ (P[s]'hbs) →
      (∀ q ∈ interior Q, G.Adj v q) →
      ¬ G.Adj v (P[s - 1]'hbs1) → ¬ G.Adj v (P[s]'hbs) → False := by
    intro v hv1 hv2 hvint hc1 hc2
    have hvQ : v ∉ Q := by
      intro hmem
      rcases hQmem v hmem with e | e | e
      · exact hv1 e
      · exact hv2 e
      · exact G.irrefl (hvint v e)
    have hsingle : IsPathFrom Gᶜ [v] v v := ⟨isPathList_singleton Gᶜ v, rfl, rfl⟩
    have hdisj : ∀ x ∈ Q, x ∉ [v] := by
      intro x hx hxv
      simp only [List.mem_singleton] at hxv
      exact hvQ (hxv ▸ hx)
    have hcross : ∀ x ∈ Q, ∀ y ∈ [v],
        (Gᶜ.Adj x y ↔ (x = (P[s]'hbs) ∧ y = v) ∨ (x = (P[s - 1]'hbs1) ∧ y = v)) := by
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      constructor
      · intro hadj
        rcases hQmem x hx with e | e | e
        · exact Or.inr ⟨e, rfl⟩
        · exact Or.inl ⟨e, rfl⟩
        · exact absurd (hvint x e).symm hadj.2
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
        · exact ⟨fun h => hv2 h.symm, fun h => hc2 h.symm⟩
        · exact ⟨fun h => hv1 h.symm, fun h => hc1 h.symm⟩
    have hhole : IsHoleList Gᶜ (Q ++ [v]) :=
      glue_hole hQ hsingle hdisj hcross
        (by simp only [hQlen, List.length_cons, List.length_nil]; omega)
    have hev := hBerge.even_of_isHoleList_compl hhole
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil,
      hQlen, Nat.even_add_one, Nat.even_iff] at hev
    rw [Nat.even_iff] at hnE
    omega
  have h1 : G.Adj (P[0]'hb0) (P[s - 1]'hbs1) ∨ G.Adj (P[0]'hb0) (P[s]'hbs) := by
    by_cases c1 : G.Adj (P[0]'hb0) (P[s - 1]'hbs1)
    · exact Or.inl c1
    by_cases c2 : G.Adj (P[0]'hb0) (P[s]'hbs)
    · exact Or.inr c2
    · exact (key _ (hneP 0 (s - 1) hb0 hbs1 (by omega))
        (hneP 0 s hb0 hbs (by omega)) (fun q hq => (hends q hq).1) c1 c2).elim
  have h2 : G.Adj (P[m - 1]'hbm) (P[s - 1]'hbs1) ∨ G.Adj (P[m - 1]'hbm) (P[s]'hbs) := by
    by_cases c1 : G.Adj (P[m - 1]'hbm) (P[s - 1]'hbs1)
    · exact Or.inl c1
    by_cases c2 : G.Adj (P[m - 1]'hbm) (P[s]'hbs)
    · exact Or.inr c2
    · exact (key _ (hneP (m - 1) (s - 1) hbm hbs1 (by omega))
        (hneP (m - 1) s hbm hbs (by omega)) (fun q hq => (hends q hq).2) c1 c2).elim
  have hseq : s = 2 := by
    rcases h1 with h1 | h1
    · have := (hadjP 0 (s - 1) hb0 hbs1).mp h1; omega
    · have := (hadjP 0 s hb0 hbs).mp h1; omega
  rcases h2 with h2 | h2
  · have := (hadjP (m - 1) (s - 1) hbm hbs1).mp h2; omega
  · have := (hadjP (m - 1) s hbm hbs).mp h2; omega

/-- When `n` is odd, `Q` is an even path in `Gᶜ` between two complete anticonnected blocks of `P`,
forcing `Q` to have length two, contradicting `n ≥ 2`. -/
private theorem not_odd_of_antipath_across_path [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {P : List V} {m : ℕ} (hP : IsPathList G P) (hPlen : P.length = m)
    {s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ m - 2)
    {Q : List V} {n : ℕ} (hQlen : Q.length = n + 2) (hn : 2 ≤ n) (hnO : Odd n)
    (hQ : IsAntipathFrom G Q P[s - 1] P[s])
    (hends : ∀ q ∈ interior Q, G.Adj P[0] q ∧ G.Adj P[m - 1] q) : False := by
  classical
  have := Fintype.ofFinite V
  have hb0 : 0 < P.length := by omega
  have hbm : m - 1 < P.length := by omega
  have hbs1 : s - 1 < P.length := by omega
  have hbs : s < P.length := by omega
  have hbsp : s + 1 < P.length := by omega
  have hbsm : s - 2 < P.length := by omega
  have hadjP := hP.2.2
  have hneP : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length),
      i ≠ j → (P[i]'hi) ≠ (P[j]'hj) :=
    fun i j hi hj hij => path_ne_of_ne_index hP hi hj hij
  have hQmem : ∀ u ∈ Q, u = (P[s - 1]'hbs1) ∨ u = (P[s]'hbs) ∨ u ∈ interior Q := by
    intro u hu
    by_cases e1 : u = (P[s - 1]'hbs1)
    · exact Or.inl e1
    by_cases e2 : u = (P[s]'hbs)
    · exact Or.inr (Or.inl e2)
    · exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hu, e1, e2⟩))
  let X : Set V := {w : V | ∃ k : ℕ, ∃ h : k < P.length, s + 1 ≤ k ∧ k ≤ m - 1 ∧ w = P[k]'h}
  let Y : Set V := {w : V | ∃ k : ℕ, ∃ h : k < P.length, 0 ≤ k ∧ k ≤ s - 2 ∧ w = P[k]'h}
  have hXY : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro w hwX hwY
    obtain ⟨k1, hk1, ha1, hb1, rfl⟩ := hwX
    obtain ⟨k2, hk2, ha2, hb2, he⟩ := hwY
    exact hneP k1 k2 hk1 hk2 (by omega) he
  have hXne : X.Nonempty := ⟨_, ⟨s + 1, hbsp, le_refl _, by omega, rfl⟩⟩
  have hYne : Y.Nonempty := ⟨_, ⟨0, hb0, Nat.zero_le _, by omega, rfl⟩⟩
  have hXa : AnticonnectedSet Gᶜ X := by
    unfold AnticonnectedSet
    rw [compl_compl]
    exact block_connected hP (s + 1) (m - 1) X (fun _ => Iff.rfl)
  have hYa : AnticonnectedSet Gᶜ Y := by
    unfold AnticonnectedSet
    rw [compl_compl]
    exact block_connected hP 0 (s - 2) Y (fun _ => Iff.rfl)
  have hcompl : Gᶜ.IsCompleteBetween X Y := by
    intro x hx y hy
    obtain ⟨k1, hk1, ha1, hb1, rfl⟩ := hx
    obtain ⟨k2, hk2, ha2, hb2, rfl⟩ := hy
    exact ⟨hneP k1 k2 hk1 hk2 (by omega), path_not_adj_of_gap hP hk1 hk2 (by omega) (by omega)⟩
  have hEven : Even (pathLength Q) := by
    rw [pathLength, hQlen, Nat.even_iff]
    rcases hnO with ⟨t, ht⟩
    omega
  have hpos : 0 < pathLength Q := by rw [pathLength, hQlen]; omega
  have hXuniq : ∀ u ∈ Q, (VertexComplete Gᶜ u X ↔ u = (P[s - 1]'hbs1)) := by
    intro u hu
    constructor
    · intro hvc
      rcases hQmem u hu with e | e | e
      · exact e
      · exfalso
        subst e
        have hxin : (P[s + 1]'hbsp) ∈ X := ⟨s + 1, hbsp, le_refl _, by omega, rfl⟩
        exact (hvc _ hxin).2 ((hadjP s (s + 1) hbs hbsp).mpr (Or.inl rfl))
      · exfalso
        have hxin : (P[m - 1]'hbm) ∈ X := ⟨m - 1, hbm, by omega, le_refl _, rfl⟩
        exact (hvc _ hxin).2 ((hends u e).2.symm)
    · rintro rfl x hx
      obtain ⟨k, hk, ha, hb, rfl⟩ := hx
      exact ⟨hneP (s - 1) k hbs1 hk (by omega),
        path_not_adj_of_gap hP hbs1 hk (by omega) (by omega)⟩
  have hYuniq : ∀ u ∈ Q, (VertexComplete Gᶜ u Y ↔ u = (P[s]'hbs)) := by
    intro u hu
    constructor
    · intro hvc
      rcases hQmem u hu with e | e | e
      · exfalso
        subst e
        have hyin : (P[s - 2]'hbsm) ∈ Y := ⟨s - 2, hbsm, Nat.zero_le _, le_refl _, rfl⟩
        exact (hvc _ hyin).2 ((hadjP (s - 1) (s - 2) hbs1 hbsm).mpr (Or.inr (by omega)))
      · exact e
      · exfalso
        have hyin : (P[0]'hb0) ∈ Y := ⟨0, hb0, Nat.zero_le _, by omega, rfl⟩
        exact (hvc _ hyin).2 ((hends u e).1.symm)
    · rintro rfl y hy
      obtain ⟨k, hk, ha, hb, rfl⟩ := hy
      exact ⟨hneP s k hbs hk (by omega), path_not_adj_of_gap hP hbs hk (by omega) (by omega)⟩
  have hlen := length_two_and_antipaths_of_even_path Gᶜ
    (inF5_compl.mpr hG.1) X Y hXY hXa hYa hcompl
    Q (P[s - 1]'hbs1) (P[s]'hbs) hQ.1 hEven hpos hQ.2.1 hQ.2.2 hXuniq hYuniq
  have hlen2 : pathLength Q = 2 := hlen.1
  rw [pathLength, hQlen] at hlen2
  omega

/-- Let `G` be in `F₆`, let `p₁-⋯-pₘ` be a path, and let `Q` be an antipath from `p_s` to `p_{s+1}`
with `n + 2` vertices, where `2 ≤ s ≤ m - 2` and `n ≥ 2`. If every internal vertex of `Q` is
adjacent to `p₁` and to `pₘ`, then `n` is even and `m = 4`. This is statement 15.4 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem even_and_eq_four_of_antipath_across_path [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (P : List V) (m : ℕ) (hP : IsPathList G P) (hPlen : P.length = m)
    (s : ℕ) (hs1 : 2 ≤ s) (hs2 : s ≤ m - 2)
    (Q : List V) (n : ℕ) (hQlen : Q.length = n + 2) (hn : 2 ≤ n)
    (hQ : IsAntipathFrom G Q P[s - 1] P[s])
    (hends : ∀ q ∈ interior Q, G.Adj P[0] q ∧ G.Adj P[m - 1] q) :
    Even n ∧ m = 4 := by
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  rcases Nat.even_or_odd n with hnE | hnO
  · exact ⟨hnE, eq_four_of_antipath_across_path_even hBerge hP hPlen hs1 hs2 hQlen hn hnE hQ hends⟩
  · exact (not_odd_of_antipath_across_path hG hP hPlen hs1 hs2 hQlen hn hnO hQ hends).elim

end PaperLib.PerfectGraph
