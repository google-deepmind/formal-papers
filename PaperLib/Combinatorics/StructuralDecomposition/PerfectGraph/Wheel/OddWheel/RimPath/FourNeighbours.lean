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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.Arcs
import Mathlib.Tactic.TypeStar

/-!
# When `v` has no far neighbour

Let `(C, Y)` be a wheel and `v` a vertex off `C ∪ Y` that is not `Y`-complete. This part of the
development proves that if a path `P` of `C` has ends adjacent to `v` of opposite wheel parity, then
`v` has a neighbour inside `P` or `P` is a single edge. Let the path run from `D 0` to `D L`, and
let `D s, D (s + 1)` be its only `Y'`-complete vertices. This file treats the case where `v` has no
neighbour among `D (L + 2), …, D (n - 2)`. It shows that `v` has exactly the four rim neighbours `D
0, D L, D (L + 1), D (n - 1)`, and that the `Y'`-complete rim vertices are exactly `D s, D (s + 1),
D c, D (c + 1)` for some odd `c`.

## Main results

* `exists_layout_of_no_far_neighbour`: the rim layout

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ## Two small helpers -/

/-- If no two vertices of `q` form a `Z`-complete edge, then the set of `Z`-complete edges with both
ends on `q` is empty. -/
theorem yEdges_empty {G : SimpleGraph V} {Z : Set V} {q : List V}
    (h : ∀ u ∈ q, ∀ w ∈ q, ¬ EdgeComplete G Z u w) :
    {e : Sym2 V | ∃ u ∈ q, ∃ w ∈ q, e = s(u, w) ∧ EdgeComplete G Z u w}.ncard = 0 := by
  have hset : {e : Sym2 V | ∃ u ∈ q, ∃ w ∈ q, e = s(u, w) ∧ EdgeComplete G Z u w} = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, w, hw, -, hE⟩
    exact h u hu w hw hE
  rw [hset, Set.ncard_empty]

/-- An arc of the rim whose only neighbours of `v` are its two ends closes through `v` into a hole,
which must have even length in a Berge graph. -/
private theorem no_odd_hole {G : SimpleGraph V} {C : List V} {D : ℕ → V} {v : V} {k n b : ℕ}
    (hBerge : IsBerge G) (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n) (hvC : v ∉ C)
    (hb : b + 2 ≤ n) (hb2 : 2 ≤ b)
    (hv : ∀ t, t ≤ b → (G.Adj v (D t) ↔ (t = 0 ∨ t = b))) :
    Even (b + 2) := by
  have harc : IsPathFrom G (rimArc C k 0 b) (D 0) (D b) :=
    rimArc_isPathFrom_of_le hC hn hD hnn (Nat.zero_le b) (by omega)
  have hmem : ∀ z : V, z ∈ rimArc C k 0 b ↔ ∃ t, 0 ≤ t ∧ t ≤ b ∧ z = D t :=
    fun z => mem_rimArc_iff hn hD hnn (Nat.zero_le b) (show b - 0 + 1 ≤ n by omega)
  have hlenarc : (rimArc C k 0 b).length = b + 1 := by
    have := rimArc_length C k 0 b (show b - 0 + 1 ≤ C.length by omega); omega
  have hhole : IsHoleList G (rimArc C k 0 b ++ [v]) := by
    refine glue_hole harc
      (⟨isPathList_singleton G v, rfl, rfl⟩ : IsPathFrom G [v] v v) ?_ ?_
      (by have hv1 : ([v] : List V).length = 1 := rfl; omega)
    · intro z hz
      obtain ⟨t, -, -, rfl⟩ := (hmem _).mp hz
      simp only [List.mem_singleton]
      intro hcon
      exact hvC (by rw [← hcon]; exact rim_mem hn hD t)
    · intro z hz w hw
      obtain ⟨t, h1, h2, rfl⟩ := (hmem _).mp hz
      rw [List.mem_singleton] at hw
      subst hw
      rw [SimpleGraph.adj_comm, hv t h2]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact Or.inr (rim_inj hC hn hD hnn (by omega) (by omega) h)
        · exact Or.inl (rim_inj hC hn hD hnn (by omega) (by omega) h)
  have hlen2 : (rimArc C k 0 b ++ [v]).length = b + 2 := by
    rw [List.length_append, hlenarc]; rfl
  have := hBerge.even_of_isHoleList hhole
  rw [holeLength, hlen2] at this
  exact this

/-- Gluing two rim arcs through `v` gives a path off `Y'` with no `Y'`-complete edge when its only
`Y'`-complete vertices are its nonadjacent endpoints. -/
private theorem glued_arcs_off_hub_no_edge {G : SimpleGraph V} {C : List V} {Y' : Set V} {v : V}
    {D : ℕ → V} {k n a₁ b₁ a₂ b₂ e₁ e₂ : ℕ} {A B : List V} {f₁ f₂ : V}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C) (hvY' : v ∉ Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hA : IsPathFrom G A f₁ (D e₁))
    (hAmem : ∀ z, z ∈ A ↔ ∃ t, a₁ ≤ t ∧ t ≤ b₁ ∧ z = D t)
    (hB : IsPathFrom G B (D e₂) f₂)
    (hBmem : ∀ z, z ∈ B ↔ ∃ t, a₂ ≤ t ∧ t ≤ b₂ ∧ z = D t)
    (hsep : b₁ + 1 < a₂) (ha₂ : a₂ ≤ b₂) (hb₂ : b₂ < n)
    (hwrap : ¬ (a₁ = 0 ∧ b₂ = n - 1))
    (he₁ : a₁ ≤ e₁ ∧ e₁ ≤ b₁) (he₂ : a₂ ≤ e₂ ∧ e₂ ≤ b₂)
    (hv₁ : ∀ t, a₁ ≤ t → t ≤ b₁ → (G.Adj v (D t) ↔ t = e₁))
    (hv₂ : ∀ t, a₂ ≤ t → t ≤ b₂ → (G.Adj v (D t) ↔ t = e₂))
    (hends : ¬ G.Adj f₁ f₂)
    (hcomp : ∀ z, ((∃ t, a₁ ≤ t ∧ t ≤ b₁ ∧ z = D t) ∨ z = v ∨ (∃ t, a₂ ≤ t ∧ t ≤ b₂ ∧ z = D t)) →
      VertexComplete G z Y' → z = f₁ ∨ z = f₂) :
    IsPathFrom G (A ++ (v :: B)) f₁ f₂ ∧
      (∀ z, z ∈ A ++ (v :: B) ↔
        ((∃ t, a₁ ≤ t ∧ t ≤ b₁ ∧ z = D t) ∨ z = v ∨ (∃ t, a₂ ≤ t ∧ t ≤ b₂ ∧ z = D t))) ∧
      (∀ w ∈ A ++ (v :: B), w ∉ Y') ∧
      (¬ ∃ u ∈ A ++ (v :: B), ∃ w ∈ A ++ (v :: B), EdgeComplete G Y' u w) := by
  have hP := glue_two_arcs hC hn hD hnn hvC hA hAmem hB hBmem hsep ha₂ hb₂ hwrap he₁ he₂ hv₁ hv₂
  have hPmem : ∀ z, z ∈ A ++ (v :: B) ↔
      ((∃ t, a₁ ≤ t ∧ t ≤ b₁ ∧ z = D t) ∨ z = v ∨ (∃ t, a₂ ≤ t ∧ t ≤ b₂ ∧ z = D t)) := by
    intro z
    rw [List.mem_append, List.mem_cons, hAmem z]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ((hBmem z).mp h))
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ((hBmem z).mpr h))
  refine ⟨hP, hPmem, ?_, ?_⟩
  · intro w hw
    rcases (hPmem w).mp hw with ⟨t, -, -, rfl⟩ | rfl | ⟨t, -, -, rfl⟩
    · exact hCY' _ (rim_mem hn hD t)
    · exact hvY'
    · exact hCY' _ (rim_mem hn hD t)
  · rintro ⟨u, hu, w, hw, hE⟩
    rcases hcomp u ((hPmem u).mp hu) hE.2.1 with rfl | rfl <;>
      rcases hcomp w ((hPmem w).mp hw) hE.2.2 with rfl | rfl
    · exact G.irrefl hE.1
    · exact hends hE.1
    · exact hends hE.1.symm
    · exact G.irrefl hE.1

/-! ## First `Y'`-complete vertex past the arc -/

/-- Choose the first `Y'`-complete rim vertex `D c` strictly after `D L`. -/
private theorem exists_c {G : SimpleGraph V} {Y' : Set V} {D : ℕ → V} {n L s : ℕ}
    (hsL : s + 1 < L)
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1))
    (hfar : ∃ q, L + 2 ≤ q ∧ q ≤ n - 2 ∧ VertexComplete G (D q) Y') :
    ∃ c, L + 1 ≤ c ∧ c ≤ n - 2 ∧ VertexComplete G (D c) Y' ∧
      (∀ t, t < c → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1)) := by
  obtain ⟨q, hq1, hq2, hq3⟩ := hfar
  obtain ⟨c, ⟨hc1, hc2, hc3⟩, hmin⟩ :=
    exists_min_nat
      (fun t : ℕ => L ≤ t ∧ t ≤ n - 2 ∧ VertexComplete G (D t) Y') id
      ⟨q, by omega, hq2, hq3⟩
  refine ⟨c, ?_, hc2, hc3, ?_⟩
  · rcases Nat.eq_or_lt_of_le hc1 with h | h
    · exact absurd (honly L le_rfl (by rw [h]; exact hc3)) (by omega)
    · omega
  · intro t ht hct
    by_cases htL : t ≤ L
    · exact honly t htL hct
    · exfalso
      have := hmin t ⟨by omega, by omega, hct⟩
      simp only [id] at this
      omega

/-! ## Parity of `c` -/

/-- The first `Y'`-complete rim vertex `D c` past the arc sits at an odd index. -/
private theorem c_odd [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y' : Set V} {D : ℕ → V} {k n L s c : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hY'anti : AnticonnectedSet G Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hseven : Even s) (hsL : s + 1 < L)
    (hcs : VertexComplete G (D s) Y') (hcs1 : VertexComplete G (D (s + 1)) Y')
    (hcL : L + 1 ≤ c) (hcn : c ≤ n - 2) (hcc : VertexComplete G (D c) Y')
    (hlow : ∀ t, t < c → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1)) :
    ¬ Even c := by
  classical
  have := Fintype.ofFinite V
  have hn2 : 4 ≤ n := by have := hC.1; omega
  have hq : IsPathFrom G (rimArc C k (s + 1) c) (D (s + 1)) (D c) :=
    rimArc_isPathFrom_of_le hC hn hD hnn (by omega) (by omega)
  have hqmem : ∀ z : V, z ∈ rimArc C k (s + 1) c ↔ ∃ t, s + 1 ≤ t ∧ t ≤ c ∧ z = D t :=
    fun z => mem_rimArc_iff hn hD hnn (by omega) (by omega)
  have hqcomp : ∀ t, s + 1 ≤ t → t ≤ c → VertexComplete G (D t) Y' → (t = s + 1 ∨ t = c) := by
    intro t h1 h2 hct
    rcases Nat.eq_or_lt_of_le h2 with h | h
    · exact Or.inr h
    · rcases hlow t h hct with h' | h' <;> omega
  have hnoedge : ∀ u ∈ rimArc C k (s + 1) c, ∀ w ∈ rimArc C k (s + 1) c, ¬ EdgeComplete G Y' u
      w := by
    intro u hu w hw hE
    obtain ⟨t₁, ht₁a, ht₁b, rfl⟩ := (hqmem u).mp hu
    obtain ⟨t₂, ht₂a, ht₂b, rfl⟩ := (hqmem w).mp hw
    have e₁ := hqcomp t₁ ht₁a ht₁b hE.2.1
    have e₂ := hqcomp t₂ ht₂a ht₂b hE.2.2
    have hadj := (rim_adj hC hn hD hnn (show t₁ < n by omega) (show t₂ < n by omega)).mp hE.1
    omega
  have hpre : ∃ m : ℕ, rimArc C k (s + 1) c <+: C.rotate m :=
    ⟨k + (s + 1), List.take_prefix _ _⟩
  rcases (completeEdge_parity G hBerge Y' hY'anti C
      hCY').1
      (rimArc C k (s + 1) c) (D (s + 1)) (D c) (Or.inr ⟨hC, hpre⟩) hq hcs1 hcc with hpar | hall
  · have hz : {e : Sym2 V | ∃ u ∈ rimArc C k (s + 1) c, ∃ w ∈ rimArc C k (s + 1) c,
        e = s(u, w) ∧ EdgeComplete G Y' u w}.ncard = 0 := yEdges_empty hnoedge
    have hlen : pathLength (rimArc C k (s + 1) c) = c - (s + 1) := by
      rw [pathLength.eq_1, rimArc_length C k (s + 1) c (by omega)]
      omega
    rw [hz, hlen] at hpar
    have hs2 : s % 2 = 0 := Nat.even_iff.mp hseven
    rw [Nat.even_iff]
    omega
  · exfalso
    rcases hall (D s) (rim_mem hn hD s) hcs with h | h
    · exact absurd (rim_inj hC hn hD hnn (show s < n by omega) (show s + 1 < n by omega) h)
        (by omega)
    · exact absurd (rim_inj hC hn hD hnn (show s < n by omega) (show c < n by omega) h) (by omega)

/-! ## Adjacency of `v` to `D (L + 1)` -/

/-- When `v` has no far rim neighbour, it must be adjacent to `D (L + 1)`. -/
private theorem adj_v_succ [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L s c : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hneven : Even n) (hvC : v ∉ C)
    (hL1 : 2 ≤ L) (hLeven : Even L) (hn4 : L + 4 ≤ n)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hY'anti : AnticonnectedSet G Y') (hvZ : ¬ VertexComplete G v Y') (hvY' : v ∉ Y')
    (hCY' : ∀ w ∈ C, w ∉ Y')
    (hseven : Even s) (hsL : s + 1 < L)
    (hcs : VertexComplete G (D s) Y')
    (hcL : L + 1 ≤ c) (hcn : c ≤ n - 2) (hcc : VertexComplete G (D c) Y') (hcodd : ¬ Even c)
    (hlow : ∀ t, t < c → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1))
    (hfar : ∃ q, L + 2 ≤ q ∧ q ≤ n - 2 ∧ VertexComplete G (D q) Y')
    (hno : ∀ t, L + 2 ≤ t → t ≤ n - 2 → ¬ G.Adj v (D t)) :
    G.Adj v (D (L + 1)) := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have hs2 : s % 2 = 0 := Nat.even_iff.mp hseven
  have hL2' : L % 2 = 0 := Nat.even_iff.mp hLeven
  have hn2' : n % 2 = 0 := Nat.even_iff.mp hneven
  have hc2 : c % 2 = 1 := by rw [Nat.even_iff] at hcodd; omega
  by_contra hcon
  have hlast : ¬ G.Adj v (D (n - 1)) := by
    intro hh
    have hD₂ : ∀ t : ℕ, C[(k + L + t) % C.length]? = some ((fun t => D (L + t)) t) := fun t => by
      rw [show k + L + t = k + (L + t) from by omega]; exact hD (L + t)
    have hev := no_odd_hole (D := fun t => D (L + t)) (b := n - 1 - L) hBerge hC hn hD₂ hnn hvC
      (by omega) (by omega) ?_
    · rw [Nat.even_iff] at hev; omega
    · intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · simpa using (hvD L le_rfl).mpr (Or.inr rfl)
      · rcases eq_or_lt_of_le ht with rfl | hlt
        · rw [show L + (n - 1 - L) = n - 1 from by omega]; exact iff_of_true hh (Or.inr rfl)
        · refine iff_of_false ?_ (by omega)
          rcases (show t = 1 ∨ 2 ≤ t by omega) with rfl | ht2
          · exact hcon
          · exact hno (L + t) (by omega) (by omega)
  have hvonly : ∀ t, t < n → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)) := by
    intro t ht
    by_cases htL : t ≤ L
    · exact hvD t htL
    · refine iff_of_false ?_ (by omega)
      rcases (show t = L + 1 ∨ (L + 2 ≤ t ∧ t ≤ n - 2) ∨ t = n - 1 by omega) with h | h | h
      · rw [h]; exact hcon
      · exact hno t h.1 h.2
      · rw [h]; exact hlast
  obtain ⟨hP, hPmem, hPY', hPnoedge⟩ :=
    glued_arcs_off_hub_no_edge (a₁ := 0) (b₁ := s) (a₂ := L) (b₂ := c) (e₁ := 0) (e₂ := L)
      hC hn hD hnn hvC hvY' hCY'
      (rimArc_reverse_isPathFrom hC hn hD hnn (Nat.zero_le s) (by omega))
      (fun z => mem_rimArc_reverse_iff hn hD hnn (Nat.zero_le s) (by omega))
      (rimArc_isPathFrom_of_le hC hn hD hnn (by omega) (by omega))
      (fun z => mem_rimArc_iff hn hD hnn (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun t _ h2 => by
        rw [hvD t (by omega)]; exact ⟨fun h => h.resolve_right (by omega), fun h => Or.inl h⟩)
      (fun t h1 h2 => by
        rw [hvonly t (by omega)]; exact ⟨fun h => h.resolve_left (by omega), fun h => Or.inr h⟩)
      (fun hadj => by
        have := (rim_adj hC hn hD hnn (show s < n by omega) (show c < n by omega)).mp hadj; omega)
      (by
        rintro z (⟨t, -, ht, rfl⟩ | rfl | ⟨t, ht, ht2, rfl⟩) hcz
        · rcases hlow t (by omega) hcz with h | h
          · exact Or.inl (by rw [h])
          · omega
        · exact absurd hcz hvZ
        · rcases Nat.eq_or_lt_of_le ht2 with h | h
          · exact Or.inr (by rw [h])
          · rcases hlow t h hcz with h' | h' <;> omega)
  have hPlen : ((rimArc C k 0 s).reverse ++ (v :: rimArc C k L c)).length = s + (c - L) + 3 := by
    rw [List.length_append, List.length_reverse, rimArc_length C k 0 s (by omega),
      List.length_cons, rimArc_length C k L c (by omega)]
    omega
  have hPodd : Odd (pathLength ((rimArc C k 0 s).reverse ++ (v :: rimArc C k L c))) := by
    rw [pathLength.eq_1, hPlen, Nat.odd_iff]; omega
  have hshort := complete_edge_or_short_of_odd_path G hG.1 _ (D s) (D c) hP hPodd Y'
    (fun y hy hmem => hPY' y hmem hy) hY'anti hcs hcc
  have hlen3 : pathLength ((rimArc C k 0 s).reverse ++ (v :: rimArc C k L c)) = 3 :=
    (hshort.resolve_left hPnoedge).1
  rw [pathLength.eq_1, hPlen] at hlen3
  have hs0 : s = 0 := by omega
  have hcL1 : c = L + 1 := by omega
  obtain ⟨q, hq1, hq2, hq3⟩ := hfar
  obtain ⟨z, hzint, hzadj⟩ :=
    exists_interior_adj_of_vertexComplete G hBerge Y' hY'anti _ (D s) (D c) hP hPY' hPodd
      hcs hcc hPnoedge (D q) hq3
  rw [mem_interior_iff_of_pathFrom hP] at hzint
  obtain ⟨hzm, hz1, hz2⟩ := hzint
  rcases (hPmem z).mp hzm with ⟨t, -, ht, rfl⟩ | rfl | ⟨t, ht, ht2, rfl⟩
  · exact hz1 (by rw [show t = s from by omega])
  · exact hno q hq1 hq2 hzadj.symm
  · have := (rim_adj hC hn hD hnn (show q < n by omega) (show t < n by omega)).mp hzadj
    have : t = L := by
      rcases (show t = L ∨ t = L + 1 from by omega) with h | h
      · exact h
      · exact absurd (by rw [h, ← hcL1] : D t = D c) hz2
    omega

/-! ## Adjacency of `v` to `D (n - 1)` -/

/-- When `v` is adjacent to `D (L + 1)` and has no far rim neighbour, it is also adjacent to
`D (n - 1)`. -/
private theorem adj_v_last {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {v : V} {D : ℕ → V} {k n L : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hneven : Even n) (hvC : v ∉ C)
    (hL1 : 2 ≤ L) (hLeven : Even L) (hn4 : L + 4 ≤ n)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hvL1 : G.Adj v (D (L + 1)))
    (hno : ∀ t, L + 2 ≤ t → t ≤ n - 2 → ¬ G.Adj v (D t)) :
    G.Adj v (D (n - 1)) := by
  have hL2' : L % 2 = 0 := Nat.even_iff.mp hLeven
  have hn2' : n % 2 = 0 := Nat.even_iff.mp hneven
  by_contra hcon
  have hDn : D n = D 0 := rim_congr hD (by rw [hnn]; simp)
  have hD₂ : ∀ t : ℕ, C[(k + (L + 1) + t) % C.length]? = some ((fun t => D (L + 1 + t)) t) := by
    intro t
    have h := hD (L + 1 + t)
    rw [show k + (L + 1) + t = k + (L + 1 + t) from by omega]
    exact h
  have hev := no_odd_hole (D := fun t => D (L + 1 + t)) (b := n - L - 1) hBerge hC hn hD₂ hnn hvC
    (by omega) (by omega) ?_
  · rw [Nat.even_iff] at hev; omega
  · intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact iff_of_true (by simpa using hvL1) (Or.inl rfl)
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · rw [show L + 1 + (n - L - 1) = n from by omega, hDn]
        exact iff_of_true ((hvD 0 (by omega)).mpr (Or.inl rfl)) (Or.inr rfl)
      · refine iff_of_false ?_ (by omega)
        rcases (show L + 1 + t ≤ n - 2 ∨ L + 1 + t = n - 1 from by omega) with h | h
        · exact hno (L + 1 + t) (by omega) h
        · rw [h]; exact hcon

/-! ## Upper bound on the last `Y'`-complete vertex -/

/-- The last `Y'`-complete rim vertex `D d` cannot be `D (n - 1)`. -/
private theorem d_le [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L s c d : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hvC : v ∉ C)
    (hL1 : 2 ≤ L) (hLeven : Even L) (hn4 : L + 4 ≤ n)
    (hvfull : ∀ t, t < n → (G.Adj v (D t) ↔ (t = 0 ∨ t = L ∨ t = L + 1 ∨ t = n - 1)))
    (hY'anti : AnticonnectedSet G Y') (hvZ : ¬ VertexComplete G v Y') (hvY' : v ∉ Y')
    (hCY' : ∀ w ∈ C, w ∉ Y')
    (hseven : Even s) (hsL : s + 1 < L)
    (hcs1 : VertexComplete G (D (s + 1)) Y')
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1))
    (hdc : L + 2 ≤ d) (hdn : d ≤ n - 1) (hcd : VertexComplete G (D d) Y')
    (hq1 : L + 2 ≤ c) (hq2 : c ≤ n - 2) (hq3 : VertexComplete G (D c) Y')
    (hno : ∀ t, L + 2 ≤ t → t ≤ n - 2 → ¬ G.Adj v (D t)) :
    d ≤ n - 2 := by
  classical
  have := Fintype.ofFinite V
  have hs2 : s % 2 = 0 := Nat.even_iff.mp hseven
  have hL2' : L % 2 = 0 := Nat.even_iff.mp hLeven
  by_contra hcon
  have hdeq : d = n - 1 := by omega
  subst hdeq
  obtain ⟨hP, hPmem, hPY', hPnoedge⟩ :=
    glued_arcs_off_hub_no_edge (a₁ := s + 1) (b₁ := L) (a₂ := n - 1) (b₂ := n - 1)
      (e₁ := L) (e₂ := n - 1) hC hn hD hnn hvC hvY' hCY'
      (rimArc_isPathFrom_of_le hC hn hD hnn (by omega) (by omega))
      (fun z => mem_rimArc_iff hn hD hnn (by omega) (by omega))
      (rimArc_isPathFrom_of_le hC hn hD hnn (le_refl _) (by omega))
      (fun z => mem_rimArc_iff hn hD hnn (le_refl _) (by omega))
      (by omega) (le_refl _) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨le_refl _, le_refl _⟩
      (fun t h1 h2 => by
        rw [hvfull t (by omega)]
        exact ⟨by rintro (h | h | h | h) <;> omega, fun h => Or.inr (Or.inl h)⟩)
      (fun t h1 h2 => by
        rw [hvfull t (by omega)]
        exact ⟨by rintro (h | h | h | h) <;> omega, fun h => Or.inr (Or.inr (Or.inr h))⟩)
      (fun hadj => by
        have := (rim_adj hC hn hD hnn (show s + 1 < n by omega) (show n - 1 < n by omega)).mp hadj
        omega)
      (by
        rintro z (⟨t, ht, ht2, rfl⟩ | rfl | ⟨t, ht, ht2, rfl⟩) hcz
        · rcases honly t ht2 hcz with h | h
          · omega
          · exact Or.inl (by rw [h])
        · exact absurd hcz hvZ
        · exact Or.inr (by rw [show t = n - 1 from by omega]))
  have hPlen : (rimArc C k (s + 1) L ++ (v :: rimArc C k (n - 1) (n - 1))).length = L - s + 2 := by
    rw [List.length_append, rimArc_length C k (s + 1) L (by omega), List.length_cons,
      rimArc_length C k (n - 1) (n - 1) (by omega)]
    omega
  have hPodd : Odd (pathLength (rimArc C k (s + 1) L ++ (v :: rimArc C k (n - 1) (n - 1)))) := by
    rw [pathLength.eq_1, hPlen, Nat.odd_iff]; omega
  obtain ⟨z, hzint, hzadj⟩ :=
    exists_interior_adj_of_vertexComplete G hBerge Y' hY'anti _ (D (s + 1)) (D (n - 1)) hP hPY'
      hPodd hcs1 hcd hPnoedge (D c) hq3
  rw [mem_interior_iff_of_pathFrom hP] at hzint
  obtain ⟨hzm, hz1, hz2⟩ := hzint
  rcases (hPmem z).mp hzm with ⟨t, ht, ht2, rfl⟩ | rfl | ⟨t, ht, ht2, rfl⟩
  · have htne : t ≠ s + 1 := fun h => hz1 (by rw [h])
    have := (rim_adj hC hn hD hnn (show c < n by omega) (show t < n by omega)).mp hzadj
    omega
  · exact hno c hq1 hq2 hzadj.symm
  · exact hz2 (by rw [show t = n - 1 from by omega])

/-! ## Parity of the last `Y'`-complete vertex -/

/-- The last `Y'`-complete rim vertex `D d` sits at an even index. -/
private theorem d_even [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y' : Set V} {D : ℕ → V} {k n L s d : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hneven : Even n)
    (hY'anti : AnticonnectedSet G Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hseven : Even s) (hsL : s + 1 < L) (hL1 : 2 ≤ L) (hn4 : L + 4 ≤ n)
    (hcs : VertexComplete G (D s) Y') (hcs1 : VertexComplete G (D (s + 1)) Y')
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1))
    (hdc : L + 2 ≤ d) (hdn : d ≤ n - 2) (hcd : VertexComplete G (D d) Y')
    (hhigh : ∀ t, d < t → t ≤ n - 1 → ¬ VertexComplete G (D t) Y') :
    Even d := by
  classical
  have := Fintype.ofFinite V
  have hs2 : s % 2 = 0 := Nat.even_iff.mp hseven
  have hn2' : n % 2 = 0 := Nat.even_iff.mp hneven
  have hD₃ : ∀ t : ℕ, C[(k + d + t) % C.length]? = some ((fun t => D (d + t)) t) := by
    intro t
    have h := hD (d + t)
    rw [show k + d + t = k + (d + t) from by omega]
    exact h
  have hP : IsPathFrom G (rimArc C (k + d) 0 (n - d + s)) (D d) (D (d + (n - d + s))) :=
    rimArc_isPathFrom_of_le hC hn hD₃ hnn (Nat.zero_le _) (by omega)
  have hDend : D (d + (n - d + s)) = D s := by
    rw [show d + (n - d + s) = n + s from by omega]
    exact rim_congr hD (by rw [hnn]; exact Nat.add_mod_left n s)
  rw [hDend] at hP
  have hmem : ∀ z : V, z ∈ rimArc C (k + d) 0 (n - d + s) ↔
      ∃ t, 0 ≤ t ∧ t ≤ n - d + s ∧ z = D (d + t) :=
    fun z => mem_rimArc_iff hn hD₃ hnn (Nat.zero_le _) (by omega)
  have hcomp : ∀ t, t ≤ n - d + s → VertexComplete G (D (d + t)) Y' →
      (t = 0 ∨ t = n - d + s) := by
    intro t ht hct
    by_cases hcase : d + t ≤ n - 1
    · rcases Nat.eq_zero_or_pos t with rfl | hpos
      · exact Or.inl rfl
      · exact absurd hct (hhigh (d + t) (by omega) hcase)
    · have hlt : d + t - n ≤ s := by omega
      have hmod : (d + t) % C.length = (d + t - n) % C.length := by
        rw [hnn]
        conv_lhs => rw [show d + t = (d + t - n) + n from by omega]
        exact Nat.add_mod_right _ n
      have heq : D (d + t) = D (d + t - n) := rim_congr hD hmod
      rw [heq] at hct
      rcases honly (d + t - n) (by omega) hct with h | h <;> omega
  have hends : ¬ G.Adj (D d) (D s) := by
    intro hadj
    have := (rim_adj hC hn hD hnn (show d < n by omega) (show s < n by omega)).mp hadj
    omega
  have hnoedge : ∀ u ∈ rimArc C (k + d) 0 (n - d + s), ∀ w ∈ rimArc C (k + d) 0 (n - d + s),
      ¬ EdgeComplete G Y' u w := by
    intro u hu w hw hE
    obtain ⟨t₁, -, ht₁, rfl⟩ := (hmem u).mp hu
    obtain ⟨t₂, -, ht₂, rfl⟩ := (hmem w).mp hw
    have e₁ := hcomp t₁ ht₁ hE.2.1
    have e₂ := hcomp t₂ ht₂ hE.2.2
    have hd0 : D (d + 0) = D d := by norm_num
    rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl
    · exact G.irrefl hE.1
    · rw [hd0, hDend] at hE
      exact hends hE.1
    · rw [hd0, hDend] at hE
      exact hends hE.1.symm
    · exact G.irrefl hE.1
  have hpre : ∃ m : ℕ, rimArc C (k + d) 0 (n - d + s) <+: C.rotate m :=
    ⟨k + d + 0, List.take_prefix _ _⟩
  rcases (completeEdge_parity G hBerge Y' hY'anti C
      hCY').1
      (rimArc C (k + d) 0 (n - d + s)) (D d) (D s) (Or.inr ⟨hC, hpre⟩) hP hcd hcs with hpar | hall
  · have hz : {e : Sym2 V | ∃ u ∈ rimArc C (k + d) 0 (n - d + s),
        ∃ w ∈ rimArc C (k + d) 0 (n - d + s), e = s(u, w) ∧ EdgeComplete G Y' u w}.ncard = 0 :=
      yEdges_empty hnoedge
    have hlen : pathLength (rimArc C (k + d) 0 (n - d + s)) = n - d + s := by
      rw [pathLength.eq_1, rimArc_length C (k + d) 0 (n - d + s) (by omega)]
      omega
    rw [hz, hlen] at hpar
    rw [Nat.even_iff]
    omega
  · exfalso
    rcases hall (D (s + 1)) (rim_mem hn hD (s + 1)) hcs1 with h | h
    · exact absurd (rim_inj hC hn hD hnn (show s + 1 < n by omega) (show d < n by omega) h)
        (by omega)
    · exact absurd (rim_inj hC hn hD hnn (show s + 1 < n by omega) (show s < n by omega) h)
        (by omega)

/-! ## Consecutiveness of the last two `Y'`-complete vertices -/

/-- The last `Y'`-complete rim vertex `D d` immediately follows `D c`. -/
private theorem d_eq [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L s c d : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (hnn : C.length = n)
    (hneven : Even n) (hvC : v ∉ C)
    (hL1 : 2 ≤ L) (hLeven : Even L) (hn4 : L + 4 ≤ n)
    (hvfull : ∀ t, t < n → (G.Adj v (D t) ↔ (t = 0 ∨ t = L ∨ t = L + 1 ∨ t = n - 1)))
    (hY'anti : AnticonnectedSet G Y') (hvZ : ¬ VertexComplete G v Y') (hvY' : v ∉ Y')
    (hCY' : ∀ w ∈ C, w ∉ Y')
    (hseven : Even s) (hsL : s + 1 < L)
    (hcs1 : VertexComplete G (D (s + 1)) Y')
    (hcL : L + 1 ≤ c) (hcn : c ≤ n - 2) (hcc : VertexComplete G (D c) Y') (hcodd : ¬ Even c)
    (hlow : ∀ t, t < c → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1))
    (hdL : L + 2 ≤ d) (hdc : c ≤ d) (hdn : d ≤ n - 2) (hcd : VertexComplete G (D d) Y')
    (hdeven : Even d)
    (hhigh : ∀ t, d < t → t ≤ n - 1 → ¬ VertexComplete G (D t) Y') :
    d = c + 1 := by
  classical
  have := Fintype.ofFinite V
  have hs2 : s % 2 = 0 := Nat.even_iff.mp hseven
  have hL2' : L % 2 = 0 := Nat.even_iff.mp hLeven
  have hn2' : n % 2 = 0 := Nat.even_iff.mp hneven
  have hc2 : c % 2 = 1 := by rw [Nat.even_iff] at hcodd; omega
  have hd2 : d % 2 = 0 := Nat.even_iff.mp hdeven
  by_contra hcon
  have hgap : c + 2 ≤ d := by omega
  obtain ⟨hP, hPmem, hPY', hPnoedge⟩ :=
    glued_arcs_off_hub_no_edge (a₁ := L + 1) (b₁ := c) (a₂ := d) (b₂ := n - 1)
      (e₁ := L + 1) (e₂ := n - 1) hC hn hD hnn hvC hvY' hCY'
      (rimArc_reverse_isPathFrom hC hn hD hnn (by omega) (by omega))
      (fun z => mem_rimArc_reverse_iff hn hD hnn (by omega) (by omega))
      (rimArc_reverse_isPathFrom hC hn hD hnn (by omega) (by omega))
      (fun z => mem_rimArc_reverse_iff hn hD hnn (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun t h1 h2 => by
        rw [hvfull t (by omega)]
        exact ⟨by rintro (h | h | h | h) <;> omega, fun h => Or.inr (Or.inr (Or.inl h))⟩)
      (fun t h1 h2 => by
        rw [hvfull t (by omega)]
        exact ⟨by rintro (h | h | h | h) <;> omega, fun h => Or.inr (Or.inr (Or.inr h))⟩)
      (fun hadj => by
        have := (rim_adj hC hn hD hnn (show c < n by omega) (show d < n by omega)).mp hadj; omega)
      (by
        rintro z (⟨t, ht, ht2, rfl⟩ | rfl | ⟨t, ht, ht2, rfl⟩) hcz
        · rcases Nat.eq_or_lt_of_le ht2 with h | h
          · exact Or.inl (by rw [h])
          · rcases hlow t h hcz with h' | h' <;> omega
        · exact absurd hcz hvZ
        · rcases Nat.eq_or_lt_of_le ht with h | h
          · exact Or.inr (by rw [h])
          · exact absurd hcz (hhigh t h ht2))
  have hPlen : ((rimArc C k (L + 1) c).reverse ++ (v :: (rimArc C k d (n - 1)).reverse)).length
      = (c - L) + 1 + (n - d) := by
    rw [List.length_append, List.length_reverse, rimArc_length C k (L + 1) c (by omega),
      List.length_cons, List.length_reverse, rimArc_length C k d (n - 1) (by omega)]
    omega
  have hPodd : Odd (pathLength ((rimArc C k (L + 1) c).reverse ++
      (v :: (rimArc C k d (n - 1)).reverse))) := by
    rw [pathLength.eq_1, hPlen, Nat.odd_iff]; omega
  obtain ⟨z, hzint, hzadj⟩ :=
    exists_interior_adj_of_vertexComplete G hBerge Y' hY'anti _ (D c) (D d) hP hPY'
      hPodd hcc hcd hPnoedge (D (s + 1)) hcs1
  rw [mem_interior_iff_of_pathFrom hP] at hzint
  obtain ⟨hzm, hz1, hz2⟩ := hzint
  rcases (hPmem z).mp hzm with ⟨t, ht, ht2, rfl⟩ | rfl | ⟨t, ht, ht2, rfl⟩
  · have htne : t ≠ c := fun h => hz1 (by rw [h])
    have := (rim_adj hC hn hD hnn (show s + 1 < n by omega) (show t < n by omega)).mp hzadj
    omega
  · have := (hvfull (s + 1) (by omega)).mp hzadj.symm; omega
  · have htne : t ≠ d := fun h => hz2 (by rw [h])
    have := (rim_adj hC hn hD hnn (show s + 1 < n by omega) (show t < n by omega)).mp hzadj
    omega

/-! ## Output configuration -/

/-- Let `G` be in `F₆` with an even hole `C` of length `n`, read from position `k` by `D`. Let `v`
off `C` be adjacent to exactly `D 0` and `D L` among `D 0, …, D L`, with `L` even and `L + 4 ≤ n`.
Let `Y'` be anticonnected off `C ∪ {v}`, with `v` not `Y'`-complete, such that `D s` and `D (s + 1)`
are the only `Y'`-complete vertices on the arc, with `s` even, and some `D q` with `L + 2 ≤ q ≤ n -
2` is `Y'`-complete. If `v` has no neighbour `D t` with `L + 2 ≤ t ≤ n - 2`, then there is an odd
`c` with `L + 1 ≤ c` and `c + 1 ≤ n - 2` such that the rim neighbours of `v` are exactly `D 0, D L,
D (L + 1), D (n - 1)` and the `Y'`-complete rim vertices are exactly `D s, D (s + 1), D c, D (c +
1)`. -/
theorem exists_layout_of_no_far_neighbour [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y' : Set V} {v : V} {D : ℕ → V} {k n L s : ℕ}
    (hC : IsHoleList G C) (hn : 0 < C.length) (hnn : C.length = n) (hneven : Even n)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t))
    (hvC : v ∉ C)
    (hL1 : 2 ≤ L) (hLeven : Even L) (hn4 : L + 4 ≤ n)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hY'anti : AnticonnectedSet G Y') (hvY' : v ∉ Y')
    (hvZ : ¬ VertexComplete G v Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hseven : Even s) (hsL : s + 1 < L)
    (hcs : VertexComplete G (D s) Y') (hcs1 : VertexComplete G (D (s + 1)) Y')
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1))
    (hfar : ∃ q, L + 2 ≤ q ∧ q ≤ n - 2 ∧ VertexComplete G (D q) Y')
    (hno : ∀ t, L + 2 ≤ t → t ≤ n - 2 → ¬ G.Adj v (D t)) :
    ∃ c : ℕ, ¬ Even c ∧ L + 1 ≤ c ∧ c + 1 ≤ n - 2 ∧
      (∀ t, t < n → (G.Adj v (D t) ↔ (t = 0 ∨ t = L ∨ t = L + 1 ∨ t = n - 1))) ∧
      (∀ t, t < n → (VertexComplete G (D t) Y' ↔
        (t = s ∨ t = s + 1 ∨ t = c ∨ t = c + 1))) := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨c, hcL, hcn, hcc, hlow⟩ := exists_c hsL honly hfar
  have hcodd : ¬ Even c :=
    c_odd hBerge hC hn hD hnn hY'anti hCY' hseven hsL hcs hcs1 hcL hcn hcc hlow
  have hvL1 : G.Adj v (D (L + 1)) :=
    adj_v_succ hG hC hn hD hnn hneven hvC hL1 hLeven hn4 hvD hY'anti hvZ hvY' hCY' hseven hsL
      hcs hcL hcn hcc hcodd hlow hfar hno
  have hvn1 : G.Adj v (D (n - 1)) :=
    adj_v_last hBerge hC hn hD hnn hneven hvC hL1 hLeven hn4 hvD hvL1 hno
  have hvfull : ∀ t, t < n → (G.Adj v (D t) ↔ (t = 0 ∨ t = L ∨ t = L + 1 ∨ t = n - 1)) := by
    intro t ht
    constructor
    · intro hadj
      by_cases htL : t ≤ L
      · rcases (hvD t htL).mp hadj with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases (show t = L + 1 ∨ (L + 2 ≤ t ∧ t ≤ n - 2) ∨ t = n - 1 from by omega) with h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact absurd hadj (hno t h.1 h.2)
        · exact Or.inr (Or.inr (Or.inr h))
    · intro hcase
      rcases hcase with h | h | h | h
      · rw [h]; exact (hvD 0 (by omega)).mpr (Or.inl rfl)
      · rw [h]; exact (hvD L le_rfl).mpr (Or.inr rfl)
      · rw [h]; exact hvL1
      · rw [h]; exact hvn1
  obtain ⟨q, hq1, hq2, hq3⟩ := hfar
  have hcq : c ≤ q := by
    by_contra hh
    rcases hlow q (by omega) hq3 with h | h <;> omega
  obtain ⟨d, ⟨hd1, hd2, hd3⟩, hmax⟩ :=
    exists_max_nat
      (fun t : ℕ => c ≤ t ∧ t ≤ n - 1 ∧ VertexComplete G (D t) Y') id (n - 1)
      (fun a ha => ha.2.1) ⟨q, hcq, by omega, hq3⟩
  have hhigh : ∀ t, d < t → t ≤ n - 1 → ¬ VertexComplete G (D t) Y' := by
    intro t h1 h2 hct
    have := hmax t ⟨by omega, h2, hct⟩
    simp only [id] at this
    omega
  have hdq : q ≤ d := by
    have := hmax q ⟨hcq, by omega, hq3⟩
    simpa using this
  have hdL : L + 2 ≤ d := by omega
  have hdn : d ≤ n - 2 :=
    d_le (c := q) hBerge hC hn hD hnn hvC hL1 hLeven hn4 hvfull hY'anti hvZ hvY' hCY'
      hseven hsL hcs1 honly hdL hd2 hd3 hq1 hq2 hq3 hno
  have hdeven : Even d :=
    d_even hBerge hC hn hD hnn hneven hY'anti hCY' hseven hsL hL1 hn4 hcs hcs1 honly hdL hdn
      hd3 hhigh
  have hdeq : d = c + 1 :=
    d_eq hBerge hC hn hD hnn hneven hvC hL1 hLeven hn4 hvfull hY'anti hvZ hvY' hCY' hseven hsL
      hcs1 hcL hcn hcc hcodd hlow hdL hd1 hdn hd3 hdeven hhigh
  subst hdeq
  refine ⟨c, hcodd, hcL, by omega, hvfull, ?_⟩
  intro t ht
  constructor
  · intro hct
    by_cases h1 : t < c
    · rcases hlow t h1 hct with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (show t = c ∨ t = c + 1 ∨ c + 1 < t from by omega) with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd hct (hhigh t (by omega) (by omega))
  · intro hcase
    rcases hcase with h | h | h | h
    · rw [h]; exact hcs
    · rw [h]; exact hcs1
    · rw [h]; exact hcc
    · rw [h]; exact hd3

end PaperLib.PerfectGraph
