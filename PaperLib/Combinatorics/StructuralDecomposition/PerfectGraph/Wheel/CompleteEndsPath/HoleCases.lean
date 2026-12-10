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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleArc
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEndsPath.SixVertexHole
import Mathlib.Tactic.TypeStar

/-!
# Paths of a hole between complete vertices

Let `G` be in `F₆`, let `C` be a hole, and let `X` be an anticonnected set disjoint from `C`. Let
`P` be a path of length more than one along `C` whose ends are `X`-complete and whose internal
vertices are not. This file proves that `P` has even length, in two cases. If `C` has length four,
then `P` has length two. If `C` has length at least six and `P` were odd, the result on odd paths
with complete ends would force `P` to have length three and `C` to have length six. That last case
is excluded by the result on holes of length six in this folder.

## Main results

* `even_of_holeLength_four`: holes of length four
* `even_of_holeLength_ge_six`: holes of length at least six

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A path of length more than one along a hole of length four has length two, so its length is
even. -/
theorem even_of_holeLength_four (G : SimpleGraph V)
    (C : List V) (hC : IsHoleList G C) (h4 : holeLength C = 4)
    (P : List V) (hP : IsPathList G P)
    (hPC : ∃ k : ℕ, P <+: C.rotate k ∨ P.reverse <+: C.rotate k)
    (hPlen : 1 < pathLength P) :
    Even (pathLength P) := by
  obtain ⟨k, hk⟩ := hPC
  have hDhole : IsHoleList G (C.rotate k) :=
    isHoleList_rotate hC k
  have hDlen : (C.rotate k).length = 4 := by rw [List.length_rotate]; exact h4
  have hPl : pathLength P = P.length - 1 := rfl
  have hP3 : 3 ≤ P.length := by omega
  have main : ∀ R : List V, IsPathList G R → R <+: C.rotate k → R.length = P.length →
      P.length = 3 := by
    intro R hR hpre hlen
    have hle : R.length ≤ (C.rotate k).length := hpre.length_le
    by_contra hne
    have hR4 : R.length = 4 := by omega
    have hRD : R = C.rotate k := hpre.eq_of_length (by omega)
    subst hRD
    exact path_ends_not_adj hR (by omega)
      (hole_adj_wrap hDhole).symm
  have h3 : P.length = 3 := by
    rcases hk with hk | hk
    · exact main P hP hk rfl
    · exact main P.reverse (isPathList_reverse hP) hk
          (by simp)
  have h2 : pathLength P = 2 := by omega
  rw [h2]
  exact even_two

omit [DecidableEq V] [Fintype V] in
private theorem no_complete_edge_of_interior_not_complete {G : SimpleGraph V}
    {P : List V} {u v : V} {X : Set V} (hP : IsPathFrom G P u v)
    (hPlen : 1 < pathLength P)
    (hint : ∀ w ∈ interior P, ¬ VertexComplete G w X) :
    ¬ ∃ a ∈ P, ∃ b ∈ P, EdgeComplete G X a b := by
  classical
  rintro ⟨a, ha, b, hb, hab, hca, hcb⟩
  have hia : a ∉ interior P := fun h => hint a h hca
  have hib : b ∉ interior P := fun h => hint b h hcb
  have hea : a = u ∨ a = v := by
    by_contra hn
    push Not at hn
    exact hia ((mem_interior_iff_of_pathFrom hP).mpr
      ⟨ha, hn.1, hn.2⟩)
  have heb : b = u ∨ b = v := by
    by_contra hn
    push Not at hn
    exact hib ((mem_interior_iff_of_pathFrom hP).mpr
      ⟨hb, hn.1, hn.2⟩)
  have hlen : 3 ≤ P.length := by
    rw [pathLength.eq_1] at hPlen
    omega
  have h0 : P[0]'(by omega) = u :=
    getElem_zero_of_head? hP.2.1 (by omega)
  have hn : P[P.length - 1]'(by omega) = v :=
    getElem_last_of_getLast? hP.2.2 (by omega)
  have hends : ¬ G.Adj u v := by
    rw [← h0, ← hn]
    exact path_ends_not_adj hP.1 hlen
  rcases hea with rfl | rfl <;> rcases heb with rfl | rfl
  · exact G.irrefl hab
  · exact hends hab
  · exact hends hab.symm
  · exact G.irrefl hab

omit [DecidableEq V] [Fintype V] in
/-- On a hole `D = [p₀, p₁, p₂, p₃] ++ T` with at least two vertices in `T`, no vertex of `T` is
adjacent to `p₁` or `p₂`. -/
private theorem not_adj_internal_of_complementary_arc {G : SimpleGraph V}
    {D T : List V} {p₀ p₁ p₂ p₃ : V} (hD : IsHoleList G D)
    (hDshape : D = [p₀, p₁, p₂, p₃] ++ T) (hT2 : 2 ≤ T.length) :
    ∀ w ∈ T, ¬ G.Adj w p₁ ∧ ¬ G.Adj w p₂ := by
  have hDlen : D.length = T.length + 4 := by simp [hDshape]
  intro w hw
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  have hi : 4 + j < D.length := by omega
  have hget : D[4 + j]'hi = T[j]'hj := by
    have h4j : 4 + j < ([p₀, p₁, p₂, p₃] ++ T).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    calc
      D[4 + j]'hi = ([p₀, p₁, p₂, p₃] ++ T)[4 + j]'h4j := getElem_congr hDshape rfl hi
      _ = T[j]'hj := by
        rw [List.getElem_append_right (by simp)]
        congr 1
        simp only [List.length_cons, List.length_nil]
        omega
  have hnot : ∀ idx : ℕ, (hidx : idx < D.length) → (idx = 1 ∨ idx = 2) →
      ¬ G.Adj (T[j]'hj) (D[idx]'hidx) := by
    intro idx hidx h12 ha
    have hh := (hole_adj_iff hD hi hidx).mp (by rw [hget]; exact ha)
    by_cases he : 4 + j + 1 = D.length
    · rw [he, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hh
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hh
      omega
  have h1 : 1 < D.length := by omega
  have h2 : 2 < D.length := by omega
  have hp1get : D[1]'h1 = p₁ := (getElem_congr hDshape rfl h1).trans (by simp)
  have hp2get : D[2]'h2 = p₂ := (getElem_congr hDshape rfl h2).trans (by simp)
  exact ⟨by simpa [hp1get] using hnot 1 h1 (Or.inl rfl),
    by simpa [hp2get] using hnot 2 h2 (Or.inr rfl)⟩

omit [DecidableEq V] [Fintype V] in
/-- For an even-length hole `D = [p₀, p₁, p₂, p₃] ++ T` with at least two vertices in `T`, the
complementary arc `p₃ :: (T ++ [p₀])` is an odd-length path from `p₃` to `p₀` with interior `T`
contained in `D`. -/
private theorem complementary_arc_isPathFrom {G : SimpleGraph V}
    {D T : List V} {p₀ p₁ p₂ p₃ : V} (hD : IsHoleList G D)
    (hDshape : D = [p₀, p₁, p₂, p₃] ++ T) (hT2 : 2 ≤ T.length) (hDeven : Even D.length) :
    let R := p₃ :: (T ++ [p₀])
    IsPathFrom G R p₃ p₀ ∧ interior R = T ∧ Odd (pathLength R) ∧ ∀ x ∈ R, x ∈ D := by
  have hDlen : D.length = T.length + 4 := by simp [hDshape]
  have hRshape : (D.rotate 3).take (D.length - 2) = p₃ :: (T ++ [p₀]) := by
    have hlit :
        (([p₀, p₁, p₂, p₃] ++ T).rotate 3).take (([p₀, p₁, p₂, p₃] ++ T).length - 2) =
          p₃ :: (T ++ [p₀]) := by
      have hrot : ([p₀, p₁, p₂, p₃] ++ T).rotate 3 = p₃ :: (T ++ [p₀, p₁, p₂]) := by
        rw [List.rotate_eq_drop_append_take] <;> simp
      rw [hrot]
      have hlen : ([p₀, p₁, p₂, p₃] ++ T).length - 2 = T.length + 2 := by simp
      rw [hlen]
      simp [List.take_append]
    simpa only [hDshape] using hlit
  have hRlist : IsPathList G (p₃ :: (T ++ [p₀])) := by
    rw [← hRshape]
    apply hole_take_isPathList (isHoleList_rotate hD 3)
    · omega
    · rw [List.length_rotate]
      omega
  have hR : IsPathFrom G (p₃ :: (T ++ [p₀])) p₃ p₀ := by
    refine ⟨hRlist, by simp, ?_⟩
    rw [← List.cons_append]
    exact List.getLast?_concat
  have hRint : interior (p₃ :: (T ++ [p₀])) = T := by simp [interior]
  have hRodd : Odd (pathLength (p₃ :: (T ++ [p₀]))) := by
    have hlenR : pathLength (p₃ :: (T ++ [p₀])) = T.length + 1 := by
      rw [pathLength.eq_1]
      simp
    rw [hlenR]
    rcases hDeven with ⟨k, hk⟩
    exact ⟨k - 2, by omega⟩
  have hRsub : ∀ x ∈ p₃ :: (T ++ [p₀]), x ∈ D := by
    intro x hx
    rw [← hRshape] at hx
    exact List.mem_rotate.mp (List.mem_of_mem_take hx)
  exact ⟨hR, hRint, hRodd, hRsub⟩

omit [DecidableEq V] [Fintype V] in
/-- A six-vertex hole `[p₀, p₁, p₂, p₃, p₄, p₅]` in `F₆` with `p₀, p₃` complete to an anticonnected
set `X` off the hole cannot have an antipath through `X` connecting `p₁` and `p₂`. -/
private theorem false_of_six_hole_from_list [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {D : List V} {p₀ p₁ p₂ p₃ p₄ p₅ : V} (hD : IsHoleList G D)
    (hDshape : D = [p₀, p₁, p₂, p₃] ++ [p₄, p₅])
    {X : Set V} (hXD : ∀ x ∈ X, x ∉ D)
    (hp₀X : VertexComplete G p₀ X) (hp₃X : VertexComplete G p₃ X)
    {Q₁ : List V}
    (hQ₁ : IsAntipathFrom G Q₁ p₁ p₂) (hQ₁int : ∀ w ∈ interior Q₁, w ∈ X) :
    False := by
  have := Fintype.ofFinite V
  classical
  have hD6 : D.length = 6 := by simp [hDshape]
  let p : Fin 6 → V := fun i => D[i.val]'(by omega)
  have hp_inj : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hD.2.1).mp hij
  have hp_adj : ∀ i j, G.Adj (p i) (p j) ↔
      (j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6) := by
    intro i j
    simpa [p, hD6] using hD.2.2 i.val j.val (by omega) (by omega)
  have hpX : ∀ i, p i ∉ X := fun i hiX => hXD _ hiX (List.getElem_mem (by omega))
  have hp0 : p 0 = p₀ := by simp [p, hDshape]
  have hp1 : p 1 = p₁ := by simp [p, hDshape]
  have hp2 : p 2 = p₂ := by simp [p, hDshape]
  have hp3 : p 3 = p₃ := by simp [p, hDshape]
  have hp4 : p 4 = p₄ := by simp [p, hDshape]
  have hp5 : p 5 = p₅ := by simp [p, hDshape]
  exact false_of_six_hole_antipaths
    hG p hp_inj hp_adj X hpX
    (by simpa [hp0] using hp₀X) (by simpa [hp3] using hp₃X)
    ⟨Q₁, by simpa [hp1, hp2] using hQ₁, hQ₁int⟩

omit [DecidableEq V] [Fintype V] in
/-- The main argument after choosing the orientation of the hole for which `P`
is an initial segment. -/
private theorem even_of_prefix_ge_six [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (D : List V) (hD : IsHoleList G D) (h6 : 6 ≤ holeLength D)
    (X : Set V) (hXD : ∀ x ∈ X, x ∉ D) (hXanti : AnticonnectedSet G X)
    (P : List V) (u v : V) (hP : IsPathFrom G P u v) (hpre : P <+: D)
    (hPlen : 1 < pathLength P)
    (hu : VertexComplete G u X) (hv : VertexComplete G v X)
    (hint : ∀ w ∈ interior P, ¬ VertexComplete G w X) :
    Even (pathLength P) := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  by_contra hnotEven
  have hPodd : Odd (pathLength P) := Nat.not_even_iff_odd.mp hnotEven
  have hXP : X ⊆ {w : V | w ∈ P}ᶜ := fun x hxX hxP => hXD x hxX (hpre.subset hxP)
  have hnoedge : ¬ ∃ a ∈ P, ∃ b ∈ P, EdgeComplete G X a b :=
    no_complete_edge_of_interior_not_complete hP hPlen hint
  rcases complete_edge_or_short_of_odd_path
      G hG.1 P u v hP hPodd X hXP hXanti hu hv with
    hedge | ⟨hP3, c, d, hcd, Q₁, hQ₁, -, hQ₁int⟩
  · exact hnoedge hedge
  have hP4 : P.length = 4 := by
    rw [pathLength.eq_1] at hP3
    omega
  obtain ⟨p₀, p₁, p₂, p₃, hPeq⟩ := exists_eq_four_of_length_eq_four hP4
  have hPint : interior P = [p₁, p₂] := by rw [hPeq]; rfl
  have hcd' : p₁ = c ∧ p₂ = d := by
    have : ([p₁, p₂] : List V) = [c, d] := by rw [← hPint, hcd]
    simpa using this
  obtain ⟨rfl, rfl⟩ := hcd'
  have hu₀ : u = p₀ := by
    have hh := hP.2.1
    rw [hPeq] at hh
    simpa using hh.symm
  have hv₃ : v = p₃ := by
    have hh := hP.2.2
    rw [hPeq] at hh
    simpa using hh.symm
  have hp₀X : VertexComplete G p₀ X := by simpa [hu₀] using hu
  have hp₃X : VertexComplete G p₃ X := by simpa [hv₃] using hv
  obtain ⟨T, hPT⟩ := hpre
  have hDshape : D = [p₀, p₁, p₂, p₃] ++ T := by rw [← hPT, hPeq]
  have hDlen : D.length = T.length + 4 := by simp [hDshape]
  have h6len : 6 ≤ D.length := by simpa [holeLength] using h6
  have hT2 : 2 ≤ T.length := by omega
  have hDeven : Even D.length := by simpa [holeLength] using hBerge.even_of_isHoleList hD
  set R := p₃ :: (T ++ [p₀])
  obtain ⟨hR, hRint, hRodd, hRsub⟩ := complementary_arc_isPathFrom hD hDshape hT2 hDeven
  have hRX : X ⊆ {w : V | w ∈ R}ᶜ := fun x hxX hxR => hXD x hxX (hRsub x hxR)
  have hTnot := not_adj_internal_of_complementary_arc hD hDshape hT2
  have hPdisj : ∀ w ∈ P, w ∉ X := fun w hw hwX => hXP hwX hw
  have h22 := exists_interior_adj_of_vertexComplete
    G hBerge X hXanti P u v hP hPdisj hPodd hu hv hnoedge
  have hintR : ∀ w ∈ interior R, ¬ VertexComplete G w X := by
    intro w hw hcomplete
    have hwT : w ∈ T := hRint ▸ hw
    obtain ⟨z, hz, hwz⟩ := h22 w hcomplete
    rw [hPint] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact (hTnot w hwT).1 hwz
    · exact (hTnot w hwT).2 hwz
  have hRlen : 1 < pathLength R := by
    rw [pathLength.eq_1]
    simp only [R, List.length_cons, List.length_append, List.length_nil]
    omega
  have hRnoedge : ¬ ∃ a ∈ R, ∃ b ∈ R, EdgeComplete G X a b :=
    no_complete_edge_of_interior_not_complete hR hRlen hintR
  rcases complete_edge_or_short_of_odd_path
      G hG.1 R p₃ p₀ hR hRodd X hRX hXanti hp₃X hp₀X with
    hedge | ⟨hR3, c, d, hcd, Q₂, hQ₂, -, hQ₂int⟩
  · exact hRnoedge hedge
  have hTlen : T.length = 2 := by
    rw [pathLength.eq_1] at hR3
    simp only [R, List.length_cons, List.length_append, List.length_nil] at hR3
    omega
  obtain ⟨p₄, p₅, hTeq⟩ := length_eq_two hTlen
  have hcd' : p₄ = c ∧ p₅ = d := by
    have hh : ([p₄, p₅] : List V) = [c, d] := by rw [← hTeq, ← hRint, hcd]
    simpa using hh
  obtain ⟨rfl, rfl⟩ := hcd'
  exact false_of_six_hole_from_list hG hD (by rwa [hTeq] at hDshape) hXD hp₀X hp₃X
    hQ₁ hQ₁int

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₆`, let `C` be a hole of length at least six, and let `X` be anticonnected and
disjoint from `C`. If a path `P` from `u` to `v` along `C` has length more than one, `u` and `v` are
`X`-complete, and no internal vertex of `P` is `X`-complete, then `P` has even length. -/
theorem even_of_holeLength_ge_six [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (hC : IsHoleList G C) (h6 : 6 ≤ holeLength C)
    (X : Set V) (hXC : ∀ x ∈ X, x ∉ C) (hXanti : AnticonnectedSet G X)
    (P : List V) (u v : V) (hP : IsPathFrom G P u v)
    (hPC : ∃ k : ℕ, P <+: C.rotate k ∨ P.reverse <+: C.rotate k)
    (hPlen : 1 < pathLength P)
    (hu : VertexComplete G u X) (hv : VertexComplete G v X)
    (hint : ∀ w ∈ interior P, ¬ VertexComplete G w X) :
    Even (pathLength P) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨k, hpre | hpre⟩ := hPC
  · exact even_of_prefix_ge_six G hG (C.rotate k)
      (isHoleList_rotate hC k)
      (by simpa [holeLength] using h6)
      X (by
        intro x hxX hxC
        exact hXC x hxX (List.mem_rotate.mp hxC))
      hXanti P u v hP hpre hPlen hu hv hint
  · have hrev := even_of_prefix_ge_six G hG (C.rotate k)
      (isHoleList_rotate hC k)
      (by simpa [holeLength] using h6)
      X (by
        intro x hxX hxC
        exact hXC x hxX (List.mem_rotate.mp hxC))
      hXanti P.reverse v u
      (isPathFrom_reverse hP) hpre
      (by simpa [pathLength_reverse] using hPlen)
      hv hu (by
        intro w hw
        exact hint w (mem_interior_reverse.mp hw))
    simpa [pathLength_reverse] using hrev

end PaperLib.PerfectGraph
