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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.TypeStar

/-!
# An even antipath from the first vertex

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. If
`x_{t+1}` is adjacent to `u₁` but `u₁` is not `X_t`-complete, there is an antipath from `u₁` to
`x_{t+1}` through `X_t`. Adding `z` and `y` gives an even antipath of length at least four that
avoids `A_t`.

## Main results

* `exists_even_antipath_of_not_complete_first`: the even antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A vertex anticomplete to a connected set of size at least two does not belong to it. -/
private theorem notMem_of_connected_anticomplete_pair {V : Type*} {G : SimpleGraph V}
    {A : Set V} {a b v : V} (hAconn : ConnectedSet G A) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hvanti : VertexAnticomplete G v A) : v ∉ A := by
  intro hvA
  obtain ⟨c, hc, hcv⟩ : ∃ c ∈ A, c ≠ v := by
    by_cases hav : a = v
    · exact ⟨b, hb, fun hbv => hab (hav.trans hbv.symm)⟩
    · exact ⟨a, ha, hav⟩
  obtain ⟨P, hP, hPmem⟩ := exists_isPathFrom_of_connected hAconn hvA hc
  have hPpos : 0 < P.length := path_length_pos hP.1
  have hP2 : 2 ≤ P.length := by
    by_contra hlt
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (by omega : P.length = 1)
    exact hcv ((Option.some_injective _ hP.2.2).symm.trans (Option.some_injective _ hP.2.1))
  have hadj := path_adj_succ hP.1 (i := 0) (by omega)
  rw [getElem_zero_of_head? hP.2.1 hPpos] at hadj
  exact hvanti _ (hPmem _ (List.getElem_mem (show 1 < P.length by omega))) hadj

/-- Extending an antipath `L` from `u₁` to `q` with interior in `X` by `z` and `y` yields an
antipath `z :: (L ++ [y])` of length at least four. -/
private theorem extend_antipath_z_y {V : Type*} {G : SimpleGraph V}
    {L : List V} {A X : Set V} {z y u₁ q : V}
    (hL : IsPathFrom Gᶜ L u₁ q) (hLint : ∀ w ∈ interior L, w ∈ X)
    (hqu₁ : G.Adj q u₁) (hzy : G.Adj z y) (hyu₁ : G.Adj y u₁) (hzq : G.Adj z q)
    (hzu₁ : z ≠ u₁) (hzu₁n : ¬ G.Adj z u₁) (hyqne : y ≠ q)
    (hcon : VertexAnticomplete G y (A ∪ {q}))
    (hzXq : VertexComplete G z (X ∪ {q})) (hyX : VertexComplete G y X) :
    IsPathFrom Gᶜ (z :: (L ++ [y])) z y ∧ 4 ≤ pathLength (z :: (L ++ [y])) := by
  have hL3 : 3 ≤ L.length := by
    have hLpos : 0 < L.length := path_length_pos hL.1
    by_contra hlt
    by_cases hLone : L.length = 1
    · obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hLone
      have hdu : d = u₁ := Option.some.inj hL.2.1
      have hdq : d = q := Option.some.inj hL.2.2
      exact G.irrefl (hdu ▸ hdq ▸ hqu₁)
    · have hplen : pathLength L = 1 := by simp only [pathLength]; omega
      exact ((G.compl_adj u₁ q).mp (isPathFrom_ends_adj_of_length_one hL hplen)).2 hqu₁.symm
  have hyq : Gᶜ.Adj y q := (G.compl_adj y q).mpr ⟨hyqne, hcon q (Or.inr rfl)⟩
  have hyNotL : y ∉ L := fun hyL => by
    by_cases hyu : y = u₁
    · exact hyu₁.ne hyu
    by_cases hyq' : y = q
    · exact hyqne hyq'
    exact G.irrefl (hyX y (hLint y ((mem_interior_iff_of_pathFrom hL).mpr ⟨hyL, hyu, hyq'⟩)))
  have hyOther : ∀ w ∈ L, w ≠ q → ¬ Gᶜ.Adj y w := by
    intro w hw hwq hyw
    by_cases hwu : w = u₁
    · subst w; exact ((G.compl_adj y u₁).mp hyw).2 hyu₁
    · exact ((G.compl_adj y w).mp hyw).2
        (hyX w (hLint w ((mem_interior_iff_of_pathFrom hL).mpr ⟨hw, hwu, hwq⟩)))
  have hLy : IsPathFrom Gᶜ (L ++ [y]) u₁ y := isPathFrom_concat hL hyq hyNotL hyOther
  have hzNotL : z ∉ L := fun hzL => by
    by_cases hzu : z = u₁
    · exact hzu₁ hzu
    by_cases hzq' : z = q
    · exact hzq.ne hzq'
    exact G.irrefl
      (hzXq z (Or.inl (hLint z ((mem_interior_iff_of_pathFrom hL).mpr ⟨hzL, hzu, hzq'⟩))))
  have hzNotLy : z ∉ L ++ [y] := fun hzmem =>
    (List.mem_append.mp hzmem).elim hzNotL (fun hzy' => hzy.ne (by simpa using hzy'))
  have hzOther : ∀ w ∈ L ++ [y], w ≠ u₁ → ¬ Gᶜ.Adj z w := by
    intro w hw hwu zcw
    rcases List.mem_append.mp hw with hwL | hwy
    · by_cases hwq : w = q
      · subst w; exact ((G.compl_adj z q).mp zcw).2 hzq
      · exact ((G.compl_adj z w).mp zcw).2
          (hzXq w (Or.inl (hLint w ((mem_interior_iff_of_pathFrom hL).mpr ⟨hwL, hwu, hwq⟩))))
    · have hwy' : w = y := by simpa using hwy
      subst w; exact ((G.compl_adj z y).mp zcw).2 hzy
  refine ⟨isPathFrom_cons hLy ((G.compl_adj z u₁).mpr ⟨hzu₁, hzu₁n⟩) hzNotLy hzOther, ?_⟩
  simp only [pathLength, List.length_cons, List.length_append, List.length_nil]; omega

/-- The extended antipath `z :: (L ++ [y])` is disjoint from both `A` and `u₂ :: r`. -/
private theorem antipath_avoids_A_and_tail {V : Type*} {G : SimpleGraph V}
    {L r : List V} {A : Set V} {z y u₁ u₂ : V} {x : ℕ → V} {t : ℕ}
    (hzA : VertexAnticomplete G z A) (hAnoX : ∀ a ∈ A, ¬ VertexComplete G a (wheelSystemX x t))
    (hzXq : VertexComplete G z (wheelSystemX x t ∪ {x (t + 1)}))
    (hyX : VertexComplete G y (wheelSystemX x t))
    (hpath' : IsPathList G (z :: y :: u₁ :: u₂ :: r))
    (hzu : VertexAnticomplete G z {v : V | v ∈ u₁ :: u₂ :: r})
    (hzNotA : z ∉ A) (hu₁NotA : u₁ ∉ A)
    (hL : IsPathFrom Gᶜ L u₁ (x (t + 1)))
    (hLint : ∀ w ∈ interior L, w ∈ wheelSystemX x t) :
    A ⊆ {w : V | w ∈ z :: (L ++ [y])}ᶜ ∧
      {w : V | w ∈ u₂ :: r} ⊆ {w : V | w ∈ z :: (L ++ [y])}ᶜ := by
  have hnd : (z :: y :: u₁ :: u₂ :: r).Nodup := path_nodup hpath'
  have hzq : G.Adj z (x (t + 1)) := hzXq _ (Or.inr rfl)
  have hzNotU : z ∉ u₂ :: r := fun hzU => (List.nodup_cons.mp hnd).1 (by simp [hzU])
  have hyNotU : y ∉ u₂ :: r := fun hyU =>
    (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [hyU])
  have hu₁NotU : u₁ ∉ u₂ :: r :=
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1
  refine ⟨fun w hwA hwK => ?_, fun w hwU hwK => ?_⟩
  · rcases mem_cons_append_singleton.mp hwK with rfl | hwL | rfl
    · exact hzNotA hwA
    · by_cases hwu : w = u₁
      · exact hu₁NotA (hwu ▸ hwA)
      by_cases hwq : w = x (t + 1)
      · exact hzA _ (hwq ▸ hwA) hzq
      exact hzA w hwA
        (hzXq w (Or.inl (hLint w ((mem_interior_iff_of_pathFrom hL).mpr ⟨hwL, hwu, hwq⟩))))
    · exact hAnoX w hwA hyX
  · rcases mem_cons_append_singleton.mp hwK with rfl | hwL | rfl
    · exact hzNotU hwU
    · by_cases hwu : w = u₁
      · exact hu₁NotU (hwu ▸ hwU)
      by_cases hwq : w = x (t + 1)
      · exact hzu (x (t + 1)) (List.mem_cons_of_mem _ (hwq ▸ hwU)) hzq
      exact hzu w (List.mem_cons_of_mem _ hwU)
        (hzXq w (Or.inl (hLint w ((mem_interior_iff_of_pathFrom hL).mpr ⟨hwL, hwu, hwq⟩))))
    · exact hyNotU hwU

/-- The extended antipath `z :: (L ++ [y])` avoids `A` and has even length. -/
private theorem antipath_avoid_and_even {V : Type*} [Finite V] {G : SimpleGraph V}
    (hF5 : InF5 G) {L r : List V} {A : Set V} {z y u₁ u₂ : V} {x : ℕ → V} {t : ℕ}
    (hAconn : ConnectedSet G A) (hzA : VertexAnticomplete G z A)
    (hAnoX : ∀ a ∈ A, ¬ VertexComplete G a (wheelSystemX x t))
    (hxNbr : ∀ j ≤ t + 1, ∃ a ∈ A, G.Adj (x j) a)
    (hcon : VertexAnticomplete G y (A ∪ {x (t + 1)}))
    (hzXq : VertexComplete G z (wheelSystemX x t ∪ {x (t + 1)}))
    (hyX : VertexComplete G y (wheelSystemX x t))
    (hpath' : IsPathList G (z :: y :: u₁ :: u₂ :: r))
    (hzu : VertexAnticomplete G z {v : V | v ∈ u₁ :: u₂ :: r})
    (hyu : ∀ v ∈ u₁ :: u₂ :: r, G.Adj y v ↔ (u₁ :: u₂ :: r).head? = some v)
    (hzNotA : z ∉ A) (hu₁NotA : u₁ ∉ A)
    (hunA : ∃ c ∈ A, G.Adj ((u₂ :: r).getLast (by simp)) c)
    (hL : IsPathFrom Gᶜ L u₁ (x (t + 1)))
    (hLint : ∀ w ∈ interior L, w ∈ wheelSystemX x t)
    (hext : IsPathFrom Gᶜ (z :: (L ++ [y])) z y)
    (hlarge : 4 ≤ pathLength (z :: (L ++ [y]))) :
    Even (pathLength (z :: (L ++ [y]))) ∧ A ⊆ {w : V | w ∈ z :: (L ++ [y])}ᶜ := by
  have := Fintype.ofFinite V
  classical
  have hnd : (z :: y :: u₁ :: u₂ :: r).Nodup := path_nodup hpath'
  have hzy : G.Adj z y := by simpa using path_adj_succ hpath' (i := 0) (by simp)
  have hu₁u₂ : G.Adj u₁ u₂ := path_adj_succ hpath' (i := 2) (by simp)
  have hUPath : IsPathList G (u₂ :: r) := by
    have hs := isPathList_drop hpath' (k := 3) (by simp); simpa using hs
  have hUconn : ConnectedSet G {w : V | w ∈ u₂ :: r} := connectedSet_setOf_mem_of_isPathList hUPath
  obtain ⟨c, hcA, hunc⟩ := hunA
  have hWconn : ConnectedSet G (A ∪ {w : V | w ∈ u₂ :: r}) :=
    connectedSet_union hAconn hUconn (Or.inr ⟨c, hcA, _, List.getLast_mem (by simp), hunc.symm⟩)
  have hWanti : AnticonnectedSet Gᶜ (A ∪ {w : V | w ∈ u₂ :: r}) := by
    simpa only [AnticonnectedSet, compl_compl] using hWconn
  have hu₁NotU : u₁ ∉ u₂ :: r :=
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1
  obtain ⟨hAavoid, hUavoid⟩ :=
    antipath_avoids_A_and_tail hzA hAnoX hzXq hyX hpath' hzu hzNotA hu₁NotA hL hLint
  have hWavoid : A ∪ {w : V | w ∈ u₂ :: r} ⊆ {w : V | w ∈ z :: (L ++ [y])}ᶜ :=
    Set.union_subset hAavoid hUavoid
  have hzWc : VertexComplete Gᶜ z (A ∪ {w : V | w ∈ u₂ :: r}) := fun w hwW =>
    (G.compl_adj z w).mpr ⟨fun he => hWavoid hwW (he ▸ List.mem_cons_self),
      hwW.elim (hzA w) (fun hwU => hzu w (List.mem_cons_of_mem _ hwU))⟩
  have hyWc : VertexComplete Gᶜ y (A ∪ {w : V | w ∈ u₂ :: r}) := by
    intro w hwW
    refine (G.compl_adj y w).mpr ⟨fun he => hWavoid hwW (he ▸ by simp), ?_⟩
    rcases hwW with hwA | hwU
    · exact hcon w (Or.inl hwA)
    · intro hyw
      have hhead := (hyu w (List.mem_cons_of_mem _ hwU)).mp hyw
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact hu₁NotU (hhead ▸ hwU)
  have hLnotWc : ∀ w ∈ L, ¬ VertexComplete Gᶜ w (A ∪ {w : V | w ∈ u₂ :: r}) := by
    intro w hwL hwWc
    by_cases hwu : w = u₁
    · subst w; exact ((G.compl_adj u₁ u₂).mp (hwWc u₂ (Or.inr (by simp)))).2 hu₁u₂
    by_cases hwq : w = x (t + 1)
    · subst w
      obtain ⟨d, hdA, hqd⟩ := hxNbr (t + 1) le_rfl
      exact ((G.compl_adj _ d).mp (hwWc d (Or.inl hdA))).2 hqd
    obtain ⟨j, hj, hwj⟩ := hLint w ((mem_interior_iff_of_pathFrom hL).mpr ⟨hwL, hwu, hwq⟩)
    obtain ⟨d, hdA, hxd⟩ := hxNbr j (by omega)
    exact ((G.compl_adj w d).mp (hwWc d (Or.inl hdA))).2 (hwj ▸ hxd)
  have hnoedge : ¬ ∃ a ∈ z :: (L ++ [y]), ∃ b ∈ z :: (L ++ [y]),
      EdgeComplete Gᶜ (A ∪ {w : V | w ∈ u₂ :: r}) a b := by
    rintro ⟨v, hvK, w, hwK, hvw, hvW, hwW⟩
    have hvends : v = z ∨ v = y :=
      (mem_cons_append_singleton.mp hvK).elim (fun h => Or.inl h)
        (fun h => h.elim (fun hvL => (hLnotWc v hvL hvW).elim) Or.inr)
    have hwends : w = z ∨ w = y :=
      (mem_cons_append_singleton.mp hwK).elim (fun h => Or.inl h)
        (fun h => h.elim (fun hwL => (hLnotWc w hwL hwW).elim) Or.inr)
    rcases hvends with rfl | rfl <;> rcases hwends with rfl | rfl
    · exact (Gᶜ).irrefl hvw
    · exact ((G.compl_adj _ _).mp hvw).2 hzy
    · exact ((G.compl_adj _ _).mp hvw).2 hzy.symm
    · exact (Gᶜ).irrefl hvw
  refine ⟨Nat.not_odd_iff_even.mp fun hodd => ?_, hAavoid⟩
  rcases complete_edge_or_short_of_odd_path Gᶜ (inF5_compl.mpr hF5)
      (z :: (L ++ [y])) z y hext hodd _ hWavoid hWanti hzWc hyWc with hedge | hshort
  · exact hnoedge hedge
  · omega

/-- Let `G` be in `F₈`, let `(C, Y)` be a wheel, and let `T` be a tail for it that starts `z-y`. Let
`x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no neighbour in
`A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. Suppose `u` has at
least two vertices, `x_{t+1}` is adjacent to `u₁`, and `u₁` is not `X_t`-complete. Then there is an
antipath `L` from `u₁` to `x_{t+1}` with interior in `X_t`, such that `z-L-y` is an antipath of even
length at least four that avoids `A_t`. -/
theorem exists_even_antipath_of_not_complete_first
    {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InF8 G)
    {C T R u r : List V} {Y A₀ : Set V} {z y u₁ u₂ : V} {x : ℕ → V} {t : ℕ}
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hTshape : T = z :: y :: R)
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    (hu : IsMinimalTailSegment G z A₀ x t Y T y u)
    (hushape : u = u₁ :: u₂ :: r)
    (hqu₁ : G.Adj (x (t + 1)) u₁)
    (hu₁notX : ¬ VertexComplete G u₁ (wheelSystemX x t)) :
    ∃ L : List V,
      IsPathFrom Gᶜ L u₁ (x (t + 1)) ∧
      (∀ w ∈ interior L, w ∈ wheelSystemX x t) ∧
      IsPathFrom Gᶜ (z :: (L ++ [y])) z y ∧
      4 ≤ pathLength (z :: (L ++ [y])) ∧
      Even (pathLength (z :: (L ++ [y]))) ∧
      wheelSystemA G z A₀ x t ⊆ {w : V | w ∈ z :: (L ++ [y])}ᶜ := by
  have := Fintype.ofFinite V
  classical
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, -, hA₀sub, -, hAconn, hzA, hAnoX, hxNbr, -, hXanti, -, -, hqX, hqYy, hqXnc, hzXq,
      -, -, hyX, -, hpath, hzu, hyu, a, haA₀, b, hbA₀, hab, -, -, -, -, -⟩ := hcons
  have ⟨_, _, huLast, huAanti, _⟩ := hu
  subst hushape
  have hu₁drop : u₁ ∈ (u₁ :: u₂ :: r).dropLast := by cases r <;> simp
  have hzy : G.Adj z y := by simpa using path_adj_succ hpath (i := 0) (by simp)
  have hyu₁ : G.Adj y u₁ := path_adj_succ hpath (i := 1) (by simp)
  have hzu₁ : z ≠ u₁ := fun heq => (List.nodup_cons.mp (path_nodup hpath)).1 (by simp [heq])
  have hzNotA : z ∉ wheelSystemA G z A₀ x t :=
    notMem_of_connected_anticomplete_pair hAconn (hA₀sub haA₀) (hA₀sub hbA₀) hab hzA
  have hu₁NotA : u₁ ∉ wheelSystemA G z A₀ x t :=
    notMem_of_connected_anticomplete_pair hAconn (hA₀sub haA₀) (hA₀sub hbA₀) hab
      (huAanti u₁ hu₁drop)
  have hu₁NotX : u₁ ∉ wheelSystemX x t := fun h => hzu u₁ (by simp) (hzXq u₁ (Or.inl h))
  have hmiss : ∀ {v : V}, ¬ VertexComplete G v (wheelSystemX x t) →
      ∃ w ∈ wheelSystemX x t, ¬ G.Adj v w := fun hv => by
    by_contra h; exact hv fun w hw => by by_contra hvw; exact h ⟨w, hw, hvw⟩
  obtain ⟨L, hL, hLint⟩ :=
    exists_antipath_interior_in hXanti hu₁NotX hqX (hmiss hu₁notX) (hmiss hqXnc)
  obtain ⟨hext, hlarge⟩ := extend_antipath_z_y hL hLint hqu₁ hzy hyu₁ (hzXq _ (Or.inr rfl))
    hzu₁ (hzu u₁ (by simp)) (fun he => hqYy (he ▸ Or.inr rfl)) hcon hzXq hyX
  have hunlast : (u₁ :: u₂ :: r).getLast? = some ((u₂ :: r).getLast (by simp)) := by
    rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_eq_some_getLast (by simp)]
  have ⟨⟨⟨hF5, _⟩, _⟩, _⟩ := hG
  obtain ⟨heven, hAavoid⟩ := antipath_avoid_and_even hF5 hAconn hzA hAnoX hxNbr hcon hzXq hyX
    hpath hzu hyu hzNotA hu₁NotA (huLast _ (by simp [hunlast])).1 hL hLint hext hlarge
  exact ⟨L, hL, hLint, hext, hlarge, heven, hAavoid⟩

end PaperLib.PerfectGraph
