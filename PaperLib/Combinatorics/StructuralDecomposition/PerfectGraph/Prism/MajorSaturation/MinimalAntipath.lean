/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A shortest antipath between triangle vertices

Let `Y` be an anticonnected set of vertices that are all major for a prism whose paths have length
at least two, and suppose the `Y`-complete vertices do not saturate the prism. This file relabels
the prism by permuting the paths, and possibly exchanging the triangles, so that the first two
vertices `α 0, α 1` of one triangle are not `Y`-complete. It then picks an antipath `Q` from `α 0`
to `α 1` with interior in `Y` that is as short as possible among all such antipaths between two
non-`Y`-complete vertices of the same triangle.

## Main results

* `exists_minimal_antipath_of_unsaturated_major`: the shortest antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If fewer than two vertices of a triple lie in `X`, then two distinct vertices lie outside
`X`. -/
private theorem two_outside_of_triple_ncard_lt_two
    {V : Type*} [Finite V]
    (c : Fin 3 → V) (X : Set V)
    (hc : ∀ i j, i ≠ j → c i ≠ c j)
    (hlt : ¬ 2 ≤ (({c 0, c 1, c 2} : Set V) ∩ X).ncard) :
    ∃ i j : Fin 3, i ≠ j ∧ c i ∉ X ∧ c j ∉ X := by
  have := Fintype.ofFinite V
  classical
  have hmem : ∀ i : Fin 3, c i ∈ ({c 0, c 1, c 2} : Set V) := by
    intro i
    fin_cases i
    · exact Set.mem_insert (c 0) _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert (c 1) _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton (c 2)))
  have pair_forces (i j : Fin 3) (hij : i ≠ j) (hi : c i ∈ X) (hj : c j ∈ X) : False := by
    have hsub : ({c i, c j} : Set V) ⊆ (({c 0, c 1, c 2} : Set V) ∩ X) := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨hmem i, hi⟩
      · exact ⟨hmem j, hj⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair (hc i j hij)] at hle
    exact hlt hle
  by_cases h0 : c 0 ∈ X
  · by_cases h1 : c 1 ∈ X
    · exact (pair_forces 0 1 (by decide) h0 h1).elim
    · by_cases h2 : c 2 ∈ X
      · exact (pair_forces 0 2 (by decide) h0 h2).elim
      · exact ⟨1, 2, by decide, h1, h2⟩
  · by_cases h1 : c 1 ∈ X
    · by_cases h2 : c 2 ∈ X
      · exact (pair_forces 1 2 (by decide) h1 h2).elim
      · exact ⟨0, 2, by decide, h0, h2⟩
    · exact ⟨0, 1, by decide, h0, h1⟩

/-- A path with distinct ends splits as its start, its interior, and its end. -/
private theorem eq_cons_interior_append_of_isPathFrom
    {V : Type*} {G : SimpleGraph V} {p : List V} {u v : V}
    (h : IsPathFrom G p u v) (huv : u ≠ v) :
    p = u :: (interior p ++ [v]) := by
  rcases p with _ | ⟨x, l⟩
  · exact absurd rfl h.1.1
  · have hxu : x = u := Option.some_injective _ h.2.1
    subst x
    have hlne : l ≠ [] := by
      intro hl
      subst l
      have huv' : u = v := Option.some_injective _ h.2.2
      exact huv huv'
    have hlast : l.getLast? = some v := by
      have hgl := h.2.2
      rwa [List.getLast?_cons_of_ne_nil hlne] at hgl
    simp only [interior, List.tail_cons]
    rw [List.dropLast_append_getLast? v hlast]

/-- Any two distinct vertices of a triple can be moved to indices `0` and `1` by a permutation. -/
private theorem exists_perm_of_ne_mem_triple {V : Type*} (c : Fin 3 → V) {u v : V}
    (huv : u ≠ v) (hu : u ∈ ({c 0, c 1, c 2} : Set V)) (hv : v ∈ ({c 0, c 1, c 2} : Set V)) :
    ∃ σ : Equiv.Perm (Fin 3), u = c (σ 0) ∧ v = c (σ 1) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with hv | hv | hv
  · exact absurd hv.symm huv
  · exact ⟨Equiv.refl _, rfl, hv⟩
  · exact ⟨Equiv.swap (1 : Fin 3) 2, congrArg c (by decide), hv.trans (congrArg c (by decide))⟩
  · exact ⟨Equiv.swap (0 : Fin 3) 1, congrArg c (by decide), hv.trans (congrArg c (by decide))⟩
  · exact absurd hv.symm huv
  · exact ⟨(Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1),
      congrArg c (by decide), hv.trans (congrArg c (by decide))⟩
  · exact ⟨(Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2),
      congrArg c (by decide), hv.trans (congrArg c (by decide))⟩
  · exact ⟨Equiv.swap (0 : Fin 3) 2, congrArg c (by decide), hv.trans (congrArg c (by decide))⟩
  · exact absurd hv.symm huv

/-- Relabel a prism by permuting the paths so that a minimal antipath runs from `α 0` to `α 1`. -/
private theorem relabel_minimal_antipath_same
    {V : Type*} {G : SimpleGraph V} {Y : Set V}
    {a b : Fin 3 → V} {P : Fin 3 → List V} {u v : V} {Q : List V}
    (hprism : FormPrism G a b (P 0) (P 1) (P 2))
    (hPoutside : ∀ i v, v ∈ P i → v ∉ Y)
    (hPlength : ∀ i, 1 < pathLength (P i))
    (hYmajor : ∀ y ∈ Y, MajorForPrism G a b y)
    (hshape : Q = u :: (interior Q ++ [v]))
    (hanti : IsAntipathFrom G Q u v)
    (hint : ∀ x ∈ interior Q, x ∈ Y)
    (hnu : ¬ VertexComplete G u Y) (hnv : ¬ VertexComplete G v Y)
    (hmin : ∀ (x y : V) (S : List V),
      x ≠ y →
      ((x ∈ ({a 0, a 1, a 2} : Set V) ∧ y ∈ ({a 0, a 1, a 2} : Set V)) ∨
        (x ∈ ({b 0, b 1, b 2} : Set V) ∧ y ∈ ({b 0, b 1, b 2} : Set V))) →
      ¬ VertexComplete G x Y → ¬ VertexComplete G y Y →
      IsAntipathFrom G S x y → (∀ z ∈ interior S, z ∈ Y) →
      pathLength Q ≤ pathLength S)
    (σ : Equiv.Perm (Fin 3)) (hu : u = a (σ 0)) (hv : v = a (σ 1)) :
    ∃ (σ : Equiv.Perm (Fin 3)) (swapped : Bool)
      (α β : Fin 3 → V) (R : Fin 3 → List V) (q Q : List V),
      (swapped = false →
        ∀ i, α i = a (σ i) ∧ β i = b (σ i) ∧ R i = P (σ i)) ∧
      (swapped = true →
        ∀ i, α i = b (σ i) ∧ β i = a (σ i) ∧ R i = (P (σ i)).reverse) ∧
      FormPrism G α β (R 0) (R 1) (R 2) ∧
      (∀ i v, v ∈ R i → v ∉ Y) ∧
      (∀ i, 1 < pathLength (R i)) ∧
      (∀ y ∈ Y, MajorForPrism G α β y) ∧
      Q = α 0 :: (q ++ [α 1]) ∧
      IsAntipathFrom G Q (α 0) (α 1) ∧
      (∀ x ∈ q, x ∈ Y) ∧
      ¬ VertexComplete G (α 0) Y ∧
      ¬ VertexComplete G (α 1) Y ∧
      ∀ (u v : V) (S : List V),
        u ≠ v →
        ((u ∈ ({α 0, α 1, α 2} : Set V) ∧ v ∈ ({α 0, α 1, α 2} : Set V)) ∨
          (u ∈ ({β 0, β 1, β 2} : Set V) ∧ v ∈ ({β 0, β 1, β 2} : Set V))) →
        ¬ VertexComplete G u Y → ¬ VertexComplete G v Y →
        IsAntipathFrom G S u v → (∀ x ∈ interior S, x ∈ Y) →
        pathLength Q ≤ pathLength S := by
  let α := fun i => a (σ i)
  let β := fun i => b (σ i)
  let R := fun i => P (σ i)
  refine ⟨σ, false, α, β, R, interior Q, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ i; exact ⟨rfl, rfl, rfl⟩
  · intro h; cases h
  · exact formPrism_perm hprism σ
  · intro i x hx; exact hPoutside (σ i) x hx
  · intro i; exact hPlength (σ i)
  · intro y hy; exact (majorForPrism_perm σ).mpr (hYmajor y hy)
  · dsimp only [α]; rw [← hu, ← hv]; exact hshape
  · dsimp only [α]; rw [← hu, ← hv]; exact hanti
  · exact hint
  · dsimp only [α]; rw [← hu]; exact hnu
  · dsimp only [α]; rw [← hv]; exact hnv
  · intro x y S hxy hside hx hy hS hSint
    apply hmin x y S hxy _ hx hy hS hSint
    simpa only [α, β, triple_perm a σ, triple_perm b σ] using hside

/-- Relabel a prism by permuting paths and swapping triangles so a minimal antipath runs from
`α 0` to `α 1`. -/
private theorem relabel_minimal_antipath_swap
    {V : Type*} {G : SimpleGraph V} {Y : Set V}
    {a b : Fin 3 → V} {P : Fin 3 → List V} {u v : V} {Q : List V}
    (hprism : FormPrism G a b (P 0) (P 1) (P 2))
    (hPoutside : ∀ i v, v ∈ P i → v ∉ Y)
    (hPlength : ∀ i, 1 < pathLength (P i))
    (hYmajor : ∀ y ∈ Y, MajorForPrism G a b y)
    (hshape : Q = u :: (interior Q ++ [v]))
    (hanti : IsAntipathFrom G Q u v)
    (hint : ∀ x ∈ interior Q, x ∈ Y)
    (hnu : ¬ VertexComplete G u Y) (hnv : ¬ VertexComplete G v Y)
    (hmin : ∀ (x y : V) (S : List V),
      x ≠ y →
      ((x ∈ ({a 0, a 1, a 2} : Set V) ∧ y ∈ ({a 0, a 1, a 2} : Set V)) ∨
        (x ∈ ({b 0, b 1, b 2} : Set V) ∧ y ∈ ({b 0, b 1, b 2} : Set V))) →
      ¬ VertexComplete G x Y → ¬ VertexComplete G y Y →
      IsAntipathFrom G S x y → (∀ z ∈ interior S, z ∈ Y) →
      pathLength Q ≤ pathLength S)
    (σ : Equiv.Perm (Fin 3)) (hu : u = b (σ 0)) (hv : v = b (σ 1)) :
    ∃ (σ : Equiv.Perm (Fin 3)) (swapped : Bool)
      (α β : Fin 3 → V) (R : Fin 3 → List V) (q Q : List V),
      (swapped = false →
        ∀ i, α i = a (σ i) ∧ β i = b (σ i) ∧ R i = P (σ i)) ∧
      (swapped = true →
        ∀ i, α i = b (σ i) ∧ β i = a (σ i) ∧ R i = (P (σ i)).reverse) ∧
      FormPrism G α β (R 0) (R 1) (R 2) ∧
      (∀ i v, v ∈ R i → v ∉ Y) ∧
      (∀ i, 1 < pathLength (R i)) ∧
      (∀ y ∈ Y, MajorForPrism G α β y) ∧
      Q = α 0 :: (q ++ [α 1]) ∧
      IsAntipathFrom G Q (α 0) (α 1) ∧
      (∀ x ∈ q, x ∈ Y) ∧
      ¬ VertexComplete G (α 0) Y ∧
      ¬ VertexComplete G (α 1) Y ∧
      ∀ (u v : V) (S : List V),
        u ≠ v →
        ((u ∈ ({α 0, α 1, α 2} : Set V) ∧ v ∈ ({α 0, α 1, α 2} : Set V)) ∨
          (u ∈ ({β 0, β 1, β 2} : Set V) ∧ v ∈ ({β 0, β 1, β 2} : Set V))) →
        ¬ VertexComplete G u Y → ¬ VertexComplete G v Y →
        IsAntipathFrom G S u v → (∀ x ∈ interior S, x ∈ Y) →
        pathLength Q ≤ pathLength S := by
  let α := fun i => b (σ i)
  let β := fun i => a (σ i)
  let R := fun i => (P (σ i)).reverse
  refine ⟨σ, true, α, β, R, interior Q, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro _ i; exact ⟨rfl, rfl, rfl⟩
  · exact formPrism_swap (formPrism_perm hprism σ)
  · intro i x hx; exact hPoutside (σ i) x (List.mem_reverse.mp hx)
  · intro i
    rw [pathLength_reverse]
    exact hPlength (σ i)
  · intro y hy
    exact majorForPrism_swap.mpr ((majorForPrism_perm σ).mpr (hYmajor y hy))
  · dsimp only [α]; rw [← hu, ← hv]; exact hshape
  · dsimp only [α]; rw [← hu, ← hv]; exact hanti
  · exact hint
  · dsimp only [α]; rw [← hu]; exact hnu
  · dsimp only [α]; rw [← hv]; exact hnv
  · intro x y S hxy hside hx hy hS hSint
    apply hmin x y S hxy _ hx hy hS hSint
    rcases hside with hside | hside
    · exact Or.inr (by simpa only [α, triple_perm b σ] using hside)
    · exact Or.inl (by simpa only [β, triple_perm a σ] using hside)

/-- Let `Y` be anticonnected, let `a, b, P` form a prism disjoint from `Y` whose paths have length
at least two, let every vertex of `Y` be major for the prism, and suppose the `Y`-complete vertices
do not saturate the prism. Then after permuting the paths, and possibly exchanging the triangles,
there is an antipath `Q` from `α 0` to `α 1` with interior in `Y`, where `α 0` and `α 1` are not
`Y`-complete. Moreover `Q` is no longer than any antipath with interior in `Y` between two distinct
non-`Y`-complete vertices of the same triangle. -/
theorem exists_minimal_antipath_of_unsaturated_major
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (Y : Set V)
    (a b : Fin 3 → V) (P : Fin 3 → List V)
    (hY : AnticonnectedSet G Y)
    (hprism : FormPrism G a b (P 0) (P 1) (P 2))
    (hPoutside : ∀ i v, v ∈ P i → v ∉ Y)
    (hPlength : ∀ i, 1 < pathLength (P i))
    (hYmajor : ∀ y ∈ Y, MajorForPrism G a b y)
    (hunsaturated : ¬ SaturatesPrism a b {x : V | VertexComplete G x Y}) :
    ∃ (σ : Equiv.Perm (Fin 3)) (swapped : Bool)
      (α β : Fin 3 → V) (R : Fin 3 → List V) (q Q : List V),
      (swapped = false →
        ∀ i, α i = a (σ i) ∧ β i = b (σ i) ∧ R i = P (σ i)) ∧
      (swapped = true →
        ∀ i, α i = b (σ i) ∧ β i = a (σ i) ∧ R i = (P (σ i)).reverse) ∧
      FormPrism G α β (R 0) (R 1) (R 2) ∧
      (∀ i v, v ∈ R i → v ∉ Y) ∧
      (∀ i, 1 < pathLength (R i)) ∧
      (∀ y ∈ Y, MajorForPrism G α β y) ∧
      Q = α 0 :: (q ++ [α 1]) ∧
      IsAntipathFrom G Q (α 0) (α 1) ∧
      (∀ x ∈ q, x ∈ Y) ∧
      ¬ VertexComplete G (α 0) Y ∧
      ¬ VertexComplete G (α 1) Y ∧
      ∀ (u v : V) (S : List V),
        u ≠ v →
        ((u ∈ ({α 0, α 1, α 2} : Set V) ∧ v ∈ ({α 0, α 1, α 2} : Set V)) ∨
          (u ∈ ({β 0, β 1, β 2} : Set V) ∧ v ∈ ({β 0, β 1, β 2} : Set V))) →
        ¬ VertexComplete G u Y →
        ¬ VertexComplete G v Y →
        IsAntipathFrom G S u v →
        (∀ x ∈ interior S, x ∈ Y) →
        pathLength Q ≤ pathLength S := by
  have := Fintype.ofFinite V
  classical
  let X : Set V := {x : V | VertexComplete G x Y}
  obtain ⟨haTri, hbTri, -, hPpath, -⟩ := formPrism_family.mp hprism
  have haout : ∀ i, a i ∉ Y := fun i => hPoutside i (a i) (isPathFrom_ends_mem (hPpath i)).1
  have hbout : ∀ i, b i ∉ Y := fun i => hPoutside i (b i) (isPathFrom_ends_mem (hPpath i)).2
  have mem_triple : ∀ (c : Fin 3 → V) (i : Fin 3), c i ∈ ({c 0, c 1, c 2} : Set V) := by
    intro c i
    fin_cases i
    · exact Set.mem_insert (c 0) _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert (c 1) _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton (c 2)))
  have badpair :
      (∃ i j : Fin 3, i ≠ j ∧ ¬ VertexComplete G (a i) Y ∧ ¬ VertexComplete G (a j) Y) ∨
      (∃ i j : Fin 3, i ≠ j ∧ ¬ VertexComplete G (b i) Y ∧ ¬ VertexComplete G (b j) Y) := by
    by_cases hA : 2 ≤ (({a 0, a 1, a 2} : Set V) ∩ X).ncard
    · have hB : ¬ 2 ≤ (({b 0, b 1, b 2} : Set V) ∩ X).ncard := fun hB => hunsaturated ⟨hA, hB⟩
      obtain ⟨i, j, hij, hi, hj⟩ :=
        two_outside_of_triple_ncard_lt_two b X (fun i j hij => (hbTri i j hij).ne) hB
      exact Or.inr ⟨i, j, hij, hi, hj⟩
    · obtain ⟨i, j, hij, hi, hj⟩ :=
        two_outside_of_triple_ncard_lt_two a X (fun i j hij => (haTri i j hij).ne) hA
      exact Or.inl ⟨i, j, hij, hi, hj⟩
  let Good : V → V → List V → Prop := fun u v S =>
    u ≠ v ∧
    ((u ∈ ({a 0, a 1, a 2} : Set V) ∧ v ∈ ({a 0, a 1, a 2} : Set V)) ∨
      (u ∈ ({b 0, b 1, b 2} : Set V) ∧ v ∈ ({b 0, b 1, b 2} : Set V))) ∧
    ¬ VertexComplete G u Y ∧ ¬ VertexComplete G v Y ∧
    IsAntipathFrom G S u v ∧ ∀ x ∈ interior S, x ∈ Y
  have hGood : ∃ u v S, Good u v S := by
    rcases badpair with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
    · have hiw : ∃ y ∈ Y, ¬ G.Adj (a i) y := by
        unfold VertexComplete at hi; push Not at hi; exact hi
      have hjw : ∃ y ∈ Y, ¬ G.Adj (a j) y := by
        unfold VertexComplete at hj; push Not at hj; exact hj
      obtain ⟨S, hS, hSint⟩ := exists_antipath_interior_in hY (haout i) (haout j) hiw hjw
      exact ⟨a i, a j, S, (haTri i j hij).ne,
        Or.inl ⟨mem_triple a i, mem_triple a j⟩, hi, hj, hS, hSint⟩
    · have hiw : ∃ y ∈ Y, ¬ G.Adj (b i) y := by
        unfold VertexComplete at hi; push Not at hi; exact hi
      have hjw : ∃ y ∈ Y, ¬ G.Adj (b j) y := by
        unfold VertexComplete at hj; push Not at hj; exact hj
      obtain ⟨S, hS, hSint⟩ := exists_antipath_interior_in hY (hbout i) (hbout j) hiw hjw
      exact ⟨b i, b j, S, (hbTri i j hij).ne,
        Or.inr ⟨mem_triple b i, mem_triple b j⟩, hi, hj, hS, hSint⟩
  have hex : ∃ n : ℕ, ∃ u v S, Good u v S ∧ pathLength S = n := by
    obtain ⟨u, v, S, hS⟩ := hGood
    exact ⟨pathLength S, u, v, S, hS, rfl⟩
  obtain ⟨u, v, Q, hQ, hQlen⟩ := Nat.find_spec hex
  have hmin : ∀ u' v' S, Good u' v' S → pathLength Q ≤ pathLength S := fun u' v' S hS => by
    rw [hQlen]
    exact Nat.find_min' hex ⟨u', v', S, hS, rfl⟩
  obtain ⟨huv, hside, hnu, hnv, hanti, hint⟩ := hQ
  have hshape : Q = u :: (interior Q ++ [v]) := eq_cons_interior_append_of_isPathFrom hanti huv
  rcases hside with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
  · obtain ⟨σ, hu, hv⟩ := exists_perm_of_ne_mem_triple a huv huA hvA
    exact relabel_minimal_antipath_same hprism hPoutside hPlength hYmajor hshape hanti hint
      hnu hnv (fun x y S hxy hs hx hy hS hSint => hmin x y S ⟨hxy, hs, hx, hy, hS, hSint⟩)
      σ hu hv
  · obtain ⟨σ, hu, hv⟩ := exists_perm_of_ne_mem_triple b huv huB hvB
    exact relabel_minimal_antipath_swap hprism hPoutside hPlength hYmajor hshape hanti hint
      hnu hnv (fun x y S hxy hs hx hy hS hSint => hmin x y S ⟨hxy, hs, hx, hy, hS, hSint⟩)
      σ hu hv

end PaperLib.PerfectGraph
