/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.StripParts
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A proper 2-join from one strip

Let `L` be a striation, and let `M` be the set of vertices off it. Suppose each component of `M` has
nonempty attachments, all inside one strip, and every antistrip has an empty middle set. This file
shows that one strip `Sᵢ`, together with the components attached to it, is one side of a proper
2-join, unless this side is just the two ends of a single-edge strip. The two end sets of the 2-join
are the end sets of `Sᵢ`. Each antistrip vertex is complete to one end set of `Sᵢ` and anticomplete
to the rest of the side, since the antistrip has no middle vertices.

## Main definitions

* `stripSide`: a strip with the components attached to it

## Main results

* `admitsProper2Join_of_stripSide`: the proper 2-join

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices of the strip `Sᵢ`, together with the vertices of every component of `M` whose
attachments are nonempty and lie in `Sᵢ`. -/
@[expose] def stripSide (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (M : Set V) (i : Fin m) : Set V :=
  stripVertices (S i) ∪
    {v : V | ∃ F : Set V, IsComponent G M F ∧ v ∈ F ∧
      (attachments G F (striationVertices S T)).Nonempty ∧
      attachments G F (striationVertices S T) ⊆ stripVertices (S i)}

open Classical in
/-- The antistrip vertices joined to the left end-set of `S i`. -/
private noncomputable def farLeft (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (i : Fin m) : Set V :=
  ⋃ j : Fin n, if ParallelStripAntistrip G (S i) (T j)
    then leftPart (T j) else rightPart (T j)

open Classical in
/-- The antistrip vertices joined to the right end-set of `S i`. -/
private noncomputable def farRight (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (i : Fin m) : Set V :=
  ⋃ j : Fin n, if ParallelStripAntistrip G (S i) (T j)
    then rightPart (T j) else leftPart (T j)

omit [Fintype V] [DecidableEq V] in
/-- A component of `X` contains every connected subset of `X` that intersects it. -/
private theorem component_swallow {G : SimpleGraph V} {X D Z : Set V}
    (hD : IsComponent G X D) (hZ : ConnectedSet G Z) (hZX : Z ⊆ X)
    (hmeet : (D ∩ Z).Nonempty) : Z ⊆ D := by
  obtain ⟨w, hwD, hwZ⟩ := hmeet
  have hcon : ConnectedSet G (D ∪ Z) :=
    connectedSet_union hD.2.1 hZ (Or.inl ⟨w, hwD, hwZ⟩)
  have heq : D ∪ Z = D :=
    hD.2.2 (D ∪ Z) Set.subset_union_left (Set.union_subset hD.1 hZX) hcon
  intro z hz
  rw [← heq]
  exact Or.inr hz

omit [Fintype V] [DecidableEq V] in
/-- Any vertex of `X` adjacent to a member of a component `D` of `X` belongs to `D`. -/
private theorem component_add_adjacent {G : SimpleGraph V} {X D : Set V}
    (hD : IsComponent G X D) {x y : V} (hx : x ∈ D) (hy : y ∈ X) (hxy : G.Adj x y) :
    y ∈ D := by
  have hcon : ConnectedSet G (D ∪ {y}) :=
    connectedSet_union_singleton hD.2.1 ⟨x, hx, hxy.symm⟩
  have heq := hD.2.2 (D ∪ {y}) Set.subset_union_left
    (Set.union_subset hD.1 (Set.singleton_subset_iff.mpr hy)) hcon
  have : y ∈ D ∪ {y} := Or.inr rfl
  rwa [heq] at this

omit [Fintype V] [DecidableEq V] in
/-- A connected subset of an induced path which contains both ends contains the whole path. -/
private theorem path_subset_of_connected {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) {C : Set V} (hCsub : C ⊆ {v : V | v ∈ p})
    (hC : ConnectedSet G C) (ha : a ∈ C) (hb : b ∈ C) :
    {v : V | v ∈ p} ⊆ C := by
  have hlen : 0 < p.length := path_length_pos hp.1
  have hzero : p[0]'hlen = a :=
    getElem_zero_of_head? hp.2.1 hlen
  have hlast : p[p.length - 1]'(by omega) = b :=
    getElem_last_of_getLast? hp.2.2 hlen
  intro x hx
  by_contra hxC
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  subst hxi
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd (hzero ▸ ha) hxC
    · exact h
  have hilast : i < p.length - 1 := by
    rcases Nat.lt_or_ge i (p.length - 1) with h | h
    · exact h
    · have : i = p.length - 1 := by omega
      subst this
      exact absurd (hlast ▸ hb) hxC
  set P : Set V := {v : V | ∃ j, ∃ _ : j < p.length, j < i ∧ v = p[j]} with hP
  set Q : Set V := {v : V | ∃ j, ∃ _ : j < p.length, i < j ∧ v = p[j]} with hQ
  have hPQ : G.IsAntiCompleteBetween P Q := by
    rintro u ⟨j, hj, hji, rfl⟩ v ⟨k, hk, hik, rfl⟩
    exact path_not_adj_of_gap hp.1 hj hk (by omega)
        (by omega)
  have hsub : C ⊆ P ∪ Q := by
    intro c hc
    obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp (hCsub hc)
    have hji : j ≠ i := by
      rintro rfl
      exact hxC (hcj ▸ hc)
    rcases Nat.lt_or_ge j i with h | h
    · exact Or.inl ⟨j, hj, h, hcj.symm⟩
    · exact Or.inr ⟨j, hj, by omega, hcj.symm⟩
  have hreach : ∀ {u v : ↥C}, (G.induce C).Reachable u v → (u : V) ∈ P → (v : V) ∈ P := by
    intro u v hr huP
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact huP
    | @cons x y _ hadj _ ih =>
        apply ih
        rcases hsub y.2 with hyP | hyQ
        · exact hyP
        · exact absurd hadj (hPQ huP hyQ)
  have haP : a ∈ P := ⟨0, hlen, hi0, hzero.symm⟩
  have hbP : b ∈ P := hreach (hC ⟨a, ha⟩ ⟨b, hb⟩) haP
  obtain ⟨k, hk, hki, hbk⟩ := hbP
  have heq : p[k]'hk = p[p.length - 1]'(by omega) := by rw [← hbk, hlast]
  have := (path_nodup hp.1).getElem_inj_iff.mp heq
  omega

omit [Fintype V] [DecidableEq V] in
/-- A path of length one from `a` to `b` is the two-element list `[a, b]`. -/
private theorem eq_pair_of_pathLength_one {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hlen : pathLength p = 1) : p = [a, b] := by
  have hlen2 : p.length = 2 := by
    rw [pathLength.eq_1] at hlen
    omega
  obtain ⟨x, y, hxy⟩ := exists_eq_pair_of_length_eq_two hlen2
  rw [hxy] at hp ⊢
  have hx : x = a := by simpa using hp.2.1
  have hy : y = b := by simpa using hp.2.2
  rw [hx, hy]

open Classical in
omit [Fintype V] [DecidableEq V] in
/-- With empty antistrip middle, the striation relation gives the two crossing pairs. -/
private theorem strip_antistrip_cross {G : SimpleGraph V}
    {S₀ T₀ : Set V × Set V × Set V}
    (hS : IsStrip G S₀) (hT : IsAntistrip G T₀)
    (hpc : ParallelStripAntistrip G S₀ T₀ ∨ CoParallel G S₀ T₀)
    (hmid : middlePart T₀ = ∅) {u v : V}
    (hu : u ∈ stripVertices S₀) (hv : v ∈ stripVertices T₀) (hadj : G.Adj u v) :
    (u ∈ leftPart S₀ ∧
        (if ParallelStripAntistrip G S₀ T₀ then v ∈ leftPart T₀ else v ∈ rightPart T₀)) ∨
      (u ∈ rightPart S₀ ∧
        (if ParallelStripAntistrip G S₀ T₀ then v ∈ rightPart T₀ else v ∈ leftPart T₀)) := by
  classical
  obtain ⟨A, C, B⟩ := S₀
  obtain ⟨X, Z, Y⟩ := T₀
  simp only [stripVertices, leftPart, middlePart, rightPart] at hu hv hmid ⊢
  have hz : Z = ∅ := hmid
  subst Z
  simp only [Set.union_empty, Set.mem_union] at hv
  rcases hpc with hp | hc
  · simp only [ite_eq_left hp]
    simp only [ParallelStripAntistrip] at hp
    rcases hu with (huA | huB) | huC <;> rcases hv with hvX | hvY
    · exact Or.inl ⟨huA, hvX⟩
    · exact absurd hadj.symm (hp.2.2 hvY (Or.inl huA))
    · exact absurd hadj.symm (hp.2.1 hvX (Or.inl huB))
    · exact Or.inr ⟨huB, hvY⟩
    · exact absurd hadj.symm (hp.2.1 hvX (Or.inr huC))
    · exact absurd hadj.symm (hp.2.2 hvY (Or.inr huC))
  · have hnp : ¬ ParallelStripAntistrip G (A, C, B) (X, ∅, Y) := by
      intro hp
      exact not_parallel_and_coParallel
        hS hT ⟨hp, hc⟩
    simp only [ite_eq_right hnp]
    simp only [CoParallel, reverseStrip, ParallelStripAntistrip] at hc
    rcases hu with (huA | huB) | huC <;> rcases hv with hvX | hvY
    · exact absurd hadj.symm (hc.2.2 hvX (Or.inl huA))
    · exact Or.inl ⟨huA, hvY⟩
    · exact Or.inr ⟨huB, hvX⟩
    · exact absurd hadj.symm (hc.2.1 hvY (Or.inl huB))
    · exact absurd hadj.symm (hc.2.2 hvX (Or.inr huC))
    · exact absurd hadj.symm (hc.2.1 hvY (Or.inr huC))

open Classical in
omit [DecidableEq V] [Fintype V] in
/-- Edges between `stripSide` for `S i` and its complement are precisely the pairs between
`leftPart (S i)` and `farLeft`, or between `rightPart (S i)` and `farRight`. -/
private theorem cross_adj_stripSide [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {M : Set V} (hpart : M = (striationVertices S T)ᶜ)
    (hassign : ∀ F : Set V, IsComponent G M F →
      ∃ k : Fin m, attachments G F (striationVertices S T) ⊆ stripVertices (S k))
    (hne : ∀ F : Set V, IsComponent G M F → F.Nonempty →
      (attachments G F (striationVertices S T)).Nonempty)
    (hmid : ∀ j : Fin n, middlePart (T j) = ∅) (i : Fin m) :
    ∀ u ∈ stripSide G S T M i, ∀ v ∈ (stripSide G S T M i)ᶜ,
      G.Adj u v ↔ ((u ∈ leftPart (S i) ∧ v ∈ farLeft G S T i) ∨
        (u ∈ rightPart (S i) ∧ v ∈ farRight G S T i)) := by
  have := Fintype.ofFinite V
  obtain ⟨hS, hT, hSS, -, -, -, -, -, -, hSanti, -, hpc, -, -⟩ := hL
  have hSX : stripVertices (S i) ⊆ stripSide G S T M i := fun _ hv => Or.inl hv
  have hFside : ∀ {F : Set V}, IsComponent G M F → F.Nonempty →
      attachments G F (striationVertices S T) ⊆ stripVertices (S i) →
      F ⊆ stripSide G S T M i :=
    fun {F} hF hFne hsub _ hv => Or.inr ⟨F, hF, hv, hne F hF hFne, hsub⟩
  intro u hu v hv
  constructor
  · intro hadj
    rcases hu with huS | ⟨F, hF, huF, -, hFsub⟩
    · by_cases hvL : v ∈ striationVertices S T
      · rcases hvL with hvSs | hvTs
        · obtain ⟨k, hvSk⟩ := Set.mem_iUnion.mp hvSs
          by_cases hki : k = i
          · subst k
            exact absurd (hSX hvSk) hv
          · rcases lt_trichotomy i k with hik | hik | hik
            · exact (hSanti i k hik huS hvSk hadj).elim
            · exact (hki hik.symm).elim
            · exact (hSanti k i hik hvSk huS hadj.symm).elim
        · obtain ⟨j, hvTj⟩ := Set.mem_iUnion.mp hvTs
          rcases strip_antistrip_cross (hS i) (hT j) (hpc i j) (hmid j) huS hvTj hadj with h | h
          · refine Or.inl ⟨h.1, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
            by_cases hp : ParallelStripAntistrip G (S i) (T j)
            · simpa only [ite_eq_left hp] using h.2
            · simpa only [ite_eq_right hp] using h.2
          · refine Or.inr ⟨h.1, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
            by_cases hp : ParallelStripAntistrip G (S i) (T j)
            · simpa only [ite_eq_left hp] using h.2
            · simpa only [ite_eq_right hp] using h.2
      · have hvM : v ∈ M := by rw [hpart]; exact hvL
        obtain ⟨D, hD, hvD⟩ := exists_isComponent_mem G M hvM
        obtain ⟨k, hDsub⟩ := hassign D hD
        have huk := hDsub ⟨Or.inl (Set.mem_iUnion.mpr ⟨i, huS⟩), v, hvD, hadj⟩
        have hki : k = i := by_contra fun hneki => Set.disjoint_left.mp (hSS k i hneki) huk huS
        subst k
        exact absurd (hFside hD ⟨v, hvD⟩ hDsub hvD) hv
    · by_cases hvL : v ∈ striationVertices S T
      · exact absurd (hSX (hFsub ⟨hvL, u, huF, hadj.symm⟩)) hv
      · have hvM : v ∈ M := by rw [hpart]; exact hvL
        obtain ⟨D, hD, hvD⟩ := exists_isComponent_mem G M hvM
        by_cases hFD : F = D
        · subst D
          exact absurd (hFside hF ⟨u, huF⟩ hFsub hvD) hv
        · exact absurd hadj (anticomplete_of_isComponent G hF hD hFD huF hvD)
  · rintro (⟨huA, hvA⟩ | ⟨huB, hvB⟩)
    · rcases Set.mem_iUnion.mp hvA with ⟨j, hvj⟩
      by_cases hp : ParallelStripAntistrip G (S i) (T j)
      · rw [ite_eq_left hp] at hvj
        exact hp.1.1 huA (Set.mem_union_left _ hvj)
      · rw [ite_eq_right hp] at hvj
        exact ((hpc i j).resolve_left hp).1.1 huA (Set.mem_union_left _ hvj)
    · rcases Set.mem_iUnion.mp hvB with ⟨j, hvj⟩
      by_cases hp : ParallelStripAntistrip G (S i) (T j)
      · rw [ite_eq_left hp] at hvj
        exact hp.1.2 huB (Set.mem_union_left _ hvj)
      · rw [ite_eq_right hp] at hvj
        exact ((hpc i j).resolve_left hp).1.2 huB (Set.mem_union_left _ hvj)

open Classical in
omit [DecidableEq V] [Fintype V] in
/-- Every component of `(stripSide G S T M i)ᶜ` meets both `farLeft` and `farRight`. -/
private theorem component_meets_far_ends [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {M : Set V} (hpart : M = (striationVertices S T)ᶜ)
    (hassign : ∀ F : Set V, IsComponent G M F →
      ∃ k : Fin m, attachments G F (striationVertices S T) ⊆ stripVertices (S k))
    (hne : ∀ F : Set V, IsComponent G M F → F.Nonempty →
      (attachments G F (striationVertices S T)).Nonempty)
    (i : Fin m) (hYne : (stripSide G S T M i)ᶜ.Nonempty)
    (hTY : ∀ j : Fin n, stripVertices (T j) ⊆ (stripSide G S T M i)ᶜ)
    (hSY : ∀ k : Fin m, k ≠ i → stripVertices (S k) ⊆ (stripSide G S T M i)ᶜ) :
    ∀ D : Set V, IsComponent G (stripSide G S T M i)ᶜ D →
      (D ∩ farLeft G S T i).Nonempty ∧ (D ∩ farRight G S T i).Nonempty := by
  have := Fintype.ofFinite V
  obtain ⟨hS, hT, -, -, -, -, -, -, hn, -, hTcomp, hpc, -, -⟩ := hL
  let X := stripSide G S T M i
  let Y := Xᶜ
  have hSX : stripVertices (S i) ⊆ X := fun _ hv => Or.inl hv
  have hFside : ∀ {F : Set V}, IsComponent G M F → F.Nonempty →
      attachments G F (striationVertices S T) ⊆ stripVertices (S i) → F ⊆ X :=
    fun {F} hF hFne hsub _ hv => Or.inr ⟨F, hF, hv, hne F hF hFne, hsub⟩
  have hTcomplete : ∀ {j k : Fin n}, j ≠ k →
      G.IsCompleteBetween (stripVertices (T j)) (stripVertices (T k)) := fun {j k} hjk => by
    rcases lt_trichotomy j k with h | h | h
    · exact hTcomp j k h
    · exact absurd h hjk
    · exact fun _ hx _ hy => (hTcomp k j h hy hx).symm
  intro D hD
  obtain ⟨v, hvD⟩ := nonempty_of_isComponent G hYne hD
  have hvY : v ∈ Y := hD.1 hvD
  have fromT : ∀ {j : Fin n} {t : V}, t ∈ D → t ∈ stripVertices (T j) →
      (D ∩ farLeft G S T i).Nonempty ∧ (D ∩ farRight G S T i).Nonempty := by
    intro j t htD htT
    obtain ⟨k, hjk⟩ : ∃ k : Fin n, j ≠ k := by
      by_cases h : j = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, h⟩
    obtain ⟨x, hx⟩ := leftPart_nonempty (hT k)
    obtain ⟨y, hy⟩ := rightPart_nonempty (hT k)
    have hxD : x ∈ D := component_add_adjacent hD htD (hTY k (leftPart_subset_stripVertices _ hx))
      (hTcomplete hjk htT (leftPart_subset_stripVertices _ hx))
    have hyD : y ∈ D := component_add_adjacent hD htD (hTY k (rightPart_subset_stripVertices _ hy))
      (hTcomplete hjk htT (rightPart_subset_stripVertices _ hy))
    by_cases hp : ParallelStripAntistrip G (S i) (T k)
    · exact ⟨⟨x, hxD, Set.mem_iUnion.mpr ⟨k, by rw [ite_eq_left hp]; exact hx⟩⟩,
        ⟨y, hyD, Set.mem_iUnion.mpr ⟨k, by rw [ite_eq_left hp]; exact hy⟩⟩⟩
    · exact ⟨⟨y, hyD, Set.mem_iUnion.mpr ⟨k, by rw [ite_eq_right hp]; exact hy⟩⟩,
        ⟨x, hxD, Set.mem_iUnion.mpr ⟨k, by rw [ite_eq_right hp]; exact hx⟩⟩⟩
  have fromS : ∀ {k : Fin m} {w : V}, k ≠ i → w ∈ D → w ∈ stripVertices (S k) →
      ∃ j : Fin n, ∃ t ∈ D, t ∈ stripVertices (T j) := by
    intro k w hki hwD hwS
    obtain ⟨p, hp, hwp⟩ := exists_rung_mem_of_isStrip (hS k) hwS
    obtain ⟨a, b, hpab, ha, -, -⟩ := id hp
    have hpdata := rung_connected_subset hp
    have hpD : {z : V | z ∈ p} ⊆ D :=
      component_swallow hD hpdata.1 (fun _ hz => hSY k hki (hpdata.2 hz)) ⟨w, hwD, hwp⟩
    have haD := hpD (isPathFrom_ends_mem hpab).1
    let j : Fin n := ⟨0, by omega⟩
    rcases hpc k j with hpar | hco
    · obtain ⟨t, ht⟩ := leftPart_nonempty (hT j)
      exact ⟨j, t, component_add_adjacent hD haD (hTY j (leftPart_subset_stripVertices _ ht))
        (hpar.1.1 ha (Set.mem_union_left _ ht)), leftPart_subset_stripVertices _ ht⟩
    · obtain ⟨t, ht⟩ := rightPart_nonempty (hT j)
      exact ⟨j, t, component_add_adjacent hD haD (hTY j (rightPart_subset_stripVertices _ ht))
        (hco.1.1 ha (Set.mem_union_left _ ht)), rightPart_subset_stripVertices _ ht⟩
  by_cases hvL : v ∈ striationVertices S T
  · rcases hvL with hvSs | hvTs
    · obtain ⟨k, hvSk⟩ := Set.mem_iUnion.mp hvSs
      have hki : k ≠ i := fun h => hvY (hSX (h ▸ hvSk))
      obtain ⟨j, t, htD, htT⟩ := fromS hki hvD hvSk
      exact fromT htD htT
    · obtain ⟨j, hvTj⟩ := Set.mem_iUnion.mp hvTs
      exact fromT hvD hvTj
  · have hvM : v ∈ M := by rw [hpart]; exact hvL
    obtain ⟨F, hF, hvF⟩ := exists_isComponent_mem G M hvM
    obtain ⟨k, hFsub⟩ := hassign F hF
    have hFne : F.Nonempty := ⟨v, hvF⟩
    obtain ⟨w, hwL, f, hfF, hwf⟩ := hne F hF hFne
    have hwSk : w ∈ stripVertices (S k) := hFsub ⟨hwL, f, hfF, hwf⟩
    have hki : k ≠ i := fun h => hvY (hFside hF hFne (h ▸ hFsub) hvF)
    have hFY : F ⊆ Y := by
      rintro z hz (hzSi | ⟨F', hF', hzF', -, hF'sub⟩)
      · exact (hpart ▸ hF.1 hz) (Or.inl (Set.mem_iUnion.mpr ⟨i, hzSi⟩))
      · have hFF' : F = F' := by_contra fun hneq =>
          Set.disjoint_left.mp (disjoint_of_isComponent G hF hF' hneq) hz hzF'
        subst F'
        exact hvY (hFside hF hFne hF'sub hvF)
    have hZsub : F ∪ {w} ⊆ Y := by
      rintro z (hz | hz)
      · exact hFY hz
      · exact (Set.mem_singleton_iff.mp hz).symm ▸ hSY k hki hwSk
    have hwD : w ∈ D := component_swallow hD (connectedSet_union_singleton hF.2.1 ⟨f, hfF, hwf⟩)
      hZsub ⟨v, hvD, Or.inl hvF⟩ (Or.inr rfl)
    obtain ⟨j, t, htD, htT⟩ := fromS hki hwD hwSk
    exact fromT htD htT

omit [DecidableEq V] [Fintype V] in
/-- If `leftPart (S i)` and `rightPart (S i)` are singletons and a path `p` spans `stripSide`, then
`p` is an odd-length rung of length at least three. -/
private theorem odd_length_of_singleton_stripSide [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {M : Set V} (i : Fin m)
    (hnondeg : 2 < (stripVertices (S i)).ncard ∨
      ∃ v ∈ stripSide G S T M i, v ∉ stripVertices (S i)) :
    ∀ a b : V, leftPart (S i) = {a} → rightPart (S i) = {b} → ∀ p : List V,
      IsPathFrom G p a b → {v : V | v ∈ p} = stripSide G S T M i →
      Odd (pathLength p) ∧ 3 ≤ pathLength p := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hS, -, -, -, -, hoddS, -⟩ := hL
  have hSX : stripVertices (S i) ⊆ stripSide G S T M i := fun _ hv => Or.inl hv
  intro a b haeq hbeq p hp hpX
  obtain ⟨R, hR⟩ := exists_rung_of_isStrip (hS i)
  obtain ⟨a', b', hRab, ha', hb', hRtail, hRdrop, hRint⟩ := id hR
  have haa : a' = a := by
    have h : a' ∈ leftPart (S i) := ha'
    rw [haeq] at h; exact h
  have hbb : b' = b := by
    have h : b' ∈ rightPart (S i) := hb'
    rw [hbeq] at h; exact h
  subst a'; subst b'
  have hRdata := rung_connected_subset hR
  have hpR : {v : V | v ∈ p} ⊆ {v : V | v ∈ R} :=
    path_subset_of_connected hp (fun _ hv => hpX.symm ▸ hSX (hRdata.2 hv)) hRdata.1
      (isPathFrom_ends_mem hRab).1 (isPathFrom_ends_mem hRab).2
  have hXeqS : stripSide G S T M i = stripVertices (S i) :=
    Set.Subset.antisymm (fun _ hvX => hRdata.2 (hpR (hpX.symm ▸ hvX))) hSX
  have htailA : ∀ v ∈ p.tail, v ∉ leftPart (S i) := by
    intro v hv hA
    have hva : v = a := by rw [haeq] at hA; exact hA
    subst v
    rcases p with _ | ⟨x, xs⟩
    · exact hp.1.1 rfl
    · simp only [List.tail_cons] at hv
      have hxa : x = a := by simpa using hp.2.1
      subst x
      exact (List.nodup_cons.mp (path_nodup hp.1)).1 hv
  have hdropB : ∀ v ∈ p.dropLast, v ∉ rightPart (S i) := by
    intro v hv hB
    have hvb : v = b := by rw [hbeq] at hB; exact hB
    subst v
    have hpne : p ≠ [] := hp.1.1
    have hlast : p.getLast hpne = b :=
      Option.some_injective _ (List.getLast?_eq_some_getLast hpne ▸ hp.2.2)
    exact ((mem_dropLast_iff (path_nodup hp.1) hpne).mp hv).2 hlast.symm
  have hint : ∀ v ∈ interior p, v ∈ middlePart (S i) := by
    intro v hv
    have hvS : v ∈ stripVertices (S i) := hXeqS ▸ hpX ▸ interior_subset hv
    rw [stripVertices_eq_parts] at hvS
    rcases hvS with (hvA | hvB) | hvC
    · have hva : v = a := by rw [haeq] at hvA; exact hvA
      exact (((mem_interior_iff_of_pathFrom hp).mp hv).2.1 hva).elim
    · have hvb : v = b := by rw [hbeq] at hvB; exact hvB
      exact (((mem_interior_iff_of_pathFrom hp).mp hv).2.2 hvb).elim
    · exact hvC
  have hpRung : IsSRung G (S i) p := by
    rcases hSi : S i with ⟨A, C, B⟩
    rw [hSi] at haeq hbeq htailA hdropB hint
    simp only [leftPart, rightPart, middlePart] at haeq hbeq htailA hdropB hint ⊢
    exact ⟨a, b, hp, by rw [haeq]; rfl, by rw [hbeq]; rfl, htailA, hdropB, hint⟩
  have hodd : Odd (pathLength p) := hoddS i p hpRung
  refine ⟨hodd, ?_⟩
  by_contra hnot
  obtain ⟨q, hq⟩ := hodd
  have hpPair := eq_pair_of_pathLength_one hp (by omega)
  have hpairset : {v : V | v ∈ p} = ({a, b} : Set V) := by rw [hpPair]; ext z; simp
  have hab : a ≠ b := fun heq => by
    subst b
    exact Set.disjoint_left.mp (disjoint_leftPart_rightPart (hS i))
      (by rw [haeq]; rfl) (by rw [hbeq]; rfl)
  rcases hnondeg with hlarge | ⟨z, hzX, hzS⟩
  · have hc : (stripVertices (S i)).ncard = 2 := by
      rw [← hXeqS, ← hpX, hpairset, Set.ncard_pair hab]
    omega
  · exact hzS (hXeqS ▸ hzX)

open Classical in
omit [DecidableEq V] [Fintype V] in
/-- The sets `farLeft` and `farRight` for a strip `S i` are disjoint. -/
private theorem disjoint_farLeft_farRight {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) (i : Fin m) :
    Disjoint (farLeft G S T i) (farRight G S T i) := by
  obtain ⟨-, hT, -, hTT, -⟩ := id hL
  refine Set.disjoint_left.mpr fun _ hvA hvB => ?_
  rcases Set.mem_iUnion.mp hvA with ⟨j, hvAj⟩
  rcases Set.mem_iUnion.mp hvB with ⟨k, hvBk⟩
  by_cases hjk : j = k
  · subst k
    by_cases hp : ParallelStripAntistrip G (S i) (T j)
    · rw [ite_eq_left hp] at hvAj hvBk
      exact Set.disjoint_left.mp (disjoint_leftPart_rightPart (hT j)) hvAj hvBk
    · rw [ite_eq_right hp] at hvAj hvBk
      exact Set.disjoint_left.mp (disjoint_leftPart_rightPart (hT j)) hvBk hvAj
  · apply Set.disjoint_left.mp (hTT j k hjk)
    · by_cases hp : ParallelStripAntistrip G (S i) (T j)
      · rw [ite_eq_left hp] at hvAj; exact leftPart_subset_stripVertices _ hvAj
      · rw [ite_eq_right hp] at hvAj; exact rightPart_subset_stripVertices _ hvAj
    · by_cases hp : ParallelStripAntistrip G (S i) (T k)
      · rw [ite_eq_left hp] at hvBk; exact rightPart_subset_stripVertices _ hvBk
      · rw [ite_eq_right hp] at hvBk; exact leftPart_subset_stripVertices _ hvBk

omit [DecidableEq V] [Fintype V] in
/-- Every component of `stripSide G S T M i` meets both end sets of `S i`. -/
private theorem component_meets_strip_ends [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {M : Set V}
    (hne : ∀ F : Set V, IsComponent G M F → F.Nonempty →
      (attachments G F (striationVertices S T)).Nonempty)
    (i : Fin m) :
    ∀ D : Set V, IsComponent G (stripSide G S T M i) D →
      (D ∩ leftPart (S i)).Nonempty ∧ (D ∩ rightPart (S i)).Nonempty := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hS, -⟩ := id hL
  have hSX : stripVertices (S i) ⊆ stripSide G S T M i := fun _ hv => Or.inl hv
  have hA₁ne : (leftPart (S i)).Nonempty := leftPart_nonempty (hS i)
  intro D hD
  obtain ⟨v, hvD⟩ := nonempty_of_isComponent G
    ⟨hA₁ne.choose, hSX (leftPart_subset_stripVertices _ hA₁ne.choose_spec)⟩ hD
  have hmeetS : (D ∩ stripVertices (S i)).Nonempty := by
    rcases hD.1 hvD with hvS | ⟨F, hF, hvF, -, hFsub⟩
    · exact ⟨v, hvD, hvS⟩
    · obtain ⟨w, hwL, f, hfF, hwf⟩ := hne F hF ⟨v, hvF⟩
      have hwS : w ∈ stripVertices (S i) := hFsub ⟨hwL, f, hfF, hwf⟩
      have hZsub : F ∪ {w} ⊆ stripSide G S T M i := by
        rintro z (hz | hz)
        · exact Or.inr ⟨F, hF, hz, hne F hF ⟨v, hvF⟩, hFsub⟩
        · exact (Set.mem_singleton_iff.mp hz).symm ▸ hSX hwS
      exact ⟨w, component_swallow hD (connectedSet_union_singleton hF.2.1 ⟨f, hfF, hwf⟩)
        hZsub ⟨v, hvD, Or.inl hvF⟩ (Or.inr rfl), hwS⟩
  obtain ⟨w, hwD, hwS⟩ := hmeetS
  obtain ⟨p, hp, hwp⟩ := exists_rung_mem_of_isStrip (hS i) hwS
  obtain ⟨a, b, hpab, ha, hb, -⟩ := id hp
  have hpdata := rung_connected_subset hp
  have hpD : {z : V | z ∈ p} ⊆ D :=
    component_swallow hD hpdata.1 (fun _ hz => hSX (hpdata.2 hz)) ⟨w, hwD, hwp⟩
  exact ⟨⟨a, hpD (isPathFrom_ends_mem hpab).1, ha⟩, ⟨b, hpD (isPathFrom_ends_mem hpab).2, hb⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, T)` be a striation, and let `M` be the set of vertices off it. Suppose every component
of `M` has its attachments inside one strip, every nonempty component has an attachment, and every
antistrip has an empty middle set. If `Sᵢ` has more than two vertices, or `stripSide` for `Sᵢ` has a
vertex outside `Sᵢ`, then `G` admits a proper 2-join. -/
theorem admitsProper2Join_of_stripSide [Finite V]
    (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (hL : IsStriation G S T) (M : Set V)
    (hpart : M = (striationVertices S T)ᶜ)
    (hassign : ∀ F : Set V, IsComponent G M F →
      ∃ k : Fin m, attachments G F (striationVertices S T) ⊆ stripVertices (S k))
    (hne : ∀ F : Set V, IsComponent G M F → F.Nonempty →
      (attachments G F (striationVertices S T)).Nonempty)
    (hmid : ∀ j : Fin n, middlePart (T j) = ∅)
    (i : Fin m)
    (hnondeg : 2 < (stripVertices (S i)).ncard ∨
      ∃ v ∈ stripSide G S T M i, v ∉ stripVertices (S i)) :
    AdmitsProper2Join G := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hS, hT, hSS, hTT, hST, -, -, -, hn, -⟩ := id hL
  let X := stripSide G S T M i
  let Y := Xᶜ
  let A₁ := leftPart (S i)
  let B₁ := rightPart (S i)
  let A₂ := farLeft G S T i
  let B₂ := farRight G S T i
  have hSX : stripVertices (S i) ⊆ X := fun _ hv => Or.inl hv
  have hTY : ∀ j : Fin n, stripVertices (T j) ⊆ Y := by
    rintro j v hv (hvS | ⟨F, hF, hvF, -, -⟩)
    · exact Set.disjoint_left.mp (hST i j) hvS hv
    · exact (hpart ▸ hF.1 hvF) (Or.inr (Set.mem_iUnion.mpr ⟨j, hv⟩))
  have hSY : ∀ k : Fin m, k ≠ i → stripVertices (S k) ⊆ Y := by
    rintro k hki v hv (hvS | ⟨F, hF, hvF, -, -⟩)
    · exact Set.disjoint_left.mp (hSS k i hki) hv hvS
    · exact (hpart ▸ hF.1 hvF) (Or.inl (Set.mem_iUnion.mpr ⟨k, hv⟩))
  have hA₂Y : A₂ ⊆ Y := fun _ hv => by
    rcases Set.mem_iUnion.mp hv with ⟨j, hvj⟩
    by_cases hp : ParallelStripAntistrip G (S i) (T j)
    · rw [ite_eq_left hp] at hvj; exact hTY j (leftPart_subset_stripVertices _ hvj)
    · rw [ite_eq_right hp] at hvj; exact hTY j (rightPart_subset_stripVertices _ hvj)
  have hB₂Y : B₂ ⊆ Y := fun _ hv => by
    rcases Set.mem_iUnion.mp hv with ⟨j, hvj⟩
    by_cases hp : ParallelStripAntistrip G (S i) (T j)
    · rw [ite_eq_left hp] at hvj; exact hTY j (rightPart_subset_stripVertices _ hvj)
    · rw [ite_eq_right hp] at hvj; exact hTY j (leftPart_subset_stripVertices _ hvj)
  have hA₂mem : ∀ j : Fin n, ∃ x ∈ stripVertices (T j), x ∈ A₂ := fun j => by
    by_cases hp : ParallelStripAntistrip G (S i) (T j)
    · obtain ⟨x, hx⟩ := leftPart_nonempty (hT j)
      exact ⟨x, leftPart_subset_stripVertices _ hx,
        Set.mem_iUnion.mpr ⟨j, by rw [ite_eq_left hp]; exact hx⟩⟩
    · obtain ⟨y, hy⟩ := rightPart_nonempty (hT j)
      exact ⟨y, rightPart_subset_stripVertices _ hy,
        Set.mem_iUnion.mpr ⟨j, by rw [ite_eq_right hp]; exact hy⟩⟩
  have hA₂ne : A₂.Nonempty := let ⟨x, _, hxA⟩ := hA₂mem ⟨0, by omega⟩; ⟨x, hxA⟩
  have hB₂ne : B₂.Nonempty := by
    let j₀ : Fin n := ⟨0, by omega⟩
    by_cases hp : ParallelStripAntistrip G (S i) (T j₀)
    · obtain ⟨y, hy⟩ := rightPart_nonempty (hT j₀)
      exact ⟨y, Set.mem_iUnion.mpr ⟨j₀, by rw [ite_eq_left hp]; exact hy⟩⟩
    · obtain ⟨x, hx⟩ := leftPart_nonempty (hT j₀)
      exact ⟨x, Set.mem_iUnion.mpr ⟨j₀, by rw [ite_eq_right hp]; exact hx⟩⟩
  have hoddY : ∀ a b : V, A₂ = {a} → B₂ = {b} → ∀ p : List V,
      IsPathFrom G p a b → {v : V | v ∈ p} = Y → Odd (pathLength p) ∧ 3 ≤ pathLength p := by
    intro a _ haeq _ _ _ _
    exfalso
    let j : Fin n := ⟨0, by omega⟩; let k : Fin n := ⟨1, by omega⟩
    obtain ⟨x, hxT, hxA⟩ := hA₂mem j; obtain ⟨y, hyT, hyA⟩ := hA₂mem k
    have hxa : x = a := by rw [haeq] at hxA; exact hxA
    have hya : y = a := by rw [haeq] at hyA; exact hyA
    subst x; subst y
    exact Set.disjoint_left.mp (hTT j k (by simp [j, k, Fin.ext_iff])) hxT hyT
  exact ⟨X, Y, Set.union_compl_self X, disjoint_compl_right, A₁, B₁, A₂, B₂,
    fun _ hv => hSX (leftPart_subset_stripVertices _ hv),
    fun _ hv => hSX (rightPart_subset_stripVertices _ hv), hA₂Y, hB₂Y,
    leftPart_nonempty (hS i), rightPart_nonempty (hS i), hA₂ne, hB₂ne,
    disjoint_leftPart_rightPart (hS i), disjoint_farLeft_farRight hL i,
    cross_adj_stripSide hL hpart hassign hne hmid i, component_meets_strip_ends hL hne i,
    component_meets_far_ends hL hpart hassign hne i ⟨hA₂ne.choose, hA₂Y hA₂ne.choose_spec⟩ hTY hSY,
    odd_length_of_singleton_stripSide hL i hnondeg, hoddY⟩

end PaperLib.PerfectGraph
