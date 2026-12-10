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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.LeftStarBanister.MinimalPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.AttachedPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.AvoidedThirdPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.LeftStarBanister.RungEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.NonlocalAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Facts about a minimal path from a left star

Choose a minimal connected set `F` with a left star and an attachment in `B ∪ C`. It is the vertex
set of a path `f₁-⋯-f_k` where `f₁` is the only left star and `f_k` the only vertex with a neighbour
in `B ∪ C`. Assume no vertex of `F` is major. This file shows that either `F` contains a banister,
or no vertex of the path is a right star and `f_k` is not `B`-complete. In the second case the path
misses the old banister, and for a suitable step the only edge between the path and the second rung
is `f₁a₂`.

## Main definitions

* `MinimalLeftStarPath`: the minimal path from a left star with no major vertex

## Main results

* `exists_banister_or_no_rightStar`: a banister, or no right star
* `path_disjoint_anticomplete_banister`: the path misses the old banister
* `exists_step_of_not_vertexComplete_B`: the choice of step
* `adj_second_rung_iff_of_minimalLeftStarPath`: the only edge to the second rung
* `exists_jump_path_of_prism`: a path that jumps across a prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The path `f₁-⋯-f_k` with vertex set `F` chosen as follows. `F` is a minimal connected set
outside the strip that contains a left star and has an attachment in `B ∪ C`, in one of the two
orientations. `f₁` is its only left star, `f_k` is its only vertex with a neighbour in `B ∪ C`, `k ≥
2`, and no vertex of `F` is major. -/
@[expose] def MinimalLeftStarPath {V : Type*} (G : SimpleGraph V) (A C B : Set V) (R₀ : List V)
    (F : Set V) (f : List V) (f₁ fk : V) : Prop :=
  LeftStarCandidate G A C B F ∧
  (∀ F'' ⊆ F, (LeftStarCandidate G A C B F'' ∨ LeftStarCandidate G B C A F'') → F'' = F) ∧
  F = {w : V | w ∈ f} ∧
  IsPathFrom G f f₁ fk ∧ 2 ≤ f.length ∧
  IsLeftStar G A C B f₁ ∧
  (∀ w ∈ f, IsLeftStar G A C B w → w = f₁) ∧
  (∃ y ∈ B ∪ C, G.Adj fk y) ∧
  (∀ w ∈ f, (∃ y ∈ B ∪ C, G.Adj w y) → w = fk) ∧
  (∀ w ∈ F, ¬ MajorForStaircase G A C B R₀ w)

variable {V : Type*}

/-- Every vertex of a rung other than its left end lies in `B ∪ C`. -/
theorem mem_far_side_of_mem_rung {G : SimpleGraph V} {A C B : Set V}
    {a b w : V} {p : List V} (h : IsRungOfStrip G A C B a p b)
    (hw : w ∈ p) (hwa : w ≠ a) : w ∈ B ∪ C := by
  rcases rung_mem_strip h w hw with (hwA | hwB) | hwC
  · exact (hwa (h.eq_left w hw hwA)).elim
  · exact Or.inl hwB
  · exact Or.inr hwC

/-- The only edges between a banister `a₀-R₀-b₀` and a rung `a-R-b` are `a₀a` and `b₀b`. -/
theorem banister_rung_adj_iff {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ a b : V} {R₀ R : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (hr : IsRungOfStrip G A C B a R b) :
    ∀ u ∈ R₀, ∀ w ∈ R,
      (G.Adj u w ↔ (u = a₀ ∧ w = a) ∨ (u = b₀ ∧ w = b)) := by
  obtain ⟨hR₀path, hR₀avoid, hLS, hRS, hR₀int⟩ := hban
  intro u hu w hw
  constructor
  · intro hadj
    have hwS := rung_mem_strip hr w hw
    by_cases hua : u = a₀
    · subst u
      refine Or.inl ⟨rfl, ?_⟩
      rcases hwS with (hwA | hwB) | hwC
      · exact hr.eq_left w hw hwA
      · exact absurd hadj (hLS.anticomplete w (Or.inl hwB))
      · exact absurd hadj (hLS.anticomplete w (Or.inr hwC))
    by_cases hub : u = b₀
    · subst u
      refine Or.inr ⟨rfl, ?_⟩
      rcases hwS with (hwA | hwB) | hwC
      · exact absurd hadj (hRS.anticomplete w (Or.inl hwA))
      · exact hr.eq_right w hw hwB
      · exact absurd hadj (hRS.anticomplete w (Or.inr hwC))
    · exact absurd hadj (hR₀int
        ((mem_interior_iff_of_pathFrom hR₀path).mpr
          ⟨hu, hua, hub⟩) hwS)
  · intro h
    rcases h with h | h
    · exact h.1 ▸ h.2 ▸ hLS.complete _ hr.left_mem
    · exact h.1 ▸ h.2 ▸ hRS.complete _ hr.right_mem

/-- Two entries of a list at equal indices are equal. -/
theorem getElem_eq_getElem_of_eq {W : Type*} (p : List W) {i j : ℕ}
    (hi : i < p.length) (hj : j < p.length) (hij : i = j) : p[i]'hi = p[j]'hj := by
  subst j
  rfl

/-- The last neighbour of `v` on a nonempty finite stretch of a path. -/
theorem exists_max_adj_on_list {G : SimpleGraph V} (v : V) (p : List V)
    (k₀ : ℕ) (hk₀ : k₀ < p.length) (hadj₀ : G.Adj v (p[k₀]'hk₀)) :
    ∃ (k : ℕ) (hk : k < p.length), G.Adj v (p[k]'hk) ∧
      ∀ (j : ℕ) (hj : j < p.length), k < j → ¬ G.Adj v (p[j]'hj) := by
  classical
  let I : Finset ℕ := (Finset.range p.length).filter
    (fun k => ∃ hk : k < p.length, G.Adj v (p[k]'hk))
  have hk₀I : k₀ ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_range]
    exact ⟨hk₀, hk₀, hadj₀⟩
  have hI : I.Nonempty := ⟨k₀, hk₀I⟩
  have hkI := Finset.max'_mem I hI
  simp only [I, Finset.mem_filter, Finset.mem_range] at hkI
  obtain ⟨hk, hk', hadj⟩ := hkI
  refine ⟨I.max' hI, hk, hadj, ?_⟩
  intro j hj hkj hjadj
  have hjI : j ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_range]
    exact ⟨hj, hj, hjadj⟩
  exact (not_lt_of_ge (Finset.le_max' I j hjI)) hkj

/-- The first neighbour of `v` on a finite path list. -/
theorem exists_min_adj_on_list {G : SimpleGraph V} (v : V) (p : List V)
    (k₀ : ℕ) (hk₀ : k₀ < p.length) (hadj₀ : G.Adj v (p[k₀]'hk₀)) :
    ∃ (k : ℕ) (hk : k < p.length), G.Adj v (p[k]'hk) ∧
      ∀ (j : ℕ) (hj : j < p.length), j < k → ¬ G.Adj v (p[j]'hj) := by
  classical
  let I : Finset ℕ := (Finset.range p.length).filter
    (fun k => ∃ hk : k < p.length, G.Adj v (p[k]'hk))
  have hk₀I : k₀ ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_range]
    exact ⟨hk₀, hk₀, hadj₀⟩
  have hI : I.Nonempty := ⟨k₀, hk₀I⟩
  have hkI := Finset.min'_mem I hI
  simp only [I, Finset.mem_filter, Finset.mem_range] at hkI
  obtain ⟨hk, hk', hadj⟩ := hkI
  refine ⟨I.min' hI, hk, hadj, ?_⟩
  intro j hj hjk hjadj
  have hjI : j ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_range]
    exact ⟨hj, hj, hjadj⟩
  exact (not_lt_of_ge (Finset.min'_le I j hjI)) hjk

/-- A vertex lies in `p.drop i` if and only if it is `p[j]` for some `j ≥ i`. -/
theorem mem_drop_with_index {W : Type*} (p : List W) (i : ℕ) {x : W} :
    x ∈ p.drop i ↔ ∃ (j : ℕ) (hj : j < p.length), i ≤ j ∧ p[j]'hj = x := by
  constructor
  · intro hx
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop] at hk
    refine ⟨i + k, by omega, by omega, ?_⟩
    rw [← hkx, List.getElem_drop]
  · rintro ⟨j, hj, hij, rfl⟩
    have hk : j - i < (p.drop i).length := by
      rw [List.length_drop]
      omega
    have hm := List.getElem_mem hk
    have heq : (p.drop i)[j - i]'hk = p[j]'hj := by
      simp only [List.getElem_drop]
      congr 1
      omega
    rwa [heq] at hm

/-- Dropping the first `i` vertices of a path gives a path from `p[i]` to the last vertex. -/
theorem isPathFrom_drop_to_last {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (i : ℕ) (hi : i < p.length) :
    IsPathFrom G (p.drop i) (p[i]'hi) v := by
  refine ⟨isPathList_drop hp.isPathList hi, ?_, ?_⟩
  · rw [List.head?_drop, List.getElem?_eq_getElem hi]
  · rw [List.getLast?_drop, ite_eq_right (by omega)]
    exact hp.getLast?_eq

/-- Keeping the first `i + 1` vertices of a path gives a path from the first vertex to `p[i]`. -/
theorem isPathFrom_take_to_index {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (i : ℕ) (hi : i < p.length) :
    IsPathFrom G (p.take (i + 1)) u (p[i]'hi) := by
  refine ⟨isPathList_take hp.isPathList (by omega), ?_, ?_⟩
  · simpa [List.head?_take] using hp.head?_eq
  · have h := getLast?_slice p (i := 0) (j := i) (by omega) hi
    simpa using h

/-- Extracts the pair `(σ 0, σ 1)` as either `(0, 1)` or `(1, 0)` when neither maps to `2`. -/
private theorem equiv_fin3_pair_of_ne_two (σ : Equiv.Perm (Fin 3)) (h0 : σ 0 ≠ 2) (h1 : σ 1 ≠ 2) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have hfin : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases hfin (σ 0) with h00 | h01 | h02 <;> rcases hfin (σ 1) with h10 | h11 | h12
  · exact absurd (σ.injective (h00.trans h10.symm)) (by decide)
  · exact Or.inl ⟨h00, h11⟩
  · exact (h1 h12).elim
  · exact Or.inr ⟨h01, h10⟩
  · exact absurd (σ.injective (h01.trans h11.symm)) (by decide)
  · exact (h1 h12).elim
  · exact (h0 h02).elim
  · exact (h0 h02).elim
  · exact (h0 h02).elim

/-- Normalizes a jump path after permuting `{0, 1}` and optionally reversing the path. -/
private theorem jump_path_of_permuted {G : SimpleGraph V} {a b a' b' : Fin 3 → V}
    {K F : Set V} {q : List V} {s t : V} {σ : Equiv.Perm (Fin 3)}
    (hq : IsPathFrom G q s t) (hqlen : 2 ≤ q.length) (hqF : ∀ x ∈ q, x ∈ F)
    (hsa0 : G.Adj s (a' 0)) (hsa1 : G.Adj s (a' 1))
    (htb0 : G.Adj t (b' 0)) (htb1 : G.Adj t (b' 1))
    (hcross : ∀ x ∈ q, ∀ z ∈ K, G.Adj x z →
      (x = s ∧ (z = a' 0 ∨ z = a' 1)) ∨ (x = t ∧ (z = b' 0 ∨ z = b' 1)))
    (hpair : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0))
    (hab' : (a' = a ∘ σ ∧ b' = b ∘ σ) ∨ (a' = b ∘ σ ∧ b' = a ∘ σ)) :
    ∃ (q' : List V) (s' t' : V),
      IsPathFrom G q' s' t' ∧ 2 ≤ q'.length ∧ (∀ x ∈ q', x ∈ F) ∧
      G.Adj s' (a 0) ∧ G.Adj s' (a 1) ∧ G.Adj t' (b 0) ∧ G.Adj t' (b 1) ∧
      (∀ x ∈ q', ∀ z ∈ K, G.Adj x z →
        (x = s' ∧ (z = a 0 ∨ z = a 1)) ∨ (x = t' ∧ (z = b 0 ∨ z = b 1))) := by
  have h1 : ∀ (x y : Fin 3 → V), a' = x ∘ σ → b' = y ∘ σ →
      G.Adj s (x 0) ∧ G.Adj s (x 1) ∧ G.Adj t (y 0) ∧ G.Adj t (y 1) ∧
      (∀ u ∈ q, ∀ z ∈ K, G.Adj u z →
        (u = s ∧ (z = x 0 ∨ z = x 1)) ∨ (u = t ∧ (z = y 0 ∨ z = y 1))) := by
    intro x y ha hb
    rcases hpair with ⟨h00, h11⟩ | ⟨h01, h10⟩
    · exact ⟨by simpa [ha, h00] using hsa0, by simpa [ha, h11] using hsa1,
        by simpa [hb, h00] using htb0, by simpa [hb, h11] using htb1,
        fun u hu z hz huz => by simpa [ha, hb, h00, h11] using hcross u hu z hz huz⟩
    · exact ⟨by simpa [ha, h10] using hsa1, by simpa [ha, h01] using hsa0,
        by simpa [hb, h10] using htb1, by simpa [hb, h01] using htb0,
        fun u hu z hz huz => by simpa [ha, hb, h01, h10, or_comm] using hcross u hu z hz huz⟩
  rcases hab' with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨h1a, h2a, h3a, h4a, h5a⟩ := h1 a b ha hb
    exact ⟨q, s, t, hq, hqlen, hqF, h1a, h2a, h3a, h4a, h5a⟩
  · obtain ⟨h1a, h2a, h3a, h4a, h5a⟩ := h1 b a ha hb
    exact ⟨q.reverse, t, s, isPathFrom_reverse hq, by simpa,
      fun x hx => hqF x (List.mem_reverse.mp hx), h3a, h4a, h1a, h2a,
      fun x hx z hz hxz => (h5a x (List.mem_reverse.mp hx) z hz hxz).symm⟩

/-- Let `F` be a connected set outside a prism with no major vertex and no neighbour on the third
rung, such that `F` has attachments on two rungs that are not local. Then `F` contains a path
`s-⋯-t` with at least two vertices, where `s` sees exactly the first two triangle vertices of one
triangle, `t` sees exactly the first two of the other, and no other vertex of the path has a
neighbour in the prism. -/
theorem exists_jump_path_of_prism {G : SimpleGraph V} [Finite V]
    (hG : IsBerge G) (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hform : FormPrism G a b (R 0) (R 1) (R 2))
    (hKeq : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hnonlocal : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hnomajor : ∀ v ∈ F, ¬ MajorForPrism G a b v)
    (hnoR2 : ∀ x ∈ F, ∀ y ∈ R 2, ¬ G.Adj x y) :
    ∃ (q : List V) (s t : V),
      IsPathFrom G q s t ∧ 2 ≤ q.length ∧ (∀ x ∈ q, x ∈ F) ∧
      G.Adj s (a 0) ∧ G.Adj s (a 1) ∧
      G.Adj t (b 0) ∧ G.Adj t (b 1) ∧
      (∀ x ∈ q, ∀ z ∈ K, G.Adj x z →
        (x = s ∧ (z = a 0 ∨ z = a 1)) ∨
          (x = t ∧ (z = b 0 ∨ z = b 1))) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, hP0, hP1, hP2, -, -, -⟩ := id hform
  have hamem : ∀ i : Fin 3, a i ∈ R i := fun i => by
    fin_cases i
    · exact List.mem_of_mem_head? hP0.head?_eq
    · exact List.mem_of_mem_head? hP1.head?_eq
    · exact List.mem_of_mem_head? hP2.head?_eq
  have hbmem : ∀ i : Fin 3, b i ∈ R i := fun i => by
    fin_cases i
    · exact List.mem_of_mem_getLast? hP0.getLast?_eq
    · exact List.mem_of_mem_getLast? hP1.getLast?_eq
    · exact List.mem_of_mem_getLast? hP2.getLast?_eq
  obtain ⟨q, s, t, hq, hqF, -, a', b', R', σ, hR', hab', hcase⟩ :=
    exists_prismPathOutcome_of_nonlocal G hG a b R K F hform hKeq hFK hFconn hnonlocal hnomajor
  have hsF : s ∈ F := hqF s (List.mem_of_mem_head? hq.head?_eq)
  have htF : t ∈ F := hqF t (List.mem_of_mem_getLast? hq.getLast?_eq)
  have ha'mem : ∀ i : Fin 3, a' i ∈ R (σ i) := fun i => by
    rcases hab' with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha]
    · exact hamem (σ i)
    · exact hbmem (σ i)
  rcases hcase with hcase1 | hcase2 | hcase3 | hcase4
  · obtain ⟨_, _, -, -, -, -, -, _, _, -, -, -, -, -, -, happ⟩ := hcase1
    exact (hK4 happ).elim
  · obtain ⟨-, hsa, -, -⟩ := hcase2
    have hm := ha'mem (σ.symm 2)
    rw [Equiv.apply_symm_apply σ 2] at hm
    exact (hnoR2 s hsF (a' (σ.symm 2)) hm (hsa (σ.symm 2))).elim
  · obtain ⟨hqlen, hsa0, hsa1, htb0, htb1, hcross⟩ := hcase3
    have hpair := equiv_fin3_pair_of_ne_two σ
      (fun he => hnoR2 s hsF (a' 0) (he ▸ ha'mem 0) hsa0)
      (fun he => hnoR2 s hsF (a' 1) (he ▸ ha'mem 1) hsa1)
    exact jump_path_of_permuted hq hqlen hqF hsa0 hsa1 htb0 htb1 hcross hpair hab'
  · obtain ⟨hsa0, hsa1, ⟨y, hy, -, hty⟩, -⟩ := hcase4
    have he : σ (σ.symm 2) = 2 := Equiv.apply_symm_apply σ 2
    have hi : σ.symm 2 = 0 ∨ σ.symm 2 = 1 ∨ σ.symm 2 = 2 :=
      (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) (σ.symm 2)
    rcases hi with hi | hi | hi
    · exact (hnoR2 s hsF (a' 0) ((hi ▸ he) ▸ ha'mem 0) hsa0).elim
    · exact (hnoR2 s hsF (a' 1) ((hi ▸ he) ▸ ha'mem 1) hsa1).elim
    · rw [hi] at he
      have hyR2 : y ∈ R 2 := by rw [← he]; simpa [hR'] using hy
      exact (hnoR2 t htF y hyR2 hty).elim

/-- If a `MinimalLeftStarPath` contains a right star, the path itself is a banister in `F`. -/
private theorem banister_of_mem_rightStar {G : SimpleGraph V}
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    {F : Set V} {f : List V} {f₁ fk : V}
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk)
    {w : V} (hwf : w ∈ f) (hwright : IsRightStar G A C B w) :
    ∃ (u v : V) (R : List V), (∀ z ∈ R, z ∈ F) ∧ IsBanister G A C B u R v := by
  obtain ⟨hCand, hmin, hF, hpath, hlen, hleft, _, hfkatt, hattuniq, _⟩ := hS
  have hf₁mem : f₁ ∈ f := List.mem_of_mem_head? hpath.head?_eq
  have hfkmem : fk ∈ f := List.mem_of_mem_getLast? hpath.getLast?_eq
  have hf₁fk : f₁ ≠ fk := by
    rintro rfl
    obtain ⟨y, hy, hadj⟩ := hfkatt
    exact hleft.anticomplete y hy hadj
  have hmemtail : ∀ z : V, z ∈ f.tail ↔ z ∈ f ∧ z ≠ f₁ := by
    intro z
    rcases f with _ | ⟨c, t⟩
    · exact (hpath.ne_nil rfl).elim
    have hc : c = f₁ := by simpa using hpath.head?_eq
    subst c
    have hnotmem : f₁ ∉ t := (List.nodup_cons.mp (path_nodup hpath.isPathList)).1
    simp only [List.tail_cons, List.mem_cons]
    exact ⟨fun hz => ⟨Or.inr hz, fun h => hnotmem (h ▸ hz)⟩,
      fun ⟨hz, hne⟩ => hz.elim (fun h => (hne h).elim) id⟩
  obtain ⟨b, hbB⟩ := hK.1.stepConnected.nonempty.2
  have hwfk : w = fk := hattuniq w hwf ⟨b, Or.inl hbB, hwright.complete b hbB⟩
  subst w
  refine ⟨f₁, fk, f, fun z hz => hF ▸ hz, hpath, fun z hz => hCand.1 (hF ▸ hz), hleft, hwright,
    fun u hu x hx hux => ?_⟩
  obtain ⟨huf, huf₁, hufk⟩ := (mem_interior_iff_of_pathFrom hpath).mp hu
  rcases hx with (hxA | hxB) | hxC
  · have hutail : u ∈ f.tail := (hmemtail u).2 ⟨huf, huf₁⟩
    have htailPath : IsPathList G f.tail := by
      simpa only [List.drop_one] using isPathList_drop hpath.isPathList (by omega : 1 < f.length)
    have htailSub : {z : V | z ∈ f.tail} ⊆ F := fun z hz => hF ▸ ((hmemtail z).1 hz).1
    have htailCand : LeftStarCandidate G B C A {z : V | z ∈ f.tail} :=
      ⟨fun z hz => by
          have hzout := hCand.1 (htailSub hz)
          simp only [Set.mem_compl_iff, Set.mem_union] at hzout ⊢; tauto,
        connectedSet_setOf_mem_of_isPathList htailPath,
        ⟨fk, (hmemtail fk).2 ⟨hfkmem, hf₁fk.symm⟩,
          fun h => hwright.notMem (by simp only [Set.mem_union] at h ⊢; tauto),
          hwright.complete, hwright.anticomplete⟩,
        ⟨x, Or.inl hxA, u, hutail, hux.symm⟩⟩
    have htailEq := hmin _ htailSub (Or.inr htailCand)
    have hf₁Tail : f₁ ∈ f.tail := htailEq.symm.subset (hF ▸ hf₁mem)
    exact ((hmemtail f₁).1 hf₁Tail).2 rfl
  · exact hufk (hattuniq u huf ⟨x, Or.inl hxB, hux⟩)
  · exact hufk (hattuniq u huf ⟨x, Or.inr hxC, hux⟩)

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. In the setting
of `MinimalLeftStarPath`, either `F` contains a banister, or no vertex of the path is a right star
and `f_k` is not `B`-complete. -/
theorem exists_banister_or_no_rightStar [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V)
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk) :
    (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G A C B u R v) ∨
      ((∀ w ∈ f, ¬ IsRightStar G A C B w) ∧ ¬ VertexComplete G fk B) := by
  have := Fintype.ofFinite V
  classical
  by_cases hrs : ∃ w ∈ f, IsRightStar G A C B w
  · obtain ⟨w, hwf, hwright⟩ := hrs
    exact Or.inl (banister_of_mem_rightStar hK hS hwf hwright)
  · right
    have hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w := fun w hw hright => hrs ⟨w, hw, hright⟩
    refine ⟨hnors, ?_⟩
    obtain ⟨hCand, _, hF, hpath, _, _, _, hfkatt, _, hnomajor⟩ := hS
    have hfkmem : fk ∈ f := List.mem_of_mem_getLast? hpath.getLast?_eq
    have hfkF : fk ∈ F := hF ▸ hfkmem
    have hnorFk : ¬ IsRightStar G A C B fk := hnors fk hfkmem
    have hban₀ := hK.1.isBanister
    have hfka₀ : fk ≠ a₀ := fun heq => by
      obtain ⟨y, hy, hadj⟩ := hfkatt
      exact hban₀.isLeftStar.anticomplete y hy (heq ▸ hadj)
    have hfkb₀ : fk ≠ b₀ := fun heq => hnorFk (heq ▸ hban₀.isRightStar)
    have hfkR₀ : fk ∉ R₀ := fun hmem => by
      obtain ⟨y, hy, hadj⟩ := hfkatt
      exact hban₀.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hban₀.isPathFrom).2 ⟨hmem, hfka₀, hfkb₀⟩)
        (hy.elim (fun hyB => Or.inl (Or.inr hyB)) Or.inr) hadj
    have hfkOutside : fk ∉ staircaseVertices A C B R₀ := fun hmem =>
      hmem.elim hfkR₀ (hCand.1 hfkF)
    obtain ⟨i, hi, -⟩ := existsUnique_staircase_vertex_case
      G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK fk hfkOutside
    fin_cases i
    · exact hi.2.2.resolve_left hnorFk
    · exact (hnomajor fk hfkF hi.1).elim
    · rcases hi with hleftFk | hrightFk
      · obtain ⟨y, hy, hadj⟩ := hfkatt
        exact (hleftFk.1.anticomplete y hy hadj).elim
      · exact (hnorFk hrightFk.1).elim

/-- In a `MinimalLeftStarPath` with no right star, no vertex after `f₁` lies on `R₀` or sees a
vertex of `R₀ \ {b₀}`. -/
private theorem suffix_avoids_banister_and_anticomplete [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    {F : Set V} {f : List V} {f₁ fk : V}
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk)
    (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w) :
    ∀ (j : ℕ) (hj : j < f.length), 1 ≤ j →
      (f[j]'hj) ∉ R₀ ∧ ∀ x ∈ R₀, x ≠ b₀ → ¬ G.Adj (f[j]'hj) x := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hFsub, -, -, -⟩, -, hFeq, hfpath, hflen, _, hf₁uniq, ⟨y0, hy0BC, hfky0⟩, _, hnomaj⟩ := hS
  have hban := hK.1.isBanister
  obtain ⟨⟨hAB, hAC, -⟩, -, -, -, -⟩ := hK.1.stepConnected
  have hpos : 0 < f.length := by omega
  have hf0 : f[0]'hpos = f₁ := getElem_zero_of_head? hfpath.head?_eq hpos
  have hflast : f[f.length - 1]'(by omega) = fk := getElem_last_of_getLast? hfpath.getLast?_eq hpos
  have hBCsub : ∀ z ∈ B ∪ C, z ∈ A ∪ B ∪ C := fun z hz =>
    hz.elim (fun h => Or.inl (Or.inr h)) Or.inr
  have hfVS : ∀ w ∈ f, w ∉ A ∪ B ∪ C := fun w hw => hFsub (hFeq ▸ hw)
  have ha₀R₀ : a₀ ∈ R₀ := List.mem_of_mem_head? hban.isPathFrom.head?_eq
  have hb₀ : b₀ ∉ f := fun hc => hnors b₀ hc hban.isRightStar
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0, hj01, hj0bad⟩ := hcon
  set P : ℕ → Prop := fun j => 1 ≤ j ∧ ∃ hj : j < f.length,
    ((f[j]'hj) ∈ R₀ ∨ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj (f[j]'hj) x)
  have hPj0 : P j0 := ⟨hj01, hj0, by
    by_cases hm : (f[j0]'hj0) ∈ R₀
    · exact Or.inl hm
    · exact Or.inr (hj0bad hm)⟩
  obtain ⟨i, ⟨hi1, hilt, hBi'⟩, hmax⟩ : ∃ i, P i ∧ ∀ j, i < j → j ≤ f.length → ¬ P j :=
    ⟨Nat.findGreatest P f.length, Nat.findGreatest_spec (le_of_lt hj0) hPj0,
      fun j h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  have hfiR : (f[i]'hilt) ∉ R₀ := by
    rcases Nat.lt_or_ge (i + 1) f.length with hnext | hnext
    · intro hmem
      exact hmax (i + 1) (by omega) (by omega) ⟨by omega, hnext, Or.inr
        ⟨f[i]'hilt, hmem, fun hc => hb₀ (hc ▸ List.getElem_mem hilt),
          (path_adj_succ hfpath.isPathList hnext).symm⟩⟩
    · have hik : (f[i]'hilt) = fk := (getElem_eq_getElem_of_eq f hilt (by omega) (by omega)).trans
        hflast
      rw [hik]
      intro hmem
      by_cases hfa : fk = a₀
      · exact hban.isLeftStar.anticomplete y0 hy0BC (hfa ▸ hfky0)
      · by_cases hfb : fk = b₀
        · exact hb₀ (hfb ▸ List.mem_of_mem_getLast? hfpath.getLast?_eq)
        · exact hban.interior_anticomplete
            ((mem_interior_iff_of_pathFrom hban.isPathFrom).mpr ⟨hmem, hfa, hfb⟩)
            (hBCsub y0 hy0BC) hfky0
  have hno : ∀ (j : ℕ) (hj : j < f.length), i ≤ j → (f[j]'hj) ∉ R₀ := fun j hj hij =>
    (eq_or_lt_of_le hij).elim (fun he => he ▸ hfiR)
      (fun hlt hmem => hmax j hlt (by omega) ⟨by omega, hj, Or.inl hmem⟩)
  have hfS : ∀ w ∈ f.drop i, w ∈ f := fun w hw => (List.drop_sublist i f).subset hw
  have hfiS : (f[i]'hilt) ∈ f.drop i := (mem_drop_with_index f i).mpr ⟨i, hilt, le_rfl, rfl⟩
  have hfkS : fk ∈ f.drop i :=
    (mem_drop_with_index f i).mpr ⟨f.length - 1, by omega, by omega, hflast⟩
  have hFK : {w : V | w ∈ f.drop i} ⊆ (staircaseVertices A C B R₀)ᶜ := fun w hw hmem => by
    obtain ⟨k, hk, hik, hkw⟩ := (mem_drop_with_index f i).mp hw
    exact hmem.elim (fun hR => hno k hk hik (hkw ▸ hR)) (hfVS w (hfS w hw))
  obtain ⟨x0, hx0R₀, hx0ne, hx0adj⟩ := hBi'.resolve_left hfiR
  have hx0att : x0 ∈ attachments G {w : V | w ∈ f.drop i} (staircaseVertices A C B R₀) :=
    ⟨Or.inl hx0R₀, f[i]'hilt, hfiS, hx0adj.symm⟩
  have hy0att : y0 ∈ attachments G {w : V | w ∈ f.drop i} (staircaseVertices A C B R₀) :=
    ⟨Or.inr (hBCsub y0 hy0BC), fk, hfkS, hfky0.symm⟩
  have hloc : ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G {w : V | w ∈ f.drop i} (staircaseVertices A C B R₀)) := by
    rintro (h | h | h | h)
    · exact hban.notMem x0 hx0R₀ (h hx0att)
    · exact hban.notMem y0 (h hy0att) (hBCsub y0 hy0BC)
    · rcases h hy0att with hA | hEq
      · exact hy0BC.elim (Set.disjoint_left.mp hAB hA) (Set.disjoint_left.mp hAC hA)
      · exact hban.notMem a₀ ha₀R₀ ((hEq : y0 = a₀) ▸ hBCsub y0 hy0BC)
    · rcases h hx0att with hB | hEq
      · exact hban.notMem x0 hx0R₀ (Or.inl (Or.inr hB))
      · exact hx0ne hEq
  rcases major_or_banister_or_star_path_of_not_local G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK
      {w : V | w ∈ f.drop i} hFK (connectedSet_setOf_mem_of_isPathList
        (isPathList_drop hfpath.isPathList hilt)) hloc with
    ⟨w, hwS, hwmaj⟩ | ⟨u, v, R, hRsub, hban', -⟩ | ⟨u, v, R, hRsub, hRpath, hcase⟩
  · exact hnomaj w (hFeq ▸ hfS w hwS) hwmaj
  · exact hnors v (hfS v (hRsub v (isPathFrom_ends_mem hban'.isPathFrom).2)) hban'.isRightStar
  · have huf : u ∈ f := hfS u (hRsub u (isPathFrom_ends_mem hRpath).1)
    rcases hcase with ⟨hls, -, -⟩ | ⟨hrs', -, -⟩
    · obtain ⟨k, hk, hik, hkw⟩ :=
        (mem_drop_with_index f i).mp (hRsub u (isPathFrom_ends_mem hRpath).1)
      have : k = 0 := (List.Nodup.getElem_inj_iff hfpath.nodup).mp
        (by rw [hkw, hf₁uniq u huf hls, hf0])
      omega
    · exact hnors u huf hrs'

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. In the setting
of `MinimalLeftStarPath`, if no vertex of the path is a right star, then the path misses the
banister, and no vertex of the path other than `f₁` has a neighbour on the banister other than `b₀`.
-/
theorem path_disjoint_anticomplete_banister [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V)
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk)
    (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w) :
    (∀ w ∈ f, w ∉ R₀) ∧
      G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀} := by
  have := Fintype.ofFinite V
  classical
  have hnobad := suffix_avoids_banister_and_anticomplete hG hK4 hprism hbreaker hK hS hnors
  obtain ⟨-, -, -, hfpath, hflen, -, -, -, -, -⟩ := hS
  have hpos : 0 < f.length := by omega
  have hf0 : f[0]'hpos = f₁ := getElem_zero_of_head? hfpath.head?_eq hpos
  have hb₀ : b₀ ∉ f := fun hc => hnors b₀ hc hK.1.isBanister.isRightStar
  refine ⟨fun w hw => ?_, fun w ⟨hwf, hwne⟩ x ⟨hxR, hxb⟩ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · intro hmem
      have h1 : (1 : ℕ) < f.length := by omega
      exact (hnobad 1 h1 le_rfl).2 (f[0]'hpos) hmem
        (fun hc => hb₀ (hc ▸ List.getElem_mem hpos)) (path_adj_succ hfpath.isPathList h1).symm
    · exact (hnobad j hj hj1).1
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwf
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact absurd hf0 hwne
    · exact (hnobad j hj hj1).2 x hxR hxb

/-- In the setting of `MinimalLeftStarPath`, if `f_k` is not `B`-complete, there is a step
`a₁-R₁-b₁`, `a₂-R₂-b₂` such that `f_k` has a neighbour in `R₁ \ a₁` and is not adjacent to `b₂`. -/
theorem exists_step_of_not_vertexComplete_B [Finite V]
    (G : SimpleGraph V)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V)
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk)
    (hnotB : ¬ VertexComplete G fk B) :
    ∃ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧
        (∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x) ∧ ¬ G.Adj fk b₂ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hsc, -, -⟩ := hK.1
  obtain ⟨⟨hAB, hAC, -⟩, -, -, hstepcover, hpart⟩ := hsc
  obtain ⟨-, -, -, -, -, -, -, ⟨y, hyBC, hfky⟩, -, -⟩ := hS
  by_cases hBnb : ∃ b ∈ B, G.Adj fk b
  · obtain ⟨b, hbB, hfkb⟩ := hBnb
    have hnon : ∃ b' ∈ B, ¬ G.Adj fk b' := by
      by_contra hcon
      push Not at hcon
      exact hnotB hcon
    obtain ⟨b', hb'B, hnb'⟩ := hnon
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hX, hY⟩ :=
      hpart {x : V | x ∈ B ∧ G.Adj fk x} {x : V | x ∈ B ∧ ¬ G.Adj fk x}
        (Or.inr (by
          ext z
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨hz, -⟩ | ⟨hz, -⟩) <;> exact hz
          · intro hz
            by_cases hzz : G.Adj fk z
            · exact Or.inl ⟨hz, hzz⟩
            · exact Or.inr ⟨hz, hzz⟩))
        (Set.disjoint_left.mpr (fun _ hz hz' => hz'.2 hz.2))
        ⟨b, hbB, hfkb⟩ ⟨b', hb'B, hnb'⟩
    have ha₁A : a₁ ∈ A := hstep.rung₁.left_mem
    have ha₂A : a₂ ∈ A := hstep.rung₂.left_mem
    have hb₁X : b₁ ∈ {x : V | x ∈ B ∧ G.Adj fk x} := by
      rcases hX with h | h
      · exact absurd h.1 (Set.disjoint_left.mp hAB ha₁A)
      · exact h
    have hb₂Y : b₂ ∈ {x : V | x ∈ B ∧ ¬ G.Adj fk x} := by
      rcases hY with h | h
      · exact absurd h.1 (Set.disjoint_left.mp hAB ha₂A)
      · exact h
    refine ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep,
      ⟨b₁, List.mem_of_mem_getLast? hstep.rung₁.isPathFrom.2.2, ?_, hb₁X.2⟩, hb₂Y.2⟩
    rintro rfl
    exact (Set.disjoint_left.mp hAB ha₁A) hb₁X.1
  · push Not at hBnb
    have hyC : y ∈ C := by
      rcases hyBC with h | h
      · exact absurd hfky (hBnb y h)
      · exact h
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hy⟩ :=
      hstepcover y (Set.mem_union_right _ hyC)
    have hAC' : ∀ z ∈ A, z ∉ C := fun _ hz => Set.disjoint_left.mp hAC hz
    rcases hy with hy1 | hy2
    · refine ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, ⟨y, hy1, ?_, hfky⟩, hBnb b₂ hstep.rung₂.right_mem⟩
      rintro rfl
      exact hAC' y hstep.rung₁.left_mem hyC
    · refine ⟨a₂, R₂, b₂, a₁, R₁, b₁, isStep_symm hstep, ⟨y, hy2, ?_, hfky⟩,
        hBnb b₁ hstep.rung₁.right_mem⟩
      rintro rfl
      exact hAC' y hstep.rung₂.left_mem hyC

/-- A step and a banister form a prism with the banister as the third rung. -/
private theorem formPrism_step_banister_third {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hAB : Disjoint A B) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀ := by
  obtain ⟨hr₁, hr₂, _, hcross₁₂⟩ := hstep
  have ha₁R₁ := List.mem_of_mem_head? hr₁.isPathFrom.head?_eq
  have hb₁R₁ := List.mem_of_mem_getLast? hr₁.isPathFrom.getLast?_eq
  have ha₂R₂ := List.mem_of_mem_head? hr₂.isPathFrom.head?_eq
  have hb₂R₂ := List.mem_of_mem_getLast? hr₂.isPathFrom.getLast?_eq
  have ha₀R₀ := List.mem_of_mem_head? hban.isPathFrom.head?_eq
  have hb₀R₀ := List.mem_of_mem_getLast? hban.isPathFrom.getLast?_eq
  have hcross₁₀ : ∀ u ∈ R₁, ∀ v ∈ R₀, (G.Adj u v ↔ (u = a₁ ∧ v = a₀) ∨ (u = b₁ ∧ v = b₀)) := by
    intro u hu v hv
    rw [SimpleGraph.adj_comm, banister_rung_adj_iff hban hr₁ v hv u hu]
    tauto
  have hcross₂₀ : ∀ u ∈ R₂, ∀ v ∈ R₀, (G.Adj u v ↔ (u = a₂ ∧ v = a₀) ∨ (u = b₂ ∧ v = b₀)) := by
    intro u hu v hv
    rw [SimpleGraph.adj_comm, banister_rung_adj_iff hban hr₂ v hv u hu]
    tauto
  exact formPrism_of_data
    ((hcross₁₂ a₁ ha₁R₁ a₂ ha₂R₂).mpr (Or.inl ⟨rfl, rfl⟩))
    (hban.isLeftStar.complete a₁ hr₁.left_mem).symm
    (hban.isLeftStar.complete a₂ hr₂.left_mem).symm
    ((hcross₁₂ b₁ hb₁R₁ b₂ hb₂R₂).mpr (Or.inr ⟨rfl, rfl⟩))
    (hban.isRightStar.complete b₁ hr₁.right_mem).symm
    (hban.isRightStar.complete b₂ hr₂.right_mem).symm
    (fun e => Set.disjoint_left.mp hAB (e ▸ hr₁.left_mem) hr₁.right_mem)
    (fun e => Set.disjoint_left.mp hAB (e ▸ hr₁.left_mem) hr₂.right_mem)
    (fun e => hban.notMem b₀ hb₀R₀ (e ▸ rung_mem_strip hr₁ a₁ ha₁R₁))
    (fun e => Set.disjoint_left.mp hAB (e ▸ hr₂.left_mem) hr₁.right_mem)
    (fun e => Set.disjoint_left.mp hAB (e ▸ hr₂.left_mem) hr₂.right_mem)
    (fun e => hban.notMem b₀ hb₀R₀ (e ▸ rung_mem_strip hr₂ a₂ ha₂R₂))
    (fun e => hban.notMem a₀ ha₀R₀ (e ▸ rung_mem_strip hr₁ b₁ hb₁R₁))
    (fun e => hban.notMem a₀ ha₀R₀ (e ▸ rung_mem_strip hr₂ b₂ hb₂R₂))
    (fun e => hban.isRightStar.anticomplete a₁ (Or.inl hr₁.left_mem)
      (e ▸ hban.isLeftStar.complete a₁ hr₁.left_mem))
    hr₁.isPathFrom hr₂.isPathFrom hban.isPathFrom hcross₁₂ hcross₁₀ hcross₂₀

/-- The last vertex `fk` of a `MinimalLeftStarPath` has no neighbour on `R₂`. -/
private theorem not_adj_last_second_rung [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    {F : Set V} {f : List V} {f₁ fk : V}
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk)
    (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w) (hdisj : ∀ w ∈ f, w ∉ R₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hform : FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀)
    {x₁ : V} (hx₁R₁ : x₁ ∈ R₁) (hx₁ne : x₁ ≠ a₁) (hfkx₁ : G.Adj fk x₁)
    (hfkb₂ : ¬ G.Adj fk b₂) :
    ∀ v ∈ R₂, ¬ G.Adj fk v := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hFout, -, -, -⟩, _, hFeq, hfpath, _, _, _, hfkatt, _, hnomajor⟩ := hS
  obtain ⟨hstrip, hban, -⟩ := hK.1
  obtain ⟨⟨hAB, hAC, hBC⟩, -, -, -, -⟩ := hstrip
  obtain ⟨hr₁, hr₂, hR₁R₂, _⟩ := hstep
  have hfkmem := List.mem_of_mem_getLast? hfpath.getLast?_eq
  have hb₁R₁ := List.mem_of_mem_getLast? hr₁.isPathFrom.getLast?_eq
  have ha₂R₂ := List.mem_of_mem_head? hr₂.isPathFrom.head?_eq
  have ha₀R₀ := List.mem_of_mem_head? hban.isPathFrom.head?_eq
  have hb₀R₀ := List.mem_of_mem_getLast? hban.isPathFrom.getLast?_eq
  have hx₁BC := mem_far_side_of_mem_rung hr₁ hx₁R₁ hx₁ne
  intro v hvR₂ hfkv
  let KP : Set V := {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}
  have hfknotK : fk ∉ KP := by
    rintro ((h | h) | h)
    · exact hFout (hFeq ▸ hfkmem) (rung_mem_strip hr₁ fk h)
    · exact hFout (hFeq ▸ hfkmem) (rung_mem_strip hr₂ fk h)
    · exact hdisj fk hfkmem h
  have hx₁att : x₁ ∈ attachments G ({fk} : Set V) KP := ⟨Or.inl (Or.inl hx₁R₁), fk, rfl, hfkx₁.symm⟩
  have hvatt : v ∈ attachments G ({fk} : Set V) KP := ⟨Or.inl (Or.inr hvR₂), fk, rfl, hfkv.symm⟩
  have hnotlocal : ¬ LocalForPrism ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀
      (attachments G ({fk} : Set V) KP) := by
    rintro (h | h | h | h | h)
    · exact hR₁R₂ v (h hvatt) hvR₂
    · exact hR₁R₂ x₁ hx₁R₁ (h hx₁att)
    · exact hban.notMem x₁ (h hx₁att) (rung_mem_strip hr₁ x₁ hx₁R₁)
    · have hx := h hx₁att
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with e | e | e
      · exact hx₁ne e
      · exact hR₁R₂ x₁ hx₁R₁ (e ▸ ha₂R₂)
      · exact hban.notMem a₀ ha₀R₀ (e ▸ rung_mem_strip hr₁ x₁ hx₁R₁)
    · have hv' := h hvatt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hv'
      rcases hv' with e | e | e
      · exact hR₁R₂ b₁ hb₁R₁ (e ▸ hvR₂)
      · exact hfkb₂ (e ▸ hfkv)
      · exact hban.notMem b₀ hb₀R₀ (e ▸ rung_mem_strip hr₂ v hvR₂)
  have hR₀nbr : ∃ z ∈ R₀, G.Adj fk z := by
    by_contra hn
    push Not at hn
    have hnoneR₀ : ∀ z ∈ attachments G ({fk} : Set V) KP, z ∉ R₀ := by
      rintro z ⟨-, w, hw, hzw⟩ hzR₀
      exact hn z hzR₀ ((Set.mem_singleton_iff.mp hw) ▸ hzw).symm
    have hfkconn : ConnectedSet G ({fk} : Set V) := fun ⟨_, hu⟩ ⟨_, hv⟩ => by
      simp only [Set.mem_singleton_iff] at hu hv
      subst hu; subst hv
      exact SimpleGraph.Reachable.refl _
    have hres := attachments_eq_rung_ends_of_none_in_third G hG
      (fun ⟨n, H, K', happ, _⟩ => hK4 ⟨n, H, K', happ⟩)
      ![a₁, a₂, a₀] ![b₁, b₂, b₀] ![R₁, R₂, R₀] KP ({fk} : Set V)
      hform rfl (by simpa using hfknotK) hfkconn
      (fun hev => (hprism ⟨_, _, _, _, _, hev⟩).elim) hnotlocal hnoneR₀
    obtain ⟨-, w, hw, hb₂w⟩ : b₂ ∈ attachments G ({fk} : Set V) KP := by rw [hres.2]; simp
    exact hfkb₂ ((Set.mem_singleton_iff.mp hw) ▸ hb₂w).symm
  have hfkOutside : fk ∉ staircaseVertices A C B R₀ := fun h =>
    h.elim (hdisj fk hfkmem) (hFout (hFeq ▸ hfkmem))
  obtain ⟨i, hi, -⟩ := existsUnique_staircase_vertex_case
    G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK fk hfkOutside
  fin_cases i
  · obtain ⟨hminor, -, -⟩ := hi
    obtain ⟨z, hzR₀, hfkz⟩ := hR₀nbr
    have hzN : z ∈ G.neighborSet fk ∩ staircaseVertices A C B R₀ := ⟨hfkz, Or.inl hzR₀⟩
    have hx₁N : x₁ ∈ G.neighborSet fk ∩ staircaseVertices A C B R₀ :=
      ⟨hfkx₁, Or.inr (hx₁BC.elim (fun h => Or.inl (Or.inr h)) Or.inr)⟩
    have hvN : v ∈ G.neighborSet fk ∩ staircaseVertices A C B R₀ :=
      ⟨hfkv, Or.inr (rung_mem_strip hr₂ v hvR₂)⟩
    rcases hminor.2 with h | h | h | h
    · exact hban.notMem z hzR₀ (h hzN)
    · exact hban.notMem x₁ (h hx₁N) (rung_mem_strip hr₁ x₁ hx₁R₁)
    · rcases h hx₁N with hxA | hxa₀
      · exact hx₁BC.elim (Set.disjoint_left.mp hAB hxA) (Set.disjoint_left.mp hAC hxA)
      · exact hban.notMem a₀ ha₀R₀ (hxa₀ ▸ rung_mem_strip hr₁ x₁ hx₁R₁)
    · rcases h hvN with hvB | hvb₀
      · exact hfkb₂ (hr₂.eq_right v hvR₂ hvB ▸ hfkv)
      · exact hban.notMem b₀ hb₀R₀ (hvb₀ ▸ rung_mem_strip hr₂ v hvR₂)
  · exact hnomajor fk (hFeq ▸ hfkmem) hi.1
  · rcases hi with hleft | hright
    · obtain ⟨y, hy, hfky⟩ := hfkatt
      exact hleft.1.anticomplete y hy hfky
    · exact hnors fk hfkmem hright.1

/-- Attachments on the prism formed by a step and banister that include `x₁ ∈ R₁ \ {a₁}` and `a₂`
cannot be local for the prism. -/
private theorem not_localForPrism_of_step_attachments
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    {a₁ b₁ a₂ b₂ x₁ : V} {R₁ R₂ : List V} {S : Set V}
    (hAB : Disjoint A B) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hx₁R₁ : x₁ ∈ R₁) (hx₁ne : x₁ ≠ a₁) (hx₁S : x₁ ∈ S) (ha₂S : a₂ ∈ S) :
    ¬ LocalForPrism ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀ S := by
  obtain ⟨hr₁, hr₂, hR₁R₂, _⟩ := hstep
  have ha₂R₂ := List.mem_of_mem_head? hr₂.isPathFrom.head?_eq
  have ha₀R₀ := List.mem_of_mem_head? hban.isPathFrom.head?_eq
  have hb₀R₀ := List.mem_of_mem_getLast? hban.isPathFrom.getLast?_eq
  rintro (h | h | h | h | h)
  · exact hR₁R₂ a₂ (h ha₂S) ha₂R₂
  · exact hR₁R₂ x₁ hx₁R₁ (h hx₁S)
  · exact hban.notMem x₁ (h hx₁S) (rung_mem_strip hr₁ x₁ hx₁R₁)
  · have hx := h hx₁S
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with e | e | e
    · exact hx₁ne e
    · exact hR₁R₂ x₁ hx₁R₁ (e ▸ ha₂R₂)
    · exact hban.notMem a₀ ha₀R₀ (e ▸ rung_mem_strip hr₁ x₁ hx₁R₁)
  · have ha := h ha₂S
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with e | e | e
    · exact Set.disjoint_left.mp hAB (e ▸ hr₂.left_mem) hr₁.right_mem
    · exact Set.disjoint_left.mp hAB (e ▸ hr₂.left_mem) hr₂.right_mem
    · exact hban.notMem b₀ hb₀R₀ (e ▸ rung_mem_strip hr₂ a₂ ha₂R₂)

/-- No vertex of `f` other than `f₁` is adjacent to `a₂`. -/
private theorem not_adj_tail_second_rung_left [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    {F : Set V} {f : List V} {f₁ fk : V}
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk)
    (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w)
    (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀})
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hform : FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀)
    {x₁ : V} (hx₁R₁ : x₁ ∈ R₁) (hx₁ne : x₁ ≠ a₁) (hfkx₁ : G.Adj fk x₁)
    (hfkb₂ : ¬ G.Adj fk b₂) :
    ∀ u ∈ f, u ≠ f₁ → ¬ G.Adj u a₂ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hFout, -, -, -⟩, _, hFeq, hfpath, hflen, _, hf₁uniq, _, hattuniq, hnomajor⟩ := hS
  obtain ⟨hstrip, hban, -⟩ := hK.1
  obtain ⟨⟨hAB, hAC, _⟩, -, -, -, -⟩ := hstrip
  obtain ⟨hr₁, hr₂, hR₁R₂, _⟩ := id hstep
  have ha₂R₂ := List.mem_of_mem_head? hr₂.isPathFrom.head?_eq
  have ha₀R₀ := List.mem_of_mem_head? hban.isPathFrom.head?_eq
  have hb₀R₀ := List.mem_of_mem_getLast? hban.isPathFrom.getLast?_eq
  have hx₁BC := mem_far_side_of_mem_rung hr₁ hx₁R₁ hx₁ne
  intro u hu huf₁ hua₂
  obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu
  have hpos : 0 < f.length := by omega
  have hf0 : f[0]'hpos = f₁ := getElem_zero_of_head? hfpath.head?_eq hpos
  have hjpos : 1 ≤ j :=
    (Nat.eq_zero_or_pos j).elim (fun h0 => (huf₁ (by subst h0; exact hju.symm.trans hf0)).elim) id
  have hfS : ∀ w ∈ f.drop j, w ∈ f := fun w hw => (List.drop_sublist j f).subset hw
  have hfjS : f[j]'hj ∈ f.drop j := (mem_drop_with_index f j).mpr ⟨j, hj, le_rfl, rfl⟩
  have hfkS : fk ∈ f.drop j := (mem_drop_with_index f j).mpr
    ⟨f.length - 1, by omega, by omega, getElem_last_of_getLast? hfpath.getLast?_eq hpos⟩
  have htail_ne_f₁ : ∀ w ∈ f.drop j, w ≠ f₁ := fun w hw heq => by
    obtain ⟨r, hr, hjr, hrw⟩ := (mem_drop_with_index f j).mp hw
    have : r = 0 := (List.Nodup.getElem_inj_iff hfpath.nodup).mp (by rw [hrw, heq, hf0])
    omega
  let KP : Set V := {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}
  let FT : Set V := {w : V | w ∈ f.drop j}
  have hFTK : FT ⊆ KPᶜ := by
    rintro w hw ((h | h) | h)
    · exact hFout (hFeq ▸ hfS w hw) (rung_mem_strip hr₁ w h)
    · exact hFout (hFeq ▸ hfS w hw) (rung_mem_strip hr₂ w h)
    · exact hdisj w (hfS w hw) h
  have hFTconn : ConnectedSet G FT :=
    connectedSet_setOf_mem_of_isPathList (isPathList_drop hfpath.isPathList hj)
  have hx₁att : x₁ ∈ attachments G FT KP := ⟨Or.inl (Or.inl hx₁R₁), fk, hfkS, hfkx₁.symm⟩
  have ha₂att : a₂ ∈ attachments G FT KP :=
    ⟨Or.inl (Or.inr ha₂R₂), f[j]'hj, hfjS, (hju ▸ hua₂).symm⟩
  have hb₂notatt : b₂ ∉ attachments G FT KP := by
    rintro ⟨-, w, hw, hb₂w⟩
    exact hfkb₂ (hattuniq w (hfS w hw) ⟨b₂, Or.inl hr₂.right_mem, hb₂w.symm⟩ ▸ hb₂w.symm)
  have hFTnotlocal : ¬ LocalForPrism ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀
      (attachments G FT KP) :=
    not_localForPrism_of_step_attachments hAB hban hstep hx₁R₁ hx₁ne hx₁att ha₂att
  have hsomeR₀ : ∃ z ∈ attachments G FT KP, z ∈ R₀ := by
    by_contra hn
    push Not at hn
    have hres := attachments_eq_rung_ends_of_none_in_third G hG
      (fun ⟨n, H, K', happ, _⟩ => hK4 ⟨n, H, K', happ⟩)
      ![a₁, a₂, a₀] ![b₁, b₂, b₀] ![R₁, R₂, R₀] KP FT hform rfl hFTK hFTconn
      (fun hev => (hprism ⟨_, _, _, _, _, hev⟩).elim) hFTnotlocal hn
    apply hb₂notatt
    rw [hres.2]; simp
  obtain ⟨z₀, ⟨_, w₀, hw₀, hz₀w⟩, hz₀R₀⟩ := hsomeR₀
  have hz₀eq : z₀ = b₀ := by_contra fun hz₀ne =>
    hanti ⟨hfS w₀ hw₀, htail_ne_f₁ w₀ hw₀⟩ ⟨hz₀R₀, hz₀ne⟩ hz₀w.symm
  have hb₀att : b₀ ∈ attachments G FT (staircaseVertices A C B R₀) :=
    ⟨Or.inl hb₀R₀, w₀, hw₀, hz₀eq ▸ hz₀w⟩
  have hx₁attK : x₁ ∈ attachments G FT (staircaseVertices A C B R₀) :=
    ⟨Or.inr (hx₁BC.elim (fun h => Or.inl (Or.inr h)) Or.inr), fk, hfkS, hfkx₁.symm⟩
  have ha₂attK : a₂ ∈ attachments G FT (staircaseVertices A C B R₀) :=
    ⟨Or.inr (Or.inl (Or.inl hr₂.left_mem)), f[j]'hj, hfjS, (hju ▸ hua₂).symm⟩
  have hFTstair : FT ⊆ (staircaseVertices A C B R₀)ᶜ := fun w hw h =>
    h.elim (hdisj w (hfS w hw)) (hFout (hFeq ▸ hfS w hw))
  have hstairNotlocal : ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G FT (staircaseVertices A C B R₀)) := by
    rintro (h | h | h | h)
    · exact hban.notMem b₀ hb₀R₀ (h hb₀att)
    · exact hban.notMem x₁ (h hx₁attK) (rung_mem_strip hr₁ x₁ hx₁R₁)
    · rcases h hx₁attK with hxA | hxa₀
      · exact hx₁BC.elim (Set.disjoint_left.mp hAB hxA) (Set.disjoint_left.mp hAC hxA)
      · exact hban.notMem a₀ ha₀R₀ (hxa₀ ▸ rung_mem_strip hr₁ x₁ hx₁R₁)
    · rcases h ha₂attK with haB | hab₀
      · exact Set.disjoint_left.mp hAB hr₂.left_mem haB
      · exact hban.notMem b₀ hb₀R₀ (hab₀ ▸ rung_mem_strip hr₂ a₂ ha₂R₂)
  rcases major_or_banister_or_star_path_of_not_local G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK
      FT hFTstair hFTconn hstairNotlocal with
    ⟨w, hw, hwmaj⟩ | ⟨_, q, _, hQsub, hQban, -⟩ | ⟨p, _, _, hQsub, hQpath, hcase⟩
  · exact hnomajor w (hFeq ▸ hfS w hw) hwmaj
  · exact hnors q (hfS q (hQsub q (isPathFrom_ends_mem hQban.isPathFrom).2)) hQban.isRightStar
  · have hpT := hQsub p (isPathFrom_ends_mem hQpath).1
    rcases hcase with ⟨hleft, -, -⟩ | ⟨hright, -, -⟩
    · exact htail_ne_f₁ p hpT (hf₁uniq p (hfS p hpT) hleft)
    · exact hnors p (hfS p hpT) hright

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. In the setting
of `MinimalLeftStarPath`, suppose no vertex of the path is a right star, the path misses the
banister, and the step is as in `exists_step_of_not_vertexComplete_B`. Then the only edge between
the path and the rung `R₂` is `f₁a₂`. -/
theorem adj_second_rung_iff_of_minimalLeftStarPath [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (f : List V) (f₁ fk : V)
    (hS : MinimalLeftStarPath G A C B R₀ F f f₁ fk)
    (hnors : ∀ w ∈ f, ¬ IsRightStar G A C B w)
    (hdisj : ∀ w ∈ f, w ∉ R₀)
    (hanti : G.IsAntiCompleteBetween {w : V | w ∈ f ∧ w ≠ f₁} {x : V | x ∈ R₀ ∧ x ≠ b₀})
    (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hfk₁ : ∃ x ∈ R₁, x ≠ a₁ ∧ G.Adj fk x) (hfkb₂ : ¬ G.Adj fk b₂) :
    ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, -, -, hf₁left, -, -, hattuniq, -⟩ := id hS
  have hform := formPrism_step_banister_third hK.1.stepConnected.disjoint.1 hK.1.isBanister hstep
  obtain ⟨x₁, hx₁R₁, hx₁ne, hfkx₁⟩ := hfk₁
  have hfkNoR₂ := not_adj_last_second_rung hG hK4 hprism hbreaker hK hS hnors hdisj hstep hform
    hx₁R₁ hx₁ne hfkx₁ hfkb₂
  have hNoTailA₂ := not_adj_tail_second_rung_left hG hK4 hprism hbreaker hK hS hnors hdisj hanti
    hstep hform hx₁R₁ hx₁ne hfkx₁ hfkb₂
  exact adj_rung_iff_of_unique_attachments G B C f R₂ f₁ fk a₂
    (hf₁left.complete a₂ hstep.rung₂.left_mem) hNoTailA₂
    (fun v hv hva₂ => mem_far_side_of_mem_rung hstep.rung₂ hv hva₂) hattuniq hfkNoR₂

end PaperLib.PerfectGraph
end
