/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.WeightedStableCover
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Colouring a side of a 2-join together with a blown-up path

Let `L` be a perfect graph whose vertices are a set `T` and an induced path `x 0, …, x (M - 1)`
outside `T`. The first vertex `x 0` is complete to a set `AA ⊆ T`, some vertices `x i` with
`i ∈ SB` are complete to a set `BB ⊆ T` disjoint from `AA`, and no other edges join the path to
`T`. This is how one side of a 2-join looks after the other side is replaced by a path.

Replace each `x i` by a clique of `f i` vertices. If the numbers `f i` are small enough, the
cliques of the new graph have at most `n` vertices. As the new graph is perfect, it has an
`n`-colouring. This file proves this, in the form used later: a colouring of `L` on `T` with `n`
colours, together with sets `Pal i` of `f i` colours for the vertices `x i`, such that adjacent
vertices get different colours.

## Main results

* `exists_colouring_chain_blowup`: the colouring and the sets of colours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The last step of `sum_le_of_isClique`. Let `ST` be a clique of `L` inside `T`, and let `I` be
a set of indices below `M` that contains `i₀` and lies in `{i₀, i₀ + 1}`. If every vertex of `ST` is
adjacent to every `x i` with `i ∈ I`, then the size of `ST` plus the weights `f i` for `i ∈ I` is at
most `n`. The bound comes from the hypotheses on `f`, one case for each shape of `I`. -/
private theorem card_add_sum_le_of_consecutive {V : Type*} [Finite V] {L : SimpleGraph V}
    {T AA BB : Set V}
    (hABd : Disjoint AA BB) {M : ℕ} {x : ℕ → V} {SB : Set ℕ} (h0SB : (0 : ℕ) ∉ SB)
    (hcross : ∀ i, i < M → ∀ t, t ∈ T →
      (L.Adj (x i) t ↔ ((i = 0 ∧ t ∈ AA) ∨ (i ∈ SB ∧ t ∈ BB))))
    {n : ℕ} {f : ℕ → ℕ} (hfle : ∀ i, i < M → f i ≤ n)
    (hfpair : ∀ i, i + 1 < M → f i + f (i + 1) ≤ n)
    (hfA : f 0 + (L.induce AA).cliqueNum ≤ n)
    (hfB1 : ∀ i, i ∈ SB → f i + (L.induce BB).cliqueNum ≤ n)
    (hfB2 : ∀ i, i ∈ SB → (i + 1) ∈ SB → f i + f (i + 1) + (L.induce BB).cliqueNum ≤ n)
    {ST : Finset V} (hSTsub : (↑ST : Set V) ⊆ T) (hSTclique : L.IsClique (↑ST : Set V))
    {I : Finset ℕ} (hIlt : ∀ i ∈ I, i < M) {i₀ : ℕ} (hi₀I : i₀ ∈ I)
    (hIsub : ∀ j ∈ I, j = i₀ ∨ j = i₀ + 1) (hSTadj : ∀ t ∈ ST, ∀ i ∈ I, L.Adj (x i) t) :
    ST.card + ∑ i ∈ I, f i ≤ n := by
  classical
  have hi₀M : i₀ < M := hIlt i₀ hi₀I
  by_cases h2 : i₀ + 1 ∈ I
  · -- two consecutive path vertices
    have hIeq : I = {i₀, i₀ + 1} := by
      apply Finset.Subset.antisymm
      · intro j hj
        rcases hIsub j hj with rfl | rfl <;> simp
      · intro j hj
        rw [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact hi₀I
        · exact h2
    have h1M : i₀ + 1 < M := hIlt _ h2
    rw [hIeq, Finset.sum_insert (by simp), Finset.sum_singleton]
    by_cases hboth : i₀ ∈ SB ∧ (i₀ + 1) ∈ SB
    · have hSTB : (↑ST : Set V) ⊆ BB := by
        intro t ht
        rcases (hcross (i₀ + 1) h1M t (hSTsub ht)).mp
            (hSTadj t (Finset.mem_coe.mp ht) (i₀ + 1) h2) with ⟨he, -⟩ | ⟨-, hb⟩
        · omega
        · exact hb
      have hle := card_le_cliqueNum_induce L hSTB hSTclique
      have hb2 := hfB2 i₀ hboth.1 hboth.2
      omega
    · have hSTempty : ST = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have htT : t ∈ T := hSTsub (Finset.mem_coe.mpr ht)
        have ha0 := (hcross i₀ hi₀M t htT).mp (hSTadj t ht i₀ hi₀I)
        rcases (hcross (i₀ + 1) h1M t htT).mp (hSTadj t ht (i₀ + 1) h2) with
          ⟨he, -⟩ | ⟨hs1, hb⟩
        · omega
        · rcases ha0 with ⟨-, ha⟩ | ⟨hs0, -⟩
          · exact Set.disjoint_left.mp hABd ha hb
          · exact hboth ⟨hs0, hs1⟩
      have hpair := hfpair i₀ h1M
      rw [hSTempty, Finset.card_empty]
      omega
  · -- a single path vertex
    have hIeq : I = {i₀} := by
      apply Finset.Subset.antisymm
      · intro j hj
        rcases hIsub j hj with rfl | rfl
        · simp
        · exact absurd hj h2
      · intro j hj
        rw [Finset.mem_singleton] at hj
        exact hj ▸ hi₀I
    rw [hIeq, Finset.sum_singleton]
    by_cases hz : i₀ = 0
    · -- the first vertex of the path
      have hSTA : (↑ST : Set V) ⊆ AA := by
        intro t ht
        rcases (hcross i₀ hi₀M t (hSTsub ht)).mp
            (hSTadj t (Finset.mem_coe.mp ht) i₀ hi₀I) with ⟨-, ha⟩ | ⟨hs, -⟩
        · exact ha
        · exact absurd (hz ▸ hs) h0SB
      have hSTAle := card_le_cliqueNum_induce L hSTA hSTclique
      rw [hz]
      omega
    · by_cases hz' : i₀ ∈ SB
      · -- a vertex complete to `BB`
        have hSTB : (↑ST : Set V) ⊆ BB := by
          intro t ht
          rcases (hcross i₀ hi₀M t (hSTsub ht)).mp
              (hSTadj t (Finset.mem_coe.mp ht) i₀ hi₀I) with ⟨he, -⟩ | ⟨-, hb⟩
          · exact absurd he hz
          · exact hb
        have hSTBle := card_le_cliqueNum_induce L hSTB hSTclique
        have hb1 := hfB1 i₀ hz'
        omega
      · -- a vertex with no neighbour in `T`
        have hSTempty : ST = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro t ht
          rcases (hcross i₀ hi₀M t (hSTsub (Finset.mem_coe.mpr ht))).mp
              (hSTadj t ht i₀ hi₀I) with ⟨he, -⟩ | ⟨hs, -⟩
          · exact hz he
          · exact hz' hs
        have := hfle i₀ hi₀M
        rw [hSTempty, Finset.card_empty]
        omega

/-- In the setting of `exists_colouring_chain_blowup`, give each vertex of `T` weight one and each
`x i` weight `f i`. Then every clique of `L` has total weight at most `n`. A clique meets the path
in at most two consecutive vertices, and the hypotheses on `f` cover each possible case. -/
private theorem sum_le_of_isClique {V : Type*} [Finite V] {L : SimpleGraph V} {T AA BB : Set V}
    (hABd : Disjoint AA BB) {M : ℕ} {x : ℕ → V} {SB : Set ℕ} (h0SB : (0 : ℕ) ∉ SB)
    (hxT : ∀ i, i < M → x i ∉ T)
    (hxinj : ∀ i, i < M → ∀ j, j < M → x i = x j → i = j)
    (hchain : ∀ i, i < M → ∀ j, j < M → (L.Adj (x i) (x j) ↔ (i + 1 = j ∨ j + 1 = i)))
    (hcross : ∀ i, i < M → ∀ t, t ∈ T →
      (L.Adj (x i) t ↔ ((i = 0 ∧ t ∈ AA) ∨ (i ∈ SB ∧ t ∈ BB))))
    (hcover : ∀ v : V, v ∈ T ∨ ∃ i, i < M ∧ v = x i)
    {n : ℕ} {f : ℕ → ℕ}
    (hTn : (L.induce T).cliqueNum ≤ n)
    (hfle : ∀ i, i < M → f i ≤ n)
    (hfpair : ∀ i, i + 1 < M → f i + f (i + 1) ≤ n)
    (hfA : f 0 + (L.induce AA).cliqueNum ≤ n)
    (hfB1 : ∀ i, i ∈ SB → f i + (L.induce BB).cliqueNum ≤ n)
    (hfB2 : ∀ i, i ∈ SB → (i + 1) ∈ SB → f i + f (i + 1) + (L.induce BB).cliqueNum ≤ n)
    {mult : V → ℕ} (hmultT : ∀ v, v ∈ T → mult v = 1) (hmultx : ∀ i, i < M → mult (x i) = f i)
    (S : Finset V) (hS : L.IsClique (S : Set V)) :
    ∑ v ∈ S, mult v ≤ n := by
  classical
  set ST : Finset V := S.filter (fun v => v ∈ T) with hST
  set I : Finset ℕ := (Finset.range M).filter (fun i => x i ∈ S) with hI
  have hImem : ∀ i, i ∈ I ↔ i < M ∧ x i ∈ S := by
    intro i
    rw [hI, Finset.mem_filter, Finset.mem_range]
  have hIlt : ∀ i ∈ I, i < M := fun i hi => ((hImem i).1 hi).1
  have hSTsub : (↑ST : Set V) ⊆ T := fun v hv => (Finset.mem_filter.mp hv).2
  have hSTclique : L.IsClique (↑ST : Set V) :=
    hS.subset fun v hv => Finset.mem_coe.mpr (Finset.mem_filter.mp hv).1
  have hSTle : ST.card ≤ (L.induce T).cliqueNum := card_le_cliqueNum_induce L hSTsub hSTclique
  -- the weight splits into the part in `T` and the part on the path
  have hsplit : ∑ v ∈ S, mult v = ST.card + ∑ i ∈ I, f i := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun v => v ∈ T)]
    congr 1
    · rw [Finset.sum_congr rfl fun v hv => hmultT v (Finset.mem_filter.mp hv).2,
        Finset.sum_const, smul_eq_mul, mul_one]
    · have himg : S.filter (fun v => v ∉ T) = I.image x := by
        ext v
        rw [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hvS, hvT⟩
          rcases hcover v with h | ⟨i, hi, rfl⟩
          · exact absurd h hvT
          · exact ⟨i, (hImem i).2 ⟨hi, hvS⟩, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨((hImem i).1 hi).2, hxT i (hIlt i hi)⟩
      rw [himg, Finset.sum_image]
      · exact Finset.sum_congr rfl fun i hi => hmultx i (hIlt i hi)
      · intro i hi j hj h
        exact hxinj i (hIlt i hi) j (hIlt j hj) h
  -- two path vertices of the clique are consecutive
  have hIcons : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (i + 1 = j ∨ j + 1 = i) := by
    intro i hi j hj hij
    obtain ⟨hiM, hiS⟩ := (hImem i).1 hi
    obtain ⟨hjM, hjS⟩ := (hImem j).1 hj
    exact (hchain i hiM j hjM).mp (hS hiS hjS fun h => hij (hxinj i hiM j hjM h))
  -- every vertex of the clique in `T` is adjacent to every path vertex of the clique
  have hSTadj : ∀ t ∈ ST, ∀ i ∈ I, L.Adj (x i) t := by
    intro t ht i hi
    obtain ⟨hiM, hiS⟩ := (hImem i).1 hi
    obtain ⟨htS, htT⟩ := Finset.mem_filter.mp ht
    exact hS hiS htS fun h => hxT i hiM (h ▸ htT)
  rw [hsplit]
  rcases Finset.eq_empty_or_nonempty I with hIe | hIne
  · rw [hIe, Finset.sum_empty]
    omega
  set i₀ : ℕ := I.min' hIne with hi₀
  have hi₀I : i₀ ∈ I := I.min'_mem hIne
  have hi₀M : i₀ < M := hIlt i₀ hi₀I
  have hIsub : ∀ j ∈ I, j = i₀ ∨ j = i₀ + 1 := by
    intro j hj
    have hle : i₀ ≤ j := I.min'_le j hj
    rcases eq_or_ne j i₀ with rfl | hne
    · exact Or.inl rfl
    · rcases hIcons i₀ hi₀I j hj (Ne.symm hne) with h | h
      · exact Or.inr h.symm
      · omega
  exact card_add_sum_le_of_consecutive hABd h0SB hcross hfle hfpair hfA hfB1 hfB2 hSTsub
    hSTclique hIlt hi₀I hIsub hSTadj

/-- Let `L` be a perfect graph whose vertices are a set `T` and an induced path
`x 0, …, x (M - 1)` outside `T`. Suppose `x 0` is complete to `AA ⊆ T`, each `x i` with `i ∈ SB`
is complete to `BB ⊆ T`, `AA` and `BB` are disjoint, and there are no other edges between the path
and `T`. Let `f i` be numbers such that replacing each `x i` by a clique of `f i` vertices gives
cliques of at most `n` vertices. Then `L` on `T` has a colouring with `n` colours, and there are
sets `Pal i` of `f i` colours, disjoint for consecutive `i`, such that `Pal 0` avoids the colours
used on `AA` and `Pal i` avoids the colours used on `BB` for `i ∈ SB`. -/
theorem exists_colouring_chain_blowup {V : Type*} [Finite V] (L : SimpleGraph V)
    (hL : L.IsPerfect) (T AA BB : Set V) (hABd : Disjoint AA BB)
    (M : ℕ) (hM : 2 ≤ M) (x : ℕ → V)
    (SB : Set ℕ) (h0SB : (0 : ℕ) ∉ SB) (hSBlt : ∀ i, i ∈ SB → i < M)
    (hxT : ∀ i, i < M → x i ∉ T)
    (hxinj : ∀ i, i < M → ∀ j, j < M → x i = x j → i = j)
    (hchain : ∀ i, i < M → ∀ j, j < M → (L.Adj (x i) (x j) ↔ (i + 1 = j ∨ j + 1 = i)))
    (hcross : ∀ i, i < M → ∀ t, t ∈ T →
      (L.Adj (x i) t ↔ ((i = 0 ∧ t ∈ AA) ∨ (i ∈ SB ∧ t ∈ BB))))
    (hcover : ∀ v : V, v ∈ T ∨ ∃ i, i < M ∧ v = x i)
    (n : ℕ) (f : ℕ → ℕ)
    (hTn : (L.induce T).cliqueNum ≤ n)
    (hfle : ∀ i, i < M → f i ≤ n)
    (hfpair : ∀ i, i + 1 < M → f i + f (i + 1) ≤ n)
    (hfA : f 0 + (L.induce AA).cliqueNum ≤ n)
    (hfB1 : ∀ i, i ∈ SB → f i + (L.induce BB).cliqueNum ≤ n)
    (hfB2 : ∀ i, i ∈ SB → (i + 1) ∈ SB → f i + f (i + 1) + (L.induce BB).cliqueNum ≤ n) :
    ∃ (col : (L.induce T).Coloring (Fin n)) (Pal : ℕ → Set (Fin n)),
      (∀ i, i < M → (Pal i).ncard = f i) ∧
      (∀ i, i + 1 < M → Disjoint (Pal i) (Pal (i + 1))) ∧
      Disjoint (col '' {v : T | (v : V) ∈ AA}) (Pal 0) ∧
      (∀ i, i ∈ SB → Disjoint (col '' {v : T | (v : V) ∈ BB}) (Pal i)) := by
  classical
  -- weight one on `T` and `f i` on `x i`
  obtain ⟨mult, hmultT, hmultx⟩ : ∃ mult : V → ℕ,
      (∀ v, v ∈ T → mult v = 1) ∧ ∀ i, i < M → mult (x i) = f i := by
    refine ⟨fun v => if h : ∃ i, i < M ∧ v = x i then f h.choose else 1, ?_, ?_⟩
    · intro v hv
      have h : ¬ ∃ i, i < M ∧ v = x i := by
        rintro ⟨i, hi, rfl⟩
        exact hxT i hi hv
      simp [h]
    · intro i hi
      have h : ∃ j, j < M ∧ x i = x j := ⟨i, hi, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact congrArg f (hxinj i hi _ h.choose_spec.1 h.choose_spec.2).symm
  obtain ⟨P, hPcard, hPdisj⟩ := exists_weighted_colouring L hL mult n
    (sum_le_of_isClique hABd h0SB hxT hxinj hchain hcross hcover hTn hfle hfpair hfA hfB1 hfB2
      hmultT hmultx)
  -- each vertex of `T` gets a single colour
  choose c hc using fun t : ↥T => Set.ncard_eq_one.mp ((hPcard t).trans (hmultT t t.2))
  have hcP : ∀ t : ↥T, c t ∈ P t := fun t => by
    rw [hc t]
    exact Set.mem_singleton _
  let col : (L.induce T).Coloring (Fin n) := SimpleGraph.Coloring.mk c fun {s t} hst h =>
    Set.disjoint_left.mp (hPdisj s t (SimpleGraph.induce_adj.mp hst)) (hcP s) (h ▸ hcP t)
  refine ⟨col, fun i => P (x i), fun i hi => (hPcard _).trans (hmultx i hi),
    fun i hi => hPdisj _ _ ((hchain i (by omega) (i + 1) hi).mpr (Or.inl rfl)), ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    have hadj : L.Adj (x 0) t := (hcross 0 (by omega) t t.2).mpr (Or.inl ⟨rfl, ht⟩)
    exact Set.disjoint_right.mp (hPdisj _ _ hadj) (hcP t)
  · intro i hiSB
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    have hadj : L.Adj (x i) t := (hcross i (hSBlt i hiSB) t t.2).mpr (Or.inr ⟨hiSB, ht⟩)
    exact Set.disjoint_right.mp (hPdisj _ _ hadj) (hcP t)

end PaperLib.PerfectGraph
