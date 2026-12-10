/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.TwoJoin.ChainBlowup
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Replication.EdgeDeleted
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Colouring a side with an odd marker path

Let `K` be a graph containing a set `X` and a path `P` from `p_A` to `p_B` off `X`, where `p_A` sees
exactly the vertices of `A ⊆ X`, `p_B` sees exactly those of `B ⊆ X`, and the interior of `P` has no
neighbour in `X`. Suppose `K` restricted to `X` and `P` is perfect. This is how one side of a 2-join
looks after the other side is replaced by a path. Let `T ⊆ X` and let `n` be at least the clique
number of `K` on `T` and `P`. This file shows that when `P` has odd length, `K` on `T` has a
colouring with `n` colours that uses exactly `a = ω(A ∩ T)` colours on `A`, exactly `b = ω(B ∩ T)`
colours on `B`, and has exactly `a + b - n` colours in common, or none if this is negative.

## Main results

* `exists_colouring_odd_marker`: the colouring
* `MarkerChain`, `exists_markerChain`: the path, seen as a chain next to `T`
* `exists_coloring_induce_of_subset`, `palette_alternate`: tools shared with the even case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Clique numbers transfer along a map that is a bijection between the two
vertex sets and preserves adjacency on them. -/
private theorem cliqueNum_map {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S₁ : Set V₁) (S₂ : Set V₂) (φ : V₁ → V₂)
    (hmaps : ∀ p, p ∈ S₁ → φ p ∈ S₂)
    (hinj : ∀ p ∈ S₁, ∀ q ∈ S₁, φ p = φ q → p = q)
    (hsurj : ∀ z ∈ S₂, ∃ p ∈ S₁, φ p = z)
    (hadj : ∀ p ∈ S₁, ∀ q ∈ S₁, (G₂.Adj (φ p) (φ q) ↔ G₁.Adj p q)) :
    (G₁.induce S₁).cliqueNum = (G₂.induce S₂).cliqueNum := by
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  classical
  have hbij : Set.BijOn φ S₁ S₂ :=
    ⟨hmaps, hinj, fun z hz => by obtain ⟨p, hp, hpz⟩ := hsurj z hz; exact ⟨p, hp, hpz⟩⟩
  let e : (G₁.induce S₁) ≃g (G₂.induce S₂) :=
    { hbij.equiv φ with
      map_rel_iff' := by
        intro α β
        exact hadj α.1 α.2 β.1 β.2 }
  exact SimpleGraph.cliqueNum_congr e

/-- Two disjoint sets of colours in `Fin n` have at most `n` colours in total. -/
theorem ncard_add_ncard_le_of_disjoint {n : ℕ} {S U : Set (Fin n)} (hd : Disjoint S U) :
    S.ncard + U.ncard ≤ n := by
  have h1 := Set.ncard_union_eq hd (Set.toFinite S) (Set.toFinite U)
  have h2 : (S ∪ U).ncard ≤ (Set.univ : Set (Fin n)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  omega

/-- If two disjoint sets of colours in `Fin n` have `n` colours in total, then the first is the
complement of the second. -/
theorem eq_compl_of_disjoint_of_ncard_add {n : ℕ} {S U : Set (Fin n)}
    (hd : Disjoint S U) (hsum : S.ncard + U.ncard = n) : S = Uᶜ := by
  have hsub : S ⊆ Uᶜ := fun z hz => Set.disjoint_left.mp hd hz
  have h1 := Set.ncard_union_eq (disjoint_compl_right (a := U)) (Set.toFinite U)
    (Set.toFinite Uᶜ)
  rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)

/-- Let `Pal 0, Pal 1, …` be sets of colours in `Fin n` such that, up to index `m`, consecutive
sets are disjoint and have `n` colours in total. Then up to index `m` the sets alternate between
`Pal 0` and its complement. -/
theorem palette_alternate {n m : ℕ} (Pal : ℕ → Set (Fin n))
    (hdisj : ∀ j, j < m → Disjoint (Pal j) (Pal (j + 1)))
    (hsum : ∀ j, j < m → (Pal j).ncard + (Pal (j + 1)).ncard = n) :
    ∀ i, i ≤ m → (i % 2 = 0 → Pal i = Pal 0) ∧ (i % 2 ≠ 0 → Pal i = (Pal 0)ᶜ) := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨fun _ => rfl, fun h => absurd (by norm_num : (0 : ℕ) % 2 = 0) h⟩
  | succ j ih =>
      intro hj
      obtain ⟨ihe, iho⟩ := ih (by omega)
      have hstep : Pal (j + 1) = (Pal j)ᶜ :=
        eq_compl_of_disjoint_of_ncard_add (hdisj j (by omega)).symm
          (by have := hsum j (by omega); omega)
      refine ⟨?_, ?_⟩
      · intro he
        rw [hstep, iho (by omega), compl_compl]
      · intro ho
        rw [hstep, ihe (by omega)]

/-- A chain `x 0, …, x (M - 1)` of length `M ≥ 2` in `L`, outside `T`, which covers every vertex
outside `T` and is an induced path. Its first vertex sees exactly `AA` in `T`, its last vertex sees
exactly `BB` in `T`, and its other vertices have no neighbour in `T`. This is how `T` and a marker
path look after the other side of a 2-join is replaced by the path. -/
structure MarkerChain {U : Type*} (L : SimpleGraph U) (T AA BB : Set U) (M : ℕ)
    (x : ℕ → U) : Prop where
  two_le : 2 ≤ M
  not_mem : ∀ i, i < M → x i ∉ T
  inj : ∀ i, i < M → ∀ j, j < M → x i = x j → i = j
  adj_iff : ∀ i, i < M → ∀ j, j < M → (L.Adj (x i) (x j) ↔ (i + 1 = j ∨ j + 1 = i))
  adj_iff_mem : ∀ i, i < M → ∀ t, t ∈ T →
    (L.Adj (x i) t ↔ ((i = 0 ∧ t ∈ AA) ∨ (i = M - 1 ∧ t ∈ BB)))
  cover : ∀ v : U, v ∈ T ∨ ∃ i, i < M ∧ v = x i

/-- In the path `0 - 1 - 2 - 3`, the chain `1, 2` is a marker chain for `T = {0, 3}`, with
`AA = {0}` and `BB = {3}`. -/
example : MarkerChain (SimpleGraph.pathGraph 4) {0, 3} {0} {3} 2
    (fun i => Fin.ofNat 4 (i + 1)) where
  two_le := le_rfl
  not_mem := by
    intro i hi
    interval_cases i <;> decide
  inj := by
    intro i hi j hj h
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd h (by decide)
  adj_iff := by
    intro i hi j hj
    interval_cases i <;> interval_cases j <;> decide
  adj_iff_mem := by
    intro i hi t ht
    rcases ht with rfl | rfl <;> interval_cases i <;> decide
  cover := by
    intro v
    fin_cases v
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨0, by norm_num, rfl⟩
    · exact Or.inr ⟨1, by norm_num, rfl⟩
    · exact Or.inl (Or.inr rfl)

/-- In `L` with a twin of `v` added and the edge between `u` and the twin deleted, two old vertices
are adjacent exactly when they are adjacent in `L`. -/
private theorem replicate_deleteEdges_adj_inl {U : Type*} (L : SimpleGraph U) (u v p q : U) :
    ((replicateVertex L v).deleteEdges {s(Sum.inl u, Sum.inr ())}).Adj (Sum.inl p) (Sum.inl q) ↔
      L.Adj p q := by
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · rintro ⟨h1, -⟩
    exact h1
  · intro h
    refine ⟨h, ?_⟩
    simp

/-- In `L` with a twin of `v` added and the edge between `u` and the twin deleted, an old vertex `p`
is adjacent to the twin exactly when `p` is `v` or adjacent to `v`, and `p ≠ u`. -/
private theorem replicate_deleteEdges_adj_inr {U : Type*} (L : SimpleGraph U) (u v p : U) :
    ((replicateVertex L v).deleteEdges {s(Sum.inl u, Sum.inr ())}).Adj (Sum.inl p) (Sum.inr ()) ↔
      ((p = v ∨ L.Adj p v) ∧ p ≠ u) := by
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro hc
    exact h2 (by rw [hc]; rfl)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro hc
    apply h2
    have hc' : s(Sum.inl p, (Sum.inr () : U ⊕ Unit)) = s(Sum.inl u, Sum.inr ()) := hc
    rw [Sym2.eq_iff] at hc'
    rcases hc' with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact Sum.inl_injective e1
    · exact absurd e1 (by simp)

/-- Extending a marker chain `x` by a twin of its last vertex, with the edge from the twin to
`x (M - 2)` deleted, gives an induced path `y 0, …, y M`. -/
private theorem replicate_chain_adj_iff {U : Type*} {L : SimpleGraph U} {T AA BB : Set U} {M : ℕ}
    {x : ℕ → U} (hx : MarkerChain L T AA BB M x) (y : ℕ → U ⊕ Unit)
    (hy1 : ∀ i, i < M → y i = Sum.inl (x i)) (hy2 : y M = Sum.inr ()) :
    ∀ i, i < M + 1 → ∀ j, j < M + 1 →
      (((replicateVertex L (x (M - 1))).deleteEdges {s(Sum.inl (x (M - 2)), Sum.inr ())}).Adj
        (y i) (y j) ↔ (i + 1 = j ∨ j + 1 = i)) := by
  have hM2 := hx.two_le
  have hM1lt : M - 1 < M := by omega
  have hM2lt : M - 2 < M := by omega
  intro i hi j hj
  by_cases hiM : i < M
  · by_cases hjM : j < M
    · rw [hy1 i hiM, hy1 j hjM, replicate_deleteEdges_adj_inl]
      exact hx.adj_iff i hiM j hjM
    · rw [hy1 i hiM, show j = M by omega, hy2, replicate_deleteEdges_adj_inr]
      constructor
      · rintro ⟨h1, h2⟩
        left
        rcases h1 with he | hadj
        · have := hx.inj i hiM (M - 1) hM1lt he
          omega
        · have h3 := (hx.adj_iff i hiM (M - 1) hM1lt).mp hadj
          have hne : i ≠ M - 2 := fun hc => h2 (by rw [hc])
          omega
      · intro h
        have hie : i = M - 1 := by omega
        refine ⟨Or.inl (by rw [hie]), ?_⟩
        intro hc
        have := hx.inj i hiM (M - 2) hM2lt hc
        omega
  · rw [show i = M by omega]
    by_cases hjM : j < M
    · rw [hy2, hy1 j hjM, SimpleGraph.adj_comm, replicate_deleteEdges_adj_inr]
      constructor
      · rintro ⟨h1, h2⟩
        right
        rcases h1 with he | hadj
        · have := hx.inj j hjM (M - 1) hM1lt he
          omega
        · have h3 := (hx.adj_iff j hjM (M - 1) hM1lt).mp hadj
          have hne : j ≠ M - 2 := fun hc => h2 (by rw [hc])
          omega
      · intro h
        have hje : j = M - 1 := by omega
        refine ⟨Or.inl (by rw [hje]), ?_⟩
        intro hc
        have := hx.inj j hjM (M - 2) hM2lt hc
        omega
    · rw [show j = M by omega, hy2]
      constructor
      · intro h
        exact ((h.ne) rfl).elim
      · intro h
        exact absurd h (by omega)

/-- In the extended chain `y` of `replicate_chain_adj_iff`, the first vertex sees exactly `AA` in
`T`, the last two see exactly `BB` in `T`, and the others have no neighbour in `T`. -/
private theorem replicate_chain_adj_iff_mem {U : Type*} {L : SimpleGraph U} {T AA BB : Set U}
    {M : ℕ} {x : ℕ → U} (hx : MarkerChain L T AA BB M x) (y : ℕ → U ⊕ Unit)
    (hy1 : ∀ i, i < M → y i = Sum.inl (x i)) (hy2 : y M = Sum.inr ()) :
    ∀ i, i < M + 1 → ∀ w, w ∈ T →
      (((replicateVertex L (x (M - 1))).deleteEdges {s(Sum.inl (x (M - 2)), Sum.inr ())}).Adj
        (y i) (Sum.inl w) ↔ ((i = 0 ∧ w ∈ AA) ∨ (i ∈ ({M - 1, M} : Set ℕ) ∧ w ∈ BB))) := by
  have hM2 := hx.two_le
  have hM1lt : M - 1 < M := by omega
  have hM2lt : M - 2 < M := by omega
  intro i hi w hw
  by_cases hiM : i < M
  · rw [hy1 i hiM, replicate_deleteEdges_adj_inl, hx.adj_iff_mem i hiM w hw]
    constructor
    · rintro (h | ⟨e, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl e, hb⟩
    · rintro (h | ⟨e, hb⟩)
      · exact Or.inl h
      · refine Or.inr ⟨?_, hb⟩
        have e' : i = M - 1 ∨ i = M := e
        rcases e' with e' | e'
        · exact e'
        · omega
  · rw [show i = M by omega]
    have hwv : w ≠ x (M - 1) := by
      intro hc
      apply hx.not_mem (M - 1) hM1lt
      rw [← hc]
      exact hw
    have hwu : w ≠ x (M - 2) := by
      intro hc
      apply hx.not_mem (M - 2) hM2lt
      rw [← hc]
      exact hw
    rw [hy2, SimpleGraph.adj_comm, replicate_deleteEdges_adj_inr]
    constructor
    · rintro ⟨h1 | h1, -⟩
      · exact absurd h1 hwv
      · refine Or.inr ⟨Or.inr rfl, ?_⟩
        rcases (hx.adj_iff_mem (M - 1) hM1lt w hw).mp h1.symm with ⟨e, -⟩ | ⟨-, hb⟩
        · omega
        · exact hb
    · rintro (⟨e, -⟩ | ⟨-, hb⟩)
      · omega
      · exact ⟨Or.inr ((hx.adj_iff_mem (M - 1) hM1lt w hw).mpr (Or.inr ⟨rfl, hb⟩)).symm, hwu⟩

/-- Deleting the edge between `x (M - 2)` and the twin of `x (M - 1)` from the replication of
`x (M - 1)` preserves perfection of `L`. -/
private theorem replicate_last_isPerfect {U : Type*} [Finite U] {L : SimpleGraph U}
    (hL : L.IsPerfect) {T AA BB : Set U} (hABd : Disjoint AA BB) {M : ℕ} {x : ℕ → U}
    (hx : MarkerChain L T AA BB M x) :
    ((replicateVertex L (x (M - 1))).deleteEdges
      {s(Sum.inl (x (M - 2)), Sum.inr ())}).IsPerfect := by
  have hM2 := hx.two_le
  have hM1lt : M - 1 < M := by omega
  have hM2lt : M - 2 < M := by omega
  have huv : L.Adj (x (M - 2)) (x (M - 1)) :=
    (hx.adj_iff (M - 2) hM2lt (M - 1) hM1lt).mpr (Or.inl (by omega))
  refine isPerfect_replicate_deleteEdge L (x (M - 2)) (x (M - 1)) huv (fun w hwu hwv => ?_) hL
  rcases hx.cover w with hwT | ⟨j, hj, rfl⟩
  · have h1 := (hx.adj_iff_mem (M - 2) hM2lt w hwT).mp hwu.symm
    have h2 := (hx.adj_iff_mem (M - 1) hM1lt w hwT).mp hwv.symm
    rcases h1 with ⟨e1, ha⟩ | ⟨e1, -⟩
    · rcases h2 with ⟨e2, -⟩ | ⟨-, hb⟩
      · omega
      · exact (Set.disjoint_left.mp hABd ha) hb
    · omega
  · have h1 := (hx.adj_iff j hj (M - 2) hM2lt).mp hwu
    have h2 := (hx.adj_iff j hj (M - 1) hM1lt).mp hwv
    omega

/-- Pulls a colouring on `Sum.inl '' T` in a graph `L2` back to `L.induce T` while preserving
boundary colour images. -/
private theorem transport_coloring_inl {U : Type*} {L : SimpleGraph U}
    {L2 : SimpleGraph (U ⊕ Unit)} {T : Set U} {n : ℕ}
    (hinl : ∀ p q : U, L2.Adj (Sum.inl p) (Sum.inl q) ↔ L.Adj p q)
    (col : (L2.induce (Sum.inl '' T)).Coloring (Fin n)) :
    ∃ colT : (L.induce T).Coloring (Fin n),
      ∀ C : Set U, colT '' {v : T | (v : U) ∈ C} =
        col '' {z : Sum.inl '' T | (z : U ⊕ Unit) ∈ Sum.inl '' C} := by
  let colT : (L.induce T).Coloring (Fin n) :=
    SimpleGraph.Coloring.mk (fun t => col ⟨Sum.inl t, (t : U), t.2, rfl⟩)
      (fun hst => col.valid ((hinl _ _).mpr hst))
  refine ⟨colT, fun C => ?_⟩
  ext c
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨Sum.inl t, (t : U), t.2, rfl⟩, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨⟨_, w, hwT, rfl⟩, ⟨w', hw'C, hw'⟩, rfl⟩
    have hww : w' = w := Sum.inl_injective hw'
    subst hww
    exact ⟨⟨w', hwT⟩, hw'C, rfl⟩

/-- Let `x` be a marker chain in a perfect graph `L`, and let `g` be weights on the indices `0, …,
M` that meet the conditions of `exists_colouring_chain_blowup` for the chain extended by a twin of
its last vertex, as in `replicate_chain_adj_iff`. Then `L` on `T` has a colouring with palettes
`Pal i` of sizes `g i` as in that lemma. -/
private theorem exists_colouring_replicate_last {U : Type*} [Finite U] {L : SimpleGraph U}
    (hL : L.IsPerfect) {T AA BB : Set U} (hABd : Disjoint AA BB) {M : ℕ} {x : ℕ → U}
    (hx : MarkerChain L T AA BB M x) (n : ℕ) (g : ℕ → ℕ)
    (hTn : (L.induce T).cliqueNum ≤ n) (hgle : ∀ i, i < M + 1 → g i ≤ n)
    (hgpair : ∀ i, i + 1 < M + 1 → g i + g (i + 1) ≤ n)
    (hgA : g 0 + (L.induce AA).cliqueNum ≤ n)
    (hgB1 : g (M - 1) + (L.induce BB).cliqueNum ≤ n) (hgB2 : g M + (L.induce BB).cliqueNum ≤ n)
    (hgB12 : g (M - 1) + g M + (L.induce BB).cliqueNum ≤ n) :
    ∃ (col : (L.induce T).Coloring (Fin n)) (Pal : ℕ → Set (Fin n)),
      (∀ i, i < M + 1 → (Pal i).ncard = g i) ∧
      (∀ i, i + 1 < M + 1 → Disjoint (Pal i) (Pal (i + 1))) ∧
      Disjoint (col '' {v : T | (v : U) ∈ AA}) (Pal 0) ∧
      Disjoint (col '' {v : T | (v : U) ∈ BB}) (Pal (M - 1)) ∧
      Disjoint (col '' {v : T | (v : U) ∈ BB}) (Pal M) := by
  have hM2 := hx.two_le
  set L2 : SimpleGraph (U ⊕ Unit) :=
    (replicateVertex L (x (M - 1))).deleteEdges {s(Sum.inl (x (M - 2)), Sum.inr ())}
  have hLperf2 : L2.IsPerfect := replicate_last_isPerfect hL hABd hx
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℕ → (U ⊕ Unit),
      (∀ i, i < M → y i = Sum.inl (x i)) ∧ y M = Sum.inr () :=
    ⟨fun i => if i < M then Sum.inl (x i) else Sum.inr (),
      fun i hi => by dsimp only; rw [ite_eq_left hi], by dsimp only; rw [ite_eq_right (by omega)]⟩
  have hinl : ∀ p q : U, L2.Adj (Sum.inl p) (Sum.inl q) ↔ L.Adj p q :=
    replicate_deleteEdges_adj_inl L _ _
  have hcn : ∀ S : Set U, (L2.induce (Sum.inl '' S)).cliqueNum = (L.induce S).cliqueNum := fun S =>
    (cliqueNum_map L L2 S (Sum.inl '' S) Sum.inl (fun p hp => ⟨p, hp, rfl⟩)
      (fun _ _ _ _ h => Sum.inl_injective h) (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩)
      (fun p _ q _ => hinl p q)).symm
  have hxT2 : ∀ i, i < M + 1 → y i ∉ Sum.inl '' T := fun i hi hmem => by
    by_cases hiM : i < M
    · rw [hy1 i hiM, Sum.inl_injective.mem_set_image] at hmem; exact hx.not_mem i hiM hmem
    · rw [show i = M by omega, hy2] at hmem; simp at hmem
  have hxinj2 : ∀ i, i < M + 1 → ∀ j, j < M + 1 → y i = y j → i = j := fun i hi j hj h => by
    by_cases hiM : i < M <;> by_cases hjM : j < M
    · rw [hy1 i hiM, hy1 j hjM] at h; exact hx.inj i hiM j hjM (Sum.inl_injective h)
    · rw [hy1 i hiM, show j = M by omega, hy2] at h; exact absurd h (by simp)
    · rw [show i = M by omega, hy2, hy1 j hjM] at h; exact absurd h (by simp)
    · omega
  have hcover2 : ∀ z : U ⊕ Unit, z ∈ Sum.inl '' T ∨ ∃ i, i < M + 1 ∧ z = y i := by
    rintro (w | ⟨⟩)
    · rcases hx.cover w with h | ⟨i, hi, rfl⟩
      · exact Or.inl ⟨w, h, rfl⟩
      · exact Or.inr ⟨i, by omega, by rw [hy1 i hi]⟩
    · exact Or.inr ⟨M, by omega, by rw [hy2]⟩
  have hcross2 : ∀ i, i < M + 1 → ∀ t, t ∈ Sum.inl '' T →
      (L2.Adj (y i) t ↔ ((i = 0 ∧ t ∈ Sum.inl '' AA) ∨
        (i ∈ ({M - 1, M} : Set ℕ) ∧ t ∈ Sum.inl '' BB))) := by
    rintro i hi _ ⟨w, hw, rfl⟩
    rw [Sum.inl_injective.mem_set_image, Sum.inl_injective.mem_set_image]
    exact replicate_chain_adj_iff_mem hx y hy1 hy2 i hi w hw
  obtain ⟨col, Pal, hsize, hdisjP, hdisjA, hdisjB⟩ :=
    exists_colouring_chain_blowup L2 hLperf2 (Sum.inl '' T) (Sum.inl '' AA) (Sum.inl '' BB)
      ((Set.disjoint_image_iff Sum.inl_injective).mpr hABd) (M + 1) (by omega) y
      ({M - 1, M} : Set ℕ)
      (fun hc => by have : (0 : ℕ) = M - 1 ∨ (0 : ℕ) = M := hc; omega)
      (fun i hi => by have : i = M - 1 ∨ i = M := hi; omega)
      hxT2 hxinj2 (replicate_chain_adj_iff hx y hy1 hy2) hcross2 hcover2 n g
      (by rw [hcn]; exact hTn) hgle hgpair (by rw [hcn]; exact hgA)
      (fun i hi => by
        have hi' : i = M - 1 ∨ i = M := hi; rw [hcn]
        rcases hi' with h | h <;> rw [h]; exacts [hgB1, hgB2])
      (fun i hi hi2 => by
        have hi' : i = M - 1 ∨ i = M := hi
        have hi2' : i + 1 = M - 1 ∨ i + 1 = M := hi2
        rw [hcn]
        rcases hi' with h | h
        · rw [h, show M - 1 + 1 = M from by omega]; exact hgB12
        · omega)
  obtain ⟨colT, himg⟩ := transport_coloring_inl hinl col
  exact ⟨colT, Pal, hsize, hdisjP, by rw [himg]; exact hdisjA,
    by rw [himg]; exact hdisjB (M - 1) (Or.inl rfl), by rw [himg]; exact hdisjB M (Or.inr rfl)⟩

/-- The case `a + b < n` of `exists_colouring_odd_marker`, for a marker chain in a perfect graph
`L`, where `a` and `b` are the clique numbers of `L` on `AA` and on `BB`. The chain is extended by a
twin of its last vertex before the weights are chosen. -/
private theorem exists_colouring_chain_of_lt {U : Type*} [Finite U] {L : SimpleGraph U}
    (hL : L.IsPerfect) {T AA BB : Set U} (hABd : Disjoint AA BB) (hAT : AA ⊆ T) (hBT : BB ⊆ T)
    {M : ℕ} {x : ℕ → U} (hx : MarkerChain L T AA BB M x) (hMpar : M % 2 = 0) {n a b : ℕ}
    (hTn : (L.induce T).cliqueNum ≤ n) (ha : (L.induce AA).cliqueNum = a)
    (hb : (L.induce BB).cliqueNum = b) (hlt : a + b < n) :
    ∃ col : (L.induce T).Coloring (Fin n),
      (col '' {v : T | (v : U) ∈ AA}).ncard = a ∧ (col '' {v : T | (v : U) ∈ BB}).ncard = b ∧
      ((col '' {v : T | (v : U) ∈ AA}) ∩ (col '' {v : T | (v : U) ∈ BB})).ncard
        = a + b - n := by
  have hM2 := hx.two_le
  -- the multiplicity schedule of 8.1.a
  obtain ⟨g, hgeq⟩ : ∃ g : ℕ → ℕ, ∀ i,
      g i = (if i = M then n - a - b else if i % 2 = 0 then n - a else a) := ⟨_, fun _ => rfl⟩
  have hg0 : g 0 = n - a := by rw [hgeq, ite_eq_right (by omega), ite_eq_left (by norm_num)]
  have hgM : g M = n - a - b := by rw [hgeq, ite_eq_left rfl]
  have hgM1 : g (M - 1) = a := by rw [hgeq, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hgeven : ∀ i, i ≠ M → i % 2 = 0 → g i = n - a := by
    intro i h1 h2
    rw [hgeq, ite_eq_right h1, ite_eq_left h2]
  have hgodd : ∀ i, i ≠ M → i % 2 ≠ 0 → g i = a := by
    intro i h1 h2
    rw [hgeq, ite_eq_right h1, ite_eq_right h2]
  have hgle : ∀ i, i < M + 1 → g i ≤ n := by
    intro i _
    rw [hgeq]
    by_cases h1 : i = M
    · rw [ite_eq_left h1]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : i % 2 = 0
      · rw [ite_eq_left h2]
        omega
      · rw [ite_eq_right h2]
        omega
  have hgpairEq : ∀ i, i + 1 ≤ M - 1 → g i + g (i + 1) = n := by
    intro i hi
    have h1 : i ≠ M := by omega
    have h2 : i + 1 ≠ M := by omega
    by_cases he : i % 2 = 0
    · rw [hgeven i h1 he, hgodd (i + 1) h2 (by omega)]
      omega
    · rw [hgodd i h1 he, hgeven (i + 1) h2 (by omega)]
      omega
  have hgpair : ∀ i, i + 1 < M + 1 → g i + g (i + 1) ≤ n := by
    intro i hi
    by_cases hlc : i + 1 = M
    · have hie : i = M - 1 := by omega
      have hsucc : M - 1 + 1 = M := by omega
      rw [hie, hgM1, hsucc, hgM]
      omega
    · have := hgpairEq i (by omega)
      omega
  obtain ⟨col, Pal, hsize, hdisjP, hdA, hdB1, hdB2⟩ :=
    exists_colouring_replicate_last hL hABd hx n g hTn hgle hgpair
      (by rw [hg0, ha]; omega) (by rw [hgM1, hb]; omega) (by rw [hgM, hb]; omega)
      (by rw [hgM1, hgM, hb]; omega)
  -- palette arithmetic
  have hle : ∀ C ⊆ T, (L.induce C).cliqueNum ≤ (col '' {v : T | (v : U) ∈ C}).ncard := by
    intro C hC
    have h := cliqueNum_induce_le_ncard_image L T C col
    rwa [Set.inter_eq_left.mpr hC] at h
  have hAge : a ≤ (col '' {v : T | (v : U) ∈ AA}).ncard := ha ▸ hle AA hAT
  have hBge : b ≤ (col '' {v : T | (v : U) ∈ BB}).ncard := hb ▸ hle BB hBT
  have hPal0 : (Pal 0).ncard = n - a := by rw [hsize 0 (by omega), hg0]
  have hPalM1 : (Pal (M - 1)).ncard = a := by rw [hsize (M - 1) (by omega), hgM1]
  have hPalM : (Pal M).ncard = n - a - b := by rw [hsize M (by omega), hgM]
  have hAcard : (col '' {v : T | (v : U) ∈ AA}).ncard = a := by
    have := ncard_add_ncard_le_of_disjoint hdA
    omega
  have hddM : Disjoint (Pal (M - 1)) (Pal M) := by
    have h := hdisjP (M - 1) (by omega)
    rwa [show M - 1 + 1 = M from by omega] at h
  have hBcard : (col '' {v : T | (v : U) ∈ BB}).ncard = b := by
    have h1 := Set.ncard_union_eq hddM (Set.toFinite _) (Set.toFinite _)
    have h2 := ncard_add_ncard_le_of_disjoint (Disjoint.union_right hdB1 hdB2)
    omega
  have hAeq : col '' {v : T | (v : U) ∈ AA} = (Pal 0)ᶜ :=
    eq_compl_of_disjoint_of_ncard_add hdA (by rw [hAcard, hPal0]; omega)
  have hPalM1eq : Pal (M - 1) = (Pal 0)ᶜ :=
    (palette_alternate Pal (fun j hj => hdisjP j (by omega))
      (fun j hj => by
        rw [hsize j (by omega), hsize (j + 1) (by omega)]
        exact hgpairEq j (by omega))
      (M - 1) le_rfl).2 (by omega)
  refine ⟨col, hAcard, hBcard, ?_⟩
  have hinter : (col '' {v : T | (v : U) ∈ AA}) ∩ (col '' {v : T | (v : U) ∈ BB}) = ∅ := by
    rw [hAeq, ← hPalM1eq, Set.eq_empty_iff_forall_notMem]
    intro z hz
    exact (Set.disjoint_right.mp hdB1) hz.1 hz.2
  rw [hinter, Set.ncard_empty]
  omega

/-- The alternating multiplicity schedule for an odd marker path when `n ≤ a + b`. -/
private lemma odd_le_schedule_bounds {M n a b : ℕ} (hM2 : 2 ≤ M) (hMpar : M % 2 = 0)
    (han : a ≤ n) (hbn : b ≤ n) (hge : n ≤ a + b) :
    ∃ f : ℕ → ℕ, f 0 = n - a ∧ f (M - 1) = n - b ∧
      (∀ i, i < M → f i ≤ n) ∧
      (∀ i, i + 1 ≤ M - 2 → f i + f (i + 1) = n) ∧
      (∀ i, i + 1 < M → f i + f (i + 1) ≤ n) := by
  let f : ℕ → ℕ := fun i => if i = M - 1 then n - b else if i % 2 = 0 then n - a else a
  have hf0 : f 0 = n - a := by simp only [f, ite_eq_right (by omega : (0 : ℕ) ≠ M - 1)]; norm_num
  have hflast : f (M - 1) = n - b := by simp only [f, ite_true]
  have hfpairEq : ∀ i, i + 1 ≤ M - 2 → f i + f (i + 1) = n := fun i hi => by
    dsimp only [f]
    rw [ite_eq_right (by omega : i ≠ M - 1), ite_eq_right (by omega : i + 1 ≠ M - 1)]
    by_cases he : i % 2 = 0
    · rw [ite_eq_left he, ite_eq_right (by omega : (i + 1) % 2 ≠ 0)]; omega
    · rw [ite_eq_right he, ite_eq_left (by omega : (i + 1) % 2 = 0)]; omega
  refine ⟨f, hf0, hflast, fun i _ => by dsimp only [f]; split <;> [omega; (split <;> omega)],
    hfpairEq, fun i hi => ?_⟩
  by_cases hlc : i + 1 = M - 1
  · have hfi : f i = n - a := by
      dsimp only [f]
      rw [ite_eq_right (by omega : i ≠ M - 1), ite_eq_left (by omega : i % 2 = 0)]
    rw [hfi, hlc, hflast]; omega
  · have := hfpairEq i (by omega); omega

/-- The case `n ≤ a + b` of `exists_colouring_odd_marker`, for a marker chain in a perfect graph
`L`, where `a` and `b` are the clique numbers of `L` on `AA` and on `BB`. -/
private theorem exists_colouring_chain_of_le {U : Type*} [Finite U] {L : SimpleGraph U}
    (hL : L.IsPerfect) {T AA BB : Set U} (hABd : Disjoint AA BB) (hAT : AA ⊆ T) (hBT : BB ⊆ T)
    {M : ℕ} {x : ℕ → U} (hx : MarkerChain L T AA BB M x) (hMpar : M % 2 = 0) {n a b : ℕ}
    (hTn : (L.induce T).cliqueNum ≤ n) (ha : (L.induce AA).cliqueNum = a)
    (hb : (L.induce BB).cliqueNum = b) (han : a ≤ n) (hbn : b ≤ n) (hge : n ≤ a + b) :
    ∃ col : (L.induce T).Coloring (Fin n),
      (col '' {v : T | (v : U) ∈ AA}).ncard = a ∧ (col '' {v : T | (v : U) ∈ BB}).ncard = b ∧
      ((col '' {v : T | (v : U) ∈ AA}) ∩ (col '' {v : T | (v : U) ∈ BB})).ncard
        = a + b - n := by
  have hM2 := hx.two_le
  obtain ⟨f, hf0, hflast, hfle, hfpairEq, hfpair⟩ :=
    odd_le_schedule_bounds hM2 hMpar han hbn hge
  obtain ⟨col, Pal, hsize, hdisjP, hdA, hdisjB⟩ :=
    exists_colouring_chain_blowup L hL T AA BB hABd M (by omega) x ({M - 1} : Set ℕ)
      (by intro hc; have h0 : (0 : ℕ) = M - 1 := hc; omega)
      (by intro i hi; have h0 : i = M - 1 := hi; omega)
      hx.not_mem hx.inj hx.adj_iff hx.adj_iff_mem hx.cover n f hTn hfle hfpair
      (by rw [hf0, ha]; omega)
      (by intro i hi; have h0 : i = M - 1 := hi; rw [h0, hflast, hb]; omega)
      (by intro i hi hi2; have h0 : i = M - 1 := hi; have h1 : i + 1 = M - 1 := hi2; omega)
  have hdB : Disjoint (col '' {v : T | (v : U) ∈ BB}) (Pal (M - 1)) := hdisjB (M - 1) rfl
  have hle : ∀ C ⊆ T, (L.induce C).cliqueNum ≤ (col '' {v : T | (v : U) ∈ C}).ncard :=
    fun C hC => by
      have h := cliqueNum_induce_le_ncard_image L T C col; rwa [Set.inter_eq_left.mpr hC] at h
  have hAge : a ≤ (col '' {v : T | (v : U) ∈ AA}).ncard := ha ▸ hle AA hAT
  have hBge : b ≤ (col '' {v : T | (v : U) ∈ BB}).ncard := hb ▸ hle BB hBT
  have hPal0 : (Pal 0).ncard = n - a := by rw [hsize 0 (by omega), hf0]
  have hPalL : (Pal (M - 1)).ncard = n - b := by rw [hsize (M - 1) (by omega), hflast]
  have hAcard : (col '' {v : T | (v : U) ∈ AA}).ncard = a := by
    have := ncard_add_ncard_le_of_disjoint hdA; omega
  have hBcard : (col '' {v : T | (v : U) ∈ BB}).ncard = b := by
    have := ncard_add_ncard_le_of_disjoint hdB; omega
  have hAeq : col '' {v : T | (v : U) ∈ AA} = (Pal 0)ᶜ :=
    eq_compl_of_disjoint_of_ncard_add hdA (by rw [hAcard, hPal0]; omega)
  have hBeq : col '' {v : T | (v : U) ∈ BB} = (Pal (M - 1))ᶜ :=
    eq_compl_of_disjoint_of_ncard_add hdB (by rw [hBcard, hPalL]; omega)
  have hPalM2 : Pal (M - 2) = Pal 0 :=
    (palette_alternate Pal (fun j hj => hdisjP j (by omega))
      (fun j hj => by
        rw [hsize j (by omega), hsize (j + 1) (by omega)]; exact hfpairEq j (by omega))
      (M - 2) le_rfl).1 (by omega)
  have hdd : Disjoint (Pal (M - 2)) (Pal (M - 1)) := by
    have h := hdisjP (M - 2) (by omega); rwa [show M - 2 + 1 = M - 1 from by omega] at h
  have hsubBA : Pal (M - 1) ⊆ col '' {v : T | (v : U) ∈ AA} := by
    rw [hAeq, ← hPalM2]; exact fun _ hz => (Set.disjoint_right.mp hdd) hz
  refine ⟨col, hAcard, hBcard, ?_⟩
  have hinter : (col '' {v : T | (v : U) ∈ AA}) ∩ (col '' {v : T | (v : U) ∈ BB}) =
      (col '' {v : T | (v : U) ∈ AA}) \ Pal (M - 1) := by rw [hBeq, Set.sdiff_eq]
  rw [hinter, Set.ncard_sdiff hsubBA (Set.toFinite _), hAcard, hPalL]; omega

/-- A path `P` of positive length off `X`, whose ends see exactly `A` and `B` in `X` and whose
interior has no neighbour in `X`, gives a marker chain in `K` on `T ∪ V(P)` for every `T ⊆ X`: the
vertices of `P` in order. -/
theorem exists_markerChain {W : Type*} (K : SimpleGraph W) (X A B : Set W)
    (P : List W) (pA pB : W) (hP : IsPathFrom K P pA pB) (hPX : Disjoint X {v : W | v ∈ P})
    (hpA : ∀ x ∈ X, K.Adj pA x ↔ x ∈ A) (hpB : ∀ x ∈ X, K.Adj pB x ↔ x ∈ B)
    (hinternal : ∀ v ∈ interior P, ∀ x ∈ X, ¬ K.Adj v x) (T : Set W) (hT : T ⊆ X)
    (hPpos : 1 ≤ pathLength P) :
    ∃ x : ℕ → ↥(T ∪ {v : W | v ∈ P}),
      MarkerChain (K.induce (T ∪ {v : W | v ∈ P})) {v | (v : W) ∈ T} {v | (v : W) ∈ A ∩ T}
        {v | (v : W) ∈ B ∩ T} P.length x := by
  classical
  set Y : Set W := T ∪ {v : W | v ∈ P} with hY
  have hYmem : ∀ w : W, (w ∈ T ∨ w ∈ P) → w ∈ Y := by
    intro w h
    rw [hY]
    exact h
  have hYcases : ∀ v : ↥Y, (v : W) ∈ T ∨ (v : W) ∈ P := by
    intro v
    have h : (v : W) ∈ T ∪ {w : W | w ∈ P} := by rw [← hY]; exact v.2
    exact h
  set M : ℕ := P.length with hMdef
  have hplen : 0 < M := path_length_pos hP.1
  have hlen : pathLength P = M - 1 := rfl
  have hM2 : 2 ≤ M := by omega
  have hmemP : ∀ (i : ℕ) (hi : i < M), (P[i]'hi) ∈ Y :=
    fun i hi => hYmem _ (Or.inr (List.getElem_mem hi))
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ↥Y, ∀ (i : ℕ) (hi : i < M), ((x i : ↥Y) : W) = P[i]'hi := by
    refine ⟨fun i => if h : i < M then ⟨P[i]'h, hmemP i h⟩ else ⟨P[0]'hplen, hmemP 0 hplen⟩, ?_⟩
    intro i hi
    dsimp only
    rw [dite_eq_left hi]
  set T' : Set ↥Y := {v : ↥Y | (v : W) ∈ T} with hT'def
  set AA : Set ↥Y := {v : ↥Y | (v : W) ∈ A ∩ T} with hAAdef
  set BB : Set ↥Y := {v : ↥Y | (v : W) ∈ B ∩ T} with hBBdef
  have hxT : ∀ i, i < M → x i ∉ T' := by
    intro i hi hmem
    have h1 : ((x i : ↥Y) : W) ∈ T := hmem
    have h2 : ((x i : ↥Y) : W) ∈ P := by rw [hx i hi]; exact List.getElem_mem hi
    exact (Set.disjoint_left.mp hPX (hT h1)) h2
  have hxinj : ∀ i, i < M → ∀ j, j < M → x i = x j → i = j := by
    intro i hi j hj h
    by_contra hij
    have h1 : (P[i]'hi) = (P[j]'hj) := by rw [← hx i hi, ← hx j hj, h]
    exact (path_ne_of_ne_index hP.1 hi hj hij) h1
  have hchain : ∀ i, i < M → ∀ j, j < M →
      ((K.induce Y).Adj (x i) (x j) ↔ (i + 1 = j ∨ j + 1 = i)) := by
    intro i hi j hj
    rw [SimpleGraph.induce_adj, hx i hi, hx j hj]
    exact hP.adj_iff i j hi hj
  have hcover : ∀ v : ↥Y, v ∈ T' ∨ ∃ i, i < M ∧ v = x i := by
    intro v
    rcases hYcases v with h | h
    · exact Or.inl h
    · obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp h
      exact Or.inr ⟨i, hi, Subtype.ext (by rw [hx i hi]; exact hiv.symm)⟩
  have h0P : (P[0]'hplen) = pA :=
    getElem_zero_of_head? hP.2.1 hplen
  have hlastP : (P[M - 1]'(by omega)) = pB :=
    getElem_last_of_getLast? hP.2.2 hplen
  have hcross0 : ∀ i, i < M → ∀ t, t ∈ T' →
      ((K.induce Y).Adj (x i) t ↔ ((i = 0 ∧ t ∈ AA) ∨ (i = M - 1 ∧ t ∈ BB))) := by
    intro i hi t ht
    have htT : ((t : ↥Y) : W) ∈ T := ht
    have htX : ((t : ↥Y) : W) ∈ X := hT htT
    have hshow : (K.induce Y).Adj (x i) t ↔ K.Adj (P[i]'hi) ((t : ↥Y) : W) := by
      rw [SimpleGraph.induce_adj, hx i hi]
    rw [hshow]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [show (P[0]'hi) = pA from h0P]
      constructor
      · intro hadj
        exact Or.inl ⟨rfl, ⟨(hpA _ htX).mp hadj, htT⟩⟩
      · intro hor
        rcases hor with ⟨-, hmem⟩ | ⟨he, -⟩
        · exact (hpA _ htX).mpr (hmem : ((t : ↥Y) : W) ∈ A ∩ T).1
        · omega
    · by_cases hlc : i = M - 1
      · subst hlc
        rw [show (P[M - 1]'hi) = pB from hlastP]
        constructor
        · intro hadj
          exact Or.inr ⟨rfl, ⟨(hpB _ htX).mp hadj, htT⟩⟩
        · intro hor
          rcases hor with ⟨he, -⟩ | ⟨-, hmem⟩
          · omega
          · exact (hpB _ htX).mpr (hmem : ((t : ↥Y) : W) ∈ B ∩ T).1
      · have hint : (P[i]'hi) ∈ interior P :=
          getElem_mem_interior hP.1 hi (by omega)
              (by omega)
        constructor
        · intro hadj
          exact absurd hadj (hinternal _ hint _ htX)
        · intro hor
          rcases hor with ⟨he, -⟩ | ⟨he, -⟩
          · omega
          · exact absurd he hlc
  exact ⟨x, ⟨hM2, hxT, hxinj, hchain, hcross0, hcover⟩⟩

/-- A colouring of `K` on `Y`, restricted to `T ⊆ Y`, gives a colouring of `K` on `T` with the same
colour sets. -/
theorem exists_coloring_induce_of_subset {W α : Type*} (K : SimpleGraph W) {T Y : Set W}
    (hTY : T ⊆ Y) (col : ((K.induce Y).induce {v : Y | (v : W) ∈ T}).Coloring α) :
    ∃ colT : (K.induce T).Coloring α, ∀ C : Set W,
      colT '' {v : T | (v : W) ∈ C} = col '' {v | ((v : Y) : W) ∈ C ∩ T} := by
  refine ⟨SimpleGraph.Coloring.mk (fun t => col ⟨⟨t, hTY t.2⟩, t.2⟩) (fun hst => col.valid hst),
    ?_⟩
  intro C
  ext c
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨⟨t, hTY t.2⟩, t.2⟩, ⟨ht, t.2⟩, rfl⟩
  · rintro ⟨⟨⟨w, hwY⟩, hwT⟩, ⟨hwC, -⟩, rfl⟩
    exact ⟨⟨w, hwT⟩, hwC, rfl⟩

/-- Let `K` restricted to `X` and the path `P` be perfect, where `P` has odd length and its ends see
exactly `A` and `B` in `X`. Let `T ⊆ X` and let `n` be at least the clique number of `K` on `T ∪
V(P)`. Then `K` on `T` has a colouring with `n` colours using exactly `ω(A ∩ T)` colours on `A ∩ T`
and `ω(B ∩ T)` colours on `B ∩ T`, with exactly `ω(A ∩ T) + ω(B ∩ T) - n` colours used on both,
where the subtraction is truncated at zero. -/
theorem exists_colouring_odd_marker
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (X A B : Set W)
    (hAB : Disjoint A B)
    (P : List W) (pA pB : W)
    (hP : IsPathFrom K P pA pB)
    (hPX : Disjoint X {v : W | v ∈ P})
    (hpA : ∀ x ∈ X, K.Adj pA x ↔ x ∈ A)
    (hpB : ∀ x ∈ X, K.Adj pB x ↔ x ∈ B)
    (hinternal : ∀ v ∈ interior P, ∀ x ∈ X, ¬ K.Adj v x)
    (hperfect : (K.induce (X ∪ {v : W | v ∈ P})).IsPerfect)
    (T : Set W) (hT : T ⊆ X) (n : ℕ)
    (hn : (K.induce (T ∪ {v : W | v ∈ P})).cliqueNum ≤ n)
    (hodd : Odd (pathLength P)) :
    ∃ col : (K.induce T).Coloring (Fin n),
      (col '' {v : T | (v : W) ∈ A}).ncard = (K.induce (A ∩ T)).cliqueNum ∧
      (col '' {v : T | (v : W) ∈ B}).ncard = (K.induce (B ∩ T)).cliqueNum ∧
      ((col '' {v : T | (v : W) ∈ A}) ∩ (col '' {v : T | (v : W) ∈ B})).ncard
        = (K.induce (A ∩ T)).cliqueNum + (K.induce (B ∩ T)).cliqueNum - n := by
  have := Fintype.ofFinite W
  classical
  set Y : Set W := T ∪ {v : W | v ∈ P} with hY
  have : Fintype ↥Y := Fintype.ofFinite _
  have : DecidableEq ↥Y := Classical.decEq _
  have hYcases : ∀ v : ↥Y, (v : W) ∈ T ∨ (v : W) ∈ P := by
    intro v
    have h : (v : W) ∈ T ∪ {w : W | w ∈ P} := by rw [← hY]; exact v.2
    exact h
  have hYsub : Y ⊆ X ∪ {v : W | v ∈ P} := by
    intro w hw
    rcases hYcases ⟨w, hw⟩ with h | h
    · exact Or.inl (hT h)
    · exact Or.inr h
  have hLperf : (K.induce Y).IsPerfect :=
    isPerfect_induce_of_subset K hYsub hperfect
  have hlen : pathLength P = P.length - 1 := rfl
  obtain ⟨x, hxc⟩ := exists_markerChain K X A B P pA pB hP hPX hpA hpB hinternal T hT
    (by obtain ⟨r, hr⟩ := hodd; omega)
  have hMpar : P.length % 2 = 0 := by obtain ⟨r, hr⟩ := hodd; omega
  set T' : Set ↥Y := {v : ↥Y | (v : W) ∈ T} with hT'def
  set AA : Set ↥Y := {v : ↥Y | (v : W) ∈ A ∩ T} with hAAdef
  set BB : Set ↥Y := {v : ↥Y | (v : W) ∈ B ∩ T} with hBBdef
  set a : ℕ := (K.induce (A ∩ T)).cliqueNum with hadef
  set b : ℕ := (K.induce (B ∩ T)).cliqueNum with hbdef
  have hABd : Disjoint AA BB := by
    rw [Set.disjoint_left]
    intro v hv hv2
    exact (Set.disjoint_left.mp hAB (hv : ((v : ↥Y) : W) ∈ A ∩ T).1)
      (hv2 : ((v : ↥Y) : W) ∈ B ∩ T).1
  have hTsubY : T ⊆ Y := by rw [hY]; exact Set.subset_union_left
  have hAsubY : A ∩ T ⊆ Y := Set.inter_subset_right.trans hTsubY
  have hBsubY : B ∩ T ⊆ Y := Set.inter_subset_right.trans hTsubY
  have hcnT : ((K.induce Y).induce T').cliqueNum = (K.induce T).cliqueNum :=
    cliqueNum_induce_induce K hTsubY
  have hcnA : ((K.induce Y).induce AA).cliqueNum = a := cliqueNum_induce_induce K hAsubY
  have hcnB : ((K.induce Y).induce BB).cliqueNum = b := cliqueNum_induce_induce K hBsubY
  have hTn' : (K.induce T).cliqueNum ≤ n :=
    le_trans (cliqueNum_induce_mono K
        hTsubY) hn
  have han : a ≤ n :=
    le_trans (cliqueNum_induce_mono K
        hAsubY) hn
  have hbn : b ≤ n :=
    le_trans (cliqueNum_induce_mono K
        hBsubY) hn
  have hAT' : AA ⊆ T' := fun v hv => hv.2
  have hBT' : BB ⊆ T' := fun v hv => hv.2
  obtain ⟨col, hAc, hBc, hABc⟩ : ∃ col : ((K.induce Y).induce T').Coloring (Fin n),
      (col '' {v : T' | (v : ↥Y) ∈ AA}).ncard = a ∧
      (col '' {v : T' | (v : ↥Y) ∈ BB}).ncard = b ∧
      ((col '' {v : T' | (v : ↥Y) ∈ AA}) ∩ (col '' {v : T' | (v : ↥Y) ∈ BB})).ncard
        = a + b - n := by
    rcases lt_or_ge (a + b) n with hlt | hge
    · exact exists_colouring_chain_of_lt hLperf hABd hAT' hBT' hxc hMpar
        (by rw [hcnT]; exact hTn') hcnA hcnB hlt
    · exact exists_colouring_chain_of_le hLperf hABd hAT' hBT' hxc hMpar
        (by rw [hcnT]; exact hTn') hcnA hcnB han hbn hge
  -- transport the colouring back to `K` on `T`
  obtain ⟨colT, hcolT⟩ := exists_coloring_induce_of_subset K hTsubY col
  refine ⟨colT, ?_, ?_, ?_⟩
  · rw [hcolT]
    exact hAc
  · rw [hcolT]
    exact hBc
  · rw [hcolT, hcolT]
    exact hABc

end PaperLib.PerfectGraph
