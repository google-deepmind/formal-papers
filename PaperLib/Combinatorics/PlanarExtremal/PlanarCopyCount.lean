/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Card
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Topology.JordanCurve.Basic

/-!
# Planar Maximum Subgraph Copy Counts and Cycle Blowups

Defines the maximum number of unlabelled copies of a pattern graph `H` in an `n`-vertex
topologically planar simple graph (`SimpleGraph.planarMaxCopyCount`), develops its basic API
(extremal attainment, monotonicity, isomorphism invariance), and constructs the planar even-cycle
blowup family `SimpleGraph.cycleBlowup` with an explicit straight-line planar embedding and
copy-count lower bound `((n - k) / k) ^ k ≤ planarMaxCopyCount n (cycleGraph (2 * k))`.

## Main declarations

* `SimpleGraph.planarMaxCopyCount`, `SimpleGraph.planarMaxCopyCount_def`: maximum number of
  unlabelled copies of `H` in an `n`-vertex topologically planar simple graph.
* `SimpleGraph.IsTopologicallyPlanar.copyCount_le_planarMaxCopyCount`,
  `SimpleGraph.exists_isTopologicallyPlanar_copyCount_eq_planarMaxCopyCount`,
  `SimpleGraph.planarMaxCopyCount_le_iff`, `SimpleGraph.le_planarMaxCopyCount_of_exists`,
  `SimpleGraph.planarMaxCopyCount_congr`, `SimpleGraph.planarMaxCopyCount_bot`: API for planar
  maximum copy counts.
* `SimpleGraph.cycleBlowup`, `SimpleGraph.cycleBlowup_adj_iff`,
  `SimpleGraph.isTopologicallyPlanar_cycleBlowup`, `SimpleGraph.pow_le_copyCount_cycleBlowup`,
  `SimpleGraph.div_pow_le_planarMaxCopyCount_cycleGraph`: even-cycle blowup graph, straight-line
  topological planarity, and copy-count lower bound.

## References

* Zequn Lv, Ervin Győri, Zhen He, Nika Salia, Casey Tompkins, et al., *The maximum number of
  copies of an even cycle in a planar graph*, arXiv:2205.15810 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Complex Function Set
open scoped unitInterval

namespace SimpleGraph

/-! ### Planar Maximum Copy Counts -/

section PlanarMaxCopyCount

variable {V W W₁ W₂ : Type*}

/-- The maximum number of unlabelled copies of `H` in a topologically planar simple graph on `n`
vertices. -/
noncomputable def planarMaxCopyCount (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧ G.copyCount H = m}

/-- Definitional unfolding of `SimpleGraph.planarMaxCopyCount`. -/
theorem planarMaxCopyCount_def (n : ℕ) (H : SimpleGraph W) :
    planarMaxCopyCount n H =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧ G.copyCount H = m} := rfl

private lemma bddAbove_planarMaxCopyCountSet (n : ℕ) (H : SimpleGraph W) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧ G.copyCount H = m} :=
  ((Set.finite_range (fun G : SimpleGraph (Fin n) ↦ G.copyCount H)).subset
    fun _ h ↦ by rcases h with ⟨G, _, hG⟩; exact ⟨G, hG⟩).bddAbove

private lemma isTopologicallyPlanar_bot_fin (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).IsTopologicallyPlanar := by
  let ν : Fin n → ℂ := fun i ↦ (i.val : ℝ)
  have hν : Injective ν := fun i j hij ↦ Fin.ext <| by
    have hre : (i.val : ℝ) = (j.val : ℝ) := by simpa [ν] using congrArg Complex.re hij
    exact Nat.cast_injective hre
  exact isTopologicallyPlanar_iff.mpr ⟨ν, fun _ _ h ↦ False.elim h,
    isPlanarDrawing_iff.mpr ⟨hν, fun _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h,
      fun _ _ h _ ↦ False.elim h, fun _ _ _ _ h ↦ False.elim h⟩⟩

/-- Any topologically planar simple graph `G` on a finite vertex type `V` satisfies
`G.copyCount H ≤ planarMaxCopyCount (Fintype.card V) H`. -/
theorem IsTopologicallyPlanar.copyCount_le_planarMaxCopyCount [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} (hpl : G.IsTopologicallyPlanar) :
    G.copyCount H ≤ planarMaxCopyCount (Fintype.card V) H := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : G ≃g G.map e.toEmbedding := Iso.map e G
  have hcopy : G.copyCount H = (G.map e.toEmbedding).copyCount H :=
    copyCount_iso_congr iso (.refl : H ≃g H)
  rw [hcopy]
  exact le_csSup (bddAbove_planarMaxCopyCountSet (Fintype.card V) H)
    ⟨G.map e.toEmbedding, (Iso.isTopologicallyPlanar_iff iso).mp hpl, rfl⟩

/-- On every order `n : ℕ`, there exists a topologically planar simple graph on `Fin n` attaining
`planarMaxCopyCount n H`. -/
theorem exists_isTopologicallyPlanar_copyCount_eq_planarMaxCopyCount (n : ℕ) (H : SimpleGraph W) :
    ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧ G.copyCount H = planarMaxCopyCount n H :=
  Nat.sSup_mem
    (s := {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧ G.copyCount H = m})
    ⟨(⊥ : SimpleGraph (Fin n)).copyCount H, ⊥, isTopologicallyPlanar_bot_fin n, rfl⟩
    (bddAbove_planarMaxCopyCountSet n H)

/-- Universal upper-bound characterization of `planarMaxCopyCount n H` over `Fin n`. -/
theorem planarMaxCopyCount_le_iff {n m : ℕ} {H : SimpleGraph W} :
    planarMaxCopyCount n H ≤ m ↔
      ∀ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar → G.copyCount H ≤ m := by
  constructor
  · intro hle G hpl
    have h := hpl.copyCount_le_planarMaxCopyCount (H := H)
    rw [Fintype.card_fin] at h
    exact h.trans hle
  · intro hall
    refine csSup_le ⟨_, ⊥, isTopologicallyPlanar_bot_fin n, rfl⟩ ?_
    rintro _ ⟨G, hpl, rfl⟩
    exact hall G hpl

/-- Lower-bound witness principle across arbitrary finite vertex types. -/
theorem le_planarMaxCopyCount_of_exists [Fintype V] {n m : ℕ} {G : SimpleGraph V}
    {H : SimpleGraph W} (hcard : Fintype.card V = n) (hpl : G.IsTopologicallyPlanar)
    (hm : m ≤ G.copyCount H) : m ≤ planarMaxCopyCount n H := by
  subst hcard
  exact hm.trans hpl.copyCount_le_planarMaxCopyCount

/-- Isomorphic pattern graphs have equal planar maximum copy counts. -/
theorem planarMaxCopyCount_congr {n₁ n₂ : ℕ} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hn : n₁ = n₂) (e : H₁ ≃g H₂) :
    planarMaxCopyCount n₁ H₁ = planarMaxCopyCount n₂ H₂ := by
  subst hn
  simp only [planarMaxCopyCount_def]
  congr 1; ext m
  exact exists_congr fun G ↦ and_congr_right fun _ ↦ by
    rw [copyCount_iso_congr (.refl : G ≃g G) e]

/-- Every `n`-vertex topologically planar graph contains exactly one unlabelled copy of the
edgeless graph on `Fin n`. -/
@[simp]
theorem planarMaxCopyCount_bot (n : ℕ) :
    planarMaxCopyCount n (⊥ : SimpleGraph (Fin n)) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [planarMaxCopyCount_le_iff]
    intro G _
    simp
  · exact le_planarMaxCopyCount_of_exists (Fintype.card_fin n) (isTopologicallyPlanar_bot_fin n)
      (by simp)

end PlanarMaxCopyCount

/-! ### Even-Cycle Blowup Graphs and Straight-Line Planarity -/

section CycleBlowup

/-- The bipartite even-cycle blowup graph on `Fin k ⊕ (Fin k × Fin m) ⊕ Fin r`, obtained from
`C_{2k}` by replacing every second cycle vertex `j` with an independent set of size `m` adjacent
to `inl j` and `inl ((j + 1) % k)`, plus `r` isolated padding vertices. -/
def cycleBlowup (k m r : ℕ) : SimpleGraph (Fin k ⊕ (Fin k × Fin m) ⊕ Fin r) where
  Adj u v :=
    (∃ i j t, u = Sum.inl i ∧ v = Sum.inr (Sum.inl (j, t)) ∧
      (i.val = j.val ∨ i.val = (j.val + 1) % k)) ∨
      (∃ i j t, v = Sum.inl i ∧ u = Sum.inr (Sum.inl (j, t)) ∧
        (i.val = j.val ∨ i.val = (j.val + 1) % k))
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨i, j, t, h1, h2, _⟩ | ⟨i, j, t, h1, h2, _⟩ <;>
      cases h1.symm.trans h2⟩

/-- Adjacency characterization for `SimpleGraph.cycleBlowup`. -/
@[simp, grind =]
theorem cycleBlowup_adj_iff (k m r : ℕ) (u v : Fin k ⊕ (Fin k × Fin m) ⊕ Fin r) :
    (cycleBlowup k m r).Adj u v ↔
      (∃ i j t, u = Sum.inl i ∧ v = Sum.inr (Sum.inl (j, t)) ∧
        (i.val = j.val ∨ i.val = (j.val + 1) % k)) ∨
        (∃ i j t, v = Sum.inl i ∧ u = Sum.inr (Sum.inl (j, t)) ∧
          (i.val = j.val ∨ i.val = (j.val + 1) % k)) :=
  Iff.rfl

private noncomputable def blowupPlanarVertex (k m r : ℕ) :
    Fin k ⊕ (Fin k × Fin m) ⊕ Fin r → ℂ
  | Sum.inl i =>
      if i.val = 0 then ((k : ℝ) / 2 : ℂ) + (-2 : ℝ) * Complex.I
      else (i.val : ℂ)
  | Sum.inr (Sum.inl (j, t)) =>
      if j.val = 0 then (-((t.val : ℝ) + 1) : ℂ) + (-1 : ℝ) * Complex.I
      else if j.val + 1 = k then ((k : ℝ) + (t.val : ℝ) + 1 : ℂ) + (-1 : ℝ) * Complex.I
      else ((j.val : ℝ) + 1 / 2 : ℂ) + ((t.val : ℝ) + 1 : ℝ) * Complex.I
  | Sum.inr (Sum.inr s) => ((s.val : ℝ) + 1 : ℝ) * Complex.I

private lemma blowupPlanarVertex_re_im (k m r : ℕ)
    (v : Fin k ⊕ (Fin k × Fin m) ⊕ Fin r) :
    match v with
    | Sum.inl i =>
        if i.val = 0 then
          (blowupPlanarVertex k m r v).re = (k : ℝ) / 2 ∧ (blowupPlanarVertex k m r v).im = -2
        else
          (blowupPlanarVertex k m r v).re = (i.val : ℝ) ∧ (blowupPlanarVertex k m r v).im = 0
    | Sum.inr (Sum.inl (j, t)) =>
        if j.val = 0 then
          (blowupPlanarVertex k m r v).re = -((t.val : ℝ) + 1) ∧
            (blowupPlanarVertex k m r v).im = -1
        else if j.val + 1 = k then
          (blowupPlanarVertex k m r v).re = (k : ℝ) + (t.val : ℝ) + 1 ∧
            (blowupPlanarVertex k m r v).im = -1
        else
          (blowupPlanarVertex k m r v).re = (j.val : ℝ) + 1 / 2 ∧
            (blowupPlanarVertex k m r v).im = (t.val : ℝ) + 1
    | Sum.inr (Sum.inr s) =>
        (blowupPlanarVertex k m r v).re = 0 ∧
          (blowupPlanarVertex k m r v).im = (s.val : ℝ) + 1 := by
  rcases v with i | ⟨j, t⟩ | s
  · by_cases hi : i.val = 0 <;> simp [blowupPlanarVertex, hi]
  · by_cases hj0 : j.val = 0
    · simp [blowupPlanarVertex, hj0]
    · by_cases hj1 : j.val + 1 = k <;> simp [blowupPlanarVertex, hj0, hj1]
  · simp [blowupPlanarVertex]

private lemma blowupPlanarVertex_im_cases (k m r : ℕ)
    (v : Fin k ⊕ (Fin k × Fin m) ⊕ Fin r) :
    let y := (blowupPlanarVertex k m r v).im
    y = -2 ∨ y = -1 ∨ y = 0 ∨ 1 ≤ y := by
  have h := blowupPlanarVertex_re_im k m r v
  rcases v with i | ⟨j, t⟩ | s
  · by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte] at h; exact Or.inl h.2
    · simp only [hi, ↓reduceIte] at h; exact Or.inr (Or.inr (Or.inl h.2))
  · by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte] at h; exact Or.inr (Or.inl h.2)
    · by_cases hj1 : j.val + 1 = k
      · simp only [hj0, hj1, ↓reduceIte] at h; exact Or.inr (Or.inl h.2)
      · simp only [hj0, hj1, ↓reduceIte] at h
        exact Or.inr (Or.inr (Or.inr (by linarith [show (0 : ℝ) ≤ (t.val : ℝ) by positivity])))
  · simp only at h
    exact Or.inr (Or.inr (Or.inr (by linarith [h.2, show (0 : ℝ) ≤ (s.val : ℝ) by positivity])))

private lemma injective_blowupPlanarVertex {k m r : ℕ} (hk : 3 ≤ k) :
    Injective (blowupPlanarVertex k m r) := by
  intro u v huv
  have hre : (blowupPlanarVertex k m r u).re = (blowupPlanarVertex k m r v).re :=
    congrArg Complex.re huv
  have him : (blowupPlanarVertex k m r u).im = (blowupPlanarVertex k m r v).im :=
    congrArg Complex.im huv
  have hu := blowupPlanarVertex_re_im k m r u
  have hv := blowupPlanarVertex_re_im k m r v
  rcases u with i₁ | ⟨j₁, t₁⟩ | s₁ <;> rcases v with i₂ | ⟨j₂, t₂⟩ | s₂
  · by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0 <;>
      simp only [h1, h2, ↓reduceIte] at hu hv
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · exfalso; linarith [hu.2, hv.2]
    · exfalso; linarith [hu.2, hv.2]
    · have : (i₁.val : ℝ) = (i₂.val : ℝ) := by linarith [hu.1, hv.1]
      exact congrArg Sum.inl (Fin.ext (Nat.cast_injective this))
  · exfalso
    by_cases h1 : i₁.val = 0 <;> simp only [h1, ↓reduceIte] at hu <;>
      (by_cases h20 : j₂.val = 0 <;> [simp only [h20, ↓reduceIte] at hv;
        by_cases h21 : j₂.val + 1 = k <;> simp only [h20, h21, ↓reduceIte] at hv]) <;>
      linarith [hu.2, hv.2, show (0 : ℝ) ≤ (t₂.val : ℝ) by positivity]
  · exfalso
    by_cases h1 : i₁.val = 0 <;> simp only [h1, ↓reduceIte] at hu <;> simp only at hv <;>
      linarith [hu.2, hv.2, show (0 : ℝ) ≤ (s₂.val : ℝ) by positivity]
  · exfalso
    by_cases h2 : i₂.val = 0 <;> simp only [h2, ↓reduceIte] at hv <;>
      (by_cases h10 : j₁.val = 0 <;> [simp only [h10, ↓reduceIte] at hu;
        by_cases h11 : j₁.val + 1 = k <;> simp only [h10, h11, ↓reduceIte] at hu]) <;>
      linarith [hu.2, hv.2, show (0 : ℝ) ≤ (t₁.val : ℝ) by positivity]
  · by_cases h10 : j₁.val = 0 <;> by_cases h20 : j₂.val = 0
    · simp only [h10, h20, ↓reduceIte] at hu hv
      have hteq : (t₁.val : ℝ) = t₂.val := by linarith [hre, hu.1, hv.1]
      exact congrArg (Sum.inr ∘ Sum.inl) <| Prod.ext (Fin.ext (by dsimp; omega))
        (Fin.ext (Nat.cast_injective hteq))
    · by_cases h21 : j₂.val + 1 = k <;> simp only [h10, h20, h21, ↓reduceIte] at hu hv
      · exfalso
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [hre, hu.1, hv.1,
          show (0 : ℝ) ≤ t₁.val by positivity, show (0 : ℝ) ≤ t₂.val by positivity]
      · exfalso; linarith [him, hu.2, hv.2, show (0 : ℝ) ≤ t₂.val by positivity]
    · by_cases h11 : j₁.val + 1 = k <;> simp only [h10, h11, h20, ↓reduceIte] at hu hv
      · exfalso
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [hre, hu.1, hv.1,
          show (0 : ℝ) ≤ t₁.val by positivity, show (0 : ℝ) ≤ t₂.val by positivity]
      · exfalso; linarith [him, hu.2, hv.2, show (0 : ℝ) ≤ t₁.val by positivity]
    · by_cases h11 : j₁.val + 1 = k <;> by_cases h21 : j₂.val + 1 = k <;>
        simp only [h10, h11, h20, h21, ↓reduceIte] at hu hv
      · have hteq : (t₁.val : ℝ) = t₂.val := by linarith [hre, hu.1, hv.1]
        exact congrArg (Sum.inr ∘ Sum.inl) <| Prod.ext (Fin.ext (by dsimp; omega))
          (Fin.ext (Nat.cast_injective hteq))
      · exfalso; linarith [him, hu.2, hv.2, show (0 : ℝ) ≤ t₂.val by positivity]
      · exfalso; linarith [him, hu.2, hv.2, show (0 : ℝ) ≤ t₁.val by positivity]
      · have hjeq : (j₁.val : ℝ) = j₂.val := by linarith [hre, hu.1, hv.1]
        have hteq : (t₁.val : ℝ) = t₂.val := by linarith [him, hu.2, hv.2]
        exact congrArg (Sum.inr ∘ Sum.inl) <| Prod.ext
          (Fin.ext (Nat.cast_injective hjeq)) (Fin.ext (Nat.cast_injective hteq))
  · exfalso
    simp only at hv
    by_cases h10 : j₁.val = 0
    · simp only [h10, ↓reduceIte] at hu
      linarith [him, hu.2, hv.2, show (0 : ℝ) ≤ s₂.val by positivity]
    · by_cases h11 : j₁.val + 1 = k <;> simp only [h10, h11, ↓reduceIte] at hu
      · linarith [him, hu.2, hv.2, show (0 : ℝ) ≤ s₂.val by positivity]
      · have hjpos : (1 : ℝ) ≤ j₁.val := by
          have : 1 ≤ j₁.val := by omega
          exact_mod_cast this
        linarith [hre, hu.1, hv.1]
  · exfalso
    simp only at hu
    by_cases h2 : i₂.val = 0 <;> simp only [h2, ↓reduceIte] at hv <;>
      linarith [him, hu.2, hv.2, show (0 : ℝ) ≤ (s₁.val : ℝ) by positivity]
  · exfalso
    simp only at hu
    by_cases h20 : j₂.val = 0
    · simp only [h20, ↓reduceIte] at hv
      linarith [him, hu.2, hv.2, show (0 : ℝ) ≤ s₁.val by positivity]
    · by_cases h21 : j₂.val + 1 = k <;> simp only [h20, h21, ↓reduceIte] at hv
      · linarith [him, hu.2, hv.2, show (0 : ℝ) ≤ s₁.val by positivity]
      · have hjpos : (1 : ℝ) ≤ j₂.val := by
          have : 1 ≤ j₂.val := by omega
          exact_mod_cast this
        linarith [hre, hu.1, hv.1]
  · simp only at hu hv
    have hseq : (s₁.val : ℝ) = s₂.val := by linarith [him, hu.2, hv.2]
    exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (Nat.cast_injective hseq))

private lemma mem_segment_Ioo_symm {x y z : ℂ}
    (hz : z ∈ _root_.Path.segment x y '' Ioo (0 : I) 1) :
    z ∈ _root_.Path.segment y x '' Ioo (0 : I) 1 := by
  rcases hz with ⟨s, hs, rfl⟩
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  refine ⟨⟨1 - (s : ℝ), by linarith, by linarith⟩,
    ⟨Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr (by linarith)⟩, ?_⟩
  rw [_root_.Path.segment_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module]
  apply Complex.ext <;> simp <;> ring

private lemma blowup_edge_decomp {k : ℕ} (hk : 3 ≤ k) {i j : Fin k}
    (hij : i.val = j.val ∨ i.val = (j.val + 1) % k) :
    (j.val = 0 ∧ i.val = 0) ∨
    (j.val + 1 = k ∧ i.val = 0) ∨
    (j.val = 0 ∧ i.val = 1) ∨
    (j.val + 1 = k ∧ i.val + 1 = k) ∨
    (1 ≤ j.val ∧ j.val + 1 < k ∧ i.val = j.val) ∨
    (1 ≤ j.val ∧ j.val + 1 < k ∧ i.val = j.val + 1) := by
  by_cases hj0 : j.val = 0
  · rcases hij with h | h
    · left; exact ⟨hj0, h ▸ hj0⟩
    · right; right; left
      rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)] at h
      exact ⟨hj0, h⟩
  · by_cases hj1 : j.val + 1 = k
    · rcases hij with h | h
      · right; right; right; left; exact ⟨hj1, h ▸ hj1⟩
      · right; left
        rw [hj1, Nat.mod_self] at h
        exact ⟨hj1, h⟩
    · have hj_lt : j.val + 1 < k := by omega
      rcases hij with h | h
      · right; right; right; right; left; exact ⟨by omega, hj_lt, h⟩
      · right; right; right; right; right
        rw [Nat.mod_eq_of_lt hj_lt] at h
        exact ⟨by omega, hj_lt, h⟩

private lemma blowup_segment_coords {k m r : ℕ} (hk : 3 ≤ k) {i j : Fin k} {t : Fin m}
    (hij : i.val = j.val ∨ i.val = (j.val + 1) % k) {z : ℂ}
    (hz : z ∈ _root_.Path.segment
      (blowupPlanarVertex k m r (Sum.inl i))
      (blowupPlanarVertex k m r (Sum.inr (Sum.inl (j, t)))) '' Ioo (0 : I) 1) :
    (j.val = 0 ∧ i.val = 0 ∧ z.im ∈ Ioo (-2) (-1) ∧ z.re < (k : ℝ) / 2 ∧
      z.re = (1 - (z.im + 2)) * ((k : ℝ) / 2) + (z.im + 2) * (-((t.val : ℝ) + 1))) ∨
    (j.val + 1 = k ∧ i.val = 0 ∧ z.im ∈ Ioo (-2) (-1) ∧ (k : ℝ) / 2 < z.re ∧
      z.re = (1 - (z.im + 2)) * ((k : ℝ) / 2) + (z.im + 2) * ((k : ℝ) + (t.val : ℝ) + 1)) ∨
    (j.val = 0 ∧ i.val = 1 ∧ z.im ∈ Ioo (-1) 0 ∧ z.re < 1 ∧
      z.re = (1 - (-z.im)) * 1 + (-z.im) * (-((t.val : ℝ) + 1))) ∨
    (j.val + 1 = k ∧ i.val + 1 = k ∧ z.im ∈ Ioo (-1) 0 ∧ 1 < z.re ∧
      z.re = (1 - (-z.im)) * ((k : ℝ) - 1) + (-z.im) * ((k : ℝ) + (t.val : ℝ) + 1)) ∨
    (1 ≤ j.val ∧ j.val + 1 < k ∧ i.val = j.val ∧
      0 < z.im ∧ z.re ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1 / 2) ∧
      z.im = 2 * (z.re - (j.val : ℝ)) * ((t.val : ℝ) + 1)) ∨
    (1 ≤ j.val ∧ j.val + 1 < k ∧ i.val = j.val + 1 ∧
      0 < z.im ∧ z.re ∈ Ioo ((j.val : ℝ) + 1 / 2) ((j.val : ℝ) + 1) ∧
      z.im = 2 * ((j.val : ℝ) + 1 - z.re) * ((t.val : ℝ) + 1)) := by
  rcases hz with ⟨s, hs, rfl⟩
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  have hre : ((1 - (s : ℝ)) • blowupPlanarVertex k m r (Sum.inl i) +
      (s : ℝ) • blowupPlanarVertex k m r (Sum.inr (Sum.inl (j, t)))).re =
      (1 - (s : ℝ)) * (blowupPlanarVertex k m r (Sum.inl i)).re +
      (s : ℝ) * (blowupPlanarVertex k m r (Sum.inr (Sum.inl (j, t)))).re := by simp
  have him : ((1 - (s : ℝ)) • blowupPlanarVertex k m r (Sum.inl i) +
      (s : ℝ) • blowupPlanarVertex k m r (Sum.inr (Sum.inl (j, t)))).im =
      (1 - (s : ℝ)) * (blowupPlanarVertex k m r (Sum.inl i)).im +
      (s : ℝ) * (blowupPlanarVertex k m r (Sum.inr (Sum.inl (j, t)))).im := by simp
  have hi_ri := blowupPlanarVertex_re_im k m r (Sum.inl i)
  have hj_ri := blowupPlanarVertex_re_im k m r (Sum.inr (Sum.inl (j, t)))
  have ht0 : (0 : ℝ) ≤ (t.val : ℝ) := by positivity
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rcases blowup_edge_decomp hk hij with
    ⟨hj0, hi0⟩ | ⟨hj1, hi0⟩ | ⟨hj0, hi1⟩ | ⟨hj1, hi1⟩ | ⟨hj1, hjlt, hijv⟩ | ⟨hj1, hjlt, hijv⟩
  · simp only [hi0, hj0, ↓reduceIte] at hi_ri hj_ri
    rw [hi_ri.1, hj_ri.1] at hre; rw [hi_ri.2, hj_ri.2] at him
    left; refine ⟨hj0, hi0, ⟨by linarith, by linarith⟩, by nlinarith, ?_⟩
    rw [hre, him]; ring
  · have hj0 : j.val ≠ 0 := by omega
    simp only [hi0, hj0, hj1, ↓reduceIte] at hi_ri hj_ri
    rw [hi_ri.1, hj_ri.1] at hre; rw [hi_ri.2, hj_ri.2] at him
    right; left; refine ⟨hj1, hi0, ⟨by linarith, by linarith⟩, by nlinarith, ?_⟩
    rw [hre, him]; ring
  · have hi0 : i.val ≠ 0 := by omega
    simp only [hi0, hj0, ↓reduceIte] at hi_ri hj_ri
    rw [hi_ri.1, hj_ri.1] at hre; rw [hi_ri.2, hj_ri.2] at him
    rw [show (i.val : ℝ) = 1 by exact_mod_cast hi1] at hre
    right; right; left; refine ⟨hj0, hi1, ⟨by linarith, by linarith⟩, by nlinarith, ?_⟩
    rw [hre, him]; ring
  · have hi0 : i.val ≠ 0 := by omega
    have hj0 : j.val ≠ 0 := by omega
    simp only [hi0, hj0, hj1, ↓reduceIte] at hi_ri hj_ri
    rw [hi_ri.1, hj_ri.1] at hre; rw [hi_ri.2, hj_ri.2] at him
    have hi_cast : (i.val : ℝ) = (k : ℝ) - 1 := by
      have : i.val + 1 = k := hi1
      have hcast : ((i.val + 1 : ℕ) : ℝ) = k := by exact_mod_cast this
      push_cast at hcast; linarith
    rw [hi_cast] at hre
    right; right; right; left; refine ⟨hj1, hi1, ⟨by linarith, by linarith⟩, by nlinarith, ?_⟩
    rw [hre, him]; ring
  · have hi0 : i.val ≠ 0 := by omega
    have hj0 : j.val ≠ 0 := by omega
    have hjne : j.val + 1 ≠ k := by omega
    simp only [hi0, hj0, hjne, ↓reduceIte] at hi_ri hj_ri
    rw [hi_ri.1, hj_ri.1] at hre; rw [hi_ri.2, hj_ri.2] at him
    rw [show (i.val : ℝ) = j.val by exact_mod_cast hijv] at hre
    right; right; right; right; left
    refine ⟨hj1, hjlt, hijv, by nlinarith, ⟨by linarith, by linarith⟩, ?_⟩
    rw [him, hre]; ring
  · have hi0 : i.val ≠ 0 := by omega
    have hj0 : j.val ≠ 0 := by omega
    have hjne : j.val + 1 ≠ k := by omega
    simp only [hi0, hj0, hjne, ↓reduceIte] at hi_ri hj_ri
    rw [hi_ri.1, hj_ri.1] at hre; rw [hi_ri.2, hj_ri.2] at him
    have hi_cast : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hijv
    rw [hi_cast] at hre
    right; right; right; right; right
    refine ⟨hj1, hjlt, hijv, by nlinarith, ⟨by linarith, by linarith⟩, ?_⟩
    rw [him, hre]; ring

private lemma blowup_edge_avoids_vertex {k m r : ℕ} (hk : 3 ≤ k) {i j : Fin k} {t : Fin m}
    (hij : i.val = j.val ∨ i.val = (j.val + 1) % k)
    (w : Fin k ⊕ (Fin k × Fin m) ⊕ Fin r) :
    blowupPlanarVertex k m r w ∉
      _root_.Path.segment (blowupPlanarVertex k m r (Sum.inl i))
        (blowupPlanarVertex k m r (Sum.inr (Sum.inl (j, t)))) '' Ioo (0 : I) 1 := by
  intro hw
  have hc := blowup_segment_coords hk hij hw
  have hvy := blowupPlanarVertex_im_cases k m r w
  dsimp at hvy
  rcases hc with
    ⟨_, _, him, _, _⟩ | ⟨_, _, him, _, _⟩ | ⟨_, _, him, _, _⟩ | ⟨_, _, him, _, _⟩ |
    ⟨hj1, _, _, _, hre, _⟩ | ⟨hj1, _, _, _, hre, _⟩
  · rcases hvy with h | h | h | h <;> linarith [him.1, him.2]
  · rcases hvy with h | h | h | h <;> linarith [him.1, him.2]
  · rcases hvy with h | h | h | h <;> linarith [him.1, him.2]
  · rcases hvy with h | h | h | h <;> linarith [him.1, him.2]
  · have hri := blowupPlanarVertex_re_im k m r w
    rcases w with i' | ⟨j', t'⟩ | s'
    · by_cases h' : i'.val = 0 <;> simp only [h', ↓reduceIte] at hri <;> linarith [hri.2]
    · by_cases h0 : j'.val = 0
      · simp only [h0, ↓reduceIte] at hri; linarith [hri.2]
      · by_cases h1 : j'.val + 1 = k <;> simp only [h0, h1, ↓reduceIte] at hri
        · linarith [hri.2]
        · have hj1' : (j.val : ℝ) < (j'.val : ℝ) + 1 := by linarith [hri.1 ▸ hre.1]
          have hj2' : (j'.val : ℝ) < (j.val : ℝ) := by linarith [hri.1 ▸ hre.2]
          have hlt : j.val < j'.val + 1 := by exact_mod_cast hj1'
          have hgt : j'.val < j.val := by exact_mod_cast hj2'
          omega
    · simp only at hri
      have hj1r : (1 : ℝ) ≤ j.val := by exact_mod_cast hj1
      linarith [hre.1, hri.1]
  · have hri := blowupPlanarVertex_re_im k m r w
    rcases w with i' | ⟨j', t'⟩ | s'
    · by_cases h' : i'.val = 0 <;> simp only [h', ↓reduceIte] at hri <;> linarith [hri.2]
    · by_cases h0 : j'.val = 0
      · simp only [h0, ↓reduceIte] at hri; linarith [hri.2]
      · by_cases h1 : j'.val + 1 = k <;> simp only [h0, h1, ↓reduceIte] at hri
        · linarith [hri.2]
        · have hj1' : (j.val : ℝ) < (j'.val : ℝ) := by linarith [hri.1 ▸ hre.1]
          have hj2' : (j'.val : ℝ) < (j.val : ℝ) + 1 := by linarith [hri.1 ▸ hre.2]
          have hlt : j.val < j'.val := by exact_mod_cast hj1'
          have hgt : j'.val < j.val + 1 := by exact_mod_cast hj2'
          omega
    · simp only at hri
      have hj1r : (1 : ℝ) ≤ j.val := by exact_mod_cast hj1
      linarith [hre.1, hri.1]

private lemma j_eq_of_Ioo_left {j₁ j₂ : ℕ} {x : ℝ}
    (hx₁ : x ∈ Ioo (j₁ : ℝ) ((j₁ : ℝ) + 1 / 2))
    (hx₂ : x ∈ Ioo (j₂ : ℝ) ((j₂ : ℝ) + 1 / 2)) : j₁ = j₂ := by
  have h1 : (j₁ : ℝ) < (j₂ : ℝ) + 1 := by linarith [hx₁.1, hx₂.2]
  have h2 : (j₂ : ℝ) < (j₁ : ℝ) + 1 := by linarith [hx₂.1, hx₁.2]
  have hn1 : j₁ < j₂ + 1 := by exact_mod_cast h1
  have hn2 : j₂ < j₁ + 1 := by exact_mod_cast h2
  omega

private lemma j_eq_of_Ioo_right {j₁ j₂ : ℕ} {x : ℝ}
    (hx₁ : x ∈ Ioo ((j₁ : ℝ) + 1 / 2) ((j₁ : ℝ) + 1))
    (hx₂ : x ∈ Ioo ((j₂ : ℝ) + 1 / 2) ((j₂ : ℝ) + 1)) : j₁ = j₂ := by
  have h1 : (j₁ : ℝ) < (j₂ : ℝ) + 1 := by linarith [hx₁.1, hx₂.2]
  have h2 : (j₂ : ℝ) < (j₁ : ℝ) + 1 := by linarith [hx₂.1, hx₁.2]
  have hn1 : j₁ < j₂ + 1 := by exact_mod_cast h1
  have hn2 : j₂ < j₁ + 1 := by exact_mod_cast h2
  omega

private lemma empty_of_Ioo_left_right {j₁ j₂ : ℕ} {x : ℝ}
    (hx₁ : x ∈ Ioo (j₁ : ℝ) ((j₁ : ℝ) + 1 / 2))
    (hx₂ : x ∈ Ioo ((j₂ : ℝ) + 1 / 2) ((j₂ : ℝ) + 1)) : False := by
  have h1 : (j₂ : ℝ) < (j₁ : ℝ) := by linarith [hx₂.1, hx₁.2]
  have h2 : (j₁ : ℝ) < (j₂ : ℝ) + 1 := by linarith [hx₁.1, hx₂.2]
  have hn1 : j₂ < j₁ := by exact_mod_cast h1
  have hn2 : j₁ < j₂ + 1 := by exact_mod_cast h2
  omega

private lemma blowup_edges_disjoint_Ioo {k m r : ℕ} (hk : 3 ≤ k)
    {i₁ j₁ i₂ j₂ : Fin k} {t₁ t₂ : Fin m}
    (h₁ : i₁.val = j₁.val ∨ i₁.val = (j₁.val + 1) % k)
    (h₂ : i₂.val = j₂.val ∨ i₂.val = (j₂.val + 1) % k)
    (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂ ∨ t₁ ≠ t₂) :
    Disjoint
      (_root_.Path.segment (blowupPlanarVertex k m r (Sum.inl i₁))
        (blowupPlanarVertex k m r (Sum.inr (Sum.inl (j₁, t₁)))) '' Ioo (0 : I) 1)
      (_root_.Path.segment (blowupPlanarVertex k m r (Sum.inl i₂))
        (blowupPlanarVertex k m r (Sum.inr (Sum.inl (j₂, t₂)))) '' Ioo (0 : I) 1) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  have hc₁ := blowup_segment_coords hk h₁ hz₁
  have hc₂ := blowup_segment_coords hk h₂ hz₂
  rcases hc₁ with
    ⟨hj0a, hi0a, ⟨hima1, hima2⟩, hrea, hza⟩ | ⟨hj1a, hi0a, ⟨hima1, hima2⟩, hrea, hza⟩ |
    ⟨hj0a, hi1a, ⟨hima1, hima2⟩, hrea, hza⟩ | ⟨hj1a, hi1a, ⟨hima1, hima2⟩, hrea, hza⟩ |
    ⟨_, _, hijva, hima1, hrea, hza⟩ | ⟨_, _, hijva, hima1, hrea, hza⟩ <;>
  rcases hc₂ with
    ⟨hj0b, hi0b, ⟨himb1, himb2⟩, hreb, hzb⟩ | ⟨hj1b, hi0b, ⟨himb1, himb2⟩, hreb, hzb⟩ |
    ⟨hj0b, hi1b, ⟨himb1, himb2⟩, hreb, hzb⟩ | ⟨hj1b, hi1b, ⟨himb1, himb2⟩, hreb, hzb⟩ |
    ⟨_, _, hijvb, himb1, hreb, hzb⟩ | ⟨_, _, hijvb, himb1, hreb, hzb⟩
  all_goals first
    | (exfalso; linarith)
    | (have hi : i₁ = i₂ := Fin.ext (by omega)
       have hj : j₁ = j₂ := Fin.ext (by omega)
       have ht : t₁ = t₂ := by
         have hne0 : z.im + 2 ≠ 0 := by linarith [hima1]
         have hmul : (z.im + 2) * ((t₁.val : ℝ) - t₂.val) = 0 := by linarith
         have hdiff : (t₁.val : ℝ) = t₂.val := by linarith [(mul_eq_zero.mp hmul).resolve_left hne0]
         exact Fin.ext (Nat.cast_injective hdiff)
       exact hne.elim (fun h ↦ h hi) fun h ↦ h.elim (fun h' ↦ h' hj) (fun h' ↦ h' ht))
    | (have hi : i₁ = i₂ := Fin.ext (by omega)
       have hj : j₁ = j₂ := Fin.ext (by omega)
       have ht : t₁ = t₂ := by
         have hne0 : -z.im ≠ 0 := by linarith [hima2]
         have hmul : (-z.im) * ((t₁.val : ℝ) - t₂.val) = 0 := by linarith
         have hdiff : (t₁.val : ℝ) = t₂.val := by linarith [(mul_eq_zero.mp hmul).resolve_left hne0]
         exact Fin.ext (Nat.cast_injective hdiff)
       exact hne.elim (fun h ↦ h hi) fun h ↦ h.elim (fun h' ↦ h' hj) (fun h' ↦ h' ht))
    | exact empty_of_Ioo_left_right hrea hreb
    | exact empty_of_Ioo_left_right hreb hrea
    | (have hjeq := j_eq_of_Ioo_left hrea hreb
       have hj : j₁ = j₂ := Fin.ext hjeq
       have hi : i₁ = i₂ := Fin.ext (by omega)
       have hmul : 2 * (z.re - (j₁.val : ℝ)) * ((t₁.val : ℝ) - t₂.val) = 0 := by
         rw [← hjeq] at hzb; linarith
       have hdiff : (t₁.val : ℝ) = t₂.val := by
         have h2 : 2 * (z.re - (j₁.val : ℝ)) ≠ 0 := by linarith [hrea.1]
         linarith [(mul_eq_zero.mp hmul).resolve_left h2]
       have ht : t₁ = t₂ := Fin.ext (Nat.cast_injective hdiff)
       exact hne.elim (fun h ↦ h hi) fun h ↦ h.elim (fun h' ↦ h' hj) (fun h' ↦ h' ht))
    | (have hjeq := j_eq_of_Ioo_right hrea hreb
       have hj : j₁ = j₂ := Fin.ext hjeq
       have hi : i₁ = i₂ := Fin.ext (by omega)
       have hmul : 2 * ((j₁.val : ℝ) + 1 - z.re) * ((t₁.val : ℝ) - t₂.val) = 0 := by
         rw [← hjeq] at hzb; linarith
       have hdiff : (t₁.val : ℝ) = t₂.val := by
         have h2 : 2 * ((j₁.val : ℝ) + 1 - z.re) ≠ 0 := by linarith [hrea.2]
         linarith [(mul_eq_zero.mp hmul).resolve_left h2]
       have ht : t₁ = t₂ := Fin.ext (Nat.cast_injective hdiff)
       exact hne.elim (fun h ↦ h hi) fun h ↦ h.elim (fun h' ↦ h' hj) (fun h' ↦ h' ht))

/-- For all `k ≥ 3` and `m, r : ℕ`, the cycle blowup graph `cycleBlowup k m r` is topologically
planar. -/
theorem isTopologicallyPlanar_cycleBlowup {k : ℕ} (hk : 3 ≤ k) (m r : ℕ) :
    (cycleBlowup k m r).IsTopologicallyPlanar := by
  let ν := blowupPlanarVertex k m r
  have hν : Injective ν := injective_blowupPlanarVertex hk
  refine IsPlanarDrawing.of_unsymmetrized hν
    (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
    (fun u v h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne)) ?_ ?_
  · intro u v h w
    rw [cycleBlowup_adj_iff] at h
    rcases h with ⟨i, j, t, rfl, rfl, hij⟩ | ⟨i, j, t, rfl, rfl, hij⟩
    · exact blowup_edge_avoids_vertex hk hij w
    · exact fun hz ↦ blowup_edge_avoids_vertex hk hij w (mem_segment_Ioo_symm hz)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hnorm : ∀ {u v}, (cycleBlowup k m r).Adj u v →
        ∃ i j t, (i.val = j.val ∨ i.val = (j.val + 1) % k) ∧
          s(u, v) = s(Sum.inl i, Sum.inr (Sum.inl (j, t))) ∧
          _root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1 =
            _root_.Path.segment (ν (Sum.inl i)) (ν (Sum.inr (Sum.inl (j, t)))) ''
              Ioo (0 : I) 1 := by
      intro u v h
      rw [cycleBlowup_adj_iff] at h
      rcases h with ⟨i, j, t, rfl, rfl, hij⟩ | ⟨i, j, t, rfl, rfl, hij⟩
      · exact ⟨i, j, t, hij, rfl, rfl⟩
      · refine ⟨i, j, t, hij, Sym2.eq_swap, Set.ext fun z ↦
          ⟨mem_segment_Ioo_symm, mem_segment_Ioo_symm⟩⟩
    obtain ⟨i₁, j₁, t₁, hij₁, hs₁, himg₁⟩ := hnorm h₁
    obtain ⟨i₂, j₂, t₂, hij₂, hs₂, himg₂⟩ := hnorm h₂
    rw [himg₁, himg₂]
    refine blowup_edges_disjoint_Ioo hk hij₁ hij₂ ?_
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨rfl, rfl, rfl⟩
    exact hne (hs₁.trans hs₂.symm)

private def blowupCycleCopy {k : ℕ} (hk : 3 ≤ k) (m r : ℕ) (t : Fin k → Fin m) :
    Copy (cycleGraph (2 * k)) (cycleBlowup k m r) where
  toHom :=
    { toFun := fun x ↦
        if x.val % 2 = 0 then Sum.inl ⟨x.val / 2, by omega⟩
        else Sum.inr (Sum.inl (⟨x.val / 2, by omega⟩, t ⟨x.val / 2, by omega⟩))
      map_rel' := by
        intro x y hxy
        have : NeZero (2 * k) := ⟨by omega⟩
        have hstep : ∀ a b : Fin (2 * k), b = a + 1 →
            (cycleBlowup k m r).Adj
              (if a.val % 2 = 0 then Sum.inl ⟨a.val / 2, by omega⟩
              else Sum.inr (Sum.inl (⟨a.val / 2, by omega⟩, t ⟨a.val / 2, by omega⟩)))
              (if b.val % 2 = 0 then Sum.inl ⟨b.val / 2, by omega⟩
              else Sum.inr (Sum.inl (⟨b.val / 2, by omega⟩, t ⟨b.val / 2, by omega⟩))) := by
          intro a b hab
          have hbv : b.val = (a.val + 1) % (2 * k) := by
            subst hab; simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < 2 * k by omega)]
          by_cases ha : a.val % 2 = 0
          · have hb_odd : b.val % 2 = 1 := by
              rw [hbv, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)]; omega
            have hqb : b.val / 2 = a.val / 2 := by
              have halt : a.val + 1 < 2 * k := by omega
              rw [hbv, Nat.mod_eq_of_lt halt]; omega
            simp only [ha, ↓reduceIte, show ¬ b.val % 2 = 0 by omega, cycleBlowup_adj_iff]
            left; exact ⟨_, _, _, rfl, rfl, Or.inl hqb.symm⟩
          · have ha1 : a.val % 2 = 1 := by omega
            have hb0 : b.val % 2 = 0 := by
              rw [hbv, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)]; omega
            simp only [ha, ↓reduceIte, hb0, cycleBlowup_adj_iff]
            right
            refine ⟨_, _, _, rfl, rfl, Or.inr ?_⟩
            by_cases hlast : a.val + 1 = 2 * k
            · have hbval : b.val = 0 := by rw [hbv, hlast, Nat.mod_self]
              have haval : a.val / 2 = k - 1 := by omega
              change b.val / 2 = (a.val / 2 + 1) % k
              rw [hbval, haval, Nat.zero_div, Nat.sub_add_cancel (by omega), Nat.mod_self]
            · have hbv' : b.val = a.val + 1 := by rw [hbv, Nat.mod_eq_of_lt (by omega)]
              change b.val / 2 = (a.val / 2 + 1) % k
              rw [hbv', Nat.mod_eq_of_lt (by omega)]
              omega
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy with rfl | rfl
        · exact hstep x (x + 1) rfl
        · exact (hstep y (y + 1) rfl).symm }
  injective' := by
    intro x y hxy
    dsimp at hxy
    by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0 <;>
      simp only [hx, hy, ↓reduceIte] at hxy
    · have := congrArg Fin.val (Sum.inl.inj hxy); exact Fin.ext (by dsimp at this; omega)
    · cases hxy
    · cases hxy
    · have := congrArg (fun p : Fin k × Fin m ↦ p.1.val) (Sum.inl.inj (Sum.inr.inj hxy))
      exact Fin.ext (by dsimp at this; omega)

/-- For `k ≥ 3`, `cycleBlowup k m r` contains at least `m ^ k` unlabelled copies of `C_{2k}`. -/
theorem pow_le_copyCount_cycleBlowup {k : ℕ} (hk : 3 ≤ k) (m r : ℕ) :
    m ^ k ≤ (cycleBlowup k m r).copyCount (cycleGraph (2 * k)) := by
  classical
  let ψ : (Fin k → Fin m) × (cycleGraph (2 * k) ≃g cycleGraph (2 * k)) →
      Copy (cycleGraph (2 * k)) (cycleBlowup k m r) :=
    fun p ↦ (blowupCycleCopy hk m r p.1).comp p.2.toCopy
  have hinj : Injective ψ := by
    rintro ⟨t₁, σ₁⟩ ⟨t₂, σ₂⟩ h
    have ht : t₁ = t₂ := by
      funext j
      let x₀ : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
      have hval := congrArg (fun f : Copy (cycleGraph (2 * k)) (cycleBlowup k m r) ↦
        f (σ₁.symm x₀)) h
      have hlhs : ψ (t₁, σ₁) (σ₁.symm x₀) = Sum.inr (Sum.inl (j, t₁ j)) := by
        change blowupCycleCopy hk m r t₁ (σ₁ (σ₁.symm x₀)) = _
        rw [σ₁.apply_symm_apply]
        change (if x₀.val % 2 = 0 then _ else _) = _
        have hodd : x₀.val % 2 ≠ 0 := by dsimp [x₀]; omega
        have hdiv : (⟨x₀.val / 2, by dsimp [x₀]; omega⟩ : Fin k) = j :=
          Fin.ext (by dsimp [x₀]; omega)
        simp only [hodd, ↓reduceIte, hdiv]
      have hrhs : ψ (t₂, σ₂) (σ₁.symm x₀) = blowupCycleCopy hk m r t₂ (σ₂ (σ₁.symm x₀)) := rfl
      rw [hlhs, hrhs] at hval
      set x := σ₂ (σ₁.symm x₀)
      have hval' : (if x.val % 2 = 0 then Sum.inl (⟨x.val / 2, by omega⟩ : Fin k)
          else Sum.inr (Sum.inl ((⟨x.val / 2, by omega⟩ : Fin k),
            t₂ ⟨x.val / 2, by omega⟩))) =
          Sum.inr (Sum.inl (j, t₁ j)) := hval.symm
      by_cases hx0 : x.val % 2 = 0
      · simp only [hx0, ↓reduceIte] at hval'; cases hval'
      · simp only [hx0, ↓reduceIte] at hval'
        have hp := Sum.inl.inj (Sum.inr.inj hval')
        have hj : (⟨x.val / 2, by omega⟩ : Fin k) = j := congrArg Prod.fst hp
        have hteq := congrArg Prod.snd hp
        rw [hj] at hteq
        exact hteq.symm
    subst ht
    refine Prod.ext rfl ?_
    ext z
    have hval := congrArg (fun f : Copy (cycleGraph (2 * k)) (cycleBlowup k m r) ↦ f z) h
    exact congrArg Fin.val ((blowupCycleCopy hk m r t₁).injective hval)
  have hle := Nat.card_le_card_of_injective ψ hinj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin, card_iso_cycleGraph (by omega)] at hle
  have hlab : Nat.card (Copy (cycleGraph (2 * k)) (cycleBlowup k m r)) =
      (cycleBlowup k m r).labelledCopyCount (cycleGraph (2 * k)) := by
    rw [labelledCopyCount, Fintype.card_eq_nat_card]
  rw [hlab, (cycleBlowup k m r).labelledCopyCount_cycleGraph_eq (r := 2 * k) (by omega),
    mul_comm (m ^ k)] at hle
  exact Nat.le_of_mul_le_mul_left hle (by omega)

/-- For `k ≥ 3` and `n ≥ k`, `((n - k) / k) ^ k ≤ planarMaxCopyCount n (cycleGraph (2 * k))`. -/
theorem div_pow_le_planarMaxCopyCount_cycleGraph {k n : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    ((n - k) / k) ^ k ≤ planarMaxCopyCount n (cycleGraph (2 * k)) := by
  let m := (n - k) / k
  let r := n - (k + k * m)
  have hkm : k * m ≤ n - k := Nat.mul_div_le (n - k) k
  have hcard : Fintype.card (Fin k ⊕ (Fin k × Fin m) ⊕ Fin r) = n := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  exact le_planarMaxCopyCount_of_exists hcard (isTopologicallyPlanar_cycleBlowup hk m r)
    (pow_le_copyCount_cycleBlowup hk m r)

/-- Concrete nontrivial witness: a blowup of `C_6` on `6` vertices gives
`1 ≤ planarMaxCopyCount 6 (cycleGraph 6)`. -/
theorem one_le_planarMaxCopyCount_six_cycleGraph_six :
    1 ≤ planarMaxCopyCount 6 (cycleGraph 6) := by
  simpa using div_pow_le_planarMaxCopyCount_cycleGraph (k := 3) (n := 6) (le_refl 3) (by decide)

end CycleBlowup

end SimpleGraph
