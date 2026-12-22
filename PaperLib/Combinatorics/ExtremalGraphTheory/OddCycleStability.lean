module

public import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteEditDistance
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Cycle Bipartite Stability Conjecture and Bipartite Base Cases

This module formalizes the odd-cycle bipartite stability conjecture of Korándi, Roberts, and
Scott (2021, Conjecture 5.1) on canonical `Mathlib` and `PaperLib` graph carriers, together
with unconditional base cases and sharpness witnesses proved under standard Lean axioms:

1. **Conjecture formulation (`OddCycleBipartiteStabilityAt`,
   `OddCycleBipartiteStabilityConjecture`)**:
   for `k ≥ 2`, `OddCycleBipartiteStabilityAt k` asserts that there exists `δMax > 0` such that
   for every `0 < δ₀ < δ ≤ δMax` and all sufficiently large `(cycleGraph (2 * k - 1))`-free
   graphs `G` with `(1 / 4 - δ) n² ≤ e(G) ≤ (1 / 4 - δ₀) n²`, some blow-up `GStar` of
   `cycleGraph (2 * k + 1)` on `n` vertices satisfies `e(G) ≤ e(GStar)` and
   `D_2(G) ≤ D_2(GStar)`. We establish `SimpleGraph.Iso.partiteDist_eq`, `Fin`-reduction
   (`of_fin`, `to_fin`, `oddCycleBipartiteStabilityAt_iff_fin`), and universe invariance.
2. **Unconditional bipartite and Turán theorems**: `turanGraph n 2` is a blow-up of
   `cycleGraph (2 * k + 1)` for all `k ≥ 2` (`exists_blowup_cycleGraph_odd_turanGraph`), and the
   conjecture's conclusion holds unconditionally for every bipartite graph (`G.Colorable 2`,
   equivalently `G.partiteDist 2 = 0` or `G.bipartiteDist = 0`).
3. **Non-vacuity and necessity of `δ₀ > 0`**: `cycleGraph (2 * k + 1)` is a self-blow-up with
   `1 ≤ (cycleGraph (2 * k + 1)).partiteDist 2`, `cycleGraph 5` gives a concrete `k = 2` witness,
   and for every `n ≥ 7`, the `cycleGraph 5`-free graph obtained from `C_6[1, 1, 1, 1, a, b]` by
   adding one vertex joined to the first three parts has `D_2 = 1` and strictly more edges than
   any `cycleGraph 7`-blow-up with `D_2 ≥ 1`, demonstrating why `0 < δ₀` cannot be omitted.

## Main declarations

- `SimpleGraph.OddCycleBipartiteStabilityAt`, `SimpleGraph.OddCycleBipartiteStabilityConjecture`,
  `SimpleGraph.oddCycleBipartiteStabilityAt_def`, `SimpleGraph.oddCycleBipartiteStabilityAt_iff`,
  `SimpleGraph.oddCycleBipartiteStabilityConjecture_def`,
  `SimpleGraph.oddCycleBipartiteStabilityConjecture_iff`.
- `SimpleGraph.Iso.partiteDist_eq`, `SimpleGraph.OddCycleBipartiteStabilityAt.of_fin`,
  `SimpleGraph.OddCycleBipartiteStabilityAt.to_fin`,
  `SimpleGraph.oddCycleBipartiteStabilityAt_iff_fin`,
  `SimpleGraph.oddCycleBipartiteStabilityAt_ulift`,
  `SimpleGraph.oddCycleBipartiteStabilityConjecture_ulift`.
- `SimpleGraph.isBlowup_turanGraph_two_cycleGraph`,
  `SimpleGraph.exists_blowup_cycleGraph_odd_turanGraph`,
  `SimpleGraph.turanGraph_two_ge_of_colorable_two`,
  `SimpleGraph.exists_blowup_cycleGraph_odd_of_colorable_two`,
  `SimpleGraph.exists_blowup_cycleGraph_odd_of_partiteDist_two_eq_zero`,
  `SimpleGraph.exists_blowup_cycleGraph_odd_of_bipartiteDist_zero`.
- `SimpleGraph.cycleGraph_isBlowup_self`, `SimpleGraph.not_colorable_two_cycleGraph_odd`,
  `SimpleGraph.one_le_partiteDist_two_cycleGraph_odd`,
  `SimpleGraph.cycleGraph_five_stability_witness`,
  `SimpleGraph.exists_cycleGraph_five_free_dense_no_blowup_cycleGraph_seven`.

## References

* Dániel Korándi, Alexander Roberts, Alex Scott, *Exact stability for Tur\'an's Theorem*,
  arXiv:2004.10685 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Odd-Cycle Bipartite Stability Conjecture and Universe Invariance -/

section Conjecture

/-- The odd-cycle bipartite stability statement at cycle parameter `k` (Korándi, Roberts, and
Scott, 2021): for `k ≥ 2`, there exists `δMax > 0` such that for any `0 < δ₀ < δ ≤ δMax` and
all sufficiently large `(cycleGraph (2 * k - 1))`-free finite graphs `G` on `V : Type u` with
`(1 / 4 - δ) * |V|² ≤ e(G) ≤ (1 / 4 - δ₀) * |V|²`, there is a blow-up `GStar` of
`cycleGraph (2 * k + 1)` on `Fin |V|` satisfying `e(G) ≤ e(GStar)` and
`G.partiteDist 2 ≤ GStar.partiteDist 2`. -/
def OddCycleBipartiteStabilityAt.{u} (k : ℕ) : Prop :=
  2 ≤ k →
    ∃ δMax : ℝ, 0 < δMax ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δMax →
        ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < δ →
          ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            N ≤ Fintype.card V →
            (cycleGraph (2 * k - 1)).Free G →
            ((1 / 4 : ℝ) - δ) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
            (G.edgeFinset.card : ℝ) ≤ ((1 / 4 : ℝ) - δ₀) * (Fintype.card V : ℝ) ^ 2 →
            ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
              PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph (2 * k + 1)) ∧
              G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
              G.partiteDist 2 ≤ GStar.partiteDist 2

/-- Definitional unfolding of `SimpleGraph.OddCycleBipartiteStabilityAt`. -/
theorem oddCycleBipartiteStabilityAt_def.{u} (k : ℕ) :
    OddCycleBipartiteStabilityAt.{u} k ↔
      (2 ≤ k →
        ∃ δMax : ℝ, 0 < δMax ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ δMax →
            ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < δ →
              ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
                N ≤ Fintype.card V →
                (cycleGraph (2 * k - 1)).Free G →
                ((1 / 4 : ℝ) - δ) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
                (G.edgeFinset.card : ℝ) ≤ ((1 / 4 : ℝ) - δ₀) * (Fintype.card V : ℝ) ^ 2 →
                ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
                  PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph (2 * k + 1)) ∧
                  G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
                  G.partiteDist 2 ≤ GStar.partiteDist 2) :=
  Iff.rfl

@[simp]
theorem oddCycleBipartiteStabilityAt_iff.{u} (k : ℕ) :
    OddCycleBipartiteStabilityAt.{u} k ↔
      (2 ≤ k →
        ∃ δMax : ℝ, 0 < δMax ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ δMax →
            ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < δ →
              ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
                N ≤ Fintype.card V →
                (cycleGraph (2 * k - 1)).Free G →
                ((1 / 4 : ℝ) - δ) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
                (G.edgeFinset.card : ℝ) ≤ ((1 / 4 : ℝ) - δ₀) * (Fintype.card V : ℝ) ^ 2 →
                ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
                  PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph (2 * k + 1)) ∧
                  G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
                  G.partiteDist 2 ≤ GStar.partiteDist 2) :=
  Iff.rfl

/-- The **Odd-Cycle Bipartite Stability Conjecture** (Korándi, Roberts, and Scott, 2021): for
every `k ≥ 2`, `SimpleGraph.OddCycleBipartiteStabilityAt k` holds. -/
def OddCycleBipartiteStabilityConjecture.{u} : Prop :=
  ∀ k : ℕ, 2 ≤ k → OddCycleBipartiteStabilityAt.{u} k

/-- Definitional unfolding of `SimpleGraph.OddCycleBipartiteStabilityConjecture`. -/
theorem oddCycleBipartiteStabilityConjecture_def.{u} :
    OddCycleBipartiteStabilityConjecture.{u} ↔
      ∀ k : ℕ, 2 ≤ k → OddCycleBipartiteStabilityAt.{u} k :=
  Iff.rfl

@[simp]
theorem oddCycleBipartiteStabilityConjecture_iff.{u} :
    OddCycleBipartiteStabilityConjecture.{u} ↔
      ∀ k : ℕ, 2 ≤ k → OddCycleBipartiteStabilityAt.{u} k :=
  Iff.rfl

/-- Specializing `SimpleGraph.OddCycleBipartiteStabilityConjecture` to a fixed `k ≥ 2`. -/
theorem OddCycleBipartiteStabilityConjecture.at.{u}
    (h : OddCycleBipartiteStabilityConjecture.{u}) {k : ℕ} (hk : 2 ≤ k) :
    OddCycleBipartiteStabilityAt.{u} k :=
  h k hk

/-- Graph isomorphisms preserve `r`-partite edit distance. -/
theorem Iso.partiteDist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) :
    G.partiteDist r = H.partiteDist r := by
  classical
  rw [partiteDist_def, partiteDist_def]
  congr 1
  ext k
  constructor
  · rintro ⟨s, hscard, ⟨C⟩⟩
    refine ⟨s.map e.toEquiv.toEmbedding.sym2Map, ?_, ?_⟩
    · simpa [Finset.card_map] using hscard
    · refine ⟨Coloring.mk (C ∘ e.symm) fun {u v} huv ↦ ?_⟩
      rw [deleteEdges_adj] at huv
      have hGadj : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv.1
      have hnot : s(e.symm u, e.symm v) ∉ (s : Set (Sym2 V)) := by
        intro hmem
        apply huv.2
        rw [Finset.mem_coe, Finset.mem_map]
        refine ⟨s(e.symm u, e.symm v), Finset.mem_coe.mp hmem, ?_⟩
        simp [e.apply_symm_apply]
      exact C.valid (deleteEdges_adj.mpr ⟨hGadj, hnot⟩)
  · rintro ⟨s, hscard, ⟨C⟩⟩
    refine ⟨s.map e.symm.toEquiv.toEmbedding.sym2Map, ?_, ?_⟩
    · simpa [Finset.card_map] using hscard
    · refine ⟨Coloring.mk (C ∘ e) fun {u v} huv ↦ ?_⟩
      rw [deleteEdges_adj] at huv
      have hHadj : H.Adj (e u) (e v) := e.map_rel_iff.mpr huv.1
      have hnot : s(e u, e v) ∉ (s : Set (Sym2 W)) := by
        intro hmem
        apply huv.2
        rw [Finset.mem_coe, Finset.mem_map]
        refine ⟨s(e u, e v), Finset.mem_coe.mp hmem, ?_⟩
        simp [e.symm_apply_apply]
      exact C.valid (deleteEdges_adj.mpr ⟨hHadj, hnot⟩)

/-- Reduction of `SimpleGraph.OddCycleBipartiteStabilityAt` from `SimpleGraph (Fin n)` to arbitrary
finite vertex types in `Type u`. -/
theorem OddCycleBipartiteStabilityAt.of_fin.{u} {k : ℕ}
    (hfin : 2 ≤ k →
      ∃ δMax : ℝ, 0 < δMax ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δMax →
          ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < δ →
            ∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
              N ≤ n →
              (cycleGraph (2 * k - 1)).Free G →
              ((1 / 4 : ℝ) - δ) * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
              (G.edgeFinset.card : ℝ) ≤ ((1 / 4 : ℝ) - δ₀) * (n : ℝ) ^ 2 →
              ∃ (GStar : SimpleGraph (Fin n)) (_ : DecidableRel GStar.Adj),
                PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph (2 * k + 1)) ∧
                G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
                G.partiteDist 2 ≤ GStar.partiteDist 2) :
    OddCycleBipartiteStabilityAt.{u} k := by
  rw [oddCycleBipartiteStabilityAt_def]
  intro hk
  obtain ⟨δMax, hδMax, h⟩ := hfin hk
  refine ⟨δMax, hδMax, fun δ hδ hδm δ₀ hδ₀ hδ₀δ ↦ ?_⟩
  obtain ⟨N, hN⟩ := h δ hδ hδm δ₀ hδ₀ hδ₀δ
  refine ⟨N, fun V _ G _ hcard hfree hlo hhi ↦ ?_⟩
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g G' := ⟨e, fun {u v} ↦ by simp [G']⟩
  have hfree' : (cycleGraph (2 * k - 1)).Free G' := (free_congr_right iso).mp hfree
  have hedge : G'.edgeFinset.card = G.edgeFinset.card := iso.card_edgeFinset_eq.symm
  have hdist : G'.partiteDist 2 = G.partiteDist 2 := (iso.partiteDist_eq 2).symm
  obtain ⟨GStar, dStar, hblow, he, hd⟩ :=
    hN (Fintype.card V) G' hcard hfree' (hedge ▸ hlo) (hedge ▸ hhi)
  exact ⟨GStar, dStar, hblow, hedge ▸ he, hdist ▸ hd⟩

/-- Specialization of `SimpleGraph.OddCycleBipartiteStabilityAt` to `SimpleGraph (Fin n)`. -/
theorem OddCycleBipartiteStabilityAt.to_fin.{u} {k : ℕ}
    (h : OddCycleBipartiteStabilityAt.{u} k) (hk : 2 ≤ k) :
    ∃ δMax : ℝ, 0 < δMax ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δMax →
        ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < δ →
          ∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            N ≤ n →
            (cycleGraph (2 * k - 1)).Free G →
            ((1 / 4 : ℝ) - δ) * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
            (G.edgeFinset.card : ℝ) ≤ ((1 / 4 : ℝ) - δ₀) * (n : ℝ) ^ 2 →
            ∃ (GStar : SimpleGraph (Fin n)) (_ : DecidableRel GStar.Adj),
              PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph (2 * k + 1)) ∧
              G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
              G.partiteDist 2 ≤ GStar.partiteDist 2 := by
  rw [oddCycleBipartiteStabilityAt_def] at h
  obtain ⟨δMax, hδMax, h⟩ := h hk
  refine ⟨δMax, hδMax, fun δ hδ hδm δ₀ hδ₀ hδ₀δ ↦ ?_⟩
  obtain ⟨N, hN⟩ := h δ hδ hδm δ₀ hδ₀ hδ₀δ
  refine ⟨N, fun n G _ hn hfree hlo hhi ↦ ?_⟩
  classical
  let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap ULift.down
  let iso : G' ≃g G := ⟨Equiv.ulift, fun {_ _} ↦ Iff.rfl⟩
  have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
  have hfree' : (cycleGraph (2 * k - 1)).Free G' := (free_congr_right iso).mpr hfree
  have hedge : G'.edgeFinset.card = G.edgeFinset.card := iso.card_edgeFinset_eq
  have hdist : G'.partiteDist 2 = G.partiteDist 2 := iso.partiteDist_eq 2
  obtain ⟨GStar, dStar, hblow, he, hd⟩ :=
    hN (ULift.{u} (Fin n)) G' (by simpa [hcard] using hn) hfree'
      (by simpa [hcard, hedge] using hlo) (by simpa [hcard, hedge] using hhi)
  let eqFin : Fin n ≃ Fin (Fintype.card (ULift.{u} (Fin n))) := finCongr hcard.symm
  let GStar' : SimpleGraph (Fin n) := GStar.comap eqFin
  let isoStar : GStar' ≃g GStar := ⟨eqFin, fun {_ _} ↦ Iff.rfl⟩
  refine ⟨GStar', inferInstance, ?_, ?_, ?_⟩
  · exact (PaperLib.SimpleGraph.IsBlowup.congr isoStar Iso.refl).mpr hblow
  · rw [isoStar.card_edgeFinset_eq, ← hedge]
    exact he
  · rw [isoStar.partiteDist_eq 2, ← hdist]
    exact hd

/-- Characterization of `SimpleGraph.OddCycleBipartiteStabilityAt` via graphs on `Fin n`. -/
theorem oddCycleBipartiteStabilityAt_iff_fin.{u} (k : ℕ) :
    OddCycleBipartiteStabilityAt.{u} k ↔
      (2 ≤ k →
        ∃ δMax : ℝ, 0 < δMax ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ δMax →
            ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < δ →
              ∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
                N ≤ n →
                (cycleGraph (2 * k - 1)).Free G →
                ((1 / 4 : ℝ) - δ) * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
                (G.edgeFinset.card : ℝ) ≤ ((1 / 4 : ℝ) - δ₀) * (n : ℝ) ^ 2 →
                ∃ (GStar : SimpleGraph (Fin n)) (_ : DecidableRel GStar.Adj),
                  PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph (2 * k + 1)) ∧
                  G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
                  G.partiteDist 2 ≤ GStar.partiteDist 2) :=
  ⟨fun h hk ↦ h.to_fin hk, fun h ↦ OddCycleBipartiteStabilityAt.of_fin h⟩

/-- Universe invariance of `SimpleGraph.OddCycleBipartiteStabilityAt`. -/
theorem oddCycleBipartiteStabilityAt_ulift.{u, v} (k : ℕ) :
    OddCycleBipartiteStabilityAt.{u} k ↔ OddCycleBipartiteStabilityAt.{v} k :=
  (oddCycleBipartiteStabilityAt_iff_fin.{u} k).trans
    (oddCycleBipartiteStabilityAt_iff_fin.{v} k).symm

/-- Universe invariance of `SimpleGraph.OddCycleBipartiteStabilityConjecture`. -/
theorem oddCycleBipartiteStabilityConjecture_ulift.{u, v} :
    OddCycleBipartiteStabilityConjecture.{u} ↔ OddCycleBipartiteStabilityConjecture.{v} := by
  simp only [oddCycleBipartiteStabilityConjecture_def]
  exact forall₂_congr fun k _ ↦ oddCycleBipartiteStabilityAt_ulift.{u, v} k

end Conjecture

/-! ### 2. Unconditional Turán and Bipartite Theorems -/

section BipartiteBaseCases

/-- For every `m ≥ 2` and `n : ℕ`, the bipartite Turán graph `turanGraph n 2` is a blow-up of
`cycleGraph m` (along `v ↦ ⟨v.1 % 2, ...⟩`). -/
theorem isBlowup_turanGraph_two_cycleGraph (m n : ℕ) (hm : 2 ≤ m) :
    PaperLib.SimpleGraph.IsBlowup (turanGraph n 2) (cycleGraph m) := by
  rw [PaperLib.SimpleGraph.isBlowup_iff]
  let f : Fin n → Fin m := fun v ↦ ⟨v.val % 2, lt_of_lt_of_le (Nat.mod_lt v.val zero_lt_two) hm⟩
  refine ⟨f, PaperLib.SimpleGraph.isBlowupOf_iff.mpr fun u v ↦ ?_⟩
  rw [turanGraph_adj]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
  rw [cycleGraph_adj]
  have hu2 : u.val % 2 = 0 ∨ u.val % 2 = 1 := Nat.mod_two_eq_zero_or_one u.val
  have hv2 : v.val % 2 = 0 ∨ v.val % 2 = 1 := Nat.mod_two_eq_zero_or_one v.val
  rcases hu2 with hu | hu <;> rcases hv2 with hv | hv
  · have hfu : f u = 0 := Fin.ext hu
    have hfv : f v = 0 := Fin.ext hv
    simp [hu, hv, hfu, hfv]
  · have hfu : f u = 0 := Fin.ext hu
    have hfv : f v = 1 := Fin.ext hv
    simp [hu, hv, hfu, hfv]
  · have hfu : f u = 1 := Fin.ext hu
    have hfv : f v = 0 := Fin.ext hv
    simp [hu, hv, hfu, hfv]
  · have hfu : f u = 1 := Fin.ext hu
    have hfv : f v = 1 := Fin.ext hv
    simp [hu, hv, hfu, hfv]

/-- For every `k ≥ 2` and `n : ℕ`, `turanGraph n 2` is a blow-up of `cycleGraph (2 * k + 1)`. -/
theorem exists_blowup_cycleGraph_odd_turanGraph (k n : ℕ) (hk : 2 ≤ k) :
    PaperLib.SimpleGraph.IsBlowup (turanGraph n 2) (cycleGraph (2 * k + 1)) :=
  isBlowup_turanGraph_two_cycleGraph (2 * k + 1) n (by omega)

/-- For any `k ≥ 2` and any `2`-colorable graph `G` on `V`, `turanGraph (Fintype.card V) 2` is a
blow-up of `cycleGraph (2 * k + 1)` with at least as many edges and `G.partiteDist 2 ≤
(turanGraph (Fintype.card V) 2).partiteDist 2`. -/
theorem turanGraph_two_ge_of_colorable_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hcol : G.Colorable 2) :
    PaperLib.SimpleGraph.IsBlowup (turanGraph (Fintype.card V) 2) (cycleGraph (2 * k + 1)) ∧
      G.edgeFinset.card ≤ (turanGraph (Fintype.card V) 2).edgeFinset.card ∧
      G.partiteDist 2 ≤ (turanGraph (Fintype.card V) 2).partiteDist 2 := by
  refine ⟨exists_blowup_cycleGraph_odd_turanGraph k (Fintype.card V) hk, ?_, ?_⟩
  · exact (hcol.cliqueFree (by decide : 2 < 3)).card_edgeFinset_le
  · rw [(G.partiteDist_eq_zero_iff_colorable zero_lt_two).mpr hcol]
    exact Nat.zero_le _

/-- Every bipartite (`G.Colorable 2`) graph unconditionally satisfies the conclusion of
`SimpleGraph.OddCycleBipartiteStabilityAt k` (with `GStar := turanGraph (Fintype.card V) 2`). -/
theorem exists_blowup_cycleGraph_odd_of_colorable_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hcol : G.Colorable 2) :
    ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
      PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph (2 * k + 1)) ∧
      G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
      G.partiteDist 2 ≤ GStar.partiteDist 2 :=
  ⟨turanGraph (Fintype.card V) 2, inferInstance, turanGraph_two_ge_of_colorable_two G hk hcol⟩

/-- Every finite graph with `G.partiteDist 2 = 0` unconditionally satisfies the conclusion of
`SimpleGraph.OddCycleBipartiteStabilityAt k`. -/
theorem exists_blowup_cycleGraph_odd_of_partiteDist_two_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hdist : G.partiteDist 2 = 0) :
    ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
      PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph (2 * k + 1)) ∧
      G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
      G.partiteDist 2 ≤ GStar.partiteDist 2 :=
  exists_blowup_cycleGraph_odd_of_colorable_two G hk
    ((G.partiteDist_eq_zero_iff_colorable zero_lt_two).mp hdist)

/-- Every finite graph with `G.bipartiteDist = 0` unconditionally satisfies the conclusion of
`SimpleGraph.OddCycleBipartiteStabilityAt k`. -/
theorem exists_blowup_cycleGraph_odd_of_bipartiteDist_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hdist : G.bipartiteDist = 0) :
    ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
      PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph (2 * k + 1)) ∧
      G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
      G.partiteDist 2 ≤ GStar.partiteDist 2 :=
  exists_blowup_cycleGraph_odd_of_partiteDist_two_eq_zero G hk
    (by rwa [partiteDist_two_eq_bipartiteDist])

end BipartiteBaseCases

/-! ### 3. Non-Vacuity Witnesses and Necessity of `δ₀ > 0` -/

section Witnesses

/-- Every cycle graph is a blow-up of itself. -/
theorem cycleGraph_isBlowup_self (m : ℕ) :
    PaperLib.SimpleGraph.IsBlowup (cycleGraph m) (cycleGraph m) :=
  PaperLib.SimpleGraph.isBlowup_refl (cycleGraph m)

/-- For every `k ≥ 1`, `cycleGraph (2 * k + 1)` is not `2`-colorable. -/
theorem not_colorable_two_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    ¬ (cycleGraph (2 * k + 1)).Colorable 2 := by
  intro hcol
  have hle : (cycleGraph (2 * k + 1)).chromaticNumber ≤ 2 := hcol.chromaticNumber_le
  have h3 : (cycleGraph (2 * k + 1)).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd (2 * k + 1) (by omega) ⟨k, by omega⟩
  rw [h3] at hle
  norm_num at hle

/-- For every `k ≥ 1`, `1 ≤ (cycleGraph (2 * k + 1)).partiteDist 2`. -/
theorem one_le_partiteDist_two_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (cycleGraph (2 * k + 1)).partiteDist 2 := by
  have hne : (cycleGraph (2 * k + 1)).partiteDist 2 ≠ 0 := by
    intro h0
    exact not_colorable_two_cycleGraph_odd hk
      (((cycleGraph (2 * k + 1)).partiteDist_eq_zero_iff_colorable zero_lt_two).mp h0)
  omega

/-- Concrete non-vacuity witness for `k = 2`: `cycleGraph 5` is `cycleGraph 3`-free, is a
blow-up of `cycleGraph 5`, has `5` edges, and satisfies `(cycleGraph 5).partiteDist 2 = 1`. -/
theorem cycleGraph_five_stability_witness :
    (cycleGraph 3).Free (cycleGraph 5) ∧
      PaperLib.SimpleGraph.IsBlowup (cycleGraph 5) (cycleGraph 5) ∧
      (cycleGraph 5).edgeFinset.card = 5 ∧
      (cycleGraph 5).partiteDist 2 = 1 := by
  refine ⟨?_, cycleGraph_isBlowup_self 5, ?_, partiteDist_cycleGraph_five⟩
  · rintro ⟨φ⟩
    have htri : ∀ a b c : Fin 5,
        ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj b c ∧ (cycleGraph 5).Adj a c) := by
      decide
    exact htri (φ 0) (φ 1) (φ 2)
      ⟨φ.toHom.map_rel (by decide), φ.toHom.map_rel (by decide), φ.toHom.map_rel (by decide)⟩
  · have hdeg := (cycleGraph 5).sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin 5, (cycleGraph 5).degree v = 10 := by decide
    omega

private lemma colorable_two_cycleGraph_induce_ne (m : ℕ) (hm : 2 ≤ m) (w : Fin m) :
    ((cycleGraph m).induce {x : Fin m | x ≠ w}).Colorable 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
  refine ⟨Coloring.mk
    (fun x ↦ ⟨(x.val - (w + 1)).val % 2, Nat.mod_lt _ zero_lt_two⟩) fun {u v} huv ↦ ?_⟩
  change (cycleGraph (m' + 2)).Adj u.val v.val at huv
  rw [cycleGraph_adj] at huv
  have step_ne : ∀ a b : Fin (m' + 2), a ≠ w → b ≠ w → a - b = 1 →
      (a - (w + 1)).val % 2 ≠ (b - (w + 1)).val % 2 := by
    intro a b _ hbw hab
    let d : Fin (m' + 2) := b - (w + 1)
    have ha_eq : a - (w + 1) = d + 1 := by
      rw [eq_add_of_sub_eq hab]
      dsimp [d]
      abel
    have hd1 : d + 1 ≠ 0 := by
      have hd_eq : d + 1 = b - w := by
        dsimp [d]
        abel
      rw [hd_eq]
      exact sub_ne_zero.mpr hbw
    have h1_val : (1 : Fin (m' + 2)).val = 1 :=
      Nat.mod_eq_of_lt (by omega : 1 < m' + 2)
    have hlt : d.val + 1 < m' + 2 := by
      by_contra hge
      have heq : d.val + 1 = m' + 2 := by omega
      apply hd1
      ext
      rw [Fin.val_add, h1_val, heq, Nat.mod_self]
      rfl
    have hval : (d + 1).val = d.val + 1 := by
      rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hlt]
    intro hmod
    rw [ha_eq, hval] at hmod
    omega
  rcases huv with huv | hvu
  · intro heq
    exact step_ne u.val v.val u.property v.property huv (congrArg Fin.val heq)
  · intro heq
    exact (step_ne v.val u.val v.property u.property hvu).symm (congrArg Fin.val heq)

private lemma surjective_of_isBlowup_cycleGraph_odd_of_not_colorable_two
    {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (hcol : ¬ G.Colorable 2) {f : V → Fin (2 * k + 1)}
    (hf : PaperLib.SimpleGraph.IsBlowupOf G (cycleGraph (2 * k + 1)) f) :
    Function.Surjective f := by
  by_contra hnsurj
  simp only [Function.Surjective, not_forall, not_exists] at hnsurj
  obtain ⟨w, hw⟩ := hnsurj
  obtain ⟨C⟩ := colorable_two_cycleGraph_induce_ne (2 * k + 1) (by omega) w
  apply hcol
  refine ⟨Coloring.mk (fun v ↦ C ⟨f v, hw v⟩) fun {u v} huv ↦ ?_⟩
  exact C.valid ((hf.adj_iff u v).mp huv)

private lemma sum_univ_seven {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have hu : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

private def c6ApexGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 6 ∧ v.val < 6 ∧ ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)) ∨
      (u.val = 6 ∧ v.val < 3) ∨ (v.val = 6 ∧ u.val < 3)
  symm := ⟨by
    rintro u v (⟨hu, hv, h | h⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact Or.inl ⟨hv, hu, Or.inr h⟩
    · exact Or.inl ⟨hv, hu, Or.inl h⟩
    · exact Or.inr (Or.inr ⟨hu, hv⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := by
    refine ⟨fun u h ↦ ?_⟩
    rcases h with ⟨hu, _, h | h⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> omega

private instance : DecidableRel c6ApexGraph.Adj := fun u v ↦ by
  dsimp [c6ApexGraph]
  infer_instance

private def c6ApexSizes (a b : ℕ) : Fin 7 → ℕ := ![1, 1, 1, 1, a, b, 1]

private lemma card_blowup_c6ApexSizes (a b : ℕ) :
    Fintype.card (Σ w : Fin 7, Fin (c6ApexSizes a b w)) = 5 + a + b := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [sum_univ_seven]
  simp [c6ApexSizes]
  omega

private lemma sum_c6Apex_adj (w : Fin 7 → ℕ) :
    (∑ u : Fin 7, ∑ v : Fin 7, if c6ApexGraph.Adj u v then w u * w v else 0) =
      2 * (w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 4 * w 5 + w 5 * w 0 +
        w 6 * w 0 + w 6 * w 1 + w 6 * w 2) := by
  have hadj : ∀ u v : Fin 7, c6ApexGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 5 ∨ v = 6)) ∨
      (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 6)) ∨
      (u = 2 ∧ (v = 1 ∨ v = 3 ∨ v = 6)) ∨
      (u = 3 ∧ (v = 2 ∨ v = 4)) ∨
      (u = 4 ∧ (v = 3 ∨ v = 5)) ∨
      (u = 5 ∧ (v = 4 ∨ v = 0)) ∨
      (u = 6 ∧ (v = 0 ∨ v = 1 ∨ v = 2)) := by
    decide
  simp_rw [hadj]
  rw [sum_univ_seven]
  simp_rw [sum_univ_seven]
  simp
  ring

private lemma card_edgeFinset_blowup_c6ApexSizes (a b : ℕ) :
    (c6ApexGraph.blowup (c6ApexSizes a b)).edgeFinset.card = 6 + a + b + a * b := by
  have h2 := two_mul_card_edgeFinset_blowup c6ApexGraph (c6ApexSizes a b)
  rw [sum_c6Apex_adj] at h2
  have hrhs :
      c6ApexSizes a b 0 * c6ApexSizes a b 1 + c6ApexSizes a b 1 * c6ApexSizes a b 2 +
        c6ApexSizes a b 2 * c6ApexSizes a b 3 + c6ApexSizes a b 3 * c6ApexSizes a b 4 +
        c6ApexSizes a b 4 * c6ApexSizes a b 5 + c6ApexSizes a b 5 * c6ApexSizes a b 0 +
        c6ApexSizes a b 6 * c6ApexSizes a b 0 + c6ApexSizes a b 6 * c6ApexSizes a b 1 +
        c6ApexSizes a b 6 * c6ApexSizes a b 2 = 6 + a + b + a * b := by
    simp [c6ApexSizes]
    ring
  rw [hrhs] at h2
  omega

private lemma cycleGraph_five_free_blowup_c6ApexSizes (a b : ℕ) :
    (cycleGraph 5).Free (c6ApexGraph.blowup (c6ApexSizes a b)) := by
  rintro ⟨φ⟩
  let g : Fin 5 → Fin 7 := fun i ↦ (φ i).1
  have hhom : ∀ u v : Fin 5, (cycleGraph 5).Adj u v → c6ApexGraph.Adj (g u) (g v) :=
    fun u v huv ↦ φ.toHom.map_rel huv
  have hinj : ∀ u v : Fin 5, u ≠ v → g u = g v → g u = 4 ∨ g u = 5 := by
    intro u v huv heq
    by_contra hnot
    have hcases : g u = 0 ∨ g u = 1 ∨ g u = 2 ∨ g u = 3 ∨ g u = 6 := by
      have hfin : ∀ x : Fin 7, x ≠ 4 → x ≠ 5 →
          x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 := by
        decide
      exact hfin (g u) (fun h ↦ hnot (Or.inl h)) (fun h ↦ hnot (Or.inr h))
    have hsz : c6ApexSizes a b (g u) = 1 := by
      rcases hcases with h | h | h | h | h <;> simp [h, c6ApexSizes]
    have h2 : (φ u).2.val = (φ v).2.val := by
      have hu1 : (φ u).2.val < 1 := hsz ▸ (φ u).2.isLt
      have hv1 : (φ v).2.val < 1 := (heq ▸ hsz) ▸ (φ v).2.isLt
      omega
    have hphi : φ u = φ v :=
      Sigma.ext heq ((Fin.heq_ext_iff (congrArg (c6ApexSizes a b) heq)).mpr h2)
    exact huv (φ.injective hphi)
  have hex6 : ∃ i₀ : Fin 5, g i₀ = 6 := by
    by_contra hno
    push Not at hno
    apply not_colorable_two_cycleGraph_odd (by decide : 1 ≤ 2)
    refine ⟨Coloring.mk (fun i ↦ ⟨(g i).val % 2, Nat.mod_lt _ zero_lt_two⟩) fun {u v} huv ↦ ?_⟩
    have hadj := hhom u v huv
    have hu6 := hno u
    have hv6 := hno v
    rcases hadj with ⟨hu, hv, h | h⟩ | ⟨hu, _⟩ | ⟨hv, _⟩
    · intro hmod
      simp only [Fin.mk.injEq] at hmod
      omega
    · intro hmod
      simp only [Fin.mk.injEq] at hmod
      omega
    · exact absurd (Fin.ext hu) hu6
    · exact absurd (Fin.ext hv) hv6
  obtain ⟨i₀, hi₀⟩ := hex6
  have hadj01 : (cycleGraph 5).Adj i₀ (i₀ + 1) := by fin_cases i₀ <;> decide
  have hadj12 : (cycleGraph 5).Adj (i₀ + 1) (i₀ + 2) := by fin_cases i₀ <;> decide
  have hadj23 : (cycleGraph 5).Adj (i₀ + 2) (i₀ + 3) := by fin_cases i₀ <;> decide
  have hadj34 : (cycleGraph 5).Adj (i₀ + 3) (i₀ + 4) := by fin_cases i₀ <;> decide
  have hadj40 : (cycleGraph 5).Adj (i₀ + 4) i₀ := by fin_cases i₀ <;> decide
  have hne02 : i₀ ≠ i₀ + 2 := by fin_cases i₀ <;> decide
  have hne03 : i₀ ≠ i₀ + 3 := by fin_cases i₀ <;> decide
  have hne12 : i₀ + 1 ≠ i₀ + 2 := by fin_cases i₀ <;> decide
  have hne13 : i₀ + 1 ≠ i₀ + 3 := by fin_cases i₀ <;> decide
  have hne14 : i₀ + 1 ≠ i₀ + 4 := by fin_cases i₀ <;> decide
  have hne23 : i₀ + 2 ≠ i₀ + 3 := by fin_cases i₀ <;> decide
  have hne24 : i₀ + 2 ≠ i₀ + 4 := by fin_cases i₀ <;> decide
  have hne34 : i₀ + 3 ≠ i₀ + 4 := by fin_cases i₀ <;> decide
  have hx1_6 : g (i₀ + 1) ≠ 6 := fun h ↦ by
    rcases hinj i₀ (i₀ + 1) (by fin_cases i₀ <;> decide) (hi₀.trans h.symm) with h4 | h5 <;>
      simp [hi₀] at *
  have hx2_6 : g (i₀ + 2) ≠ 6 := fun h ↦ by
    rcases hinj i₀ (i₀ + 2) hne02 (hi₀.trans h.symm) with h4 | h5 <;> simp [hi₀] at *
  have hx3_6 : g (i₀ + 3) ≠ 6 := fun h ↦ by
    rcases hinj i₀ (i₀ + 3) hne03 (hi₀.trans h.symm) with h4 | h5 <;> simp [hi₀] at *
  have hx4_6 : g (i₀ + 4) ≠ 6 := fun h ↦ by
    rcases hinj i₀ (i₀ + 4) (by fin_cases i₀ <;> decide) (hi₀.trans h.symm) with h4 | h5 <;>
      simp [hi₀] at *
  have hfinite : ∀ x₁ x₂ x₃ x₄ : Fin 7,
      c6ApexGraph.Adj 6 x₁ →
      c6ApexGraph.Adj x₁ x₂ →
      c6ApexGraph.Adj x₂ x₃ →
      c6ApexGraph.Adj x₃ x₄ →
      c6ApexGraph.Adj x₄ 6 →
      x₁ ≠ 6 → x₂ ≠ 6 → x₃ ≠ 6 → x₄ ≠ 6 →
      (x₁ = x₂ → x₁ = 4 ∨ x₁ = 5) →
      (x₁ = x₃ → x₁ = 4 ∨ x₁ = 5) →
      (x₁ = x₄ → x₁ = 4 ∨ x₁ = 5) →
      (x₂ = x₃ → x₂ = 4 ∨ x₂ = 5) →
      (x₂ = x₄ → x₂ = 4 ∨ x₂ = 5) →
      (x₃ = x₄ → x₃ = 4 ∨ x₃ = 5) →
      False := by
    intro x₁ x₂ x₃ x₄ h1 h2 h3 h4 h5 hx1 hx2 hx3 hx4 _ h13 _ _ h24 _
    have hc6 : ∀ u v : Fin 7, c6ApexGraph.Adj u v → u ≠ 6 → v ≠ 6 →
        (u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val := by
      rintro u v (⟨_, _, h⟩ | ⟨hu, _⟩ | ⟨hv, _⟩) hu6 hv6
      · exact h
      · exact absurd (Fin.ext hu) hu6
      · exact absurd (Fin.ext hv) hv6
    have h6 : ∀ u : Fin 7, c6ApexGraph.Adj 6 u → u.val < 3 := by
      rintro u (⟨h, _, _⟩ | ⟨_, hu⟩ | ⟨_, _⟩) <;> omega
    have h1' := h6 x₁ h1
    have h5' := h6 x₄ h5.symm
    have h2' := hc6 x₁ x₂ h2 hx1 hx2
    have h3' := hc6 x₂ x₃ h3 hx2 hx3
    have h4' := hc6 x₃ x₄ h4 hx3 hx4
    have hx2_lt : x₂.val < 6 := by have := x₂.isLt; omega
    have hx3_lt : x₃.val < 6 := by have := x₃.isLt; omega
    have hne13 : x₁.val ≠ x₃.val := fun h ↦ by
      rcases h13 (Fin.ext h) with heq | heq <;> simp [heq] at h1'
    have hne24 : x₂.val ≠ x₄.val := fun h ↦ by
      rcases h24 (Fin.ext h) with heq | heq <;> simp [← h, heq] at h5'
    omega
  exact hfinite (g (i₀ + 1)) (g (i₀ + 2)) (g (i₀ + 3)) (g (i₀ + 4))
    (hi₀ ▸ hhom i₀ (i₀ + 1) hadj01)
    (hhom (i₀ + 1) (i₀ + 2) hadj12)
    (hhom (i₀ + 2) (i₀ + 3) hadj23)
    (hhom (i₀ + 3) (i₀ + 4) hadj34)
    (hi₀ ▸ hhom (i₀ + 4) i₀ hadj40)
    hx1_6 hx2_6 hx3_6 hx4_6
    (hinj (i₀ + 1) (i₀ + 2) hne12)
    (hinj (i₀ + 1) (i₀ + 3) hne13)
    (hinj (i₀ + 1) (i₀ + 4) hne14)
    (hinj (i₀ + 2) (i₀ + 3) hne23)
    (hinj (i₀ + 2) (i₀ + 4) hne24)
    (hinj (i₀ + 3) (i₀ + 4) hne34)

private lemma partiteDist_two_blowup_c6ApexSizes (a b : ℕ) :
    (c6ApexGraph.blowup (c6ApexSizes a b)).partiteDist 2 = 1 := by
  let G := c6ApexGraph.blowup (c6ApexSizes a b)
  change G.partiteDist 2 = 1
  apply le_antisymm
  · let c : (Σ w : Fin 7, Fin (c6ApexSizes a b w)) → Fin 2 :=
      fun v ↦ if v.1 = 6 then 1 else ⟨v.1.val % 2, Nat.mod_lt _ zero_lt_two⟩
    refine (G.partiteDist_le_card_monoEdges c).trans ?_
    let e₀ : Sym2 (Σ w : Fin 7, Fin (c6ApexSizes a b w)) :=
      s(⟨1, ⟨0, by simp [c6ApexSizes]⟩⟩, ⟨6, ⟨0, by simp [c6ApexSizes]⟩⟩)
    have hsub : G.monoEdges c ⊆ {e₀} := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_monoEdges] at he
      rcases he with ⟨hadj, hcol⟩
      change c6ApexGraph.Adj u.1 v.1 at hadj
      have hc_adj : ∀ x y : Fin 7, c6ApexGraph.Adj x y →
          (if x = 6 then (1 : Fin 2) else ⟨x.val % 2, Nat.mod_lt _ zero_lt_two⟩) =
            (if y = 6 then (1 : Fin 2) else ⟨y.val % 2, Nat.mod_lt _ zero_lt_two⟩) →
          (x = 1 ∧ y = 6) ∨ (x = 6 ∧ y = 1) := by
        decide
      have hpair := hc_adj u.1 v.1 hadj hcol
      rw [Finset.mem_singleton]
      rcases hpair with ⟨hu1, hv6⟩ | ⟨hu6, hv1⟩
      · have hu2 : u.2.val = 0 := by
          have hlt := u.2.isLt
          simp [hu1, c6ApexSizes] at hlt
          omega
        have hv2 : v.2.val = 0 := by
          have hlt := v.2.isLt
          simp [hv6, c6ApexSizes] at hlt
          omega
        have hu_eq : u = ⟨1, ⟨0, by simp [c6ApexSizes]⟩⟩ :=
          Sigma.ext hu1 ((Fin.heq_ext_iff (congrArg (c6ApexSizes a b) hu1)).mpr hu2)
        have hv_eq : v = ⟨6, ⟨0, by simp [c6ApexSizes]⟩⟩ :=
          Sigma.ext hv6 ((Fin.heq_ext_iff (congrArg (c6ApexSizes a b) hv6)).mpr hv2)
        rw [hu_eq, hv_eq]
      · have hu2 : u.2.val = 0 := by
          have hlt := u.2.isLt
          simp [hu6, c6ApexSizes] at hlt
          omega
        have hv2 : v.2.val = 0 := by
          have hlt := v.2.isLt
          simp [hv1, c6ApexSizes] at hlt
          omega
        have hu_eq : u = ⟨6, ⟨0, by simp [c6ApexSizes]⟩⟩ :=
          Sigma.ext hu6 ((Fin.heq_ext_iff (congrArg (c6ApexSizes a b) hu6)).mpr hu2)
        have hv_eq : v = ⟨1, ⟨0, by simp [c6ApexSizes]⟩⟩ :=
          Sigma.ext hv1 ((Fin.heq_ext_iff (congrArg (c6ApexSizes a b) hv1)).mpr hv2)
        rw [hu_eq, hv_eq, Sym2.eq_swap]
    exact (Finset.card_le_card hsub).trans (by simp)
  · by_contra hlt
    have h0 : G.partiteDist 2 = 0 := by omega
    obtain ⟨C⟩ := (G.partiteDist_eq_zero_iff_colorable zero_lt_two).mp h0
    let v0 : Σ w : Fin 7, Fin (c6ApexSizes a b w) := ⟨0, ⟨0, by simp [c6ApexSizes]⟩⟩
    let v1 : Σ w : Fin 7, Fin (c6ApexSizes a b w) := ⟨1, ⟨0, by simp [c6ApexSizes]⟩⟩
    let v6 : Σ w : Fin 7, Fin (c6ApexSizes a b w) := ⟨6, ⟨0, by simp [c6ApexSizes]⟩⟩
    have h01 : C v0 ≠ C v1 := C.valid (by decide : c6ApexGraph.Adj 0 1)
    have h16 : C v1 ≠ C v6 := C.valid (by decide : c6ApexGraph.Adj 1 6)
    have h06 : C v0 ≠ C v6 := C.valid (by decide : c6ApexGraph.Adj 0 6)
    have hfin2 : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x ≠ z → False := by decide
    exact hfin2 (C v0) (C v1) (C v6) h01 h16 h06

private def c7Quad (b : Fin 7 → ℕ) : ℕ :=
  b 0 * b 1 + b 1 * b 2 + b 2 * b 3 + b 3 * b 4 + b 4 * b 5 + b 5 * b 6 + b 6 * b 0

private lemma fin_seven_cases :
    ∀ x : Fin 7, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
  decide

private lemma c7Quad_le_of_eq_zero (b : Fin 7 → ℕ) (i : Fin 7) (hi : b i = 0) :
    4 * c7Quad b ≤ (b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6) ^ 2 := by
  dsimp [c7Quad]
  rcases fin_seven_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hi] <;> zify
  · nlinarith [sq_nonneg ((b 1 + b 3 + b 5 : ℤ) - (b 2 + b 4 + b 6))]
  · nlinarith [sq_nonneg ((b 2 + b 4 + b 6 : ℤ) - (b 3 + b 5 + b 0))]
  · nlinarith [sq_nonneg ((b 3 + b 5 + b 0 : ℤ) - (b 4 + b 6 + b 1))]
  · nlinarith [sq_nonneg ((b 4 + b 6 + b 1 : ℤ) - (b 5 + b 0 + b 2))]
  · nlinarith [sq_nonneg ((b 5 + b 0 + b 2 : ℤ) - (b 6 + b 1 + b 3))]
  · nlinarith [sq_nonneg ((b 6 + b 1 + b 3 : ℤ) - (b 0 + b 2 + b 4))]
  · nlinarith [sq_nonneg ((b 0 + b 2 + b 4 : ℤ) - (b 1 + b 3 + b 5))]

private lemma four_mul_c7Quad_le (b : Fin 7 → ℕ) :
    4 * c7Quad b ≤ (b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6) ^ 2 := by
  let nbrSum : Fin 7 → ℕ := fun x ↦ b (x - 1) + b (x + 1)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7)) nbrSum
    ⟨0, Finset.mem_univ 0⟩
  let i : Fin 7 := j + 2
  have hi_le : nbrSum i ≤ nbrSum j := hj i (Finset.mem_univ i)
  let b' : Fin 7 → ℕ := fun x ↦ if x = i then 0 else if x = j then b j + b i else b x
  have hsum : b' 0 + b' 1 + b' 2 + b' 3 + b' 4 + b' 5 + b' 6 =
      b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 := by
    rcases fin_seven_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp [b', i] <;> omega
  have hQ : c7Quad b ≤ c7Quad b' := by
    dsimp [c7Quad, nbrSum] at hi_le ⊢
    rcases fin_seven_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp [b', i] at hi_le ⊢ <;> nlinarith
  have h0 : b' i = 0 := by simp [b']
  calc
    4 * c7Quad b ≤ 4 * c7Quad b' := Nat.mul_le_mul_left 4 hQ
    _ ≤ (b' 0 + b' 1 + b' 2 + b' 3 + b' 4 + b' 5 + b' 6) ^ 2 := c7Quad_le_of_eq_zero b' i h0
    _ = (b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6) ^ 2 := by rw [hsum]

private lemma sum_cycleGraph_seven (a : Fin 7 → ℕ) :
    (∑ u : Fin 7, ∑ v : Fin 7, if (cycleGraph 7).Adj u v then a u * a v else 0) =
      2 * c7Quad a := by
  have hadj : ∀ u v : Fin 7,
      (cycleGraph 7).Adj u v ↔
        (u = 0 ∧ (v = 1 ∨ v = 6)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨
        (u = 2 ∧ (v = 1 ∨ v = 3)) ∨ (u = 3 ∧ (v = 2 ∨ v = 4)) ∨
        (u = 4 ∧ (v = 3 ∨ v = 5)) ∨ (u = 5 ∧ (v = 4 ∨ v = 6)) ∨
        (u = 6 ∧ (v = 5 ∨ v = 0)) := by
    decide
  simp_rw [hadj]
  rw [sum_univ_seven]
  simp_rw [sum_univ_seven]
  simp [c7Quad]
  ring

private lemma c7_linear_bound {e q s n : ℕ} (hn : 7 ≤ n)
    (hs : s = n - 7) (he : e = 7 + 2 * s + q) (hquad : 4 * q ≤ s ^ 2) :
    4 * e ≤ n ^ 2 + 21 - 6 * n := by
  zify [hn, show 6 * n ≤ n ^ 2 + 21 by nlinarith] at hquad ⊢
  zify [hn] at hs
  nlinarith

private lemma card_edgeFinset_blowup_cycleGraph_seven_le {n : ℕ}
    (GStar : SimpleGraph (Fin n)) [DecidableRel GStar.Adj]
    (hblow : PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph 7))
    (hdist : 1 ≤ GStar.partiteDist 2) :
    4 * GStar.edgeFinset.card ≤ n ^ 2 + 21 - 6 * n ∧ 7 ≤ n := by
  obtain ⟨f, hf⟩ := PaperLib.SimpleGraph.isBlowup_iff.mp hblow
  have hncol : ¬ GStar.Colorable 2 := by
    intro hcol
    have h0 := (GStar.partiteDist_eq_zero_iff_colorable zero_lt_two).mpr hcol
    omega
  have hsurj : Function.Surjective f :=
    surjective_of_isBlowup_cycleGraph_odd_of_not_colorable_two GStar (by decide : 1 ≤ 3) hncol hf
  let a : Fin 7 → ℕ := fun i ↦ (Finset.univ.filter (fun v : Fin n ↦ f v = i)).card
  have ha_pos : ∀ i : Fin 7, 1 ≤ a i := fun i ↦ by
    obtain ⟨v, hv⟩ := hsurj i
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have ha_sum : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 = n := by
    have hs : ∑ i : Fin 7, a i = n := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin 7))) (fun _ _ ↦ Finset.mem_univ _)
      simpa [a] using hcard.symm
    simpa [sum_univ_seven] using hs
  have hn7 : 7 ≤ n := by
    have h0 := ha_pos 0; have h1 := ha_pos 1; have h2 := ha_pos 2; have h3 := ha_pos 3
    have h4 := ha_pos 4; have h5 := ha_pos 5; have h6 := ha_pos 6
    omega
  classical
  have fib_equiv : ∀ i : Fin 7, Fin (a i) ≃ {v : Fin n // f v = i} := fun i ↦
    (Fintype.equivFinOfCardEq (by simp [a, Fintype.card_subtype])).symm
  let eqV : (Σ i : Fin 7, Fin (a i)) ≃ Fin n :=
    (Equiv.sigmaCongrRight fib_equiv).trans (Equiv.sigmaFiberEquiv f)
  have heqV_fst : ∀ x : (Σ i : Fin 7, Fin (a i)), f (eqV x) = x.1 := fun x ↦ by
    dsimp [eqV]
    exact (fib_equiv x.1 x.2).property
  let iso : (cycleGraph 7).blowup a ≃g GStar :=
    ⟨eqV, fun {x y} ↦ by
      change GStar.Adj (eqV x) (eqV y) ↔ (cycleGraph 7).Adj x.1 y.1
      rw [hf.adj_iff (eqV x) (eqV y), heqV_fst x, heqV_fst y]⟩
  have h2 := two_mul_card_edgeFinset_blowup (cycleGraph 7) a
  rw [sum_cycleGraph_seven] at h2
  have hcard_iso : ((cycleGraph 7).blowup a).edgeFinset.card = GStar.edgeFinset.card := by
    convert iso.card_edgeFinset_eq
  have hedge : GStar.edgeFinset.card = c7Quad a := by omega
  let b : Fin 7 → ℕ := fun i ↦ a i - 1
  have hb_sum : b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 = n - 7 := by
    have h0 := ha_pos 0; have h1 := ha_pos 1; have h2 := ha_pos 2; have h3 := ha_pos 3
    have h4 := ha_pos 4; have h5 := ha_pos 5; have h6 := ha_pos 6
    dsimp [b]
    omega
  have ha_eq : ∀ i : Fin 7, a i = b i + 1 := fun i ↦ (Nat.sub_add_cancel (ha_pos i)).symm
  have hQ_eq : c7Quad a = 7 + 2 * (n - 7) + c7Quad b := by
    dsimp [c7Quad]
    rw [ha_eq 0, ha_eq 1, ha_eq 2, ha_eq 3, ha_eq 4, ha_eq 5, ha_eq 6]
    linarith
  have hquad := four_mul_c7Quad_le b
  rw [hb_sum] at hquad
  exact ⟨c7_linear_bound hn7 rfl (hedge.trans hQ_eq) hquad, hn7⟩

/-- Necessity of the upper density gap `0 < δ₀` in
`SimpleGraph.OddCycleBipartiteStabilityConjecture` at `k = 3`: for every `n ≥ 7`, there exists a
`cycleGraph 5`-free graph `G` on `Fin n` with `e(G) = n + 1 + ⌊(n - 5) / 2⌋ * ⌈(n - 5) / 2⌉`
(which satisfies `(1 / 4) n² - (3 / 2) n ≤ e(G)`) and `G.partiteDist 2 = 1`, such that no
blow-up `GStar` of `cycleGraph 7` on `Fin n` satisfies both `e(G) ≤ e(GStar)` and
`G.partiteDist 2 ≤ GStar.partiteDist 2`. -/
theorem exists_cycleGraph_five_free_dense_no_blowup_cycleGraph_seven
    {n : ℕ} (hn : 7 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      (cycleGraph 5).Free G ∧
      G.edgeFinset.card = n + 1 + ((n - 5) / 2) * (n - 5 - (n - 5) / 2) ∧
      G.partiteDist 2 = 1 ∧
      ∀ (GStar : SimpleGraph (Fin n)) [DecidableRel GStar.Adj],
        PaperLib.SimpleGraph.IsBlowup GStar (cycleGraph 7) →
        G.edgeFinset.card ≤ GStar.edgeFinset.card →
        ¬ G.partiteDist 2 ≤ GStar.partiteDist 2 := by
  classical
  let a : ℕ := (n - 5) / 2
  let b : ℕ := n - 5 - a
  let H := c6ApexGraph.blowup (c6ApexSizes a b)
  have hcard : Fintype.card (Σ w : Fin 7, Fin (c6ApexSizes a b w)) = n := by
    rw [card_blowup_c6ApexSizes]
    dsimp [a, b]
    omega
  obtain ⟨e⟩ := Fintype.truncEquivFin (Σ w : Fin 7, Fin (c6ApexSizes a b w))
  let eqV : (Σ w : Fin 7, Fin (c6ApexSizes a b w)) ≃ Fin n := e.trans (finCongr hcard)
  let G : SimpleGraph (Fin n) := H.comap eqV.symm
  let iso : H ≃g G := ⟨eqV, fun {u v} ↦ by simp [G]⟩
  have hfree : (cycleGraph 5).Free G :=
    (free_congr_right iso).mp (cycleGraph_five_free_blowup_c6ApexSizes a b)
  have hedge : G.edgeFinset.card = n + 1 + a * b := by
    rw [← iso.card_edgeFinset_eq, card_edgeFinset_blowup_c6ApexSizes]
    dsimp [a, b]
    omega
  have hdist : G.partiteDist 2 = 1 := by
    rw [← iso.partiteDist_eq 2, partiteDist_two_blowup_c6ApexSizes]
  refine ⟨G, inferInstance, hfree, hedge, hdist, fun GStar _ hblow hle hdist_le ↦ ?_⟩
  have h1 : 1 ≤ GStar.partiteDist 2 := hdist ▸ hdist_le
  have hbound := (card_edgeFinset_blowup_cycleGraph_seven_le GStar hblow h1).1
  have h4ab : (n - 5) ^ 2 ≤ 4 * (a * b) + 1 := by
    have hq : n - 5 = 2 * a + (n - 5) % 2 := by
      dsimp [a]
      omega
    have hmod : (n - 5) % 2 = 0 ∨ (n - 5) % 2 = 1 := Nat.mod_two_eq_zero_or_one (n - 5)
    rcases hmod with hm | hm
    · have hb : b = a := by dsimp [a, b]; omega
      rw [hb]
      nlinarith
    · have hb : b = a + 1 := by dsimp [a, b]; omega
      rw [hb]
      nlinarith
  have hG_gt : n ^ 2 + 21 - 6 * n < 4 * G.edgeFinset.card := by
    rw [hedge]
    zify [hn, show 6 * n ≤ n ^ 2 + 21 by nlinarith, show 5 ≤ n by omega] at h4ab ⊢
    nlinarith
  omega

end Witnesses

end SimpleGraph
