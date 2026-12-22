module

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension

import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# The Cycle-Rank Conjecture Connecting Metric Dimension and Zero Forcing

States the open **Cycle-Rank Conjecture** of Eroh, Kang, and Yi (2017) bounding the metric
dimension of any finite connected simple graph by the sum of its zero forcing number and its
cyclomatic number (cycle rank):
$$\dim(G) \le Z(G) + c(G).$$

## Main declarations

* `SimpleGraph.CycleRankConjecture`: canonical universe-independent `Prop` formulation of the
  Eroh–Kang–Yi cycle-rank conjecture over finite connected simple graphs on `Fin n`.
* `SimpleGraph.cycleRankConjecture_def`, `SimpleGraph.cycleRankConjecture_iff`: definitional and
  `@[simp]` unfolding lemmas.
* `SimpleGraph.CycleRankConjecture.bound`, `SimpleGraph.cycleRankConjecture_iff_forall_fintype`:
  universe-polymorphic specialization and equivalence for arbitrary `[Fintype V]`.
* `SimpleGraph.CycleRankConjecture.metricDim_le_zeroForcingNumber_of_isTree`,
  `SimpleGraph.CycleRankConjecture.metricDim_le_zeroForcingNumber_add_one_of_isUnicyclic`:
  conditional specializations to trees and unicyclic graphs under standard Lean axioms.
* `SimpleGraph.metricDim_le_zeroForcingNumber_add_cyclomaticNumber_completeGraph`,
  `SimpleGraph.metricDim_le_zeroForcingNumber_add_cyclomaticNumber_bot_fin_one`: unconditional
  verifications of the cycle-rank inequality on complete graphs and the singleton graph under
  standard Lean axioms.

## References

* L. Eroh, C. X. Kang, and E. Yi, *A comparison between the metric dimension and zero forcing
  number of trees and unicyclic graphs*, Acta Mathematica Sinica, English Series **33** (2017),
  731–747.
* Nicolas Bousquet, Quentin Deschamps, Aline Parreau, Ignacio M. Pelayo, *Metric dimension on
  sparse graphs and its applications to zero forcing sets*, arXiv:2111.07845 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-- **Cycle-rank conjecture** (Eroh, Kang, and Yi, *Acta Math. Sin. (Engl. Ser.)* **33** (2017),
731–747): for every finite connected simple graph `G`, the metric dimension `G.metricDim` is at
most `G.zeroForcingNumber + G.cyclomaticNumber`. -/
def CycleRankConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [Fintype G.edgeSet],
    G.Connected → G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber

/-- Definitional expansion of `SimpleGraph.CycleRankConjecture`. -/
theorem cycleRankConjecture_def :
    CycleRankConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [Fintype G.edgeSet],
        G.Connected → G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber) := by rfl

@[simp]
theorem cycleRankConjecture_iff :
    CycleRankConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [Fintype G.edgeSet],
        G.Connected → G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber := by rfl

/-- Universe-polymorphic specialization of `SimpleGraph.CycleRankConjecture` to a finite connected
simple graph on an arbitrary vertex type `V`. -/
theorem CycleRankConjecture.bound (hconj : CycleRankConjecture) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.Connected) :
    G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let φ : G' ≃g G := ⟨e.symm, fun {a b} ↦ Iff.rfl⟩
  let _ := Fintype.ofFinite G'.edgeSet
  have hbound := cycleRankConjecture_iff.mp hconj (Fintype.card V) G' (φ.connected_iff.mpr hG)
  rwa [φ.metricDim_eq, φ.zeroForcingNumber_eq, φ.cyclomaticNumber_eq] at hbound

/-- Equivalence between `SimpleGraph.CycleRankConjecture` (stated over `Fin n`) and the universally
quantified inequality over arbitrary finite vertex types `V : Type u`. -/
theorem cycleRankConjecture_iff_forall_fintype.{u} :
    CycleRankConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
        G.Connected → G.metricDim ≤ G.zeroForcingNumber + G.cyclomaticNumber := by
  refine ⟨fun h {V} _ G _ hG ↦ h.bound G hG, fun h ↦ cycleRankConjecture_iff.mpr fun n G _ hG ↦ ?_⟩
  classical
  let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift
  let φ : G' ≃g G := ⟨Equiv.ulift, fun {a b} ↦ Iff.rfl⟩
  let _ := Fintype.ofFinite G'.edgeSet
  have hbound := h G' (φ.connected_iff.mpr hG)
  rwa [φ.metricDim_eq, φ.zeroForcingNumber_eq, φ.cyclomaticNumber_eq] at hbound

/-- Conditional tree specialization of `SimpleGraph.CycleRankConjecture`: on any finite tree `T`,
`T.cyclomaticNumber = 0`, so `CycleRankConjecture` specializes to
`T.metricDim ≤ T.zeroForcingNumber`. -/
theorem CycleRankConjecture.metricDim_le_zeroForcingNumber_of_isTree
    (hconj : CycleRankConjecture) {V : Type*} [Finite V] (T : SimpleGraph V)
    (hT : T.IsTree) : T.metricDim ≤ T.zeroForcingNumber := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite T.edgeSet
  simpa [hT.cyclomaticNumber_eq_zero] using hconj.bound T hT.connected

/-- Conditional unicyclic specialization of `SimpleGraph.CycleRankConjecture`: on any finite
unicyclic graph `G`, `G.cyclomaticNumber = 1`, so `CycleRankConjecture` specializes to
`G.metricDim ≤ G.zeroForcingNumber + 1`. -/
theorem CycleRankConjecture.metricDim_le_zeroForcingNumber_add_one_of_isUnicyclic
    (hconj : CycleRankConjecture) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    G.metricDim ≤ G.zeroForcingNumber + 1 := by
  simpa [hG.cyclomaticNumber_eq_one] using hconj.bound G hG.1

/-- Unconditional verification of the cycle-rank inequality on every nonempty finite complete graph
`completeGraph V`: in fact `(completeGraph V).metricDim ≤ (completeGraph V).zeroForcingNumber`, and
hence `(completeGraph V).metricDim ≤ (completeGraph V).zeroForcingNumber +
(completeGraph V).cyclomaticNumber`. -/
theorem metricDim_le_zeroForcingNumber_add_cyclomaticNumber_completeGraph
    {V : Type*} [Fintype V] [Nonempty V] [Fintype (completeGraph V).edgeSet] :
    (completeGraph V).metricDim ≤
      (completeGraph V).zeroForcingNumber + (completeGraph V).cyclomaticNumber := by
  classical
  have hle_dim : (completeGraph V).metricDim ≤ Fintype.card V - 1 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hgen :
        (completeGraph V).IsMetricGenerator ((Finset.univ.erase v₀ : Finset V) : Set V) := by
      intro x y hxy
      by_cases hxv : x ≠ v₀
      · refine ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩), ?_⟩
        rw [edist_self]
        exact (edist_pos_of_ne hxy).ne
      · push Not at hxv
        have hyv : y ≠ v₀ := hxv ▸ hxy.symm
        refine ⟨y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩), ?_⟩
        rw [edist_self]
        exact (edist_pos_of_ne hxy.symm).ne'
    exact (metricDim_le_of_isMetricGenerator hgen).trans_eq
      (Finset.card_erase_of_mem (Finset.mem_univ v₀))
  have hge_zf : Fintype.card V - 1 ≤ (completeGraph V).zeroForcingNumber := by
    by_cases h1 : Fintype.card V ≤ 1
    · omega
    · obtain ⟨B, hB, hcard⟩ := (completeGraph V).exists_isZeroForcingSet_ncard_eq
      rw [← hcard]
      by_contra hlt
      have hdiff : 2 ≤ (Bᶜ : Set V).ncard := by
        have hsum := Set.ncard_add_ncard_compl B
        rw [Nat.card_eq_fintype_card] at hsum
        omega
      obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
      cases L with
      | nil =>
        simp only [List.map_nil, List.not_mem_nil, Set.ofPred_false, Set.union_empty] at huniv
        rw [huniv, Set.compl_univ, Set.ncard_empty] at hdiff
        omega
      | cons p L' =>
        have hzf := hL ⟨0, by simp⟩
        rw [forcingPrefix_def] at hzf
        simp only [List.take_zero, List.map_nil, List.not_mem_nil, Set.ofPred_false,
          Set.union_empty] at hzf
        obtain ⟨huB, hxW, _, huniq⟩ := hzf
        have hsub : ({p.2} : Set V) ⊂ Bᶜ := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr hxW, fun heq ↦ ?_⟩
          rw [← heq, Set.ncard_singleton] at hdiff
          omega
        obtain ⟨w, hwW, hwx⟩ := Set.exists_of_ssubset hsub
        have huw : p.1 ≠ w := fun h ↦ hwW (h ▸ huB)
        exact Set.notMem_singleton_iff.mp hwx (huniq w huw hwW)
  omega

/-- Concrete base-case check on the singleton graph `(⊥ : SimpleGraph (Fin 1))`:
`metricDim = 0`, `zeroForcingNumber = 1`, and `cyclomaticNumber = 0`. -/
theorem metricDim_le_zeroForcingNumber_add_cyclomaticNumber_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).metricDim = 0 ∧
      (⊥ : SimpleGraph (Fin 1)).zeroForcingNumber = 1 ∧
      (⊥ : SimpleGraph (Fin 1)).cyclomaticNumber = 0 := by
  refine ⟨?_, ?_, cyclomaticNumber_bot⟩
  · exact Nat.eq_zero_of_le_zero ((metricDim_le_of_isMetricGenerator (S := ∅) fun x y hxy ↦
      (hxy (Subsingleton.elim x y)).elim).trans_eq Finset.card_empty)
  · exact le_antisymm ((zeroForcingNumber_le_card _).trans_eq (by simp))
      (one_le_zeroForcingNumber _)

end SimpleGraph
