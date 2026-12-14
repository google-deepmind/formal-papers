/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Theta.RawTheta
import Mathlib.Tactic.TypeStar

/-!
# A prism is the line graph of a theta graph

A theta graph consists of two vertices joined by three internally disjoint tracks. Every prism is
the line graph of a theta graph whose tracks correspond to the three paths of the prism. The `k`-th
edge of each track is sent to the `k`-th vertex of the corresponding path.

## Main definitions

* `IsThetaDatum`: a graph made of three tracks between two vertices
* `IsPrismTheta`: a theta graph presenting a prism as its line graph, with matching indices

## Main results

* `exists_isPrismTheta`: every prism is the line graph of a theta graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The graph `Θ` consists of two vertices `x ≠ y` joined by three tracks `Q 0, Q 1, Q 2`, each with
at least one edge. The tracks meet only at their ends, and together they use every vertex and every
edge of `Θ`. -/
@[expose] def IsThetaDatum {m : ℕ} (Θ : SimpleGraph (Fin m)) (x y : Fin m)
    (Q : Fin 3 → List (Fin m)) : Prop :=
  x ≠ y ∧
  (∀ i : Fin 3, IsTrackFrom Θ (Q i) x y) ∧
  (∀ i : Fin 3, 2 ≤ (Q i).length) ∧
  (∀ i j : Fin 3, i ≠ j → ∀ v ∈ trackInterior (Q i), v ∉ Q j) ∧
  (∀ i : Fin 3, ∀ v ∈ trackInterior (Q i), v ≠ x ∧ v ≠ y) ∧
  (∀ v : Fin m, v = x ∨ v = y ∨ ∃ i : Fin 3, v ∈ trackInterior (Q i)) ∧
  Θ.edgeSet = ⋃ i : Fin 3, trackEdges (Q i)

/-- The theta graph `Θ` presents the prism with paths `R` as its line graph through `φ`. The track
`Q i` has one more vertex than `R i`, and the `k`-th edge of `Q i` is sent to the `k`-th vertex of
`R i`. -/
@[expose] def IsPrismTheta {V : Type*} (G : SimpleGraph V) (R : Fin 3 → List V) (K : Set V)
    {m : ℕ} (Θ : SimpleGraph (Fin m)) (x y : Fin m) (Q : Fin 3 → List (Fin m))
    (φ : Θ.lineGraph ≃g G.induce K) : Prop :=
  IsThetaDatum Θ x y Q ∧
  (∀ i : Fin 3, (Q i).length = (R i).length + 1) ∧
  (∀ (i : Fin 3) (k : ℕ) (hk : k + 1 < (Q i).length),
    ∃ he : s((Q i)[k]'(by omega), (Q i)[k + 1]'hk) ∈ Θ.edgeSet,
      (R i)[k]? = some (↑(φ ⟨_, he⟩) : V))

end PaperLib.PerfectGraph

namespace PaperLib.PerfectGraph

/-- Every prism is the line graph of a theta graph, with the tracks and indices matching the paths
of the prism. -/
theorem exists_isPrismTheta {V : Type*}
    (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V) (K : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2}) :
    ∃ (Θ : SimpleGraph (Fin (pathLength (R 0) + pathLength (R 1) + pathLength (R 2) + 2)))
      (x y : Fin (pathLength (R 0) + pathLength (R 1) + pathLength (R 2) + 2))
      (Q : Fin 3 → List (Fin (pathLength (R 0) + pathLength (R 1) + pathLength (R 2) + 2)))
      (φ : Θ.lineGraph ≃g G.induce K),
      IsPrismTheta G R K Θ x y Q φ := by
  classical
  let psi : rawTheta (rungSize R) ≃g rawThetaFin (rungSize R) :=
    SimpleGraph.Iso.map (rawThetaFinEquiv (rungSize R)) (rawTheta (rungSize R))
  let phi : (rawThetaFin (rungSize R)).lineGraph ≃g G.induce K :=
    psi.lineGraph.symm.trans (rawPrismIso G a b R K hprism hK)
  have htheta : IsThetaDatum (rawThetaFin (rungSize R)) (rawThetaFinLeft (rungSize R))
      (rawThetaFinRight (rungSize R)) (rawThetaFinTrack (rungSize R)) :=
    isRawThetaDatum_rawThetaFin (rungSize R)
  have hqfin : ∀ i : Fin 3, (rawThetaFinTrack (rungSize R) i).length = rungSize R i + 2 := fun i =>
    by simp only [rawThetaFinTrack, List.length_map, rawThetaTrack_length]
  refine ⟨rawThetaFin (rungSize R), rawThetaFinLeft (rungSize R), rawThetaFinRight (rungSize R),
    rawThetaFinTrack (rungSize R), phi, htheta, ?_, ?_⟩
  · intro i
    have hsize := rungSize_add_one hprism i
    exact (hqfin i).trans (by omega)
  · intro i k hk
    have hkedge : k < rungSize R i + 1 := by
      have hk' : k + 1 < rungSize R i + 2 := (hqfin i) ▸ hk
      omega
    let p : ThetaEdgeIndex (rungSize R) := ⟨i, ⟨k, hkedge⟩⟩
    let eraw : (rawTheta (rungSize R)).edgeSet := rawThetaIndexedEdge (rungSize R) p
    let efin : (rawThetaFin (rungSize R)).edgeSet := psi.lineGraph eraw
    have heval :
        (efin : Sym2 (Fin (rungSize R 0 + rungSize R 1 + rungSize R 2 + 2))) =
          s((rawThetaFinTrack (rungSize R) i)[k]'(Nat.lt_of_succ_lt hk),
            (rawThetaFinTrack (rungSize R) i)[k + 1]'hk) := by
      simp only [rawThetaFinTrack, List.getElem_map]
      rfl
    have he :
        s((rawThetaFinTrack (rungSize R) i)[k]'(Nat.lt_of_succ_lt hk),
          (rawThetaFinTrack (rungSize R) i)[k + 1]'hk) ∈ (rawThetaFin (rungSize R)).edgeSet := by
      rw [← heval]
      exact efin.2
    refine ⟨he, ?_⟩
    have hefin :
        (⟨s((rawThetaFinTrack (rungSize R) i)[k]'(Nat.lt_of_succ_lt hk),
            (rawThetaFinTrack (rungSize R) i)[k + 1]'hk), he⟩ :
          (rawThetaFin (rungSize R)).edgeSet) = efin := Subtype.ext heval.symm
    have happval :
        (↑(phi ⟨s((rawThetaFinTrack (rungSize R) i)[k]'(Nat.lt_of_succ_lt hk),
            (rawThetaFinTrack (rungSize R) i)[k + 1]'hk), he⟩) : V) = (↑(phi efin) : V) :=
      congrArg (fun x : K => (x : V)) (congrArg phi hefin)
    have hkR : k < (R i).length := by
      rw [← rungSize_add_one hprism i]
      exact hkedge
    have hbase : (R i)[k]? = some (↑(phi efin) : V) := by
      rw [List.getElem?_eq_getElem hkR]
      congr 1
      simp only [phi, efin, eraw, p, RelIso.trans_apply, RelIso.symm_apply_apply,
        rawPrismIso_rawThetaIndexedEdge, rungInK, rungVertex]
    exact hbase.trans (congrArg some happval.symm)

end PaperLib.PerfectGraph
