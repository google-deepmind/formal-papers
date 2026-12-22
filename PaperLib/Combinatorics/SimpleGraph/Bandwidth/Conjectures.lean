module

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal

/-!
# Cyclic Power and Path-Power Half-Degree Hamiltonicity Conjectures

This module defines canonical open conjecture predicates for bounded-bandwidth and cyclic
power Hamiltonicity (`PaperLib/CONJECTURES.md`):

* `SimpleGraph.CyclePowerHamiltonianConjectureAt`, `SimpleGraph.CyclePowerHamiltonianConjecture`:
  the Espuny Díaz–Lichev–Wunsch conjecture that for `3 ≤ n` and `1 ≤ k` with `2 * k ≤ n`,
  every spanning subgraph `G ≤ (cycleGraph n).graphPower k` with minimum degree at least `k + 1`
  is Hamiltonian.
* `SimpleGraph.PathPowerHalfDegreeHamiltonianConjectureAt`,
  `SimpleGraph.PathPowerHalfDegreeHamiltonianConjecture`: the half-degree bandwidth conjecture
  (`n ≥ 4`, `k ≥ 2`) that every spanning subgraph `G ≤ (pathGraph n).graphPower k` satisfying
  `2 * deg_G(v) ≥ deg_{P_n^k}(v) + 4` (equivalently `deg_G(v) ≥ deg_{P_n^k}(v) / 2 + 2` in `ℝ`)
  is Hamiltonian.
* Universe-polymorphic `[Fintype V]` equivalences, unconditional Dirac base cases (`2 * k = n`
  for cycles; `n = 4`, `k ≤ 3` vacuity and `(n, k) = (5, 4)` for path powers), and concrete
  nontrivial witnesses.

## References

* Alberto Espuny Díaz, Pranshu Gupta, Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia,
  *Dirac's theorem for graphs of bounded bandwidth*, arXiv:2407.05889 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Cycle Power Hamiltonicity Conjecture (Espuny Díaz–Lichev–Wunsch) -/

/-- Object-wise `(n, k)` case of the Espuny Díaz–Lichev–Wunsch cycle power Hamiltonicity
conjecture: every spanning subgraph `G ≤ (cycleGraph n).graphPower k` on `n` vertices with
minimum degree at least `k + 1` is Hamiltonian. -/
def CyclePowerHamiltonianConjectureAt (n k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    G ≤ (cycleGraph n).graphPower k →
    (∀ v : Fin n, k + 1 ≤ (G.neighborSet v).ncard) →
    G.IsHamiltonian

/-- Definitional expansion of `SimpleGraph.CyclePowerHamiltonianConjectureAt`. -/
lemma cyclePowerHamiltonianConjectureAt_def (n k : ℕ) :
    CyclePowerHamiltonianConjectureAt n k =
      (∀ G : SimpleGraph (Fin n),
        G ≤ (cycleGraph n).graphPower k →
        (∀ v : Fin n, k + 1 ≤ (G.neighborSet v).ncard) →
        G.IsHamiltonian) := rfl

@[simp, grind =]
lemma cyclePowerHamiltonianConjectureAt_iff (n k : ℕ) :
    CyclePowerHamiltonianConjectureAt n k ↔
      ∀ G : SimpleGraph (Fin n),
        G ≤ (cycleGraph n).graphPower k →
        (∀ v : Fin n, k + 1 ≤ (G.neighborSet v).ncard) →
        G.IsHamiltonian := Iff.rfl

/-- **Espuny Díaz–Lichev–Wunsch Cycle Power Hamiltonicity Conjecture**: for all integers
`n ≥ 3` and `k` with `1 ≤ k` and `2 * k ≤ n`, every spanning subgraph
`G ≤ (cycleGraph n).graphPower k` with minimum degree at least `k + 1` is Hamiltonian. -/
def CyclePowerHamiltonianConjecture : Prop :=
  ∀ ⦃n k : ℕ⦄, 3 ≤ n → 1 ≤ k → 2 * k ≤ n → CyclePowerHamiltonianConjectureAt n k

/-- Definitional expansion of `SimpleGraph.CyclePowerHamiltonianConjecture`. -/
lemma cyclePowerHamiltonianConjecture_def :
    CyclePowerHamiltonianConjecture =
      (∀ ⦃n k : ℕ⦄, 3 ≤ n → 1 ≤ k → 2 * k ≤ n → CyclePowerHamiltonianConjectureAt n k) := rfl

lemma cyclePowerHamiltonianConjecture_iff :
    CyclePowerHamiltonianConjecture ↔
      ∀ ⦃n k : ℕ⦄, 3 ≤ n → 1 ≤ k → 2 * k ≤ n → CyclePowerHamiltonianConjectureAt n k := Iff.rfl

private lemma Iso.isHamiltonian_iff {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsHamiltonian ↔ H.IsHamiltonian := by
  have hcard : Fintype.card V = Fintype.card W := e.card_eq
  refine ⟨fun hG hW ↦ ?_, fun hH hV ↦ ?_⟩
  · obtain ⟨a, p, hp⟩ := hG (hcard.symm ▸ hW)
    exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩
  · obtain ⟨a, p, hp⟩ := hH (hcard ▸ hV)
    exact ⟨e.symm a, p.map e.symm.toHom, hp.map e.symm.bijective⟩

/-- Universe-polymorphic characterization of `CyclePowerHamiltonianConjectureAt` over arbitrary
finite vertex types `V` of cardinality `n`. -/
theorem cyclePowerHamiltonianConjectureAt_iff_forall_fintype.{u} (n k : ℕ) :
    CyclePowerHamiltonianConjectureAt n k ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (e : V ≃ Fin n) (G : SimpleGraph V),
        G.comap e.symm ≤ (cycleGraph n).graphPower k →
        (∀ v : V, k + 1 ≤ (G.neighborSet v).ncard) →
        G.IsHamiltonian := by
  constructor
  · intro h V _ _ e G hsub hdeg
    have hH : (G.comap e.symm).IsHamiltonian := h (G.comap e.symm) hsub fun i ↦ by
      have hiso : G.comap e.symm ≃g G := Iso.comap e.symm G
      rw [← Set.ncard_image_of_injective _ hiso.injective, hiso.image_neighborSet]
      exact hdeg _
    exact ((Iso.comap e.symm G).isHamiltonian_iff).mp hH
  · intro h G hsub hdeg
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap e
    let hiso : G' ≃g G := Iso.comap e G
    have hcomap_eq : G'.comap e.symm = G := by
      ext a b
      simp [G']
    have hsub' : G'.comap e.symm ≤ (cycleGraph n).graphPower k := by
      rwa [hcomap_eq]
    have hdeg' : ∀ w : ULift.{u} (Fin n), k + 1 ≤ (G'.neighborSet w).ncard := fun w ↦ by
      have hcard : (G'.neighborSet w).ncard = (G.neighborSet (e w)).ncard := by
        rw [← Set.ncard_image_of_injective _ hiso.injective, hiso.image_neighborSet,
          Iso.comap_apply]
      exact hcard ▸ hdeg (e w)
    exact ((Iso.comap e G).isHamiltonian_iff).mp (h (ULift.{u} (Fin n)) e G' hsub' hdeg')

/-! ### Path-Power Half-Degree Hamiltonicity Conjecture -/

/-- Object-wise `(n, k)` case of the path-power half-degree Hamiltonicity conjecture: every
spanning subgraph `G ≤ (pathGraph n).graphPower k` satisfying
`deg_{P_n^k}(v) + 4 ≤ 2 * deg_G(v)` for all `v : Fin n` is Hamiltonian. -/
def PathPowerHalfDegreeHamiltonianConjectureAt (n k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    G ≤ (pathGraph n).graphPower k →
    (∀ v : Fin n,
      (((pathGraph n).graphPower k).neighborSet v).ncard + 4 ≤ 2 * (G.neighborSet v).ncard) →
    G.IsHamiltonian

/-- Definitional expansion of `SimpleGraph.PathPowerHalfDegreeHamiltonianConjectureAt`. -/
lemma pathPowerHalfDegreeHamiltonianConjectureAt_def (n k : ℕ) :
    PathPowerHalfDegreeHamiltonianConjectureAt n k =
      (∀ G : SimpleGraph (Fin n),
        G ≤ (pathGraph n).graphPower k →
        (∀ v : Fin n,
          (((pathGraph n).graphPower k).neighborSet v).ncard + 4 ≤ 2 * (G.neighborSet v).ncard) →
        G.IsHamiltonian) := rfl

@[simp, grind =]
lemma pathPowerHalfDegreeHamiltonianConjectureAt_iff (n k : ℕ) :
    PathPowerHalfDegreeHamiltonianConjectureAt n k ↔
      ∀ G : SimpleGraph (Fin n),
        G ≤ (pathGraph n).graphPower k →
        (∀ v : Fin n,
          (((pathGraph n).graphPower k).neighborSet v).ncard + 4 ≤ 2 * (G.neighborSet v).ncard) →
        G.IsHamiltonian := Iff.rfl

/-- Real-division equivalence of the half-degree condition: for natural numbers `dG` and `dH`,
`dH + 4 ≤ 2 * dG` is equivalent to `(dH : ℝ) / 2 + 2 ≤ (dG : ℝ)`. -/
theorem two_mul_ge_add_four_iff_real_div (dG dH : ℕ) :
    dH + 4 ≤ 2 * dG ↔ (dH : ℝ) / 2 + 2 ≤ (dG : ℝ) := by
  constructor <;> intro h
  · have h' : (dH : ℝ) + 4 ≤ 2 * (dG : ℝ) := by exact_mod_cast h
    linarith
  · have h' : (dH : ℝ) + 4 ≤ 2 * (dG : ℝ) := by linarith
    exact_mod_cast h'

/-- **Path-Power Half-Degree Hamiltonicity Conjecture**: for all integers `n ≥ 4` and `k ≥ 2`,
every spanning subgraph `G ≤ (pathGraph n).graphPower k` satisfying
`deg_G(v) ≥ deg_{P_n^k}(v) / 2 + 2` (equivalently `deg_{P_n^k}(v) + 4 ≤ 2 * deg_G(v)`) for every
`v : Fin n` is Hamiltonian. -/
def PathPowerHalfDegreeHamiltonianConjecture : Prop :=
  ∀ ⦃n k : ℕ⦄, 4 ≤ n → 2 ≤ k → PathPowerHalfDegreeHamiltonianConjectureAt n k

/-- Definitional expansion of `SimpleGraph.PathPowerHalfDegreeHamiltonianConjecture`. -/
lemma pathPowerHalfDegreeHamiltonianConjecture_def :
    PathPowerHalfDegreeHamiltonianConjecture =
      (∀ ⦃n k : ℕ⦄, 4 ≤ n → 2 ≤ k → PathPowerHalfDegreeHamiltonianConjectureAt n k) := rfl

lemma pathPowerHalfDegreeHamiltonianConjecture_iff :
    PathPowerHalfDegreeHamiltonianConjecture ↔
      ∀ ⦃n k : ℕ⦄, 4 ≤ n → 2 ≤ k → PathPowerHalfDegreeHamiltonianConjectureAt n k := Iff.rfl

/-- Universe-polymorphic characterization of `PathPowerHalfDegreeHamiltonianConjectureAt` over
arbitrary finite vertex types `V` of cardinality `n`. -/
theorem pathPowerHalfDegreeHamiltonianConjectureAt_iff_forall_fintype.{u} (n k : ℕ) :
    PathPowerHalfDegreeHamiltonianConjectureAt n k ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (e : V ≃ Fin n) (G : SimpleGraph V),
        G.comap e.symm ≤ (pathGraph n).graphPower k →
        (∀ v : V,
          (((pathGraph n).graphPower k).neighborSet (e v)).ncard + 4 ≤
            2 * (G.neighborSet v).ncard) →
        G.IsHamiltonian := by
  constructor
  · intro h V _ _ e G hsub hdeg
    let hiso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hH : (G.comap e.symm).IsHamiltonian := h (G.comap e.symm) hsub fun i ↦ by
      have himg : ((G.comap e.symm).neighborSet i).ncard =
          (G.neighborSet (e.symm i)).ncard := by
        rw [← Set.ncard_image_of_injective _ hiso.injective, hiso.image_neighborSet,
          Iso.comap_apply]
      rw [himg]
      simpa using hdeg (e.symm i)
    exact (hiso.isHamiltonian_iff).mp hH
  · intro h G hsub hdeg
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap e
    let hiso : G' ≃g G := Iso.comap e G
    have hcomap_eq : G'.comap e.symm = G := by
      ext a b
      simp [G']
    have hsub' : G'.comap e.symm ≤ (pathGraph n).graphPower k := by
      rwa [hcomap_eq]
    have hdeg' : ∀ w : ULift.{u} (Fin n),
        (((pathGraph n).graphPower k).neighborSet (e w)).ncard + 4 ≤
          2 * (G'.neighborSet w).ncard := fun w ↦ by
      have hcard : (G'.neighborSet w).ncard = (G.neighborSet (e w)).ncard := by
        rw [← Set.ncard_image_of_injective _ hiso.injective, hiso.image_neighborSet,
          Iso.comap_apply]
      rw [hcard]
      exact hdeg (e w)
    exact (hiso.isHamiltonian_iff).mp (h (ULift.{u} (Fin n)) e G' hsub' hdeg')

/-! ### Unconditional Base Cases and Nontrivial Witnesses -/

/-- When `2 * k = n` with `3 ≤ n`, the cycle power conjecture holds unconditionally by Dirac's
theorem. -/
theorem cyclePowerHamiltonianConjectureAt_of_two_mul_eq {n k : ℕ} (hn : 3 ≤ n) (hkn : 2 * k = n) :
    CyclePowerHamiltonianConjectureAt n k := fun G _ hdeg ↦ by
  classical
  refine isHamiltonian_of_dirac (by rw [Fintype.card_fin]; exact hn) fun v ↦ ?_
  have hnc := hdeg v
  rw [ncard_neighborSet] at hnc
  rw [Fintype.card_fin]
  omega

/-- Concrete base case `CyclePowerHamiltonianConjectureAt 4 2`. -/
theorem cyclePowerHamiltonianConjectureAt_four_two :
    CyclePowerHamiltonianConjectureAt 4 2 :=
  cyclePowerHamiltonianConjectureAt_of_two_mul_eq (by decide) rfl

/-- Nontrivial witness for `CyclePowerHamiltonianConjectureAt 4 2`: `⊤ : SimpleGraph (Fin 4)`
satisfies all hypotheses and is Hamiltonian. -/
theorem exists_subgraph_cycleGraph_four_two_isHamiltonian :
    ∃ G : SimpleGraph (Fin 4),
      G ≤ (cycleGraph 4).graphPower 2 ∧
      (∀ v : Fin 4, 2 + 1 ≤ (G.neighborSet v).ncard) ∧
      G.IsHamiltonian := by
  have hle : (⊤ : SimpleGraph (Fin 4)) ≤ (cycleGraph 4).graphPower 2 := fun u v huv ↦ by
    rw [graphPower_cycleGraph_adj]
    refine ⟨(top_adj _ _).mp huv, ?_⟩
    fin_cases u <;> fin_cases v <;> decide
  have hdeg : ∀ v : Fin 4, 2 + 1 ≤ ((⊤ : SimpleGraph (Fin 4)).neighborSet v).ncard := fun v ↦ by
    rw [ncard_neighborSet, complete_graph_degree, Fintype.card_fin]
  exact ⟨⊤, hle, hdeg, cyclePowerHamiltonianConjectureAt_four_two ⊤ hle hdeg⟩

/-- Vacuous base case: when `n = 4`, the path-power half-degree hypothesis fails at vertex `0`
(where `deg_{P_4^k}(0) ≤ 3`). -/
theorem pathPowerHalfDegreeHamiltonianConjectureAt_of_four (k : ℕ) :
    PathPowerHalfDegreeHamiltonianConjectureAt 4 k := fun G hle hdeg ↦ by
  exfalso
  have h0 := hdeg ⟨0, by decide⟩
  rw [ncard_neighborSet_graphPower_pathGraph] at h0
  have hsub := Set.ncard_le_ncard (neighborSet_mono hle ⟨0, by decide⟩)
  rw [ncard_neighborSet_graphPower_pathGraph] at hsub
  dsimp at h0 hsub
  omega

/-- Vacuous base case: when `k ≤ 3` and `n ≥ 1`, the path-power half-degree hypothesis fails at
vertex `0` (`deg_{P_n^k}(0) ≤ k ≤ 3`). -/
theorem pathPowerHalfDegreeHamiltonianConjectureAt_of_le_three {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ 3) : PathPowerHalfDegreeHamiltonianConjectureAt n k := fun G hle hdeg ↦ by
  exfalso
  have h0 := hdeg ⟨0, hn⟩
  rw [ncard_neighborSet_graphPower_pathGraph] at h0
  have hsub := Set.ncard_le_ncard (neighborSet_mono hle ⟨0, hn⟩)
  rw [ncard_neighborSet_graphPower_pathGraph] at hsub
  dsimp at h0 hsub
  omega

/-- First non-vacuous base case `(n, k) = (5, 4)` of the path-power half-degree conjecture, proved
unconditionally via Dirac's theorem. -/
theorem pathPowerHalfDegreeHamiltonianConjectureAt_five_four :
    PathPowerHalfDegreeHamiltonianConjectureAt 5 4 := fun G _ hdeg ↦ by
  classical
  refine isHamiltonian_of_dirac (by simp) fun v ↦ ?_
  have hv := hdeg v
  rw [ncard_neighborSet_graphPower_pathGraph, ncard_neighborSet] at hv
  have hdeg_p : min v.val 4 + min (5 - 1 - v.val) 4 = 4 := by
    have hvlt : v.val < 5 := v.isLt
    omega
  rw [Fintype.card_fin]
  omega

/-- Non-vacuous witness at `(n, k) = (5, 4)`: `⊤ : SimpleGraph (Fin 5)` satisfies all hypotheses
of `PathPowerHalfDegreeHamiltonianConjectureAt 5 4` and is Hamiltonian. -/
theorem top_five_pathPowerHalfDegree_witness :
    (⊤ : SimpleGraph (Fin 5)) ≤ (pathGraph 5).graphPower 4 ∧
      (∀ v : Fin 5,
        (((pathGraph 5).graphPower 4).neighborSet v).ncard + 4 ≤
          2 * ((⊤ : SimpleGraph (Fin 5)).neighborSet v).ncard) ∧
      (⊤ : SimpleGraph (Fin 5)).IsHamiltonian := by
  have hle : (⊤ : SimpleGraph (Fin 5)) ≤ (pathGraph 5).graphPower 4 := fun u v huv ↦ by
    rw [graphPower_pathGraph_adj]
    refine ⟨(top_adj _ _).mp huv, ?_⟩
    have hu : u.val < 5 := u.isLt
    have hv : v.val < 5 := v.isLt
    omega
  have hdeg : ∀ v : Fin 5,
      (((pathGraph 5).graphPower 4).neighborSet v).ncard + 4 ≤
        2 * ((⊤ : SimpleGraph (Fin 5)).neighborSet v).ncard := fun v ↦ by
    rw [ncard_neighborSet_graphPower_pathGraph, ncard_neighborSet, complete_graph_degree,
      Fintype.card_fin]
    have hv : v.val < 5 := v.isLt
    omega
  exact ⟨hle, hdeg, pathPowerHalfDegreeHamiltonianConjectureAt_five_four _ hle hdeg⟩

end SimpleGraph
