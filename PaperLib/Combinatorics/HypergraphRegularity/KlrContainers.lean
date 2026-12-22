module

public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference

/-!
# Disjoint-Increment Hypergraph Container Tuples

This module derives `TauCeti.UniformHypergraph.exists_disjoint_container_tuple` directly from
`TauCeti.UniformHypergraph.hypergraph_container` (`Container.lean`) and
`TauCeti.UniformHypergraph.IsDisjointIncrementTuple` (`ContainerTransference.lean`).

## Main declarations

- `TauCeti.UniformHypergraph.exists_disjoint_container_tuple`: proved under standard Lean axioms,
  disjoint-increment container-tuple theorem for `(K, τ)`-codegree bounded `r`-uniform
  hypergraphs (`2 ≤ r`), ready for sparse random transference and the probabilistic KŁR theorem.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-- **standard Lean axioms Disjoint-Increment Hypergraph Container Theorem**: for every
uniformity `2 ≤ r`, co-degree bound `1 ≤ K`, and target induced-edge fraction `ε ∈ (0, 1)`, there
exist a tuple length `L ≥ 1` and fingerprint constant `C₀ > 0` such that every `(K, τ)`-codegree
bounded `r`-uniform hypergraph `H` on a finite vertex type `V` (`0 < τ ≤ 1`) admits a
disjoint-increment fingerprint map `Φ : Finset V → Fin L → Finset V`, a secondary choice family
`M`, and containers `cont` covering every weak independent set of `H` with
`#(H.induce (cont R μ)).edges ≤ ε * #H.edges`. -/
theorem exists_disjoint_container_tuple.{u} {r : ℕ} (hr : 2 ≤ r)
    {K ε : ℝ} (hK : 1 ≤ K) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    ∃ (L : ℕ) (C₀ : ℝ), 1 ≤ L ∧ 0 < C₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → τ ≤ 1 → H.IsCodegreeBounded K τ →
        let rStar := ⌊C₀ * τ * (Fintype.card V : ℝ)⌋₊
        ∃ (Φ : Finset V → Fin L → Finset V)
          (M : (Fin L → Finset V) → Finset (Fin L → Finset V))
          (cont : (Fin L → Finset V) → (Fin L → Finset V) → Finset V),
          (∀ R, IsDisjointIncrementTuple L rStar R →
            #(M R) ≤ 2 ^ (L * ∑ i, #(R i)) ∧
            ∀ μ ∈ M R, (#(H.induce (cont R μ)).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
          (∀ I : Finset V, H.IsWeakIndep I →
            IsDisjointIncrementTuple L rStar (Φ I) ∧
            ∃ μ ∈ M (Φ I), univ.biUnion (Φ I) ⊆ I ∧ I ⊆ cont (Φ I) μ) := by
  classical
  obtain ⟨C₀, hC₀, hcont⟩ :=
    hypergraph_container.{u} (r := r) (by omega) (by linarith : 0 < K) hε0
  refine ⟨1, C₀, le_rfl, hC₀, fun {V} _ _ H {τ} hτ0 hτ1 hbdd ↦ ?_⟩
  obtain ⟨f, g, hfg⟩ := hcont H hτ0 hτ1 hbdd
  let Φ (I : Finset V) : Fin 1 → Finset V := fun _ ↦ f I
  let cont (R _ : Fin 1 → Finset V) : Finset V := g (R 0)
  let M (R : Fin 1 → Finset V) : Finset (Fin 1 → Finset V) :=
    if (#(H.induce (g (R 0))).edges : ℝ) ≤ ε * (#H.edges : ℝ) then {fun _ ↦ ∅} else ∅
  refine ⟨Φ, M, cont, fun R _ ↦ ⟨?_, fun μ hμ ↦ ?_⟩, fun I hI ↦ ?_⟩
  · dsimp only [M]
    split_ifs
    · rw [card_singleton]
      exact Nat.one_le_pow _ _ (by omega)
    · rw [card_empty]
      exact Nat.zero_le _
  · dsimp only [M] at hμ
    split_ifs at hμ with hle
    · exact hle
    · simp at hμ
  · obtain ⟨hfsub, hfcard, hIg, hedge⟩ := hfg I hI
    refine ⟨isDisjointIncrementTuple_iff.mpr ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      fun _ ↦ Nat.le_floor hfcard⟩, fun _ ↦ ∅, ?_, ?_, hIg⟩
    · dsimp only [M, Φ]
      simp [hedge]
    · exact biUnion_subset.mpr fun _ _ ↦ hfsub

end TauCeti.UniformHypergraph
