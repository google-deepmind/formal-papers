module

public import PaperLib.Combinatorics.Hypergraph.Uniform

import PaperLib.Combinatorics.HypergraphRegularity.ContainerScythe

/-!
# Balogh–Morris–Samotij Hypergraph Containers

This module exposes `TauCeti.UniformHypergraph.bms_hypergraph_container` by delegating to the
canonical Balogh–Morris–Samotij weighted scythe container theorem
(`TauCeti.UniformHypergraph.exists_hypergraph_container`) in
`PaperLib.Combinatorics.HypergraphRegularity.ContainerScythe`.

## Main declarations

- `TauCeti.UniformHypergraph.bms_hypergraph_container`: fingerprint-form hypergraph container
  theorem for arbitrary uniformity `r ≥ 1`, codegree constant `K > 0`, and edge reduction factor
  `ε > 0`.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-- **Balogh–Morris–Samotij Hypergraph Container Theorem (under standard Lean axioms)**: for every
uniformity `r ≥ 1` and constants `K > 0`, `ε > 0`, there exists `C > 0` such that every
`(K, τ)`-codegree bounded `r`-uniform hypergraph `H` on a finite vertex type `V` (`0 < τ ≤ 1`)
admits a fingerprint map `f : Finset V → Finset V` and a container map `g : Finset V → Finset V`
such that every weak independent set `I` of `H` satisfies `f I ⊆ I`, `#(f I) ≤ C * τ * |V|`,
`I ⊆ g (f I)`, and `#(H.induce (g (f I))).edges ≤ ε * #H.edges`. -/
theorem bms_hypergraph_container.{u} {r : ℕ} (hr : 1 ≤ r)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → τ ≤ 1 →
        (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
          (H.codegree T : ℝ) * (Fintype.card V : ℝ) ≤ K * τ ^ (ℓ - 1) * (#H.edges : ℝ)) →
        ∃ (f g : Finset V → Finset V),
          ∀ I : Finset V, H.IsWeakIndep I →
            f I ⊆ I ∧
            (#(f I) : ℝ) ≤ C * τ * (Fintype.card V : ℝ) ∧
            I ⊆ g (f I) ∧
            (#(H.induce (g (f I))).edges : ℝ) ≤ ε * (#H.edges : ℝ) :=
  exists_hypergraph_container.{u} hr hK hε

end TauCeti.UniformHypergraph
