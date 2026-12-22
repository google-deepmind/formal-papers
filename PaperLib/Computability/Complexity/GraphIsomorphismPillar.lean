module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Computability.Complexity.GraphIsomorphism

/-!
# Babai's Quasipolynomial-Time Theorem for Graph Isomorphism

This module states Babai's quasipolynomial-time decision theorem for Graph Isomorphism on finite
simple graphs as an isolated `megatheorem` over the canonical unary-delimited pair encoding and
multi-stack Turing machine time complexity predicate, together with small-graph base and
separation theorems proved under standard Lean axioms.

## Main results

- `PaperLib.Computability.graphIsoLanguage_of_le_one`: every pair of simple graphs on `Fin n`
  with `n ≤ 1` belongs to `graphIsoLanguage`, proved under standard Lean axioms.
- `PaperLib.Computability.not_mem_graphIsoLanguage_bot_top`: for `2 ≤ n`, the edgeless graph
  `⊥` and complete graph `⊤` on `Fin n` are not isomorphic (`∉ graphIsoLanguage`), proved under
  standard Lean axioms.
- `PaperLib.Computability.babai_graphIso_quasiPolyTime`: Babai's (STOC 2016) quasipolynomial-time
  decision `megatheorem` for `graphIsoLanguage` relative to `encodeGraphPair`.

## References

* L. Babai, *Graph Isomorphism in Quasipolynomial Time* (2016), Proceedings of the 48th Annual ACM
  SIGACT Symposium on Theory of Computing (STOC 2016), 684--697, Main Theorem,
  doi:10.1145/2897518.2897542.
* Keita Ishizuka, *The Closure of LCD-to-GI Reductions via Generalized Inner Products*,
  arXiv:2605.23120 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability

/-- Every two simple graphs on `Fin n` with `n ≤ 1` are isomorphic, so the pair
`(⟨n, G⟩, ⟨n, H⟩)` belongs to `graphIsoLanguage`. -/
theorem graphIsoLanguage_of_le_one {n : ℕ} (hn : n ≤ 1) (G H : SimpleGraph (Fin n)) :
    ((⟨n, G⟩, ⟨n, H⟩) :
      (Σ m : ℕ, SimpleGraph (Fin m)) × (Σ m : ℕ, SimpleGraph (Fin m))) ∈
      graphIsoLanguage := by
  rw [mem_graphIsoLanguage_iff]
  have : Subsingleton (Fin n) :=
    ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  refine ⟨⟨Equiv.refl (Fin n), ?_⟩⟩
  intro u v
  change H.Adj u v ↔ G.Adj u v
  have huv : u = v := Subsingleton.elim u v
  exact ⟨fun h ↦ absurd huv (H.ne_of_adj h), fun h ↦ absurd huv (G.ne_of_adj h)⟩

/-- For `2 ≤ n`, the edgeless graph `⊥` and complete graph `⊤` on `Fin n` are not isomorphic, so
`(⟨n, ⊥⟩, ⟨n, ⊤⟩)` does not belong to `graphIsoLanguage`. -/
theorem not_mem_graphIsoLanguage_bot_top {n : ℕ} (hn : 2 ≤ n) :
    ((⟨n, ⊥⟩, ⟨n, ⊤⟩) :
      (Σ m : ℕ, SimpleGraph (Fin m)) × (Σ m : ℕ, SimpleGraph (Fin m))) ∉
      graphIsoLanguage := by
  rw [mem_graphIsoLanguage_iff]
  rintro ⟨e⟩
  have hadj : (⊤ : SimpleGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    (SimpleGraph.top_adj _ _).mpr fun h ↦ by
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
  exact (SimpleGraph.bot_adj _ _).mp (e.symm.map_rel_iff.mpr hadj)

/-- **Babai's Quasipolynomial-Time Theorem for Graph Isomorphism**:
there exist constants `c ≥ 1` and `C > 0` and a decision function `d` deciding
`PaperLib.Computability.graphIsoLanguage` in deterministic multi-stack Turing machine time
`⌈2 ^ (C * (log₂ L)^c)⌉` with respect to the injective encoding
`PaperLib.Computability.encodeGraphPair`.

Reference: L. Babai, "Graph Isomorphism in Quasipolynomial Time", *Proceedings of the 48th
Annual ACM SIGACT Symposium on Theory of Computing (STOC 2016)*, ACM, 2016, pp. 684--697,
Main Theorem (`doi:10.1145/2897518.2897542`). -/
megatheorem babai_graphIso_quasiPolyTime :
    ∃ (c : ℕ) (C : ℝ) (_ : 1 ≤ c) (_ : 0 < C)
      (d : (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n)) → Bool),
      (∀ I : (Σ n : ℕ, SimpleGraph (Fin n)) × (Σ n : ℕ, SimpleGraph (Fin n)),
        I ∈ graphIsoLanguage ↔ d I = true) ∧
      _root_.Computability.ComputableInTime encodeGraphPair _root_.Computability.encodeBool
        (fun L ↦ Nat.ceil (Real.rpow 2 (C * (Real.logb 2 L) ^ c))) d

end PaperLib.Computability
