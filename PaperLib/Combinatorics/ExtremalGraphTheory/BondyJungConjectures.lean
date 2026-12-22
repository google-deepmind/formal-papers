module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.Linarith

/-!
# The Conjectures of Bondy and Jung on Generalized Cycle Domination

This module formalizes the six open conjectures of Bondy (1980), Jung (2001), and Nikoghosyan
for $\mathrm{PD}_\lambda$- and $\mathrm{CD}_\lambda$-cycles on finite simple graphs under
standard Lean axioms:

1. **Isomorphism invariance on complement subgraphs**: `Iso.longestPathOrder_delete_eq` and
   `Iso.extCircumference_delete_eq`.
2. **Six open conjecture predicates** on canonical finite types `Fin n`:
   - `BondySigmaPathConjecture` ($(\sigma, \overline{p})$-version, Bondy 1980);
   - `ReverseBondySigmaPathConjecture` (reverse $(\sigma, \overline{p})$-version);
   - `BondyDeltaPathConjecture` ($(\delta, \overline{p})$-version, Bondy 1980);
   - `JungDeltaPathConjecture` (reverse $(\delta, \overline{p})$-version, Jung 2001);
   - `BondySigmaCycleConjecture` ($(\sigma, \overline{c})$-version);
   - `ReverseBondySigmaCycleConjecture` (reverse $(\sigma, \overline{c})$-version).
3. **Universe-polymorphic lifting**: each conjecture lifts to arbitrary `{V : Type u} [Fintype V]`.
4. **Implication hierarchy and unconditional $\lambda = 1$ cases**: proves
   $(\sigma, \overline{p}) \implies (\delta, \overline{p})$,
   $(\sigma, \overline{p}) \implies (\sigma, \overline{c})$,
   $(\text{rev } \sigma, \overline{p}) \implies (\text{rev } \delta, \overline{p})$,
   $(\text{rev } \sigma, \overline{p}) \implies (\text{rev } \sigma, \overline{c})$,
   as well as all $\lambda = 1$ cases (Ore's theorem and Dirac's theorem).

## Main declarations

* `SimpleGraph.Iso.longestPathOrder_delete_eq`, `SimpleGraph.Iso.extCircumference_delete_eq`:
  isomorphism transfer for $p(G - C)$ and $c_{\mathrm{ext}}(G - C)$.
* `SimpleGraph.BondySigmaPathConjecture`, `SimpleGraph.ReverseBondySigmaPathConjecture`,
  `SimpleGraph.BondyDeltaPathConjecture`, `SimpleGraph.JungDeltaPathConjecture`,
  `SimpleGraph.BondySigmaCycleConjecture`, `SimpleGraph.ReverseBondySigmaCycleConjecture`
  (with `_def` and `@[simp] _iff` lemmas).
* `SimpleGraph.longestPathOrder_delete_le_of_bondySigmaPathConjecture`,
  `SimpleGraph.indepDegreeSum_sub_le_order_of_reverseBondySigmaPathConjecture`,
  `SimpleGraph.longestPathOrder_delete_le_of_bondyDeltaPathConjecture`,
  `SimpleGraph.mul_le_order_of_jungDeltaPathConjecture`,
  `SimpleGraph.extCircumference_delete_le_of_bondySigmaCycleConjecture`,
  `SimpleGraph.indepDegreeSum_sub_le_order_of_reverseBondySigmaCycleConjecture`:
  universe-polymorphic conditional corollaries.
* `SimpleGraph.bondyDeltaPathConjecture_of_bondySigmaPathConjecture`,
  `SimpleGraph.bondySigmaCycleConjecture_of_bondySigmaPathConjecture`,
  `SimpleGraph.jungDeltaPathConjecture_of_reverseBondySigmaPathConjecture`,
  `SimpleGraph.reverseBondySigmaCycleConjecture_of_reverseBondySigmaPathConjecture`:
  unconditional implication hierarchy.
* `SimpleGraph.longestPathOrder_delete_eq_zero_of_indepDegreeSum_two_ge`,
  `SimpleGraph.longestPathOrder_delete_eq_zero_of_dirac_one`,
  `SimpleGraph.indepDegreeSum_one_sub_le_order`: unconditional $\lambda = 1$ cases under standard
  Lean axioms.

## References

* Zhora Nikoghosyan, *A Note on Large Cycles in Graphs Around Conjectures of Bondy and Jung*,
  arXiv:2211.16446 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Isomorphism invariance on complement subgraphs -/

section IsoDelete

universe u v

private def isoInduceCompl {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : G.ExtCycle) :
    (G.induce C.vertsᶜ) ≃g (H.induce (C.map e.toHom e.injective).vertsᶜ) where
  toFun x := ⟨e x.val, fun hmem ↦ by
    rw [C.verts_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    exact x.property (e.injective hyx ▸ hy)⟩
  invFun y := ⟨e.symm y.val, fun hmem ↦ by
    let z : W := y.val
    have hmem' : z ∈ (C.map e.toHom e.injective).verts := by
      rw [C.verts_map]
      exact ⟨e.symm z, hmem, e.apply_symm_apply z⟩
    exact y.property hmem'⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' {a b} := e.map_adj_iff

/-- Graph isomorphisms preserve the longest path order of the complement `G - C`. -/
theorem Iso.longestPathOrder_delete_eq {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (C : G.ExtCycle) :
    (G.induce C.vertsᶜ).longestPathOrder =
      (H.induce (C.map e.toHom e.injective).vertsᶜ).longestPathOrder :=
  (isoInduceCompl e C).longestPathOrder_eq

/-- Graph isomorphisms preserve the extended circumference of the complement `G - C`. -/
theorem Iso.extCircumference_delete_eq {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (C : G.ExtCycle) :
    (G.induce C.vertsᶜ).extCircumference =
      (H.induce (C.map e.toHom e.injective).vertsᶜ).extCircumference :=
  (isoInduceCompl e C).extCircumference_eq

end IsoDelete

/-! ### 2. Statements of the six Bondy and Jung conjectures -/

section ConjectureDefs

/-- **Bondy's 1980 conjecture, $(\sigma, \overline{p})$-version**: if `G` is a finite
`lam`-vertex-connected simple graph of order `n` with `1 ≤ lam ≤ G.minDegree` and
`n + lam * (lam - 1) ≤ G.indepDegreeSum (lam + 1)`, then every longest extended cycle `C` in `G`
satisfies `(G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1`.

*Citation*: J. A. Bondy, *Longest paths and cycles in graphs of high degree*, Research Report
CORR 80-16, University of Waterloo (1980). -/
def BondySigmaPathConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
    ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
    ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1

/-- Definitional expansion of `SimpleGraph.BondySigmaPathConjecture`. -/
theorem bondySigmaPathConjecture_def :
    BondySigmaPathConjecture =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
        ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1) := by
  unfold BondySigmaPathConjecture; rfl

/-- Logical characterization of `SimpleGraph.BondySigmaPathConjecture`. -/
@[simp]
theorem bondySigmaPathConjecture_iff :
    BondySigmaPathConjecture ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
        ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1 := by
  rw [bondySigmaPathConjecture_def]

/-- **Reverse $(\sigma, \overline{p})$-version of Bondy's conjecture**: if `G` is a finite
`lam`-vertex-connected simple graph with `1 ≤ lam ≤ G.minDegree` and a longest extended cycle `C`
satisfies `lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder`, then `G.indepDegreeSum lam` is finite
and `(G.indepDegreeSum lam : ℤ) - lam * (lam - 2) ≤ C.order`. -/
def ReverseBondySigmaPathConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
    ∀ C : G.ExtCycle, C.IsLongest →
    lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder →
    ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
      (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ)

/-- Definitional expansion of `SimpleGraph.ReverseBondySigmaPathConjecture`. -/
theorem reverseBondySigmaPathConjecture_def :
    ReverseBondySigmaPathConjecture =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ∀ C : G.ExtCycle, C.IsLongest →
        lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder →
        ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
          (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ)) := by
  unfold ReverseBondySigmaPathConjecture; rfl

/-- Logical characterization of `SimpleGraph.ReverseBondySigmaPathConjecture`. -/
@[simp]
theorem reverseBondySigmaPathConjecture_iff :
    ReverseBondySigmaPathConjecture ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ∀ C : G.ExtCycle, C.IsLongest →
        lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder →
        ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
          (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ) := by
  rw [reverseBondySigmaPathConjecture_def]

/-- **Bondy's 1980 conjecture, $(\delta, \overline{p})$-version**: if `G` is a finite
`lam`-vertex-connected simple graph of order `n` with `1 ≤ lam ≤ G.minDegree` and
`(n + 2) / (lam + 1) + lam - 2 ≤ G.minDegree`, then every longest extended cycle `C` satisfies
`(G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1`.

*Citation*: J. A. Bondy, *Longest paths and cycles in graphs of high degree*, Research Report
CORR 80-16, University of Waterloo (1980). -/
def BondyDeltaPathConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
    ((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ) →
    ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1

/-- Definitional expansion of `SimpleGraph.BondyDeltaPathConjecture`. -/
theorem bondyDeltaPathConjecture_def :
    BondyDeltaPathConjecture =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ) →
        ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1) := by
  unfold BondyDeltaPathConjecture; rfl

/-- Logical characterization of `SimpleGraph.BondyDeltaPathConjecture`. -/
@[simp]
theorem bondyDeltaPathConjecture_iff :
    BondyDeltaPathConjecture ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ) →
        ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1 := by
  rw [bondyDeltaPathConjecture_def]

/-- **Jung's 2001 conjecture, reverse $(\delta, \overline{p})$-version**: if `G` is a finite
`lam`-vertex-connected simple graph with `1 ≤ lam ≤ G.minDegree` and a longest extended cycle `C`
satisfies `lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder`, then
`lam * (G.minDegree - lam + 2) ≤ C.order`.

*Citation*: H. A. Jung, *Degree bounds for long paths and cycles in $k$-connected graphs*, in
Computational Discrete Mathematics, Lecture Notes in Comput. Sci. **2122**, Springer (2001),
56–60. -/
def JungDeltaPathConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
    ∀ C : G.ExtCycle, C.IsLongest →
    lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder →
    lam * (G.minDegree - lam + 2) ≤ C.order

/-- Definitional expansion of `SimpleGraph.JungDeltaPathConjecture`. -/
theorem jungDeltaPathConjecture_def :
    JungDeltaPathConjecture =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ∀ C : G.ExtCycle, C.IsLongest →
        lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder →
        lam * (G.minDegree - lam + 2) ≤ C.order) := by
  unfold JungDeltaPathConjecture; rfl

/-- Logical characterization of `SimpleGraph.JungDeltaPathConjecture`. -/
@[simp]
theorem jungDeltaPathConjecture_iff :
    JungDeltaPathConjecture ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ∀ C : G.ExtCycle, C.IsLongest →
        lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder →
        lam * (G.minDegree - lam + 2) ≤ C.order := by
  rw [jungDeltaPathConjecture_def]

/-- **Bondy-type conjecture, $(\sigma, \overline{c})$-version**: if `G` is a finite
`lam`-vertex-connected simple graph of order `n` with `1 ≤ lam ≤ G.minDegree` and
`n + lam * (lam - 1) ≤ G.indepDegreeSum (lam + 1)`, then every longest extended cycle `C`
satisfies `(G.induce C.vertsᶜ).extCircumference ≤ lam - 1`. -/
def BondySigmaCycleConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
    ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
    ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).extCircumference ≤ lam - 1

/-- Definitional expansion of `SimpleGraph.BondySigmaCycleConjecture`. -/
theorem bondySigmaCycleConjecture_def :
    BondySigmaCycleConjecture =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
        ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).extCircumference ≤ lam - 1) := by
  unfold BondySigmaCycleConjecture; rfl

/-- Logical characterization of `SimpleGraph.BondySigmaCycleConjecture`. -/
@[simp]
theorem bondySigmaCycleConjecture_iff :
    BondySigmaCycleConjecture ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
        ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 := by
  rw [bondySigmaCycleConjecture_def]

/-- **Reverse $(\sigma, \overline{c})$-version of Bondy's conjecture**: if `G` is a finite
`lam`-vertex-connected simple graph with `1 ≤ lam ≤ G.minDegree` and a longest extended cycle `C`
satisfies `lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference`, then `G.indepDegreeSum lam` is finite
and `(G.indepDegreeSum lam : ℤ) - lam * (lam - 2) ≤ C.order`. -/
def ReverseBondySigmaCycleConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
    ∀ C : G.ExtCycle, C.IsLongest →
    lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference →
    ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
      (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ)

/-- Definitional expansion of `SimpleGraph.ReverseBondySigmaCycleConjecture`. -/
theorem reverseBondySigmaCycleConjecture_def :
    ReverseBondySigmaCycleConjecture =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ∀ C : G.ExtCycle, C.IsLongest →
        lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference →
        ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
          (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ)) := by
  unfold ReverseBondySigmaCycleConjecture; rfl

/-- Logical characterization of `SimpleGraph.ReverseBondySigmaCycleConjecture`. -/
@[simp]
theorem reverseBondySigmaCycleConjecture_iff :
    ReverseBondySigmaCycleConjecture ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree → G.IsVertexConnected lam →
        ∀ C : G.ExtCycle, C.IsLongest →
        lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference →
        ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
          (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ) := by
  rw [reverseBondySigmaCycleConjecture_def]

end ConjectureDefs

/-! ### 3. Universe-polymorphic lifting from `Fin n` -/

section Lifting

universe u

private lemma longest_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (i : G ≃g H) {C : G.ExtCycle} (hC : C.IsLongest) :
    (C.map i.toHom i.injective).IsLongest := by
  rw [ExtCycle.isLongest_iff] at hC ⊢
  rw [C.order_map, hC, i.extCircumference_eq]

/-- Universe-polymorphic form of `BondySigmaPathConjecture`. -/
theorem longestPathOrder_delete_le_of_bondySigmaPathConjecture
    (hConj : BondySigmaPathConjecture)
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    (hσ : ((Fintype.card V + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let i : G ≃g G' := Iso.map e G
  have h1 := (bondySigmaPathConjecture_iff.mp hConj) G' hlam (i.minDegree_eq ▸ hlam_le)
    (i.isVertexConnected_iff.mpr hconn) (i.indepDegreeSum_eq (lam + 1) ▸ hσ)
    (C.map i.toHom i.injective) (longest_map_iso i hC)
  rwa [← i.longestPathOrder_delete_eq C] at h1

/-- Universe-polymorphic form of `ReverseBondySigmaPathConjecture`. -/
theorem indepDegreeSum_sub_le_order_of_reverseBondySigmaPathConjecture
    (hConj : ReverseBondySigmaPathConjecture)
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hpbar : lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder) :
    ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
      (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let i : G ≃g G' := Iso.map e G
  have hpbar' : lam - 1 ≤ (G'.induce (C.map i.toHom i.injective).vertsᶜ).longestPathOrder := by
    rwa [← i.longestPathOrder_delete_eq C]
  obtain ⟨s, hs, hord⟩ := (reverseBondySigmaPathConjecture_iff.mp hConj) G' hlam
    (i.minDegree_eq ▸ hlam_le) (i.isVertexConnected_iff.mpr hconn)
    (C.map i.toHom i.injective) (longest_map_iso i hC) hpbar'
  rw [← i.indepDegreeSum_eq lam] at hs
  rw [C.order_map] at hord
  exact ⟨s, hs, hord⟩

/-- Universe-polymorphic form of `BondyDeltaPathConjecture`. -/
theorem longestPathOrder_delete_le_of_bondyDeltaPathConjecture
    (hConj : BondyDeltaPathConjecture)
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).longestPathOrder ≤ lam - 1 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let i : G ≃g G' := Iso.map e G
  have h1 := (bondyDeltaPathConjecture_iff.mp hConj) G' hlam (i.minDegree_eq ▸ hlam_le)
    (i.isVertexConnected_iff.mpr hconn) (i.minDegree_eq ▸ hδ)
    (C.map i.toHom i.injective) (longest_map_iso i hC)
  rwa [← i.longestPathOrder_delete_eq C] at h1

/-- Universe-polymorphic form of `JungDeltaPathConjecture`. -/
theorem mul_le_order_of_jungDeltaPathConjecture
    (hConj : JungDeltaPathConjecture)
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hpbar : lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let i : G ≃g G' := Iso.map e G
  have hpbar' : lam - 1 ≤ (G'.induce (C.map i.toHom i.injective).vertsᶜ).longestPathOrder := by
    rwa [← i.longestPathOrder_delete_eq C]
  have h1 := (jungDeltaPathConjecture_iff.mp hConj) G' hlam (i.minDegree_eq ▸ hlam_le)
    (i.isVertexConnected_iff.mpr hconn) (C.map i.toHom i.injective) (longest_map_iso i hC) hpbar'
  rwa [← i.minDegree_eq, C.order_map] at h1

/-- Universe-polymorphic form of `BondySigmaCycleConjecture`. -/
theorem extCircumference_delete_le_of_bondySigmaCycleConjecture
    (hConj : BondySigmaCycleConjecture)
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    (hσ : ((Fintype.card V + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let i : G ≃g G' := Iso.map e G
  have h1 := (bondySigmaCycleConjecture_iff.mp hConj) G' hlam (i.minDegree_eq ▸ hlam_le)
    (i.isVertexConnected_iff.mpr hconn) (i.indepDegreeSum_eq (lam + 1) ▸ hσ)
    (C.map i.toHom i.injective) (longest_map_iso i hC)
  rwa [← i.extCircumference_delete_eq C] at h1

/-- Universe-polymorphic form of `ReverseBondySigmaCycleConjecture`. -/
theorem indepDegreeSum_sub_le_order_of_reverseBondySigmaCycleConjecture
    (hConj : ReverseBondySigmaCycleConjecture)
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
      (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let i : G ≃g G' := Iso.map e G
  have hcbar' : lam - 1 ≤ (G'.induce (C.map i.toHom i.injective).vertsᶜ).extCircumference := by
    rwa [← i.extCircumference_delete_eq C]
  obtain ⟨s, hs, hord⟩ := (reverseBondySigmaCycleConjecture_iff.mp hConj) G' hlam
    (i.minDegree_eq ▸ hlam_le) (i.isVertexConnected_iff.mpr hconn)
    (C.map i.toHom i.injective) (longest_map_iso i hC) hcbar'
  rw [← i.indepDegreeSum_eq lam] at hs
  rw [C.order_map] at hord
  exact ⟨s, hs, hord⟩

end Lifting

/-! ### 4. Implication hierarchy and unconditional `λ = 1` cases -/

section HierarchyAndBaseCases

private lemma nat_mul_add_le_of_div_bound {n δ lam : ℕ} (hlam1 : 1 ≤ lam) (hlamδ : lam ≤ δ)
    (hδ : ((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (δ : ℝ)) :
    n + lam * (lam - 1) ≤ (lam + 1) * δ := by
  have hden : (0 : ℝ) < (lam : ℝ) + 1 := by positivity
  have h1 : (n : ℝ) + 2 ≤ ((δ : ℝ) - (lam : ℝ) + 2) * ((lam : ℝ) + 1) :=
    (div_le_iff₀ hden).mp (by linarith)
  have hsub : ((δ - lam + 2 : ℕ) : ℝ) = (δ : ℝ) - (lam : ℝ) + 2 := by
    rw [Nat.cast_add, Nat.cast_sub hlamδ]; norm_num
  rw [← hsub] at h1
  have hnat : n + 2 ≤ (δ - lam + 2) * (lam + 1) := by exact_mod_cast h1
  zify [hlam1, hlamδ] at hnat ⊢
  nlinarith

/-- `BondySigmaPathConjecture` implies `BondyDeltaPathConjecture`. -/
theorem bondyDeltaPathConjecture_of_bondySigmaPathConjecture
    (hConj : BondySigmaPathConjecture) : BondyDeltaPathConjecture := by
  rw [bondyDeltaPathConjecture_iff]
  intro n G _ lam hlam hlam_le hconn hδ C hC
  have hmul := nat_mul_add_le_of_div_bound hlam hlam_le hδ
  have hσ : ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) :=
    (Nat.cast_le.mpr hmul).trans (G.mul_minDegree_le_indepDegreeSum (lam + 1))
  exact (bondySigmaPathConjecture_iff.mp hConj) G hlam hlam_le hconn hσ C hC

/-- `BondySigmaPathConjecture` implies `BondySigmaCycleConjecture`. -/
theorem bondySigmaCycleConjecture_of_bondySigmaPathConjecture
    (hConj : BondySigmaPathConjecture) : BondySigmaCycleConjecture := by
  rw [bondySigmaCycleConjecture_iff]
  intro n G _ lam hlam hlam_le hconn hσ C hC
  have hp := (bondySigmaPathConjecture_iff.mp hConj) G hlam hlam_le hconn hσ C hC
  exact (G.induce C.vertsᶜ).extCircumference_le_longestPathOrder.trans hp

/-- `ReverseBondySigmaPathConjecture` implies `JungDeltaPathConjecture`. -/
theorem jungDeltaPathConjecture_of_reverseBondySigmaPathConjecture
    (hConj : ReverseBondySigmaPathConjecture) : JungDeltaPathConjecture := by
  rw [jungDeltaPathConjecture_iff]
  intro n G _ lam hlam hlam_le hconn C hC hpbar
  obtain ⟨s, hs, hord⟩ := (reverseBondySigmaPathConjecture_iff.mp hConj) G hlam hlam_le hconn
    C hC hpbar
  have hmul : lam * G.minDegree ≤ s := by
    have hle := G.mul_minDegree_le_indepDegreeSum lam
    rw [hs] at hle
    exact_mod_cast hle
  zify [hlam_le] at hmul ⊢
  nlinarith

/-- `ReverseBondySigmaPathConjecture` implies `ReverseBondySigmaCycleConjecture`. -/
theorem reverseBondySigmaCycleConjecture_of_reverseBondySigmaPathConjecture
    (hConj : ReverseBondySigmaPathConjecture) : ReverseBondySigmaCycleConjecture := by
  rw [reverseBondySigmaCycleConjecture_iff]
  intro n G _ lam hlam hlam_le hconn C hC hcbar
  have hpbar : lam - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder :=
    hcbar.trans (G.induce C.vertsᶜ).extCircumference_le_longestPathOrder
  exact (reverseBondySigmaPathConjecture_iff.mp hConj) G hlam hlam_le hconn C hC hpbar

universe u

/-- **Unconditional `λ = 1` case of Bondy's $(\sigma, \overline{p})$-conjecture (Ore's theorem,
under standard Lean axioms)**: if `G` is `1`-vertex-connected with `1 ≤ G.minDegree` and
`n ≤ G.indepDegreeSum 2`, then every longest extended cycle `C` is Hamiltonian and
`(G.induce C.vertsᶜ).longestPathOrder = 0`. -/
theorem longestPathOrder_delete_eq_zero_of_indepDegreeSum_two_ge
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ1 : 1 ≤ G.minDegree) (hconn : G.IsVertexConnected 1)
    (hσ : (Fintype.card V : ℕ∞) ≤ G.indepDegreeSum 2)
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).longestPathOrder = 0 := by
  classical
  have hcard2 : 2 ≤ Fintype.card V := by
    have h := hconn.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at h
  have hC_ord : C.order = Fintype.card V := by
    rw [C.isLongest_iff.mp hC]
    refine le_antisymm ?_ ?_
    · simpa [Nat.card_eq_fintype_card] using G.extCircumference_le_natCard
    · rcases eq_or_lt_of_le hcard2 with h2 | h3
      · exact h2 ▸ (by omega : 2 ≤ G.minDegree + 1).trans
          (G.minDegree_add_one_le_extCircumference_of_one_le hδ1)
      · have hore : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
            Fintype.card V ≤ G.degree u + G.degree v := fun u v huv hna ↦ by
          let I : Finset V := {u, v}
          have hI : G.IsNIndepSet 2 I := by
            refine ⟨fun x hx y hy hxy hadj ↦ ?_, Finset.card_pair huv⟩
            simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact hxy rfl
            · exact hna hadj
            · exact hna hadj.symm
            · exact hxy rfl
          have hle := hσ.trans (G.indepDegreeSum_le_of_isNIndepSet hI)
          rw [Finset.sum_pair huv] at hle
          exact_mod_cast hle
        have hHam : G.IsHamiltonian := isHamiltonian_of_ore h3 hore
        have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v₀⟩ := hnt.to_nonempty
        obtain ⟨p, hp⟩ := hHam.exists_isHamiltonianCycle v₀
        exact HasExtCycleOfLength.le_extCircumference
          ((G.hasExtCycleOfLength_iff _).mpr ⟨.cycle p hp.isCycle,
            by rw [ExtCycle.order_cycle, hp.length_eq]⟩)
  have hHamC : C.IsHamiltonian := by
    rw [ExtCycle.isHamiltonian_iff]
    have hsub : C.verts ⊆ Set.univ := Set.subset_univ _
    have hncard : (Set.univ : Set V).ncard ≤ C.verts.ncard := by
      rw [← C.order_eq_ncard_verts, hC_ord, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact Set.eq_of_subset_of_ncard_le hsub hncard (Set.toFinite _)
  exact C.isHamiltonian_iff_longestPathOrder_delete_eq_zero.mp hHamC

/-- **Unconditional `λ = 1` case of Bondy's $(\delta, \overline{p})$-conjecture (Dirac's theorem,
under standard Lean axioms)**: if `G` is `1`-vertex-connected with `1 ≤ G.minDegree` and
`(n + 2) / 2 + 1 - 2 ≤ G.minDegree`, then every longest extended cycle `C` satisfies
`(G.induce C.vertsᶜ).longestPathOrder = 0`. -/
theorem longestPathOrder_delete_eq_zero_of_dirac_one
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ1 : 1 ≤ G.minDegree) (hconn : G.IsVertexConnected 1)
    (hδ : ((Fintype.card V : ℝ) + 2) / (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).longestPathOrder = 0 := by
  have hmul : Fintype.card V + 1 * (1 - 1) ≤ (1 + 1) * G.minDegree :=
    nat_mul_add_le_of_div_bound le_rfl hδ1 hδ
  have hσ : (Fintype.card V : ℕ∞) ≤ G.indepDegreeSum 2 := by
    refine (Nat.cast_le.mpr (by omega : Fintype.card V ≤ 2 * G.minDegree)).trans ?_
    exact G.mul_minDegree_le_indepDegreeSum 2
  exact longestPathOrder_delete_eq_zero_of_indepDegreeSum_two_ge hδ1 hconn hσ hC

/-- **Unconditional `λ = 1` case of the reverse $(\sigma, \overline{p})$- and
$(\sigma, \overline{c})$-conjectures (Dirac's bound, under standard Lean axioms)**: for
`1 ≤ G.minDegree` and any longest extended cycle `C`, `G.indepDegreeSum 1` is finite and equals
`G.minDegree`, with `(G.minDegree : ℤ) - 1 * (1 - 2) ≤ C.order`. -/
theorem indepDegreeSum_one_sub_le_order
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ1 : 1 ≤ G.minDegree) {C : G.ExtCycle} (hC : C.IsLongest) :
    ∃ s : ℕ, G.indepDegreeSum 1 = (s : ℕ∞) ∧
      (s : ℤ) - (1 : ℤ) * ((1 : ℤ) - 2) ≤ (C.order : ℤ) := by
  have : Nonempty V := (nontrivial_of_one_le_minDegree hδ1).to_nonempty
  refine ⟨G.minDegree, G.indepDegreeSum_one_eq_minDegree, ?_⟩
  have hord := G.minDegree_add_one_le_extCircumference_of_one_le hδ1
  rw [← C.isLongest_iff.mp hC] at hord
  omega

end HierarchyAndBaseCases

end SimpleGraph
