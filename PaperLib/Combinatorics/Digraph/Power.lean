/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.MetricGirth

/-!
# Directed Graph Powers and Hamiltonicity of High Powers

This module develops the `k`-th distance power `Digraph.powerGraph` of a directed graph
`D : Digraph V` (permitting self-loops on `D`, while `D.powerGraph k` is always loopless) on an
arbitrary universe-polymorphic vertex type `V`, proved unconditionally under standard Lean axioms:

1. **Definition and basic algebra (`Digraph.powerGraph`)**:
   `(D.powerGraph k).Adj u v ↔ u ≠ v ∧ D.edist u v ≤ k`, looplessness, zero-power vanishing,
   unit-power identification `D.powerGraph 1 = D.loopless`, monotonicity in both `k` and `D`,
   invariance under self-loop truncation (`D.loopless.powerGraph k = D.powerGraph k`), converse
   duality `D.reverse.powerGraph k = (D.powerGraph k).reverse`, and digraph isomorphism transport.
2. **Diameter collapse and Hamiltonicity**:
   on any strongly connected finite digraph `D` with `n = Fintype.card V`, every pair `(u, v)` has
   `D.edist u v ≤ n - 1`, so `D.powerGraph k = (⊤ : Digraph V).loopless` whenever `n - 1 ≤ k`,
   and `(D.powerGraph k).HasDirectedHamiltonCycle` whenever `2 ≤ n` and `n - 1 ≤ k`.
3. **Finite witnesses**:
   explicit verification on `directedCycle 4` (`C_4^1 = C_4`, `C_4^2 ≠ (⊤ : Digraph _).loopless`,
   `C_4^3 = (⊤ : Digraph _).loopless`, and `(C_4^3).HasDirectedHamiltonCycle`) and on
   `(⊥ : Digraph (Fin 4)).powerGraph 3`.

## Main definitions

- `Digraph.powerGraph`: the `k`-th distance power of a directed graph `D`.
- `Digraph.Iso.powerGraph`: transport of `Digraph.powerGraph` along a digraph isomorphism.

## Main results

- `Digraph.powerGraph_def`, `Digraph.powerGraph_adj`, `Digraph.isLoopless_powerGraph`,
  `Digraph.powerGraph_zero`, `Digraph.powerGraph_bot`, `Digraph.powerGraph_one`,
  `Digraph.IsLoopless.powerGraph_one`, `Digraph.le_powerGraph_of_isLoopless`,
  `Digraph.powerGraph_mono_right`, `Digraph.powerGraph_mono_left`,
  `Digraph.powerGraph_loopless`, `Digraph.powerGraph_reverse`: algebraic, order, loop-deletion,
  and converse properties of `Digraph.powerGraph`.
- `Digraph.IsStronglyConnected.edist_le_card_sub_one`,
  `Digraph.IsStronglyConnected.powerGraph_of_card_sub_one_le`,
  `Digraph.IsStronglyConnected.hasDirectedHamiltonCycle_powerGraph_of_le`: diameter bound,
  complete loopless collapse, and Hamiltonicity of high powers of strongly connected digraphs.
- `Digraph.powerGraph_directedCycle_fin4_one`,
  `Digraph.powerGraph_directedCycle_fin4_two_ne_top`,
  `Digraph.hasDirectedHamiltonCycle_powerGraph_directedCycle_fin4_three`,
  `Digraph.not_hasDirectedHamiltonCycle_powerGraph_bot_fin4`: separation and Hamiltonicity
  witnesses on `Fin 4`.

## References

* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Ch. 1 & Ch.
  10, doi:10.1007/978-3-662-70107-2.
* Enrico Celestino Colón, John Urschel, *Hamilton Powers of Eulerian Digraphs*, arXiv:2210.10259
  (2022) (source licensed under CC BY 4.0).

## Tags

directed graph, digraph power, distance power, strong connectivity, Hamilton cycle
-/

public section

open Relation

namespace Digraph

section PowerGraph
variable {V W : Type*}

/-- The `k`-th power digraph `D.powerGraph k` of `D`, whose arcs are the ordered pairs `(u, v)`
of distinct vertices joined by a directed walk in `D` of length at most `k`. -/
@[expose] def powerGraph (D : Digraph V) (k : ℕ) : Digraph V where
  Adj u v := u ≠ v ∧ D.edist u v ≤ k

/-- Definitional unfolding of `Digraph.powerGraph`. -/
lemma powerGraph_def (D : Digraph V) (k : ℕ) :
    D.powerGraph k = ⟨fun u v ↦ u ≠ v ∧ D.edist u v ≤ k⟩ := rfl

/-- Adjacency characterization for `Digraph.powerGraph`. -/
@[simp, grind =] theorem powerGraph_adj {D : Digraph V} {k : ℕ} {u v : V} :
    (D.powerGraph k).Adj u v ↔ u ≠ v ∧ D.edist u v ≤ k := .rfl

/-- Every digraph power is loopless. -/
theorem isLoopless_powerGraph (D : Digraph V) (k : ℕ) : (D.powerGraph k).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- The `0`-th power of any digraph is the empty digraph `⊥`. -/
@[simp] theorem powerGraph_zero (D : Digraph V) : D.powerGraph 0 = ⊥ := by
  ext u v
  simp only [powerGraph_adj, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff, bot_adj,
    iff_false, not_and]
  exact fun hne ↦ hne

/-- Every power of the empty digraph `⊥` is `⊥`. -/
@[simp] theorem powerGraph_bot (k : ℕ) : (⊥ : Digraph V).powerGraph k = ⊥ := by
  ext u v
  simp only [powerGraph_adj, bot_adj, iff_false, not_and]
  intro hne hle
  rw [edist_bot_of_ne hne] at hle
  exact ENat.natCast_ne_top k (top_le_iff.mp hle)

/-- The `1`-st power of any digraph coincides with its loopless truncation `D.loopless`. -/
@[simp] theorem powerGraph_one (D : Digraph V) : D.powerGraph 1 = D.loopless := by
  ext u v
  simp only [powerGraph_adj, loopless_adj, Nat.cast_one]
  refine ⟨fun ⟨hne, hle⟩ ↦ ?_, fun ⟨hadj, hne⟩ ↦ ⟨hne, edist_le_of_adj hadj⟩⟩
  have hpos : (0 : ℕ∞) < D.edist u v := edist_pos_of_ne hne
  have heq : D.edist u v = 1 := le_antisymm hle (Order.one_le_iff_pos.mpr hpos)
  exact ⟨(edist_eq_one_iff.mp heq).1, hne⟩

/-- The `1`-st power of a loopless digraph is the digraph itself. -/
theorem IsLoopless.powerGraph_one {D : Digraph V} (hD : D.IsLoopless) : D.powerGraph 1 = D := by
  rw [Digraph.powerGraph_one, isLoopless_iff_loopless_eq.mp hD]

/-- Any loopless digraph is a spanning subdigraph of `D.powerGraph k` for `1 ≤ k`. -/
theorem le_powerGraph_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k) :
    D ≤ D.powerGraph k := fun _ _ huv ↦
  ⟨hD.ne_of_adj huv, (edist_le_of_adj huv).trans (by exact_mod_cast hk)⟩

/-- `D.powerGraph k` is monotone in the power exponent `k`. -/
@[gcongr, mono] theorem powerGraph_mono_right (D : Digraph V) : Monotone D.powerGraph :=
  fun _ _ hk _ _ ⟨hne, hle⟩ ↦ ⟨hne, hle.trans (Nat.cast_le.mpr hk)⟩

/-- `D.powerGraph k` is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr, mono] theorem powerGraph_mono_left {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (k : ℕ) :
    D₁.powerGraph k ≤ D₂.powerGraph k := fun u v ⟨hne, hd⟩ ↦
  ⟨hne, (edist_anti hle u v).trans hd⟩

private lemma exists_arrowWalk_loopless_length_le {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∃ q : TauCeti.ArrowWalk D.loopless.AdjHom u v, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨TauCeti.ArrowWalk.nil u, le_rfl⟩
  | @cons x y _ e ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases hxy : x = y
    · subst hxy; exact ⟨q, hq.trans (Nat.le_succ _)⟩
    · exact ⟨q.cons ⟨(loopless_adj D x y).mpr ⟨e.down, hxy⟩⟩, Nat.succ_le_succ hq⟩

private lemma edist_loopless (D : Digraph V) (u v : V) :
    D.loopless.edist u v = D.edist u v := by
  refine le_antisymm ?_ (edist_anti D.loopless_le u v)
  rw [edist_def]
  refine le_iInf fun p ↦ ?_
  obtain ⟨q, hq⟩ := exists_arrowWalk_loopless_length_le p
  exact (edist_le_length q).trans (Nat.cast_le.mpr hq)

/-- Truncating self-loops from `D` does not change `D.powerGraph k`. -/
@[simp] theorem powerGraph_loopless (D : Digraph V) (k : ℕ) :
    D.loopless.powerGraph k = D.powerGraph k := by
  ext u v
  simp [powerGraph_adj, edist_loopless]

/-- Arc reversal commutes with taking the `k`-th digraph power. -/
@[simp] theorem powerGraph_reverse (D : Digraph V) (k : ℕ) :
    D.reverse.powerGraph k = (D.powerGraph k).reverse := by
  ext u v
  simp only [powerGraph_adj, reverse_adj, edist_reverse, ne_comm]

/-- Digraph isomorphisms transport `Digraph.powerGraph`. -/
@[expose] def Iso.powerGraph {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (k : ℕ) :
    (D.powerGraph k).Iso (E.powerGraph k) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    change (E.powerGraph k).Adj (φ u) (φ v) ↔ (D.powerGraph k).Adj u v
    simp only [powerGraph_adj, φ.injective.ne_iff, φ.edist_eq]

end PowerGraph

section DiameterAndHamiltonicity
variable {V : Type*}

/-- In a strongly connected finite digraph `D`, every pair of vertices lies at extended directed
distance at most `Fintype.card V - 1`. -/
theorem IsStronglyConnected.edist_le_card_sub_one [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u v : V) :
    D.edist u v ≤ (Fintype.card V - 1 : ℕ) := by
  obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hD u v)
  obtain ⟨p, hp, -⟩ := q.exists_isPath_arrows_subset
  have hlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
  have hnd : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have hcard : p.vertices.length ≤ Fintype.card V := hnd.length_le_card
  have hplen : p.length ≤ Fintype.card V - 1 := by omega
  exact (edist_le_length p).trans (Nat.cast_le.mpr hplen)

/-- For any strongly connected finite digraph `D`, `D.powerGraph k` equals the complete loopless
digraph `(⊤ : Digraph V).loopless` whenever `Fintype.card V - 1 ≤ k`. -/
theorem IsStronglyConnected.powerGraph_of_card_sub_one_le [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {k : ℕ} (hk : Fintype.card V - 1 ≤ k) :
    D.powerGraph k = (⊤ : Digraph V).loopless := by
  ext u v
  simp only [powerGraph_adj, loopless_adj, top_adj, true_and, and_iff_left_iff_imp]
  intro _
  exact (hD.edist_le_card_sub_one u v).trans (Nat.cast_le.mpr hk)

/-- Every `(Fintype.card V - 1)`-th or higher power of a strongly connected digraph on at least two
vertices contains a directed Hamilton cycle. -/
theorem IsStronglyConnected.hasDirectedHamiltonCycle_powerGraph_of_le [Fintype V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hD : D.IsStronglyConnected) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) :
    (D.powerGraph k).HasDirectedHamiltonCycle := by
  rw [hD.powerGraph_of_card_sub_one_le hk]
  exact hasDirectedHamiltonCycle_top_loopless hcard

end DiameterAndHamiltonicity

section Witnesses

private lemma directedCycle_fin4_isStronglyConnected :
    (directedCycle 4).IsStronglyConnected :=
  isStronglyConnected_iff_quiver.mpr
    (hasDirectedHamiltonCycle_cycle (by decide : 1 ≤ 4)).isStronglyConnected

/-- Positive witness on `Fin 4`: `(directedCycle 4).powerGraph 1 = directedCycle 4`. -/
theorem powerGraph_directedCycle_fin4_one :
    (directedCycle 4).powerGraph 1 = directedCycle 4 :=
  (isLoopless_directedCycle (by omega : 1 < 4)).powerGraph_one

/-- Negative witness on `Fin 4`: `(directedCycle 4).powerGraph 2 ≠ (⊤ : Digraph (Fin 4)).loopless`
because `(3, 2)` has directed distance `3 > 2`. -/
theorem powerGraph_directedCycle_fin4_two_ne_top :
    (directedCycle 4).powerGraph 2 ≠ (⊤ : Digraph (Fin 4)).loopless := by
  intro hEq
  have hadj : ((directedCycle 4).powerGraph 2).Adj (3 : Fin 4) 2 := by
    rw [hEq, loopless_adj]
    exact ⟨trivial, by decide⟩
  obtain ⟨-, hle⟩ := powerGraph_adj.mp hadj
  obtain ⟨p, hplen⟩ := edist_le_iff_exists_arrowWalk.mp hle
  cases p with
  | @cons x _ q e =>
    have hx2 : (x.val + 1) % 4 = 2 := (directedCycle_adj x 2).mp e.down
    cases q with
    | nil => revert hx2; decide
    | @cons y _ r f =>
      cases r with
      | nil =>
        have hyx : (3 + 1) % 4 = x.val := (directedCycle_adj 3 x).mp f.down
        omega
      | @cons z _ s g =>
        change TauCeti.ArrowWalk.length (Q := (directedCycle 4).AdjHom) s + 1 + 1 + 1 ≤ 2 at hplen
        omega

/-- Positive witness on `Fin 4`: `(directedCycle 4).powerGraph 3` is the complete loopless digraph
and contains a directed Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_powerGraph_directedCycle_fin4_three :
    ((directedCycle 4).powerGraph 3).HasDirectedHamiltonCycle :=
  directedCycle_fin4_isStronglyConnected.hasDirectedHamiltonCycle_powerGraph_of_le
    (by decide) (by decide)

/-- Negative witness on `Fin 4`: `(⊥ : Digraph (Fin 4)).powerGraph 3` is empty and has no directed
Hamilton cycle. -/
theorem not_hasDirectedHamiltonCycle_powerGraph_bot_fin4 :
    ¬ ((⊥ : Digraph (Fin 4)).powerGraph 3).HasDirectedHamiltonCycle := by
  rw [powerGraph_bot]
  exact not_hasDirectedHamiltonCycle_bot_fin4

end Witnesses

end Digraph
