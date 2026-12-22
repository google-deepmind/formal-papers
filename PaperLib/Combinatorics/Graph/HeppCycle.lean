/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.HeppBound
public import PaperLib.Combinatorics.Graph.Tree
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle Multigraphs and Exact Cycle Hepp Bounds

This module defines the `n`-edge cycle multigraph `Graph.cyclicMultigraph n` for `[NeZero n]`
(`n ≥ 1`, including the `1`-edge tadpole loop) and proves connectivity, cyclomatic number `1`,
spanning-tree edge deletion, and closed rational and real Hepp bound formulas
`n / (n - X / 2)`.

## References

* Michael Borinsky, Jury Radkovski, Suriyah Rajalingam Kannagi, *Tropical QFT and the
  sine-Gordon model*, arXiv:2610.12653 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

namespace Graph

section CyclicMultigraph

/-- The canonical cycle multigraph on `n ≥ 1` vertices (`Fin n`), where edge `e` links `e` and
`e + 1` (yielding a single self-loop tadpole when `n = 1`). -/
def cyclicMultigraph (n : ℕ) [NeZero n] : Graph (Fin n) (Fin n) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e ∧ y = e + 1) ∨ (y = e ∧ x = e + 1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e, e + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Unfolding characterization of `Graph.cyclicMultigraph`. -/
theorem cyclicMultigraph_def (n : ℕ) [NeZero n] :
    V(cyclicMultigraph n) = Set.univ ∧ E(cyclicMultigraph n) = Set.univ ∧
      ∀ e x y, (cyclicMultigraph n).IsLink e x y ↔ (x = e ∧ y = e + 1) ∨ (y = e ∧ x = e + 1) := by
  refine ⟨?_, ?_, fun _ _ _ ↦ ?_⟩ <;> simp [cyclicMultigraph]

/-- The vertex set of `cyclicMultigraph n` is `Set.univ`. -/
@[simp, grind =] theorem vertexSet_cyclicMultigraph (n : ℕ) [NeZero n] :
    V(cyclicMultigraph n) = Set.univ := by rw [cyclicMultigraph]

/-- The edge set of `cyclicMultigraph n` is `Set.univ`. -/
@[simp, grind =] theorem edgeSet_cyclicMultigraph (n : ℕ) [NeZero n] :
    E(cyclicMultigraph n) = Set.univ := by rw [cyclicMultigraph]

/-- Link characterization for `cyclicMultigraph n`. -/
@[simp, grind =] theorem cyclicMultigraph_isLink (n : ℕ) [NeZero n] (e x y : Fin n) :
    (cyclicMultigraph n).IsLink e x y ↔ (x = e ∧ y = e + 1) ∨ (y = e ∧ x = e + 1) := by
  rw [cyclicMultigraph]

private theorem cyclicMultigraph_reachable_zero (n : ℕ) [NeZero n] :
    ∀ k : ℕ, (hk : k < n) → (cyclicMultigraph n).Reachable 0 ⟨k, hk⟩
  | 0, _ => Reachable.refl (Set.mem_univ _)
  | k + 1, hk => by
    have hk' : k < n := by omega
    have hlink : (cyclicMultigraph n).IsLink ⟨k, hk'⟩ ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
      rw [cyclicMultigraph_isLink]
      exact Or.inl ⟨rfl, Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hk])⟩
    exact (cyclicMultigraph_reachable_zero n k hk').trans hlink.reachable

/-- Every `cyclicMultigraph n` (`n ≥ 1`) is connected. -/
theorem cyclicMultigraph_connected (n : ℕ) [NeZero n] : (cyclicMultigraph n).Connected := by
  rw [connected_iff_forall_reachable]
  exact ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦
    (cyclicMultigraph_reachable_zero n x.val x.isLt).symm.trans
      (cyclicMultigraph_reachable_zero n y.val y.isLt)⟩

/-- Every `cyclicMultigraph n` (`n ≥ 1`) has cyclomatic number `1`. -/
@[simp] theorem cyclicMultigraph_cyclomaticNumber (n : ℕ) [NeZero n] :
    (cyclicMultigraph n).cyclomaticNumber = 1 := by
  rw [cyclomaticNumber_def, componentCount_eq_one_iff.mpr (cyclicMultigraph_connected n),
    vertexSet_cyclicMultigraph, edgeSet_cyclicMultigraph, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]; omega

private theorem cyclicMultigraph_deleteEdges_reachable (n : ℕ) [NeZero n] (e : Fin n) :
    ∀ k : ℕ, (hk : k < n) →
      ((cyclicMultigraph n).deleteEdges {e}).Reachable (e + 1) (e + 1 + ⟨k, hk⟩)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k < n := by omega
    have hne : e + 1 + ⟨k, hk'⟩ ≠ e := fun heq ↦ by
      have hmod := congrArg Fin.val (by simpa [add_assoc] using sub_eq_zero.mpr heq :
        (1 : Fin n) + ⟨k, hk'⟩ = 0)
      simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + k < n)] at hmod
      omega
    have hsucc : (⟨k, hk'⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := Fin.ext (by
      simp only [Fin.val_add, Fin.val_one']
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hk])
    have hlink : ((cyclicMultigraph n).deleteEdges {e}).IsLink (e + 1 + ⟨k, hk'⟩)
        (e + 1 + ⟨k, hk'⟩) (e + 1 + ⟨k + 1, hk⟩) := by
      rw [deleteEdges_isLink, Set.mem_singleton_iff, cyclicMultigraph_isLink]
      exact ⟨Or.inl ⟨rfl, by rw [← hsucc]; abel⟩, hne⟩
    exact (cyclicMultigraph_deleteEdges_reachable n e k hk').trans hlink.reachable

/-- Deleting any edge from `cyclicMultigraph n` produces a tree. -/
theorem cyclicMultigraph_deleteEdges_isTree (n : ℕ) [NeZero n] (e : Fin n) :
    ((cyclicMultigraph n).deleteEdges {e}).IsTree := by
  rw [isTree_iff_connected_and_ncard_vertexSet_eq]
  refine ⟨connected_iff_forall_reachable.mpr ⟨⟨e + 1, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩, ?_⟩
  · have hx : ((cyclicMultigraph n).deleteEdges {e}).Reachable (e + 1) x := by
      simpa using cyclicMultigraph_deleteEdges_reachable n e (x - (e + 1)).val (x - (e + 1)).isLt
    have hy : ((cyclicMultigraph n).deleteEdges {e}).Reachable (e + 1) y := by
      simpa using cyclicMultigraph_deleteEdges_reachable n e (y - (e + 1)).val (y - (e + 1)).isLt
    exact hx.symm.trans hy
  · have hV : V((cyclicMultigraph n).deleteEdges {e}).ncard = n := by
      rw [vertexSet_deleteEdges, vertexSet_cyclicMultigraph, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hE : E((cyclicMultigraph n).deleteEdges {e}).ncard = n - 1 := by
      have := Set.ncard_sdiff_singleton_add_one (Set.mem_univ e)
        (Set.toFinite (Set.univ : Set (Fin n)))
      have : (Set.univ : Set (Fin n)).ncard = n := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [edgeSet_deleteEdges, edgeSet_cyclicMultigraph]; omega
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n); omega

/-- Exact Hepp bound formula for the `n`-edge cycle multigraph. -/
theorem heppBound_cyclicMultigraph (n : ℕ) [NeZero n] :
    (cyclicMultigraph n).heppBound = RatFunc.C (n : ℚ) / (RatFunc.C (n : ℚ) - RatFunc.X / 2) := by
  have hE : E(cyclicMultigraph n).ncard = n := by
    rw [edgeSet_cyclicMultigraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hOm : (cyclicMultigraph n).heppOmega = RatFunc.C (n : ℚ) - RatFunc.X / 2 := by
    rw [heppOmega_eq, hE, cyclicMultigraph_cyclomaticNumber]
    simp only [Nat.cast_one, map_div₀, map_one, map_ofNat]; ring
  have hterm : ∀ e ∈ (Finset.univ : Finset (Fin n)),
      ((cyclicMultigraph n).deleteEdges {e}).heppBound = 1 := fun e _ ↦
    heppBound_eq_one_of_isForest (cyclicMultigraph_deleteEdges_isTree n e).isForest
  rw [heppBound_rec_finset (G := cyclicMultigraph n) Finset.univ
      (by simp [edgeSet_cyclicMultigraph]) Finset.univ_nonempty,
    hOm, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    ← map_natCast RatFunc.C, inv_mul_eq_div]

private theorem eval_algebraMap_div (D : ℝ) {p q : Polynomial ℚ}
    (hq : q.eval₂ (algebraMap ℚ ℝ) D ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℝ) D
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q) =
      p.eval₂ (algebraMap ℚ ℝ) D / q.eval₂ (algebraMap ℚ ℝ) D := by
  let r : RatFunc ℚ :=
    algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q
  have hnum := (RatFunc.num_mul_eq_mul_denom_iff (x := r) (fun h ↦ hq (by simp [h]))).mpr rfl
  have hr_denom_ne : r.denom.eval₂ (algebraMap ℚ ℝ) D ≠ 0 := fun h0 ↦ hq
    (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℝ) D
      (RatFunc.denom_div_dvd p q) h0)
  have hev := congrArg (Polynomial.eval₂ (algebraMap ℚ ℝ) D) hnum
  simp only [Polynomial.eval₂_mul] at hev
  exact (div_eq_div_iff hr_denom_ne hq).mpr hev

/-- Real specialization of `(cyclicMultigraph n).heppBound` at any dimension `D ≠ 2 * n`. -/
theorem heppBoundEval_cyclicMultigraph (n : ℕ) [NeZero n] {D : ℝ} (hD : D ≠ 2 * n) :
    (cyclicMultigraph n).heppBoundEval D = (n : ℝ) / ((n : ℝ) - D / 2) := by
  have hrat : RatFunc.C (n : ℚ) / (RatFunc.C (n : ℚ) - RatFunc.X / 2) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (n : ℚ)) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (Polynomial.C (n : ℚ) - Polynomial.C ((1 : ℚ) / 2) * Polynomial.X) := by
    rw [RatFunc.algebraMap_C, map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, map_div₀, map_one, map_ofNat]; ring
  have hq : (Polynomial.C (n : ℚ) - Polynomial.C ((1 : ℚ) / 2) * Polynomial.X).eval₂
      (algebraMap ℚ ℝ) D ≠ 0 := fun heq ↦ by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
      Polynomial.eval₂_X] at heq
    simp only [map_natCast, map_div₀, map_one, map_ofNat] at heq
    apply hD; linarith
  rw [heppBoundEval_apply, heppBound_cyclicMultigraph, hrat, eval_algebraMap_div D hq]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  simp only [map_natCast, map_div₀, map_one, map_ofNat]; ring

end CyclicMultigraph

end Graph
