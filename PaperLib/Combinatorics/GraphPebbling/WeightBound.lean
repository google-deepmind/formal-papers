/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphPebbling.Defs
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hurlbert--Chung Weight Function, Single-Stack Reachability, and Small-Graph Pebbling Numbers

This module develops the reachability-guarded Hurlbert--Chung distance-halving weight function,
its monotonicity under pebbling moves, the exact single-stack reachability characterization, the
double-counting lower bound on optimal pebbling numbers, and exact small-graph evaluations:

1. **Reachability-guarded Hurlbert--Chung weight**: `SimpleGraph.pebblingWeight` sums
   $D(u) 2^{-\mathrm{dist}_G(u, v)}$ over vertices `u` walk-connected to target `v`, with
   connected and hypercube simplifications, additivity, nonnegativity, pointwise monotonicity,
   single-stack evaluations, edgeless evaluation, supergraph monotonicity, and isomorphism
   invariance.
2. **Weight monotonicity, single-stack reachability, and double-counting lower bound**:
   `SimpleGraph.PebblingStep.pebblingWeight_le`, `SimpleGraph.PebblingSteps.pebblingWeight_le`,
   reachability and solvability lower bounds, the exact equivalences
   `SimpleGraph.canReachTarget_pebblingSingleStack_iff` and
   `SimpleGraph.pebblingReachable_pebblingSingleStack_iff` (proved without `[Fintype V]` via
   finite-support restriction), and the double-counting lower bounds
   `SimpleGraph.div_le_optimalDemandPebblingNumber` and
   `SimpleGraph.div_le_optimalPebblingNumber`.
3. **Complete graphs and low-dimensional hypercubes**: exact evaluations
   $o(K_V) = 0, 1, 2$ for empty, unique, and nontrivial finite complete graphs, the demand-`2`
   evaluation $o_2(K_2) = 3 < 4$, the hypercube weight sum
   $\sum_v 2^{-d_{\mathrm{H}}(u, v)} = (3/2)^n$, the fractional lower bounds
   $o_T(Q_n) \ge T (4/3)^n$ and $o(Q_n) \ge (4/3)^n$, and exact values
   $o(Q_0) = 1$, $o(Q_1) = 2$, $o(Q_2) = 3$.

## Main declarations

- `SimpleGraph.pebblingWeight`, `SimpleGraph.pebblingWeight_def`,
  `SimpleGraph.Connected.pebblingWeight_eq`, `SimpleGraph.pebblingWeight_hypercubeGraph`,
  `SimpleGraph.pebblingWeight_zero`, `SimpleGraph.pebblingWeight_add`,
  `SimpleGraph.pebblingWeight_nonneg`, `SimpleGraph.pebblingWeight_mono`,
  `SimpleGraph.pebblingWeight_pebblingSingleStack_of_reachable`,
  `SimpleGraph.pebblingWeight_pebblingSingleStack_of_not_reachable`,
  `SimpleGraph.pebblingWeight_pebblingSingleStack_self`
- `SimpleGraph.PebblingStep.pebblingWeight_le`, `SimpleGraph.PebblingSteps.pebblingWeight_le`,
  `SimpleGraph.CanReachTarget.le_pebblingWeight`,
  `SimpleGraph.PebblingReachable.one_le_pebblingWeight`,
  `SimpleGraph.IsDemandSolvable.le_pebblingWeight`,
  `SimpleGraph.IsPebblingSolvable.one_le_pebblingWeight`,
  `SimpleGraph.canReachTarget_pebblingSingleStack_iff`,
  `SimpleGraph.pebblingReachable_pebblingSingleStack_iff`,
  `SimpleGraph.mul_card_le_mul_pebblingSize_of_isDemandSolvable`,
  `SimpleGraph.mul_card_le_mul_optimalDemandPebblingNumber`,
  `SimpleGraph.div_le_optimalDemandPebblingNumber`, `SimpleGraph.div_le_optimalPebblingNumber`
- `SimpleGraph.optimalPebblingNumber_top_of_isEmpty`,
  `SimpleGraph.optimalPebblingNumber_top_of_unique`,
  `SimpleGraph.optimalPebblingNumber_top_of_nontrivial`,
  `SimpleGraph.optimalDemandPebblingNumber_top_fin_two_eq_three`,
  `SimpleGraph.sum_two_zpow_neg_hammingDist`,
  `SimpleGraph.mul_four_thirds_pow_le_pebblingSize_of_isDemandSolvable_hypercubeGraph`,
  `SimpleGraph.mul_four_thirds_pow_le_optimalDemandPebblingNumber_hypercubeGraph`,
  `SimpleGraph.four_thirds_pow_le_optimalPebblingNumber_hypercubeGraph`,
  `SimpleGraph.optimalPebblingNumber_hypercubeGraph_zero`,
  `SimpleGraph.optimalPebblingNumber_hypercubeGraph_one`,
  `SimpleGraph.optimalPebblingNumber_hypercubeGraph_two`

## References

* Lior Pachter (2026), Optimal pebbling of the hypercube, arXiv:2606.01685 & companion Lean 4
  repository https://github.com/pachterlab/P_2026_2 — originating paper and directly
  corresponding Lean 4/Mathlib mechanization.
* Lior Pachter, Hunter S. Snevily, and Bill Voxman (1995), On pebbling graphs, Congressus
  Numerantium 107 — foundational classical reference introducing optimal pebbling o(G)
* David Moews (1998), Optimally pebbling hypercubes and powers, Discrete Mathematics 190 —
  classical (4/3)^n lower bound on optimal pebbling of hypercubes.
* David S. Herscovici, Benjamin D. Hester, and Glenn H. Hurlbert (2013), Optimal pebbling in
  products of graphs, Australasian J. Combinatorics 55 — named in BoxProduct.lean docstring
  without bibliographic metadata.
* Prior mechanization — Lean 4 / Mathlib: Lior Pachter (2026), Optimal pebbling of the hypercube
  (arXiv:2606.01685), https://github.com/pachterlab/P_2026_2.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Reachability-Guarded Hurlbert--Chung Weight Function -/

section PebblingWeight

/-- Reachability-guarded Hurlbert--Chung distance-halving weight
$W_v(D) = \sum_{u \sim_G v} D(u)\, 2^{-\mathrm{dist}_G(u, v)}$ of a distribution `D : V → ℕ`
relative to a target vertex `v : V` on a finite simple graph `G`. -/
noncomputable def pebblingWeight {V : Type*} (G : SimpleGraph V) [Fintype V]
    (D : V → ℕ) (v : V) : ℝ := by
  classical
  exact ∑ u : V, if G.Reachable u v then (D u : ℝ) * (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0

/-- Definitional expansion of `SimpleGraph.pebblingWeight`. -/
lemma pebblingWeight_def {V : Type*} (G : SimpleGraph V) [Fintype V] (D : V → ℕ) (v : V) :
    G.pebblingWeight D v = by
      classical
      exact ∑ u : V,
        if G.Reachable u v then (D u : ℝ) * (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0 := rfl

/-- On a connected finite graph `G`, every vertex is reachable from `v`, so `G.pebblingWeight D v`
reduces to the unguarded sum $\sum_{u \in V} D(u)\, 2^{-\mathrm{dist}_G(u, v)}$. -/
theorem Connected.pebblingWeight_eq {V : Type*} {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) (D : V → ℕ) (v : V) :
    G.pebblingWeight D v = ∑ u : V, (D u : ℝ) * (2 : ℝ) ^ (-(G.dist u v : ℤ)) := by
  classical
  rw [pebblingWeight_def]
  exact Finset.sum_congr rfl fun u _ ↦ by simp only [hconn u v, ↓reduceIte]

/-- Hypercube simplification of `SimpleGraph.pebblingWeight` using Hamming distance. -/
@[simp, grind =]
lemma pebblingWeight_hypercubeGraph (n : ℕ) (D : (Fin n → Bool) → ℕ) (v : Fin n → Bool) :
    (hypercubeGraph n).pebblingWeight D v =
      ∑ u : Fin n → Bool, (D u : ℝ) * (2 : ℝ) ^ (-(hammingDist u v : ℤ)) := by
  rw [(connected_hypercubeGraph n).pebblingWeight_eq D v]
  simp only [dist_hypercubeGraph]

/-- The Hurlbert--Chung weight of the zero distribution vanishes. -/
@[simp, grind =]
lemma pebblingWeight_zero {V : Type*} (G : SimpleGraph V) [Fintype V] (v : V) :
    G.pebblingWeight (0 : V → ℕ) v = 0 := by
  classical
  simp [pebblingWeight_def]

/-- Pointwise additivity of `SimpleGraph.pebblingWeight`. -/
@[simp, grind =]
lemma pebblingWeight_add {V : Type*} (G : SimpleGraph V) [Fintype V] (D₁ D₂ : V → ℕ) (v : V) :
    G.pebblingWeight (D₁ + D₂) v = G.pebblingWeight D₁ v + G.pebblingWeight D₂ v := by
  classical
  rw [pebblingWeight_def, pebblingWeight_def, pebblingWeight_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · simp only [Pi.add_apply, Nat.cast_add]; ring
  · simp

/-- Finite-sum linearity of `SimpleGraph.pebblingWeight` over a family indexed by `s : Finset ι`. -/
theorem pebblingWeight_finset_sum {ι V : Type*} (s : Finset ι) (G : SimpleGraph V) [Fintype V]
    (A : ι → V → ℕ) (v : V) :
    G.pebblingWeight (fun u ↦ ∑ i ∈ s, A i u) v = ∑ i ∈ s, G.pebblingWeight (A i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact G.pebblingWeight_zero v
  | insert a s ha ih =>
    have hsum : (fun u ↦ ∑ i ∈ insert a s, A i u) = A a + fun u ↦ ∑ i ∈ s, A i u :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum, pebblingWeight_add, ih, Finset.sum_insert ha]

/-- The Hurlbert--Chung weight `G.pebblingWeight D v` is always nonnegative. -/
theorem pebblingWeight_nonneg {V : Type*} (G : SimpleGraph V) [Fintype V]
    (D : V → ℕ) (v : V) : 0 ≤ G.pebblingWeight D v := by
  classical
  rw [pebblingWeight_def]
  exact Finset.sum_nonneg fun u _ ↦ by split_ifs <;> positivity

/-- Pointwise inequality of distributions implies inequality of their Hurlbert--Chung weights. -/
theorem pebblingWeight_mono {V : Type*} {G : SimpleGraph V} [Fintype V]
    {D₁ D₂ : V → ℕ} (hle : D₁ ≤ D₂) (v : V) :
    G.pebblingWeight D₁ v ≤ G.pebblingWeight D₂ v := by
  classical
  rw [pebblingWeight_def, pebblingWeight_def]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  split_ifs
  · have hu : (D₁ u : ℝ) ≤ (D₂ u : ℝ) := Nat.cast_le.mpr (hle u)
    gcongr
  · exact le_rfl

/-- Evaluation of `pebblingWeight` on a single stack `pebblingSingleStack u s` when `u` and `v`
are walk-connected in `G`. -/
theorem pebblingWeight_pebblingSingleStack_of_reachable {V : Type*} {G : SimpleGraph V}
    [Fintype V] {u v : V} (huv : G.Reachable u v) (s : ℕ) :
    G.pebblingWeight (pebblingSingleStack u s) v = (s : ℝ) * (2 : ℝ) ^ (-(G.dist u v : ℤ)) := by
  classical
  rw [pebblingWeight_def, Finset.sum_eq_single u]
  · simp [huv]
  · intro w _ hwu; simp [pebblingSingleStack_of_ne s hwu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Evaluation of `pebblingWeight` on a single stack `pebblingSingleStack u s` when `u` and `v`
lie in distinct connected components of `G`. -/
theorem pebblingWeight_pebblingSingleStack_of_not_reachable {V : Type*} {G : SimpleGraph V}
    [Fintype V] {u v : V} (huv : ¬ G.Reachable u v) (s : ℕ) :
    G.pebblingWeight (pebblingSingleStack u s) v = 0 := by
  classical
  rw [pebblingWeight_def, Finset.sum_eq_single u]
  · simp [huv]
  · intro w _ hwu; simp [pebblingSingleStack_of_ne s hwu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Weight of a single stack `pebblingSingleStack v s` relative to its own base vertex `v`. -/
@[simp, grind =]
lemma pebblingWeight_pebblingSingleStack_self {V : Type*} (G : SimpleGraph V) [Fintype V]
    (v : V) (s : ℕ) :
    G.pebblingWeight (pebblingSingleStack v s) v = (s : ℝ) := by
  rw [pebblingWeight_pebblingSingleStack_of_reachable (Reachable.refl v) s]
  simp

/-- On the edgeless graph `⊥ : SimpleGraph V`, the Hurlbert--Chung weight at `v` equals `D v`. -/
@[simp]
lemma pebblingWeight_bot {V : Type*} [Fintype V] (D : V → ℕ) (v : V) :
    (⊥ : SimpleGraph V).pebblingWeight D v = (D v : ℝ) := by
  classical
  rw [pebblingWeight_def, Finset.sum_eq_single v]
  · simp
  · intro u _ huv; simp [reachable_bot, huv]
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- Passing to a supergraph `G' ≥ G` never decreases `pebblingWeight`. -/
theorem pebblingWeight_mono_graph {V : Type*} {G G' : SimpleGraph V} [Fintype V]
    (hle : G ≤ G') (D : V → ℕ) (v : V) :
    G.pebblingWeight D v ≤ G'.pebblingWeight D v := by
  classical
  rw [pebblingWeight_def, pebblingWeight_def]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases huv : G.Reachable u v
  · have huv' : G'.Reachable u v := huv.mono hle
    have hdist : G'.dist u v ≤ G.dist u v := huv.dist_anti hle
    simp only [huv, huv', ↓reduceIte]
    have hpow : (2 : ℝ) ^ (-(G.dist u v : ℤ)) ≤ (2 : ℝ) ^ (-(G'.dist u v : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    gcongr
  · simp only [huv, ↓reduceIte]; split_ifs <;> positivity

/-- Graph isomorphisms preserve `SimpleGraph.pebblingWeight` via pushforward `D ∘ e.symm`. -/
theorem Iso.pebblingWeight_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (D : V → ℕ) (v : V) :
    G'.pebblingWeight (D ∘ e.symm) (e v) = G.pebblingWeight D v := by
  classical
  rw [pebblingWeight_def, pebblingWeight_def]
  refine (Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_).symm
  simp only [Function.comp_apply, RelIso.coe_fn_toEquiv, e.symm_apply_apply,
    e.reachable_iff, e.dist_eq]

end PebblingWeight

/-! ### 2. Weight Monotonicity, Single-Stack Reachability, and Double-Counting Lower Bounds -/

section WeightBound

private noncomputable def finsetPebblingWeight {V : Type*} (S : Finset V) (G : SimpleGraph V)
    (D : V → ℕ) (v : V) : ℝ := by
  classical
  exact ∑ u ∈ S, if G.Reachable u v then (D u : ℝ) * (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0

private lemma finsetPebblingWeight_univ_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    (D : V → ℕ) (v : V) :
    finsetPebblingWeight Finset.univ G D v = G.pebblingWeight D v := by
  classical
  rw [pebblingWeight_def, finsetPebblingWeight]

private lemma finsetPebblingWeight_le_of_step_mem {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {D D' : V → ℕ} {x y v : V}
    (hadj : G.Adj x y) (hxS : x ∈ S) (hyS : y ∈ S)
    (hx' : D' x + 2 = D x) (hy' : D' y = D y + 1)
    (hz' : ∀ z : V, z ≠ x → z ≠ y → D' z = D z) :
    finsetPebblingWeight S G D' v ≤ finsetPebblingWeight S G D v := by
  classical
  let w : (V → ℕ) → V → ℝ := fun F u ↦
    if G.Reachable u v then (F u : ℝ) * (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0
  have hdef : ∀ F, finsetPebblingWeight S G F v = ∑ u ∈ S, w F u := fun F ↦ rfl
  rw [hdef D', hdef D]
  by_cases hxv : G.Reachable x v
  · have hyv : G.Reachable y v := hadj.reachable.symm.trans hxv
    have htri : G.dist x v ≤ G.dist x y + G.dist y v := hadj.reachable.dist_triangle_left v
    have hxy : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hadj
    have hpow : (2 : ℝ) ^ (-(G.dist y v : ℤ)) ≤ 2 * (2 : ℝ) ^ (-(G.dist x v : ℤ)) := by
      calc (2 : ℝ) ^ (-(G.dist y v : ℤ))
          ≤ (2 : ℝ) ^ (-(G.dist x v : ℤ) + 1) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 2 * (2 : ℝ) ^ (-(G.dist x v : ℤ)) := by
            rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    have hsplit : ∀ F : V → ℕ,
        ∑ u ∈ S, w F u = w F y + (w F x + ∑ z ∈ (S.erase y).erase x, w F z) := fun F ↦ by
      rw [← Finset.add_sum_erase _ _ hyS,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hadj.ne, hxS⟩)]
    have hrest : ∑ z ∈ (S.erase y).erase x, w D' z = ∑ z ∈ (S.erase y).erase x, w D z :=
      Finset.sum_congr rfl fun z hz ↦ by
        simp only [Finset.mem_erase] at hz
        simp only [w, hz' z hz.1 hz.2.1]
    have hxreal : (D' x : ℝ) = (D x : ℝ) - 2 := by
      have h : (D' x : ℝ) + 2 = (D x : ℝ) := by exact_mod_cast hx'
      linarith
    have hyreal : (D' y : ℝ) = (D y : ℝ) + 1 := by exact_mod_cast hy'
    rw [hsplit D', hsplit D, hrest]
    simp only [w, hyv, hxv, ↓reduceIte]
    rw [hyreal, hxreal]
    linarith
  · have hyv : ¬ G.Reachable y v := fun h ↦ hxv (hadj.reachable.trans h)
    refine Finset.sum_le_sum fun u _ ↦ ?_
    obtain rfl | hux := eq_or_ne u x
    · simp [w, hxv]
    · obtain rfl | huy := eq_or_ne u y
      · simp [w, hyv]
      · simp [w, hz' u hux huy]

private lemma exists_finset_le_finsetPebblingWeight {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {D D' : V → ℕ} (hsteps : G.PebblingSteps D D')
    (hsupp : ∀ w ∉ S, D w = 0) (v : V) :
    ∃ S' : Finset V, S ⊆ S' ∧ (∀ w ∉ S', D' w = 0) ∧
      finsetPebblingWeight S' G D' v ≤ finsetPebblingWeight S G D v := by
  classical
  induction hsteps using PebblingSteps.tail_induction_on with
  | refl => exact ⟨S, Finset.Subset.rfl, hsupp, le_rfl⟩
  | @tail D₁ D₂ _ hstep ih =>
    rcases ih with ⟨S₁, hSS₁, hsupp₁, hw₁⟩
    rcases (pebblingStep_iff).mp hstep with ⟨x, y, hadj, hx, hx', hy', hz'⟩
    have hxS₁ : x ∈ S₁ := by
      by_contra hxnot; have := hsupp₁ x hxnot; omega
    let S₂ : Finset V := insert y S₁
    refine ⟨S₂, hSS₁.trans (Finset.subset_insert y S₁), fun w hw ↦ ?_, ?_⟩
    · have hwy : w ≠ y := fun h ↦ hw (h ▸ Finset.mem_insert_self y S₁)
      have hwS₁ : w ∉ S₁ := fun h ↦ hw (Finset.mem_insert_of_mem h)
      have hwx : w ≠ x := fun h ↦ hwS₁ (h ▸ hxS₁)
      rw [hz' w hwx hwy, hsupp₁ w hwS₁]
    · have hEq : finsetPebblingWeight S₂ G D₁ v = finsetPebblingWeight S₁ G D₁ v := by
        by_cases hyS₁ : y ∈ S₁
        · simp [S₂, Finset.insert_eq_of_mem hyS₁]
        · rw [finsetPebblingWeight, finsetPebblingWeight, Finset.sum_insert hyS₁]
          simp [hsupp₁ y hyS₁]
      exact (finsetPebblingWeight_le_of_step_mem (v := v) hadj
        (Finset.mem_insert_of_mem hxS₁) (Finset.mem_insert_self y S₁) hx' hy' hz').trans
        (hEq.le.trans hw₁)

/-- Every single legal pebbling move `D ⇝_G D'` is non-increasing in `G.pebblingWeight · v`. -/
theorem PebblingStep.pebblingWeight_le {V : Type*} {G : SimpleGraph V} [Fintype V]
    {D D' : V → ℕ} (h : G.PebblingStep D D') (v : V) :
    G.pebblingWeight D' v ≤ G.pebblingWeight D v := by
  rcases (pebblingStep_iff).mp h with ⟨x, y, hadj, _, hx', hy', hz'⟩
  rw [← finsetPebblingWeight_univ_eq, ← finsetPebblingWeight_univ_eq]
  exact finsetPebblingWeight_le_of_step_mem hadj (Finset.mem_univ x) (Finset.mem_univ y)
    hx' hy' hz'

/-- Every multi-step pebbling sequence `D ⇝_G^* D'` is non-increasing in `G.pebblingWeight · v`. -/
theorem PebblingSteps.pebblingWeight_le {V : Type*} {G : SimpleGraph V} [Fintype V]
    {D D' : V → ℕ} (h : G.PebblingSteps D D') (v : V) :
    G.pebblingWeight D' v ≤ G.pebblingWeight D v := by
  induction h using PebblingSteps.tail_induction_on with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (hstep.pebblingWeight_le v).trans ih

/-- If target `v` is `T`-reachable from `D` in `G`, then `(T : ℝ) ≤ G.pebblingWeight D v`. -/
theorem CanReachTarget.le_pebblingWeight {V : Type*} {G : SimpleGraph V} [Fintype V]
    {D : V → ℕ} {v : V} {T : ℕ} (h : G.CanReachTarget D v T) :
    (T : ℝ) ≤ G.pebblingWeight D v := by
  rcases h with ⟨D', hsteps, hDv⟩
  calc (T : ℝ)
      ≤ (D' v : ℝ) := Nat.cast_le.mpr hDv
    _ = G.pebblingWeight (pebblingSingleStack v (D' v)) v :=
        (G.pebblingWeight_pebblingSingleStack_self v (D' v)).symm
    _ ≤ G.pebblingWeight D' v := pebblingWeight_mono (pebblingSingleStack_le_iff.mpr le_rfl) v
    _ ≤ G.pebblingWeight D v := hsteps.pebblingWeight_le v

/-- If target `v` is `1`-reachable from `D` in `G`, then `1 ≤ G.pebblingWeight D v`. -/
theorem PebblingReachable.one_le_pebblingWeight {V : Type*} {G : SimpleGraph V} [Fintype V]
    {D : V → ℕ} {v : V} (h : G.PebblingReachable D v) :
    (1 : ℝ) ≤ G.pebblingWeight D v := by
  simpa using (pebblingReachable_iff.mp h).le_pebblingWeight

/-- Every `T`-solvable distribution `D` on finite `G` has Hurlbert--Chung weight at least `T`
relative to every target `v : V`. -/
theorem IsDemandSolvable.le_pebblingWeight {V : Type*} {G : SimpleGraph V} [Fintype V]
    {T : ℕ} {D : V → ℕ} (h : G.IsDemandSolvable T D) :
    ∀ v : V, (T : ℝ) ≤ G.pebblingWeight D v :=
  fun v ↦ (h v).le_pebblingWeight

/-- Every `1`-solvable distribution `D` on finite `G` has Hurlbert--Chung weight at least `1`
relative to every target `v : V`. -/
theorem IsPebblingSolvable.one_le_pebblingWeight {V : Type*} {G : SimpleGraph V} [Fintype V]
    {D : V → ℕ} (h : G.IsPebblingSolvable D) :
    ∀ v : V, (1 : ℝ) ≤ G.pebblingWeight D v :=
  fun v ↦ (isPebblingSolvable_iff_forall.mp h v).one_le_pebblingWeight

/-- Exact characterization of `T`-reachability (`1 ≤ T`) from a single stack
`pebblingSingleStack u s`: `v` is `T`-reachable from `δ_{u, s}` in `G` iff `u` and `v` are
walk-connected in `G` and `T * 2 ^ G.dist u v ≤ s`. -/
theorem canReachTarget_pebblingSingleStack_iff {V : Type*} {G : SimpleGraph V}
    {u v : V} {s T : ℕ} (hT : 1 ≤ T) :
    G.CanReachTarget (pebblingSingleStack u s) v T ↔
      G.Reachable u v ∧ T * 2 ^ G.dist u v ≤ s := by
  constructor
  · classical
    rintro ⟨D', hsteps, hDv⟩
    let S₀ : Finset V := ({u, v} : Finset V)
    have hsupp : ∀ w ∉ S₀, pebblingSingleStack u s w = 0 := fun w hw ↦
      pebblingSingleStack_of_ne s fun hwu ↦ hw (hwu ▸ Finset.mem_insert_self u {v})
    obtain ⟨S', hS₀S', -, hweight⟩ := exists_finset_le_finsetPebblingWeight hsteps hsupp v
    have hvS' : v ∈ S' := hS₀S' (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hTv : (T : ℝ) ≤ finsetPebblingWeight S' G D' v := by
      rw [finsetPebblingWeight]
      have hnonneg : ∀ w ∈ S', 0 ≤ if G.Reachable w v then
          (D' w : ℝ) * (2 : ℝ) ^ (-(G.dist w v : ℤ)) else 0 := fun w _ ↦ by
        split_ifs <;> positivity
      exact (Nat.cast_le.mpr hDv).trans (by simpa using Finset.single_le_sum hnonneg hvS')
    have hS₀_eval : finsetPebblingWeight S₀ G (pebblingSingleStack u s) v =
        if G.Reachable u v then (s : ℝ) * (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0 := by
      rw [finsetPebblingWeight, Finset.sum_eq_single u]
      · simp
      · intro w _ hwu; simp [pebblingSingleStack_of_ne s hwu]
      · intro hu; exact absurd (Finset.mem_insert_self u {v}) hu
    have hle := hS₀_eval ▸ hTv.trans hweight
    have huv : G.Reachable u v := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hle
      have hTpos : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      linarith
    simp only [huv, ↓reduceIte] at hle
    refine ⟨huv, ?_⟩
    have hmul : (T : ℝ) * (2 : ℝ) ^ (G.dist u v) ≤ (s : ℝ) := by
      calc (T : ℝ) * (2 : ℝ) ^ (G.dist u v)
          ≤ ((s : ℝ) * (2 : ℝ) ^ (-(G.dist u v : ℤ))) * (2 : ℝ) ^ (G.dist u v) := by gcongr
        _ = (s : ℝ) * ((2 : ℝ) ^ (-(G.dist u v : ℤ)) * (2 : ℝ) ^ ((G.dist u v : ℤ))) := by
            rw [zpow_natCast]; ring
        _ = (s : ℝ) := by
            rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
    exact_mod_cast hmul
  · rintro ⟨huv, hs⟩
    obtain ⟨w, hw⟩ := huv.exists_walk_length_eq_dist
    exact w.canReachTarget_pebblingSingleStack (hw ▸ hs)

/-- Exact characterization of `1`-reachability from a single stack `pebblingSingleStack u s`:
`v` is pebbling-reachable from `δ_{u, s}` in `G` iff `u` and `v` are walk-connected in `G` and
`2 ^ G.dist u v ≤ s`. -/
theorem pebblingReachable_pebblingSingleStack_iff {V : Type*} {G : SimpleGraph V}
    {u v : V} {s : ℕ} :
    G.PebblingReachable (pebblingSingleStack u s) v ↔ G.Reachable u v ∧ 2 ^ G.dist u v ≤ s := by
  rw [pebblingReachable_iff, canReachTarget_pebblingSingleStack_iff le_rfl, one_mul]

/-- Double-counting identity expressing $\sum_{v \in V} W_v(D)$ by swapping summation over
`u` and `v`. -/
theorem sum_pebblingWeight_eq {V : Type*} (G : SimpleGraph V) [Fintype V] (D : V → ℕ) :
    ∑ v : V, G.pebblingWeight D v = by
      classical
      exact ∑ u : V, (D u : ℝ) *
        ∑ v : V, if G.Reachable u v then (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0 := by
  classical
  simp_rw [pebblingWeight_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

/-- On a nonempty finite graph, any uniform upper bound `B` on
$\sum_{v : u \sim_G v} 2^{-\mathrm{dist}_G(u, v)}$ satisfies `1 ≤ B` (hence `0 < B`). -/
theorem one_le_of_forall_sum_two_zpow_le {V : Type*} (G : SimpleGraph V) [Fintype V] [Nonempty V]
    {B : ℝ} (hB : ∀ u : V, (by
        classical
        exact ∑ v : V,
          if G.Reachable u v then (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0) ≤ B) :
    (1 : ℝ) ≤ B := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hnonneg : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ if G.Reachable u₀ v then
      (2 : ℝ) ^ (-(G.dist u₀ v : ℤ)) else 0 := fun v _ ↦ by split_ifs <;> positivity
  have h1 : (1 : ℝ) ≤
      ∑ v : V, if G.Reachable u₀ v then (2 : ℝ) ^ (-(G.dist u₀ v : ℤ)) else 0 := by
    simpa using Finset.single_le_sum hnonneg (Finset.mem_univ u₀)
  exact h1.trans (hB u₀)

/-- Double-counting size bound: if every vertex `u` satisfies
$\sum_{v : u \sim_G v} 2^{-\mathrm{dist}_G(u, v)} \le B$, then every `T`-solvable distribution
`D` satisfies $T |V| \le B \cdot |D|$. -/
theorem mul_card_le_mul_pebblingSize_of_isDemandSolvable {V : Type*} {G : SimpleGraph V}
    [Fintype V] {T : ℕ} {D : V → ℕ} {B : ℝ} (hD : G.IsDemandSolvable T D)
    (hB : ∀ u : V, (by
        classical
        exact ∑ v : V,
          if G.Reachable u v then (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0) ≤ B) :
    (T : ℝ) * (Fintype.card V : ℝ) ≤ B * (pebblingSize D : ℝ) := by
  classical
  calc (T : ℝ) * (Fintype.card V : ℝ)
      = ∑ _v : V, (T : ℝ) := by simp [mul_comm]
    _ ≤ ∑ v : V, G.pebblingWeight D v := Finset.sum_le_sum fun v _ ↦ hD.le_pebblingWeight v
    _ = ∑ u : V, (D u : ℝ) *
          ∑ v : V, if G.Reachable u v then (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0 :=
        sum_pebblingWeight_eq G D
    _ ≤ ∑ u : V, (D u : ℝ) * B :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hB u) (Nat.cast_nonneg _)
    _ = B * (pebblingSize D : ℝ) := by
        rw [← Finset.sum_mul, pebblingSize_def, Nat.cast_sum, mul_comm]

/-- Double-counting bound on the optimal `T`-pebbling number:
$T |V| \le B \cdot o_T(G)$. -/
theorem mul_card_le_mul_optimalDemandPebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V]
    (T : ℕ) {B : ℝ} (hB : ∀ u : V, (by
        classical
        exact ∑ v : V,
          if G.Reachable u v then (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0) ≤ B) :
    (T : ℝ) * (Fintype.card V : ℝ) ≤ B * (G.optimalDemandPebblingNumber T : ℝ) := by
  obtain ⟨D, hD, hsz⟩ := G.exists_isDemandSolvable_pebblingSize_eq T
  simpa [hsz] using mul_card_le_mul_pebblingSize_of_isDemandSolvable hD hB

/-- Double-counting fractional lower bound on the optimal `T`-pebbling number:
$T |V| / B \le o_T(G)$ whenever `0 < B`. -/
theorem div_le_optimalDemandPebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V]
    (T : ℕ) {B : ℝ} (hBpos : 0 < B) (hB : ∀ u : V, (by
        classical
        exact ∑ v : V,
          if G.Reachable u v then (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0) ≤ B) :
    (T : ℝ) * (Fintype.card V : ℝ) / B ≤ (G.optimalDemandPebblingNumber T : ℝ) :=
  (div_le_iff₀ hBpos).mpr <| by
    simpa [mul_comm B] using mul_card_le_mul_optimalDemandPebblingNumber G T hB

/-- Double-counting fractional lower bound on the optimal pebbling number:
$|V| / B \le o(G)$ whenever `0 < B`. -/
theorem div_le_optimalPebblingNumber {V : Type*} (G : SimpleGraph V) [Fintype V]
    {B : ℝ} (hBpos : 0 < B) (hB : ∀ u : V, (by
        classical
        exact ∑ v : V,
          if G.Reachable u v then (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0) ≤ B) :
    (Fintype.card V : ℝ) / B ≤ (G.optimalPebblingNumber : ℝ) := by
  rw [optimalPebblingNumber_def]
  simpa using div_le_optimalDemandPebblingNumber G 1 hBpos hB

/-- Connected specialization of `SimpleGraph.div_le_optimalDemandPebblingNumber` without a
reachability guard. -/
theorem Connected.div_le_optimalDemandPebblingNumber {V : Type*} {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) (T : ℕ) {B : ℝ}
    (hB : ∀ u : V, (∑ v : V, (2 : ℝ) ^ (-(G.dist u v : ℤ))) ≤ B) :
    (T : ℝ) * (Fintype.card V : ℝ) / B ≤ (G.optimalDemandPebblingNumber T : ℝ) := by
  classical
  have hB' : ∀ u : V, (∑ v : V, if G.Reachable u v then (2 : ℝ) ^ (-(G.dist u v : ℤ)) else 0) ≤
      B := fun u ↦ by simpa [hconn u _] using hB u
  let _ : Nonempty V := hconn.nonempty
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (one_le_of_forall_sum_two_zpow_le G hB')
  exact SimpleGraph.div_le_optimalDemandPebblingNumber G T hBpos hB'

/-- Connected specialization of `SimpleGraph.div_le_optimalPebblingNumber` without a reachability
guard. -/
theorem Connected.div_le_optimalPebblingNumber {V : Type*} {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) {B : ℝ}
    (hB : ∀ u : V, (∑ v : V, (2 : ℝ) ^ (-(G.dist u v : ℤ))) ≤ B) :
    (Fintype.card V : ℝ) / B ≤ (G.optimalPebblingNumber : ℝ) := by
  rw [optimalPebblingNumber_def]
  simpa using hconn.div_le_optimalDemandPebblingNumber 1 hB

/-- Disconnected witness on $\overline{K}_2$: a stack of `s` pebbles at `0` has weight `0` at `1`,
cannot `1`-reach `1`, and the reachability-guarded bound with `B = 1` yields
`2 * T ≤ o_T(\overline{K}_2)`. -/
theorem bot_fin_two_weight_witness (s T : ℕ) :
    (⊥ : SimpleGraph (Fin 2)).pebblingWeight (pebblingSingleStack 0 s) 1 = 0 ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).PebblingReachable (pebblingSingleStack 0 s) 1 ∧
      (2 * T : ℝ) ≤ ((⊥ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber T : ℝ) := by
  refine ⟨pebblingWeight_pebblingSingleStack_of_not_reachable (by simp [reachable_bot]) s,
    by rw [pebblingReachable_pebblingSingleStack_iff]; simp [reachable_bot], ?_⟩
  have hbound := div_le_optimalDemandPebblingNumber (⊥ : SimpleGraph (Fin 2)) T (B := 1)
    one_pos fun u ↦ by
      classical
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [reachable_bot, hvu.symm]
      · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [Fintype.card_fin, Nat.cast_ofNat, div_one] at hbound
  linarith

end WeightBound

/-! ### 3. Complete Graphs, Hypercube Fractional Bound, and Small Hypercubes -/

section SmallExamples

/-- The optimal pebbling number of the empty complete graph $K_0$ is `0`. -/
@[simp]
theorem optimalPebblingNumber_top_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] :
    (⊤ : SimpleGraph V).optimalPebblingNumber = 0 := by
  have hle : (⊤ : SimpleGraph V).optimalPebblingNumber ≤ Fintype.card V :=
    (⊤ : SimpleGraph V).optimalPebblingNumber_le_card
  simpa [Fintype.card_eq_zero] using hle

/-- The optimal pebbling number of a one-vertex complete graph $K_1$ is `1`. -/
@[simp]
theorem optimalPebblingNumber_top_of_unique {V : Type*} [Fintype V] [Unique V] :
    (⊤ : SimpleGraph V).optimalPebblingNumber = 1 := by
  have hupper : (⊤ : SimpleGraph V).optimalPebblingNumber ≤ 1 := by
    simpa [Fintype.card_unique] using (⊤ : SimpleGraph V).optimalPebblingNumber_le_card
  have hlower_r : (1 : ℝ) ≤ ((⊤ : SimpleGraph V).optimalPebblingNumber : ℝ) := by
    have hdiv := connected_top.div_le_optimalPebblingNumber (V := V) (B := 1) fun u ↦ by
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; exact absurd (Subsingleton.elim v u) hvu
      · intro hu; exact absurd (Finset.mem_univ u) hu
    simpa [Fintype.card_unique] using hdiv
  have hlower : 1 ≤ (⊤ : SimpleGraph V).optimalPebblingNumber := by exact_mod_cast hlower_r
  omega

/-- Every complete graph $K_n$ on `n ≥ 2` vertices has optimal pebbling number `2`. -/
@[simp]
theorem optimalPebblingNumber_top_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).optimalPebblingNumber = 2 := by
  let u₀ : V := Classical.arbitrary V
  have hsolv : (⊤ : SimpleGraph V).IsPebblingSolvable (pebblingSingleStack u₀ 2) := fun v ↦ by
    obtain rfl | hne := eq_or_ne u₀ v
    · exact canReachTarget_of_le (by simp)
    · have hadj : (⊤ : SimpleGraph V).Adj u₀ v := hne
      exact hadj.toWalk.pebblingReachable_pebblingSingleStack (by simp)
  have hupper : (⊤ : SimpleGraph V).optimalPebblingNumber ≤ 2 := by
    simpa using (⊤ : SimpleGraph V).optimalPebblingNumber_le_of_isPebblingSolvable hsolv
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  let n : ℕ := Fintype.card V
  let B : ℝ := ((n : ℝ) + 1) / 2
  have hsum : ∀ u : V, (∑ v : V, (2 : ℝ) ^ (-((⊤ : SimpleGraph V).dist u v : ℤ))) ≤ B := by
    classical
    intro u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), dist_self]
    have hcongr : ∑ v ∈ Finset.univ.erase u,
        (2 : ℝ) ^ (-((⊤ : SimpleGraph V).dist u v : ℤ)) = ((n - 1 : ℕ) : ℝ) / 2 := by
      have hc : ∑ v ∈ Finset.univ.erase u,
          (2 : ℝ) ^ (-((⊤ : SimpleGraph V).dist u v : ℤ)) =
          ∑ _v ∈ Finset.univ.erase u, ((1 : ℝ) / 2) := Finset.sum_congr rfl fun v hv ↦ by
        rw [dist_top_of_ne (Finset.mem_erase.mp hv).1.symm]; norm_num
      rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        nsmul_eq_mul]
      simp [n, div_eq_mul_inv]
    rw [hcongr, Nat.cast_sub (by omega)]
    simp only [Nat.cast_one, Nat.cast_zero, neg_zero, zpow_zero, B]
    linarith
  have hdiv := connected_top.div_le_optimalPebblingNumber (V := V) (B := B) hsum
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  have hBpos : 0 < B := by dsimp [B]; linarith
  have hlt_one : (1 : ℝ) < (Fintype.card V : ℝ) / B := by
    rw [one_lt_div hBpos]; dsimp [B, n]; linarith
  have hlt_nat : 1 < (⊤ : SimpleGraph V).optimalPebblingNumber := by
    exact_mod_cast hlt_one.trans_le hdiv
  omega

/-- Demand-`2` optimal pebbling number on $K_2$: $o_2(K_2) = 3$. -/
theorem optimalDemandPebblingNumber_top_fin_two_eq_three :
    (⊤ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber 2 = 3 := by
  let D : Fin 2 → ℕ := pebblingSingleStack 0 2 + pebblingSingleStack 1 1
  have hsolv : (⊤ : SimpleGraph (Fin 2)).IsDemandSolvable 2 D := fun v ↦ by
    fin_cases v
    · exact canReachTarget_of_le (by simp [D])
    · have h := (PebblingSteps.single (PebblingStep.pebblingSingleStack_two
        (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1))).add_right (pebblingSingleStack 1 1)
      rw [← pebblingSingleStack_add] at h
      exact ⟨pebblingSingleStack 1 2, h, by simp⟩
  have hupper : (⊤ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber 2 ≤ 3 := by
    simpa [D] using
      (⊤ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber_le_of_isDemandSolvable hsolv
  have hsum : ∀ u : Fin 2,
      (∑ v : Fin 2, (2 : ℝ) ^ (-((⊤ : SimpleGraph (Fin 2)).dist u v : ℤ))) ≤ (3 : ℝ) / 2 := by
    intro u
    have hu : u = 0 ∨ u = 1 := match u with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
    rcases hu with rfl | rfl <;> simp only [Fin.sum_univ_two]
    · rw [dist_self, dist_top_of_ne (by decide : (0 : Fin 2) ≠ 1)]; norm_num
    · rw [dist_self, dist_top_of_ne (by decide : (1 : Fin 2) ≠ 0)]; norm_num
  have hdiv := connected_top.div_le_optimalDemandPebblingNumber (V := Fin 2) 2 hsum
  have htwo : (2 : ℝ) < (2 : ℝ) * (Fintype.card (Fin 2) : ℝ) / ((3 : ℝ) / 2) := by
    simp; norm_num
  have hlt : 2 < (⊤ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber 2 :=
    Nat.cast_lt.mp (htwo.trans_le (by simpa using hdiv))
  omega

/-- Demand-`2` separation on two vertices: $o_2(K_2) = 3 < 4 = o_2(\overline{K}_2)$. -/
theorem optimalDemandPebblingNumber_top_fin_two_lt_bot :
    (⊤ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber 2 <
      (⊥ : SimpleGraph (Fin 2)).optimalDemandPebblingNumber 2 := by
  rw [optimalDemandPebblingNumber_top_fin_two_eq_three, optimalDemandPebblingNumber_bot]
  norm_num

/-- Exact hypercube weight sum: for any vertex `u : Fin n → Bool`,
$\sum_{v \in \{0, 1\}^n} 2^{-d_{\mathrm{H}}(u, v)} = (3 / 2)^n$. -/
theorem sum_two_zpow_neg_hammingDist {n : ℕ} (u : Fin n → Bool) :
    (∑ v : Fin n → Bool, (2 : ℝ) ^ (-(hammingDist u v : ℤ))) = ((3 : ℝ) / 2) ^ n := by
  classical
  have huniv : (Finset.univ : Finset (Fin n → Bool)) =
      (Finset.range (n + 1)).biUnion (TauCeti.hammingSphere u) := by
    rw [← TauCeti.hammingBall_eq_biUnion_hammingSphere,
      TauCeti.hammingBall_eq_univ_of_le u (by simp)]
  rw [huniv, Finset.sum_biUnion ((TauCeti.pairwiseDisjoint_hammingSphere u _).subset
      (Set.subset_univ _))]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (∑ v ∈ TauCeti.hammingSphere u j, (2 : ℝ) ^ (-(hammingDist u v : ℤ))) =
        ((1 / 2 : ℝ) ^ j) * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) := fun j _ ↦ by
    have hcongr : ∑ v ∈ TauCeti.hammingSphere u j, (2 : ℝ) ^ (-(hammingDist u v : ℤ)) =
        ∑ _v ∈ TauCeti.hammingSphere u j, (2 : ℝ) ^ (-(j : ℤ)) :=
      Finset.sum_congr rfl fun v hv ↦ by rw [TauCeti.mem_hammingSphere.mp hv]
    rw [hcongr, Finset.sum_const, TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]
    simp only [Fintype.card_bool, Fintype.card_fin, Nat.add_one_sub_one, one_pow, mul_one,
      nsmul_eq_mul, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← add_pow]
  norm_num

/-- Every `T`-solvable distribution `D` on the `n`-dimensional hypercube $Q_n$ satisfies
$|D| \ge T (4 / 3)^n$. -/
theorem mul_four_thirds_pow_le_pebblingSize_of_isDemandSolvable_hypercubeGraph {n T : ℕ}
    {D : (Fin n → Bool) → ℕ} (hD : (hypercubeGraph n).IsDemandSolvable T D) :
    (T : ℝ) * ((4 : ℝ) / 3) ^ n ≤ (pebblingSize D : ℝ) := by
  have hB : ∀ u : Fin n → Bool, (by
      classical
      exact ∑ v : Fin n → Bool, if (hypercubeGraph n).Reachable u v then
        (2 : ℝ) ^ (-((hypercubeGraph n).dist u v : ℤ)) else 0) ≤ ((3 : ℝ) / 2) ^ n := fun u ↦ by
    have hreach : ∀ v, (hypercubeGraph n).Reachable u v := connected_hypercubeGraph n u
    simp only [hreach, ↓reduceIte, dist_hypercubeGraph]
    exact (sum_two_zpow_neg_hammingDist u).le
  have hmul := mul_card_le_mul_pebblingSize_of_isDemandSolvable hD hB
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp [Fintype.card_pi]
  have hpos : (0 : ℝ) < ((3 : ℝ) / 2) ^ n := by positivity
  rw [hcard] at hmul
  calc (T : ℝ) * ((4 : ℝ) / 3) ^ n
      = ((T : ℝ) * (2 : ℝ) ^ n) / ((3 : ℝ) / 2) ^ n := by rw [mul_div_assoc, ← div_pow]; norm_num
    _ ≤ (((3 : ℝ) / 2) ^ n * (pebblingSize D : ℝ)) / ((3 : ℝ) / 2) ^ n := by gcongr
    _ = (pebblingSize D : ℝ) := mul_div_cancel_left₀ _ hpos.ne'

/-- Fractional lower bound on the optimal `T`-pebbling number of the `n`-cube:
$o_T(Q_n) \ge T (4 / 3)^n$. -/
theorem mul_four_thirds_pow_le_optimalDemandPebblingNumber_hypercubeGraph (n T : ℕ) :
    (T : ℝ) * ((4 : ℝ) / 3) ^ n ≤ ((hypercubeGraph n).optimalDemandPebblingNumber T : ℝ) := by
  obtain ⟨D, hD, hsz⟩ := (hypercubeGraph n).exists_isDemandSolvable_pebblingSize_eq T
  simpa [hsz] using mul_four_thirds_pow_le_pebblingSize_of_isDemandSolvable_hypercubeGraph hD

/-- Fractional lower bound on the optimal pebbling number of the `n`-cube:
$o(Q_n) \ge (4 / 3)^n$. -/
theorem four_thirds_pow_le_optimalPebblingNumber_hypercubeGraph (n : ℕ) :
    ((4 : ℝ) / 3) ^ n ≤ ((hypercubeGraph n).optimalPebblingNumber : ℝ) := by
  rw [optimalPebblingNumber_def]
  simpa using mul_four_thirds_pow_le_optimalDemandPebblingNumber_hypercubeGraph n 1

/-- The optimal pebbling number of the `0`-dimensional hypercube $Q_0$ is `1`. -/
@[simp]
theorem optimalPebblingNumber_hypercubeGraph_zero :
    (hypercubeGraph 0).optimalPebblingNumber = 1 := by
  let e : hypercubeGraph 0 ≃g (⊤ : SimpleGraph Unit) :=
    { toFun := fun _ ↦ ()
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun x ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro x y; simp [Subsingleton.elim x y] }
  exact e.optimalPebblingNumber_eq.trans optimalPebblingNumber_top_of_unique

/-- The optimal pebbling number of the `1`-dimensional hypercube $Q_1$ is `2`. -/
@[simp]
theorem optimalPebblingNumber_hypercubeGraph_one :
    (hypercubeGraph 1).optimalPebblingNumber = 2 := by
  rw [hypercubeGraph_eq_hammingGraph]
  exact (hammingGraphUniqueIsoTop (Fin 1) Bool).optimalPebblingNumber_eq.trans
    optimalPebblingNumber_top_of_nontrivial

/-- Positive `3`-pebble solvability witness on $Q_2$: placing `2` pebbles at `(false, false)` and
`1` pebble at `(false, true)` is `1`-solvable on `hypercubeGraph 2`. -/
theorem isPebblingSolvable_hypercubeGraph_two_witness :
    (hypercubeGraph 2).IsPebblingSolvable
      (pebblingSingleStack (fun _ : Fin 2 ↦ false) 2 +
        pebblingSingleStack (Function.update (fun _ : Fin 2 ↦ false) 1 true) 1) := by
  intro v
  let x00 : Fin 2 → Bool := fun _ ↦ false
  let x01 : Fin 2 → Bool := Function.update x00 1 true
  let x10 : Fin 2 → Bool := Function.update x00 0 true
  let x11 : Fin 2 → Bool := Function.update x01 0 true
  change (hypercubeGraph 2).PebblingReachable
    (pebblingSingleStack x00 2 + pebblingSingleStack x01 1) v
  have hv : v = x00 ∨ v = x01 ∨ v = x10 ∨ v = x11 := by
    rcases Bool.dichotomy (v 0) with h0 | h0 <;> rcases Bool.dichotomy (v 1) with h1 | h1
    · left; ext i; fin_cases i <;> simp [x00, h0, h1]
    · right; left; ext i; fin_cases i <;> simp [x00, x01, h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [x00, x10, h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [x00, x01, x11, h0, h1]
  rcases hv with rfl | rfl | rfl | rfl
  · exact canReachTarget_of_le (by simp; omega)
  · exact canReachTarget_of_le (by simp)
  · have hadj : (hypercubeGraph 2).Adj x00 x10 := adj_hypercubeGraph_update x00 0 (by decide)
    exact (hadj.toWalk.pebblingReachable_pebblingSingleStack (by simp)).mono_dist le_self_add
  · have hadj1 : (hypercubeGraph 2).Adj x00 x01 := adj_hypercubeGraph_update x00 1 (by decide)
    have hadj2 : (hypercubeGraph 2).Adj x01 x11 := adj_hypercubeGraph_update x01 0 (by decide)
    have h1 := (PebblingSteps.pebblingSingleStack_adj hadj1 1).add_right
      (pebblingSingleStack x01 1)
    rw [← pebblingSingleStack_add] at h1
    exact ⟨pebblingSingleStack x11 1, h1.trans (PebblingSteps.pebblingSingleStack_adj hadj2 1),
      by simp⟩

/-- Sharpness witness on $Q_2$: a single stack of `2` pebbles at `u` cannot `1`-reach the
antipodal vertex `fun i ↦ !u i` in `hypercubeGraph 2`. -/
theorem not_pebblingReachable_pebblingSingleStack_antipodal_hypercubeGraph_two
    (u : Fin 2 → Bool) :
    ¬ (hypercubeGraph 2).PebblingReachable (pebblingSingleStack u 2) (fun i ↦ !u i) := by
  rw [pebblingReachable_pebblingSingleStack_iff, dist_hypercubeGraph]
  have hsum := hammingDist_add_hammingDist_not u u
  simp only [hammingDist_self, zero_add, Fintype.card_fin] at hsum
  rw [hammingDist_comm] at hsum
  rw [hsum]
  omega

/-- The optimal pebbling number of the `2`-dimensional hypercube $Q_2$ is `3`. -/
@[simp]
theorem optimalPebblingNumber_hypercubeGraph_two :
    (hypercubeGraph 2).optimalPebblingNumber = 3 := by
  refine le_antisymm ?_ ?_
  · simpa using (hypercubeGraph 2).optimalPebblingNumber_le_of_isPebblingSolvable
      isPebblingSolvable_hypercubeGraph_two_witness
  · rw [le_optimalPebblingNumber_iff]
    intro D hD
    by_contra hlt
    by_cases hall : ∀ x : Fin 2 → Bool, D x < 2
    · have hone : ∀ v : Fin 2 → Bool, 1 ≤ D v := fun v ↦ by
        obtain ⟨D', hsteps, hDv⟩ := hD v
        rwa [hsteps.eq_of_forall_lt_two hall] at hDv
      have hcard : 4 ≤ pebblingSize D := calc
        4 = ∑ _v : Fin 2 → Bool, 1 := by simp [Fintype.card_pi]
        _ ≤ pebblingSize D := by
          rw [pebblingSize_def]; exact Finset.sum_le_sum fun v _ ↦ hone v
      omega
    · push Not at hall
      obtain ⟨u, hu⟩ := hall
      have hDu2 : D u = 2 := le_antisymm ((le_pebblingSize D u).trans (by omega)) hu
      have hzero : ∀ w : Fin 2 → Bool, w ≠ u → D w = 0 := fun w hwu ↦ by
        have hsum : D u + D w ≤ pebblingSize D := by
          rw [pebblingSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)) _
        omega
      have hEq : D = pebblingSingleStack u 2 := funext fun w ↦ by
        obtain rfl | hwu := eq_or_ne w u
        · simp [hDu2]
        · simp [pebblingSingleStack_of_ne 2 hwu, hzero w hwu]
      exact not_pebblingReachable_pebblingSingleStack_antipodal_hypercubeGraph_two u
        (hEq ▸ hD (fun i ↦ !u i))

end SmallExamples

end SimpleGraph
