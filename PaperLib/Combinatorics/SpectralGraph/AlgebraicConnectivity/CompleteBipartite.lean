/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Edge Counts and Algebraic Connectivity of Complete Bipartite Graphs and the Petersen Graph

This module computes the exact edge counts and combinatorial Laplacian algebraic connectivity
(Fiedler value `SimpleGraph.algebraicConnectivity`) of complete bipartite graphs
`SimpleGraph.completeBipartiteGraph` and the `3`-regular Petersen graph `SimpleGraph.petersenGraph`,
and separates the two `10`-vertex graphs $K_{2,8}$ and the Petersen graph by their edge counts even
though both have algebraic connectivity $2$. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.instDecidableRelCompleteBipartiteAdj`: scoped decidable adjacency
  instance for `SimpleGraph.completeBipartiteGraph`.

## Main results

- **Edge counts of complete bipartite graphs**:
  `PaperLib.SimpleGraph.ncard_edgeSet_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.card_edgeFinset_completeBipartiteGraph`.
- **Algebraic connectivity of complete bipartite graphs**:
  `PaperLib.SimpleGraph.algebraicConnectivity_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.algebraicConnectivity_completeBipartiteGraph_fin_two`,
  `PaperLib.SimpleGraph.algebraicConnectivity_completeBipartiteGraph_fin_two_one`,
  `PaperLib.SimpleGraph.algebraicConnectivity_completeBipartiteGraph_fin_one_one`.
- **Petersen graph invariants and separation from $K_{2,8}$**:
  `PaperLib.SimpleGraph.card_edgeFinset_petersenGraph`,
  `PaperLib.SimpleGraph.ncard_edgeSet_petersenGraph`,
  `PaperLib.SimpleGraph.petersenGraph_adjMatrix_sq_add_sub`,
  `PaperLib.SimpleGraph.algebraicConnectivity_petersenGraph`,
  `PaperLib.SimpleGraph.isEmpty_iso_completeBipartiteGraph_two_eight_petersenGraph`.

## References

* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal **23** (1973),
  no. 2, 298–305, doi:10.21136/cmj.1973.101168.
* N. M. M. de Abreu, *Old and new results on algebraic connectivity of graphs*, Linear Algebra and
  its Applications **423** (2006), no. 1, 53–73, doi:10.1016/j.laa.2006.08.017.
* S. L. Bezrukov, *An edge-isoperimetric problem for powers of the Petersen graph*, Annals of
  Combinatorics **4** (2000), 153–169, doi:10.1007/s000260050003.
* D. A. Holton and J. Sheehan, *The Petersen Graph*, Cambridge University Press, 1993,
  doi:10.1017/cbo9780511662058.
* L. W. Beineke and R. J. Wilson (eds.), *Topics in Algebraic Graph Theory*, Cambridge University
  Press, 2004, doi:10.1017/cbo9780511529993.
* Cheng Chi, Junjie Wang, Jiaxin Zheng, *On a conjecture of Kolokolnikov on algebraic
  connectivity*, arXiv:2608.09822 (2026) (source licensed under CC BY 4.0).

## Tags

spectral graph theory, algebraic connectivity, complete bipartite graph, Petersen graph
-/

public section

open _root_.SimpleGraph
open scoped Matrix

namespace PaperLib.SimpleGraph

/-! ### 1. Edge Counts of Complete Bipartite Graphs -/

section CompleteBipartiteEdges

/-- Decidable adjacency instance for `completeBipartiteGraph α β`. -/
scoped instance instDecidableRelCompleteBipartiteAdj (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-- The edge set of `completeBipartiteGraph α β` on finite vertex parts `α` and `β` has
`Set.ncard` equal to `Nat.card α * Nat.card β`. -/
theorem ncard_edgeSet_completeBipartiteGraph {α β : Type*} [Finite α] [Finite β] :
    (completeBipartiteGraph α β).edgeSet.ncard = Nat.card α * Nat.card β := by
  rw [Set.ncard_def, encard_edgeSet_completeBipartiteGraph, ENat.card_eq_coe_natCard,
    ENat.card_eq_coe_natCard, ← Nat.cast_mul, ENat.toNat_natCast]

/-- The finite edge set of `completeBipartiteGraph α β` on `Fintype` parts `α` and `β` has
cardinality `Fintype.card α * Fintype.card β`. -/
theorem card_edgeFinset_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    [Fintype (completeBipartiteGraph α β).edgeSet] :
    (completeBipartiteGraph α β).edgeFinset.card = Fintype.card α * Fintype.card β := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_completeBipartiteGraph,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

end CompleteBipartiteEdges

/-! ### 2. Algebraic Connectivity of Complete Bipartite Graphs -/

section CompleteBipartiteAlgebraicConnectivity

private lemma rayleigh_completeBipartiteGraph_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] {u : α ⊕ β → ℝ}
    (hu0 : ∑ x : α ⊕ β, u x = 0) :
    (1 / 2 : ℝ) * ∑ x : α ⊕ β, ∑ y : α ⊕ β,
        (if (completeBipartiteGraph α β).Adj x y then (u x - u y) ^ 2 else 0) =
      (Fintype.card β : ℝ) * ∑ a : α, u (.inl a) ^ 2 +
        (Fintype.card α : ℝ) * ∑ b : β, u (.inr b) ^ 2 +
        2 * (∑ a : α, u (.inl a)) ^ 2 := by
  have hsum_split : ∑ a : α, u (.inl a) + ∑ b : β, u (.inr b) = 0 := by
    simpa [Fintype.sum_sum_type] using hu0
  have hsum_inr : ∑ b : β, u (.inr b) = -∑ a : α, u (.inl a) :=
    eq_neg_of_add_eq_zero_right hsum_split
  have hdouble :
      ∑ x : α ⊕ β, ∑ y : α ⊕ β,
          (if (completeBipartiteGraph α β).Adj x y then (u x - u y) ^ 2 else 0) =
        2 * ∑ a : α, ∑ b : β, (u (.inl a) - u (.inr b)) ^ 2 := by
    have hll : ∀ a a' : α, (completeBipartiteGraph α β).Adj (.inl a) (.inl a') = False := by
      simp
    have hrr : ∀ b b' : β, (completeBipartiteGraph α β).Adj (.inr b) (.inr b') = False := by
      simp
    have hlr : ∀ (a : α) (b : β), (completeBipartiteGraph α β).Adj (.inl a) (.inr b) = True := by
      simp
    have hrl : ∀ (b : β) (a : α), (completeBipartiteGraph α β).Adj (.inr b) (.inl a) = True := by
      simp
    simp_rw [Fintype.sum_sum_type, hll, hrr, hlr, hrl, ite_false, ite_true,
      Finset.sum_const_zero, zero_add, add_zero]
    have hswap :
        ∑ b : β, ∑ a : α, (u (.inr b) - u (.inl a)) ^ 2 =
          ∑ a : α, ∑ b : β, (u (.inl a) - u (.inr b)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    rw [hswap, two_mul]
  rw [hdouble, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  have hexpand :
      ∑ a : α, ∑ b : β, (u (.inl a) - u (.inr b)) ^ 2 =
        ∑ a : α, ∑ b : β, (u (.inl a) ^ 2 - 2 * (u (.inl a) * u (.inr b)) + u (.inr b) ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 :
      ∑ a : α, ∑ _b : β, u (.inl a) ^ 2 = (Fintype.card β : ℝ) * ∑ a : α, u (.inl a) ^ 2 := by
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have h2 :
      ∑ a : α, ∑ b : β, 2 * (u (.inl a) * u (.inr b)) =
        -(2 * (∑ a : α, u (.inl a)) ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_inr]
    ring
  have h3 :
      ∑ _a : α, ∑ b : β, u (.inr b) ^ 2 = (Fintype.card α : ℝ) * ∑ b : β, u (.inr b) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h1, h2, h3]
  ring

private lemma algebraicConnectivity_completeBipartiteGraph_le_left
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 2 ≤ Fintype.card β) :
    (completeBipartiteGraph α β).algebraicConnectivity ≤ (Fintype.card α : ℝ) := by
  classical
  have hnt : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b₀, b₁, hne⟩ := exists_pair_ne β
  let u : α ⊕ β → ℝ := fun x ↦ match x with
    | .inl _ => 0
    | .inr b => (if b = b₀ then (1 : ℝ) else 0) - (if b = b₁ then (1 : ℝ) else 0)
  have hu0 : ∑ x : α ⊕ β, u x = 0 := by
    rw [Fintype.sum_sum_type]
    simp [u, Finset.sum_sub_distrib]
  have hu_sq_pos : 0 < ∑ x : α ⊕ β, u x ^ 2 := by
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨.inr b₀, Finset.mem_univ _, ?_⟩
    simp [u, hne]
  have hle := algebraicConnectivity_mul_sum_sq_le (completeBipartiteGraph α β) hu0
  rw [rayleigh_completeBipartiteGraph_eq hu0] at hle
  have hleft_sq : ∑ a : α, u (.inl a) ^ 2 = 0 := by simp [u]
  have hleft_sum : ∑ a : α, u (.inl a) = 0 := by simp [u]
  have hright_sq : ∑ b : β, u (.inr b) ^ 2 = ∑ x : α ⊕ β, u x ^ 2 := by
    rw [Fintype.sum_sum_type, hleft_sq, zero_add]
  rw [hleft_sq, hleft_sum, hright_sq] at hle
  have hle' : (completeBipartiteGraph α β).algebraicConnectivity * ∑ x : α ⊕ β, u x ^ 2 ≤
      (Fintype.card α : ℝ) * ∑ x : α ⊕ β, u x ^ 2 := by
    linarith
  exact le_of_mul_le_mul_right hle' hu_sq_pos

private def completeBipartiteGraphComm (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' {x y} := by
    rcases x with a | b <;> rcases y with a' | b' <;> simp

/-- For nonempty finite parts `α` and `β` with `3 ≤ Fintype.card α + Fintype.card β`, the
algebraic connectivity of `completeBipartiteGraph α β` equals
`min (Fintype.card α : ℝ) (Fintype.card β : ℝ)`. -/
theorem algebraicConnectivity_completeBipartiteGraph {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (hcard : 3 ≤ Fintype.card α + Fintype.card β) :
    (completeBipartiteGraph α β).algebraicConnectivity =
      min (Fintype.card α : ℝ) (Fintype.card β : ℝ) := by
  classical
  let K := completeBipartiteGraph α β
  obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty β)
  have hnt : Nontrivial (α ⊕ β) := ⟨⟨.inl a₀, .inr b₀, Sum.inl_ne_inr⟩⟩
  have hge : min (Fintype.card α : ℝ) (Fintype.card β : ℝ) ≤ K.algebraicConnectivity := by
    obtain ⟨u, hu1, hu0, ha⟩ := (isLeast_algebraicConnectivity K).1
    rw [ha, rayleigh_completeBipartiteGraph_eq hu0]
    have hsplit_sq : ∑ a : α, u (.inl a) ^ 2 + ∑ b : β, u (.inr b) ^ 2 = 1 := by
      simpa [Fintype.sum_sum_type] using hu1
    have hmin_le : min (Fintype.card α : ℝ) (Fintype.card β : ℝ) =
        min (Fintype.card α : ℝ) (Fintype.card β : ℝ) *
          (∑ a : α, u (.inl a) ^ 2 + ∑ b : β, u (.inr b) ^ 2) := by
      rw [hsplit_sq, mul_one]
    rw [hmin_le, mul_add]
    have h1 : min (Fintype.card α : ℝ) (Fintype.card β : ℝ) * ∑ a : α, u (.inl a) ^ 2 ≤
        (Fintype.card β : ℝ) * ∑ a : α, u (.inl a) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : min (Fintype.card α : ℝ) (Fintype.card β : ℝ) * ∑ b : β, u (.inr b) ^ 2 ≤
        (Fintype.card α : ℝ) * ∑ b : β, u (.inr b) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h3 : 0 ≤ 2 * (∑ a : α, u (.inl a)) ^ 2 := by positivity
    linarith
  have hle : K.algebraicConnectivity ≤ min (Fintype.card α : ℝ) (Fintype.card β : ℝ) := by
    by_cases hα : 2 ≤ Fintype.card α <;> by_cases hβ : 2 ≤ Fintype.card β
    · refine le_min ?_ ?_
      · exact algebraicConnectivity_completeBipartiteGraph_le_left hβ
      · rw [(completeBipartiteGraphComm α β).algebraicConnectivity_eq]
        exact algebraicConnectivity_completeBipartiteGraph_le_left hα
    · have hmin_eq : min (Fintype.card α : ℝ) (Fintype.card β : ℝ) = (Fintype.card β : ℝ) :=
        min_eq_right (by exact_mod_cast (by omega : Fintype.card β ≤ Fintype.card α))
      rw [hmin_eq, (completeBipartiteGraphComm α β).algebraicConnectivity_eq]
      exact algebraicConnectivity_completeBipartiteGraph_le_left hα
    · have hmin_eq : min (Fintype.card α : ℝ) (Fintype.card β : ℝ) = (Fintype.card α : ℝ) :=
        min_eq_left (by exact_mod_cast (by omega : Fintype.card α ≤ Fintype.card β))
      rw [hmin_eq]
      exact algebraicConnectivity_completeBipartiteGraph_le_left hβ
    · omega
  exact le_antisymm hle hge

/-- For every `m ≥ 2`, the complete bipartite graph $K_{2, m}$ has algebraic connectivity $2$. -/
theorem algebraicConnectivity_completeBipartiteGraph_fin_two (m : ℕ) (hm : 2 ≤ m) :
    (completeBipartiteGraph (Fin 2) (Fin m)).algebraicConnectivity = 2 := by
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [algebraicConnectivity_completeBipartiteGraph (by simp; omega)]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  exact min_eq_left (by exact_mod_cast hm)

/-- The path graph $K_{2, 1} \cong P_3$ has algebraic connectivity $1$. -/
theorem algebraicConnectivity_completeBipartiteGraph_fin_two_one :
    (completeBipartiteGraph (Fin 2) (Fin 1)).algebraicConnectivity = 1 := by
  rw [algebraicConnectivity_completeBipartiteGraph (by decide)]
  norm_num

/-- Sharpness witness for `3 ≤ Fintype.card α + Fintype.card β` in
`PaperLib.SimpleGraph.algebraicConnectivity_completeBipartiteGraph`: $K_{1, 1} \cong K_2$ has
algebraic connectivity $2$, whereas `min 1 1 = 1`. -/
theorem algebraicConnectivity_completeBipartiteGraph_fin_one_one :
    (completeBipartiteGraph (Fin 1) (Fin 1)).algebraicConnectivity = 2 := by
  let e : completeBipartiteGraph (Fin 1) (Fin 1) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i = 0 then .inl 0 else .inr 0
      left_inv := fun x ↦ by
        rcases x with a | b
        · simp [Fin.eq_zero a]
        · simp [Fin.eq_zero b]
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with a | b <;> rcases y with a' | b' <;> simp }
  rw [e.algebraicConnectivity_eq, algebraicConnectivity_top_fin_two]

end CompleteBipartiteAlgebraicConnectivity

/-! ### 3. Petersen Graph Edge Count, Algebraic Connectivity, and Non-Isomorphism with $K_{2,8}$ -/

section PetersenGraph

/-- The Petersen graph has $15$ edges (`petersenGraph.edgeFinset.card = 15`). -/
theorem card_edgeFinset_petersenGraph : petersenGraph.edgeFinset.card = 15 := by
  have hsum := petersenGraph.sum_degrees_eq_twice_card_edges
  simp_rw [isRegularOfDegree_petersenGraph.degree_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul] at hsum
  omega

/-- The Petersen graph has $15$ edges (`petersenGraph.edgeSet.ncard = 15`). -/
theorem ncard_edgeSet_petersenGraph : petersenGraph.edgeSet.ncard = 15 := by
  rw [← petersenGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_petersenGraph]

/-- The strongly regular adjacency matrix identity $A^2 + A - 2I = J$ for the Petersen graph
(a strongly regular graph with parameters $(10, 3, 0, 1)$). -/
theorem petersenGraph_adjMatrix_sq_add_sub :
    petersenGraph.adjMatrix ℝ * petersenGraph.adjMatrix ℝ + petersenGraph.adjMatrix ℝ -
      (2 : ℝ) • (1 : Matrix (Fin 5 × Bool) (Fin 5 × Bool) ℝ) =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have hZ_mat :
      petersenGraph.adjMatrix ℤ * petersenGraph.adjMatrix ℤ +
        petersenGraph.adjMatrix ℤ - (1 + 1 : Matrix (Fin 5 × Bool) (Fin 5 × Bool) ℤ) =
        Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
    decide
  let φ : Matrix (Fin 5 × Bool) (Fin 5 × Bool) ℤ →+*
      Matrix (Fin 5 × Bool) (Fin 5 × Bool) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  have hφ_adj : φ (petersenGraph.adjMatrix ℤ) = petersenGraph.adjMatrix ℝ := by
    ext i j
    simp [φ, adjMatrix_apply]
  have hφ_J : φ (Matrix.of (fun _ _ ↦ (1 : ℤ))) = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext i j
    simp [φ]
  have hmap := congrArg φ hZ_mat
  simp only [map_sub, map_add, map_mul, map_one, hφ_adj, hφ_J] at hmap
  rwa [← two_smul ℝ (1 : Matrix (Fin 5 × Bool) (Fin 5 × Bool) ℝ)] at hmap

private lemma petersenGraph_adjMatrix_mulVec_of_lapMatrix {u : Fin 5 × Bool → ℝ} {μ : ℝ}
    (heig : petersenGraph.lapMatrix ℝ *ᵥ u = μ • u) :
    petersenGraph.adjMatrix ℝ *ᵥ u = (3 - μ) • u := by
  ext x
  have hx := congr_fun heig x
  rw [lapMatrix_mulVec_apply, isRegularOfDegree_petersenGraph.degree_eq x, ← adjMatrix_mulVec_apply]
    at hx
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at hx ⊢
  linarith

/-- The algebraic connectivity of the Petersen graph is $2$. -/
theorem algebraicConnectivity_petersenGraph : petersenGraph.algebraicConnectivity = 2 := by
  let uZ : Fin 5 × Bool → ℤ := fun x ↦
    if x.2 then ![1, 0, 0, 0, -1] x.1 else ![1, 1, 0, -1, -1] x.1
  let u : Fin 5 × Bool → ℝ := fun x ↦ (uZ x : ℝ)
  have huZ_sum : ∑ x : Fin 5 × Bool, uZ x = 0 := by decide
  have huZ_adj : petersenGraph.adjMatrix ℤ *ᵥ uZ = uZ := by decide
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congr_fun h0 ((0 : Fin 5), false)
    simp [u, uZ] at hval
  have hu_sum : ∑ x : Fin 5 × Bool, u x = 0 := by
    simpa [u] using congrArg (Int.cast (R := ℝ)) huZ_sum
  have hu_adj : petersenGraph.adjMatrix ℝ *ᵥ u = u := by
    ext x
    have hmap := (Int.castRingHom ℝ).map_mulVec (petersenGraph.adjMatrix ℤ) uZ x
    have hmat :
        (petersenGraph.adjMatrix ℤ).map (Int.castRingHom ℝ) = petersenGraph.adjMatrix ℝ := by
      ext i j
      simp [adjMatrix_apply]
    rw [hmat, huZ_adj] at hmap
    simpa [u, Function.comp_def] using hmap.symm
  have hu_lap : petersenGraph.lapMatrix ℝ *ᵥ u = (2 : ℝ) • u := by
    ext x
    rw [lapMatrix_mulVec_apply, isRegularOfDegree_petersenGraph.degree_eq x,
      ← adjMatrix_mulVec_apply, hu_adj]
    simp only [Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul]
    ring
  have hle : petersenGraph.algebraicConnectivity ≤ 2 :=
    algebraicConnectivity_le_of_eigenvector petersenGraph hu_ne hu_sum hu_lap
  obtain ⟨v, hv1, hv0, hv_eig⟩ := exists_unit_eigenvector_algebraicConnectivity petersenGraph
  have hv_adj : petersenGraph.adjMatrix ℝ *ᵥ v = (3 - petersenGraph.algebraicConnectivity) • v :=
    petersenGraph_adjMatrix_mulVec_of_lapMatrix hv_eig
  have hJ : Matrix.of (fun _ _ : Fin 5 × Bool ↦ (1 : ℝ)) *ᵥ v = 0 := by
    ext x
    simp [Matrix.mulVec, dotProduct, hv0]
  have hv_rel := congrArg (· *ᵥ v) petersenGraph_adjMatrix_sq_add_sub
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv_adj, Matrix.mulVec_smul,
    hv_adj, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec, hJ] at hv_rel
  have hv_ne : v ≠ 0 := by
    intro h0
    simp [h0] at hv1
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv_ne
  have hx₀_eq := congr_fun hv_rel x₀
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx₀_eq
  have hpoly : (3 - petersenGraph.algebraicConnectivity) *
      (3 - petersenGraph.algebraicConnectivity) +
      (3 - petersenGraph.algebraicConnectivity) - 2 = 0 := by
    apply mul_right_cancel₀ hx₀
    linarith
  have hcases : petersenGraph.algebraicConnectivity = 2 ∨
      petersenGraph.algebraicConnectivity = 5 := by
    have hfac : (petersenGraph.algebraicConnectivity - 2) *
        (petersenGraph.algebraicConnectivity - 5) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h2 | h5
    · exact Or.inl (sub_eq_zero.mp h2)
    · exact Or.inr (sub_eq_zero.mp h5)
  rcases hcases with h2 | h5
  · exact h2
  · linarith

/-- The complete bipartite graph $K_{2, 8}$ and the Petersen graph are not isomorphic (they both
have $10$ vertices and algebraic connectivity $2$, yet $16 \ne 15$ edges). -/
theorem isEmpty_iso_completeBipartiteGraph_two_eight_petersenGraph :
    IsEmpty (completeBipartiteGraph (Fin 2) (Fin 8) ≃g petersenGraph) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard : (completeBipartiteGraph (Fin 2) (Fin 8)).edgeFinset.card =
      petersenGraph.edgeFinset.card :=
    Iso.card_edgeFinset_eq e
  rw [card_edgeFinset_completeBipartiteGraph, card_edgeFinset_petersenGraph] at hcard
  simp at hcard

end PetersenGraph

end PaperLib.SimpleGraph
