/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

/-!
# Seidel Matrices, Seidel Switching, and Equitable Switching Spectrum

Theory of Seidel matrices, Seidel switching across vertex subsets, and the spectral effect of
Seidel switching across equitable two-partitions:

1. **Seidel matrices (`PaperLib.Combinatorics.SpectralGraph.seidelMatrix`)**: entrywise
characterization, symmetry, and
   diagonal conjugation under Seidel switching (`SimpleGraph.seidelMatrix_seidelSwitch`).
2. **Equitable two-partitions and Muzychuk–Klin's switching spectrum identity**:
   `SimpleGraph.seidelSwitchQuotient`, `SimpleGraph.isEquitablePartition_seidelSwitch`, and
   `SimpleGraph.charpoly_seidelSwitch_mul_quotient`.
3. **Concrete `[Nontrivial]` witnesses** on `Fin 2`:
   `SimpleGraph.seidelSwitch_bot_singleton_fin_two`,
   `SimpleGraph.seidelMatrix_bot_fin_two_ne_zero`, and
   `SimpleGraph.seidelSwitch_bot_empty_fin_two_ne_top`.

## Main declarations

- `PaperLib.Combinatorics.SpectralGraph.seidelMatrix`, `SimpleGraph.seidelMatrix_def`,
  `PaperLib.Combinatorics.SpectralGraph.seidelMatrix_apply`,
  `PaperLib.Combinatorics.SpectralGraph.seidelMatrix_apply_self`,
  `PaperLib.Combinatorics.SpectralGraph.isSymm_seidelMatrix`,
  `SimpleGraph.instDecidableRelSeidelSwitchAdj`, `SimpleGraph.seidelSwitch_adj_iff`,
  `SimpleGraph.seidelMatrix_seidelSwitch`, `SimpleGraph.seidelSwitchQuotient`,
  `SimpleGraph.seidelSwitchQuotient_def`, `SimpleGraph.seidelSwitchQuotient_apply`,
  `SimpleGraph.seidelSwitchQuotient_zero_zero`, `SimpleGraph.seidelSwitchQuotient_zero_one`,
  `SimpleGraph.seidelSwitchQuotient_one_zero`, `SimpleGraph.seidelSwitchQuotient_one_one`,
  `SimpleGraph.isEquitablePartition_seidelSwitch`,
  `SimpleGraph.charpoly_seidelSwitch_mul_quotient` (reusing `SimpleGraph.seidelSwitch` from
  `PaperLib.Combinatorics.Hypergraph.TwoGraph`).
- `SimpleGraph.seidelSwitch_bot_singleton_fin_two`,
  `SimpleGraph.seidelMatrix_bot_fin_two_ne_zero`,
  `SimpleGraph.seidelSwitch_bot_empty_fin_two_ne_top`.

## References

* Gary Greaves, Jose Yip, *Graphs with three eigenvalues from group divisible designs*,
  arXiv:2610.21724 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

section SeidelSwitching

variable {V : Type*}

/-- The **Seidel matrix** `S(G) = J - I - 2 A(G)` of a simple graph `G` over a ring `R`. -/
def _root_.PaperLib.Combinatorics.SpectralGraph.seidelMatrix (G : SimpleGraph V)
  [DecidableRel G.Adj] (R : Type*) [Ring R] [DecidableEq V] :
    Matrix V V R :=
  AssociationScheme.allOnes V R - 1 - (2 : R) • G.adjMatrix R

/-- Definitional unfolding of `PaperLib.Combinatorics.SpectralGraph.seidelMatrix`. -/
theorem seidelMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Ring R]
    [DecidableEq V] :
    (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) R = AssociationScheme.allOnes V R - 1 -
      (2 : R) • G.adjMatrix R := rfl

/-- Entrywise formula for `PaperLib.Combinatorics.SpectralGraph.seidelMatrix`: `0` on the diagonal,
`-1` on edges, and `1`
on distinct non-edges. -/
@[simp, grind =]
theorem _root_.PaperLib.Combinatorics.SpectralGraph.seidelMatrix_apply (G : SimpleGraph V)
  [DecidableRel G.Adj] (R : Type*) [Ring R]
    [DecidableEq V] (x y : V) :
    (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) R x y = if x
      = y then 0 else if G.Adj x y then -1 else 1 := by
  simp only [seidelMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    AssociationScheme.allOnes_apply, adjMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte, Matrix.one_apply_ne hxy, sub_zero]
    split_ifs
    · rw [mul_one, show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, sub_add_eq_sub_sub,
        sub_self, zero_sub]
    · rw [mul_zero, sub_zero]

/-- Diagonal entries of `PaperLib.Combinatorics.SpectralGraph.seidelMatrix` vanish. -/
theorem _root_.PaperLib.Combinatorics.SpectralGraph.seidelMatrix_apply_self (G : SimpleGraph V)
  [DecidableRel G.Adj] (R : Type*)
    [Ring R] [DecidableEq V] (x : V) : (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) R x x
      = 0 := by
  simp

/-- The Seidel matrix of a simple graph is symmetric. -/
theorem _root_.PaperLib.Combinatorics.SpectralGraph.isSymm_seidelMatrix (G : SimpleGraph V)
  [DecidableRel G.Adj] (R : Type*) [Ring R]
    [DecidableEq V] : ((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) R).IsSymm := by
  ext
    x y; simp only [Matrix.transpose_apply, PaperLib.Combinatorics.SpectralGraph.seidelMatrix_apply,
    eq_comm (a := y), G.adj_comm]

/-- Decidability of adjacency in `G.seidelSwitch U`. -/
instance instDecidableRelSeidelSwitchAdj (G : SimpleGraph V) (U : Set V)
    [DecidableEq V] [DecidableRel G.Adj] [DecidablePred (· ∈ U)] :
    DecidableRel (G.seidelSwitch U).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ((u ∈ U ↔ v ∈ U) ↔ G.Adj u v)) seidelSwitch_adj.symm

/-- Characterization of adjacency in `G.seidelSwitch U`. -/
theorem seidelSwitch_adj_iff (G : SimpleGraph V) (U : Set V) [DecidablePred (· ∈ U)] (x y : V) :
    (G.seidelSwitch U).Adj x y ↔
      x ≠ y ∧ if (x ∈ U ↔ y ∈ U) then G.Adj x y else ¬ G.Adj x y := by
  simp only [seidelSwitch_adj]; by_cases h : x ∈ U ↔ y ∈ U <;> simp [h]

/-- **Seidel matrix conjugation**: Seidel switching conjugates the Seidel matrix by the diagonal
`±1` matrix `D = diag(1 on U, -1 on Uᶜ)`. -/
theorem seidelMatrix_seidelSwitch [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Set V) [DecidablePred (· ∈ U)] (R : Type*) [Ring R] :
    (PaperLib.Combinatorics.SpectralGraph.seidelMatrix (G.seidelSwitch U)) R =
      Matrix.diagonal (fun x ↦ if x ∈ U then (1 : R) else -1) *
        (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) R *
        Matrix.diagonal (fun x ↦ if x ∈ U then (1 : R) else -1) := by
  ext x y
  simp
    only
    [Matrix.diagonal_mul,
    Matrix.mul_diagonal, PaperLib.Combinatorics.SpectralGraph.seidelMatrix_apply,
    seidelSwitch_adj_iff]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> by_cases hadj : G.Adj x y <;>
      simp [hxy, hx, hy, hadj]

/-- The switched `2 × 2` quotient matrix associated with a subset `U : Finset V` and an equitable
quotient matrix `Q` for `{U, Uᶜ}`. -/
def seidelSwitchQuotient [Fintype V] (U : Finset V) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Q 0 0, ((Fintype.card V - U.card : ℕ) : ℝ) - Q 0 1],
    ![(U.card : ℝ) - Q 1 0, Q 1 1]]

/-- Definitional unfolding of `SimpleGraph.seidelSwitchQuotient`. -/
theorem seidelSwitchQuotient_def [Fintype V] (U : Finset V) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    seidelSwitchQuotient U Q =
      ![![Q 0 0, ((Fintype.card V - U.card : ℕ) : ℝ) - Q 0 1],
        ![(U.card : ℝ) - Q 1 0, Q 1 1]] := rfl

/-- Entrywise formula for `SimpleGraph.seidelSwitchQuotient`. -/
@[simp, grind =]
theorem seidelSwitchQuotient_apply [Fintype V] (U : Finset V) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) :
    seidelSwitchQuotient U Q i j =
      if i = 0 then
        (if j = 0 then Q 0 0 else ((Fintype.card V - U.card : ℕ) : ℝ) - Q 0 1)
      else
        (if j = 0 then (U.card : ℝ) - Q 1 0 else Q 1 1) := by
  fin_cases i <;> fin_cases j <;> simp [seidelSwitchQuotient_def]

/-- The `(0, 0)` entry of `seidelSwitchQuotient U Q`. -/
theorem seidelSwitchQuotient_zero_zero [Fintype V] (U : Finset V) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    seidelSwitchQuotient U Q 0 0 = Q 0 0 := by simp

/-- The `(0, 1)` entry of `seidelSwitchQuotient U Q`. -/
theorem seidelSwitchQuotient_zero_one [Fintype V] (U : Finset V) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    seidelSwitchQuotient U Q 0 1 = ((Fintype.card V - U.card : ℕ) : ℝ) - Q 0 1 := by simp

/-- The `(1, 0)` entry of `seidelSwitchQuotient U Q`. -/
theorem seidelSwitchQuotient_one_zero [Fintype V] (U : Finset V) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    seidelSwitchQuotient U Q 1 0 = (U.card : ℝ) - Q 1 0 := by simp

/-- The `(1, 1)` entry of `seidelSwitchQuotient U Q`. -/
theorem seidelSwitchQuotient_one_one [Fintype V] (U : Finset V) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    seidelSwitchQuotient U Q 1 1 = Q 1 1 := by simp

private lemma adjMatrix_seidelSwitch_same [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} [DecidablePred (· ∈ U)] {x y : V} (h : x ∈ U ↔ y ∈ U) :
    (G.seidelSwitch U).adjMatrix ℝ x y = G.adjMatrix ℝ x y := by
  simp only [adjMatrix_apply, seidelSwitch_adj_iff, h, ↓reduceIte]
  by_cases hadj : G.Adj x y <;> [simp [hadj, hadj.ne]; simp [hadj]]

private lemma adjMatrix_seidelSwitch_diff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} [DecidablePred (· ∈ U)] {x y : V} (h : ¬ (x ∈ U ↔ y ∈ U)) :
    (G.seidelSwitch U).adjMatrix ℝ x y = 1 - G.adjMatrix ℝ x y := by
  have hne : x ≠ y := fun h0 ↦ h (by rw [h0])
  simp only [adjMatrix_apply, seidelSwitch_adj_iff, h, ↓reduceIte, hne, ne_eq, not_false_eq_true,
    true_and]; split_ifs <;> norm_num

/-- Seidel switching across an equitable two-partition `{U, Uᶜ}` with quotient matrix `Q` preserves
equitability with quotient matrix `seidelSwitchQuotient U Q`. -/
theorem isEquitablePartition_seidelSwitch [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (heq : Matrix.IsEquitablePartition (fun x ↦ if x ∈ U then (0 : Fin 2) else 1) Q
      (G.adjMatrix ℝ)) :
    Matrix.IsEquitablePartition (fun x ↦ if x ∈ U then (0 : Fin 2) else 1)
      (seidelSwitchQuotient U Q) ((G.seidelSwitch (U : Set V)).adjMatrix ℝ) := by
  intro x b
  have hfilt0 : (Finset.univ.filter fun y : V ↦ (if y ∈ U then (0 : Fin 2) else 1) = 0) = U := by
    ext y; simp
  have hfilt1 : (Finset.univ.filter fun y : V ↦ (if y ∈ U then (0 : Fin 2) else 1) = 1) = Uᶜ := by
    ext y; simp
  fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · rw [hfilt0]; have hsum := heq x 0; rw [hfilt0] at hsum; by_cases hx : x ∈ U
    · simp only [hx, ↓reduceIte, seidelSwitchQuotient_zero_zero] at hsum ⊢
      rw [← hsum]
      exact Finset.sum_congr rfl fun y hy ↦ adjMatrix_seidelSwitch_same (by simp [hx, hy])
    · simp only [hx, ↓reduceIte, seidelSwitchQuotient_one_zero] at hsum ⊢
      rw [← hsum, show (U.card : ℝ) = ∑ _ ∈ U, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y hy ↦ adjMatrix_seidelSwitch_diff (by simp [hx, hy])
  · rw [hfilt1]; have hsum := heq x 1; rw [hfilt1] at hsum; by_cases hx : x ∈ U
    · simp only [hx, ↓reduceIte, seidelSwitchQuotient_zero_one] at hsum ⊢
      rw [← hsum, ← Finset.card_compl, show (Uᶜ.card : ℝ) = ∑ _ ∈ Uᶜ, (1 : ℝ) by simp,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y hy ↦
        adjMatrix_seidelSwitch_diff (by simp [hx, Finset.mem_compl.mp hy])
    · simp only [hx, ↓reduceIte, seidelSwitchQuotient_one_one] at hsum ⊢
      rw [← hsum]
      exact Finset.sum_congr rfl fun y hy ↦
        adjMatrix_seidelSwitch_same (by simp [hx, Finset.mem_compl.mp hy])

/-- **Muzychuk–Klin switching spectrum identity**: if `{U, Uᶜ}` is a nontrivial equitable
two-partition of a finite simple graph `G` with quotient matrix `Q`, then the adjacency
characteristic polynomial of the Seidel-switched graph satisfies
`χ(G^U) * χ(Q) = χ(G) * χ(seidelSwitchQuotient U Q)`. -/
theorem charpoly_seidelSwitch_mul_quotient [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} (hUpos : 0 < U.card) (hUlt : U.card < Fintype.card V)
    {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (heq : Matrix.IsEquitablePartition (fun x ↦ if x ∈ U then (0 : Fin 2) else 1) Q
      (G.adjMatrix ℝ)) :
    ((G.seidelSwitch (U : Set V)).adjMatrix ℝ).charpoly * Q.charpoly =
      (G.adjMatrix ℝ).charpoly * (seidelSwitchQuotient U Q).charpoly := by
  let π : V → Fin 2 := fun x ↦ if x ∈ U then 0 else 1
  have hπ_surj : Function.Surjective π := fun b ↦ by
    fin_cases b
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp hUpos; exact ⟨x, by simp [π, hx]⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [Finset.card_compl]; omega : 0 < Uᶜ.card)
      exact ⟨x, by simp [π, Finset.mem_compl.mp hx]⟩
  let lift : (Fin 2 → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun v ↦ v ∘ π, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hlift_inj : Function.Injective lift := fun v₁ v₂ hv ↦
    funext fun b ↦ let ⟨x, hx⟩ := hπ_surj b; hx ▸ congrFun hv x
  let S : Submodule ℝ (V → ℝ) := LinearMap.range lift
  let T : Submodule ℝ (V → ℝ) :=
    { carrier := {w : V → ℝ | ∑ x ∈ U, w x = 0 ∧ ∑ x ∈ Uᶜ, w x = 0}
      add_mem' := fun ha hb ↦ ⟨by simp [Finset.sum_add_distrib, ha.1, hb.1],
        by simp [Finset.sum_add_distrib, ha.2, hb.2]⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun _ _ ha ↦ ⟨by simp [← Finset.mul_sum, ha.1],
        by simp [← Finset.mul_sum, ha.2]⟩ }
  have hU_ne : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hUpos.ne'
  have hUc_ne : (Uᶜ.card : ℝ) ≠ 0 := by
    rw [Finset.card_compl]; exact Nat.cast_ne_zero.mpr (by omega)
  have hST : IsCompl S T := by
    refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_),
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun w ↦ ?_)⟩
    · rcases hw with ⟨⟨v, rfl⟩, hT1, hT2⟩
      rw [Finset.sum_congr rfl fun x hx ↦ show lift v x = v 0 by simp [lift, π, hx]] at hT1
      rw [Finset.sum_congr rfl fun x hx ↦ show lift v x = v 1 by
        simp [lift, π, Finset.mem_compl.mp hx]] at hT2
      simp only [Finset.sum_const, nsmul_eq_mul] at hT1 hT2
      have hv0 := (mul_eq_zero.mp hT1).resolve_left hU_ne
      have hv1 := (mul_eq_zero.mp hT2).resolve_left hUc_ne
      ext x; by_cases hx : x ∈ U <;> simp [lift, π, hx, hv0, hv1]
    · let v : Fin 2 → ℝ := ![(∑ x ∈ U, w x) / (U.card : ℝ), (∑ x ∈ Uᶜ, w x) / (Uᶜ.card : ℝ)]
      rw [Submodule.mem_sup]
      refine ⟨lift v, ⟨v, rfl⟩, w - lift v, ⟨?_, ?_⟩, add_sub_cancel _ _⟩
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl fun x hx ↦ show lift v x = v 0 by simp [lift, π, hx]]
        simp [v, mul_div_cancel₀ _ hU_ne]
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl fun x hx ↦ show lift v x = v 1 by
          simp [lift, π, Finset.mem_compl.mp hx]]
        simp [v, mul_div_cancel₀ _ hUc_ne]
  let eS : (Fin 2 → ℝ) ≃ₗ[ℝ] S := LinearEquiv.ofInjective lift hlift_inj
  have hfactor : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (M : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.IsEquitablePartition π M (H.adjMatrix ℝ) →
      ∃ hT : ∀ w ∈ T, (H.adjMatrix ℝ).mulVecLin w ∈ T,
        (H.adjMatrix ℝ).charpoly =
          M.charpoly * ((H.adjMatrix ℝ).mulVecLin.restrict hT).charpoly := by
    intro H _ M hM
    have hS : ∀ x ∈ S, (H.adjMatrix ℝ).mulVecLin x ∈ S := by
      rintro _ ⟨v, rfl⟩; exact ⟨M *ᵥ v, (hM.mulVec_comp v).symm⟩
    have hT : ∀ w ∈ T, (H.adjMatrix ℝ).mulVecLin w ∈ T := fun w ⟨hw1, hw2⟩ ↦ by
      have hpart : ∀ (b : Fin 2), ∑ x ∈ Finset.univ.filter (fun y ↦ π y = b),
          (H.adjMatrix ℝ *ᵥ w) x = 0 := fun b ↦ by
        simp_rw [Matrix.mulVec, dotProduct, Finset.sum_comm (s := Finset.univ.filter _)]
        have hrew : ∀ y : V, ∑ x ∈ Finset.univ.filter (fun z ↦ π z = b),
            H.adjMatrix ℝ x y * w y = M (π y) b * w y := fun y ↦ by
          rw [← Finset.sum_mul]
          congr 1; simpa [adjMatrix_apply, H.adj_comm] using hM y b
        simp_rw [hrew, ← Finset.sum_add_sum_compl U]
        rw [Finset.sum_congr rfl fun y hy ↦ show M (π y) b * w y = M 0 b * w y by simp [π, hy],
          Finset.sum_congr rfl fun y hy ↦ show M (π y) b * w y = M 1 b * w y by
            simp [π, Finset.mem_compl.mp hy],
          ← Finset.mul_sum, ← Finset.mul_sum, hw1, hw2]; ring
      have hf0 : (Finset.univ.filter fun y ↦ π y = 0) = U := by ext y; simp [π]
      have hf1 : (Finset.univ.filter fun y ↦ π y = 1) = Uᶜ := by ext y; simp [π]
      exact ⟨hf0 ▸ hpart 0, hf1 ▸ hpart 1⟩
    have hconj : eS.conj M.mulVecLin = (H.adjMatrix ℝ).mulVecLin.restrict hS := by
      apply LinearMap.ext; rintro ⟨_, v, rfl⟩; apply Subtype.ext
      have hsymm : eS.symm ⟨lift v, ⟨v, rfl⟩⟩ = v := eS.symm_apply_apply v
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.restrict_apply, Matrix.mulVecLin_apply, hsymm]
      exact (hM.mulVec_comp v).symm
    refine ⟨hT, ?_⟩
    have hmul := LinearMap.charpoly_eq_mul_of_isCompl_invariant (H.adjMatrix ℝ).mulVecLin hST hS hT
    rwa [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin,
      Matrix.charpoly_mulVecLin] at hmul
  obtain ⟨hT₁, hfac₁⟩ := hfactor G Q heq
  obtain ⟨hT₂, hfac₂⟩ := hfactor (G.seidelSwitch (U : Set V)) (seidelSwitchQuotient U Q)
    (isEquitablePartition_seidelSwitch heq)
  let sgn : V → ℝ := fun x ↦ if x ∈ U then 1 else -1
  have hsgn_mem : ∀ w : T, (fun x ↦ sgn x * w.val x) ∈ T := fun w ↦ ⟨by
    rw [Finset.sum_congr rfl fun x hx ↦ show sgn x * w.val x =
        w.val x by simp [sgn, hx]]; exact w.property.1,
    by rw [Finset.sum_congr rfl fun x hx ↦ show sgn x * w.val x = -w.val x by
        simp [sgn, Finset.mem_compl.mp hx], Finset.sum_neg_distrib, w.property.2, neg_zero]⟩
  let φ : T ≃ₗ[ℝ] T :=
    { toFun := fun w ↦ ⟨fun x ↦ sgn x * w.val x, hsgn_mem w⟩
      invFun := fun w ↦ ⟨fun x ↦ sgn x * w.val x, hsgn_mem w⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun x ↦ by simp [mul_add])
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun x ↦ by simp [mul_left_comm])
      left_inv := fun w ↦ Subtype.ext (funext fun x ↦ by by_cases hx : x ∈ U <;> simp [sgn, hx])
      right_inv := fun w ↦ Subtype.ext (funext fun x ↦ by by_cases hx : x ∈ U <;> simp [sgn, hx]) }
  have hconj_T : φ.conj ((G.adjMatrix ℝ).mulVecLin.restrict hT₁) =
      ((G.seidelSwitch (U : Set V)).adjMatrix ℝ).mulVecLin.restrict hT₂ := by
    apply LinearMap.ext; intro w; apply Subtype.ext; ext x
    change sgn x * ∑ y : V, G.adjMatrix ℝ x y * (sgn y * w.val y) =
      ∑ y : V, (G.seidelSwitch (U : Set V)).adjMatrix ℝ x y * w.val y
    rw [Finset.mul_sum, ← Finset.sum_add_sum_compl U, ← Finset.sum_add_sum_compl U]
    have hdiff_sum : ∀ (S₀ : Finset V), ∑ y ∈ S₀, w.val y = 0 →
        (∀ y ∈ S₀, ¬ (x ∈ U ↔ y ∈ U)) →
        ∑ y ∈ S₀, sgn x * (G.adjMatrix ℝ x y * (sgn y * w.val y)) =
          ∑ y ∈ S₀, (G.seidelSwitch (U : Set V)).adjMatrix ℝ x y * w.val y := fun S₀ h0 hne ↦ by
      have hR : ∑ y ∈ S₀, (G.seidelSwitch (U : Set V)).adjMatrix ℝ x y * w.val y =
          ∑ y ∈ S₀, (1 - G.adjMatrix ℝ x y) * w.val y :=
        Finset.sum_congr rfl fun y hy ↦ by rw [adjMatrix_seidelSwitch_diff (hne y hy)]
      rw [hR]
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, h0, zero_sub, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y hy ↦ by
        have hxy : sgn x * sgn y = -1 := by
          by_cases hx : x ∈ U <;> by_cases hy' : y ∈ U
          · exact absurd (by simp [hx, hy']) (hne y hy)
          · simp [sgn, hx, hy']
          · simp [sgn, hx, hy']
          · exact absurd (by simp [hx, hy']) (hne y hy)
        calc sgn x * (G.adjMatrix ℝ x y * (sgn y * w.val y))
            = (sgn x * sgn y) * (G.adjMatrix ℝ x y * w.val y) := by ring
          _ = -(G.adjMatrix ℝ x y * w.val y) := by rw [hxy]; ring
    by_cases hx : x ∈ U
    · congr 1
      · exact Finset.sum_congr rfl fun y hy ↦ by
          rw [adjMatrix_seidelSwitch_same (by simp [hx, hy])]; simp [sgn, hx, hy]
      · exact hdiff_sum Uᶜ w.property.2 fun y hy ↦ by simp [hx, Finset.mem_compl.mp hy]
    · congr 1
      · exact hdiff_sum U w.property.1 fun y hy ↦ by simp [hx, hy]
      · exact Finset.sum_congr rfl fun y hy ↦ by
          rw [adjMatrix_seidelSwitch_same (by simp [hx, Finset.mem_compl.mp hy])]
          simp only [sgn, hx, Finset.mem_compl.mp hy, ↓reduceIte]; ring
  have hcp_T : (((G.seidelSwitch (U : Set V)).adjMatrix ℝ).mulVecLin.restrict hT₂).charpoly =
      ((G.adjMatrix ℝ).mulVecLin.restrict hT₁).charpoly := by
    rw [← hconj_T, LinearMap.charpoly_eq_of_conj]
  rw [hfac₁, hfac₂, hcp_T]; ring

end SeidelSwitching

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness: Seidel switching the empty graph on `Fin 2` at `{0}` produces the complete
graph `K₂`. -/
theorem seidelSwitch_bot_singleton_fin_two :
    (⊥ : SimpleGraph (Fin 2)).seidelSwitch ({0} : Set (Fin 2)) = ⊤ := by
  ext x y; fin_cases x <;> fin_cases y <;> simp

/-- Positive witness: the Seidel matrix of the empty graph on `Fin 2` is nonzero. -/
theorem seidelMatrix_bot_fin_two_ne_zero :
    (PaperLib.Combinatorics.SpectralGraph.seidelMatrix (⊥ : SimpleGraph (Fin 2))) ℝ ≠ 0 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp at h01

/-- Negative witness: Seidel switching the empty graph on `Fin 2` at `∅` does not produce `K₂`. -/
theorem seidelSwitch_bot_empty_fin_two_ne_top :
    (⊥ : SimpleGraph (Fin 2)).seidelSwitch (∅ : Set (Fin 2)) ≠ ⊤ := by
  intro h
  have h01 := congr_fun (congr_fun (congrArg Adj h) 0) 1
  simp at h01

end Witnesses

end SimpleGraph
