/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.SignedGraphicMatroid
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.LatticePolytope.ZonotopeEhrhart

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic

/-!
# Switching–Balance, Signed Pseudo-Forests, and Bias Matroid Foundations

This module develops Zaslavsky's structural and matroidal foundations for signed bidirected graphs
`SignedBidirectedGraph V E` under standard Lean axioms:

1. **Block-diagonal and reindexed minor gcds (`namespace Matrix`)**: equivalence invariance
   (`Matrix.minorGcd_submatrix_equiv`), two-block multiplicativity
   (`Matrix.minorGcd_fromBlocks_zero`), and arbitrary finite indexed block-diagonal
   multiplicativity (`Matrix.minorGcd_sigma_block`) for rectangular matrices over normalized GCD
   domains and `ℤ`.
2. **Balance and the switching–balance theorem (`namespace SignedGraph.SignedBidirectedGraph`)**:
   halfedges, negative loops, balanced and unbalanced circles, balance, and Harary–Zaslavsky's
   characterization identifying balance with vertex-switching equivalence to all-positive links
   (with no finiteness or connectedness hypotheses).
3. **Connected components, signed pseudo-forests, and signed circuits**: component induction
   (`SignedGraph.SignedBidirectedGraph.induceComponent`), the four pseudo-tree component classes
   (`IsSignedTree`, `IsHalfedgeTree`, `IsLoopTree`, `IsSignedPseudoTree`), signed pseudo-forests,
   component counts and edge-counting identities (`card_eq_sub_treeCompCount`), signed spanning
   sets (`IsSignedSpanning`), and signed circuits (`IsSignedCircuit`) alongside balanced circles
   and handcuffs (`IsHandcuff`).
4. **Zaslavsky's bias matroid and invariance**: `biasMatroid` and biorientation-independent
   `signedMatroid`, together with invariance under biorientation changes
   (`biasMatroid_eq_of_orient`) and vertex switching (`biasMatroid_switchVertices`).

## Main declarations

- **Block minor gcds**: `Matrix.minorGcd_submatrix_equiv_left`,
  `Matrix.minorGcd_submatrix_equiv_right`, `Matrix.minorGcd_submatrix_equiv`,
  `Matrix.minorGcd_fromBlocks_zero`, `Matrix.natAbs_minorGcd_fromBlocks_zero`,
  `Matrix.minorGcd_sigma_block`, `Matrix.natAbs_minorGcd_sigma_block`.
- **Balance and switching**: `SignedGraph.SignedBidirectedGraph.HasHalfedge`,
  `SignedGraph.SignedBidirectedGraph.HasNegLoop`,
  `SignedGraph.SignedBidirectedGraph.IsBalancedCircle`,
  `SignedGraph.SignedBidirectedGraph.IsUnbalancedCircle`,
  `SignedGraph.SignedBidirectedGraph.IsBalanced`,
  `SignedGraph.SignedBidirectedGraph.isBalancedEdgeSet`,
  `SignedGraph.SignedBidirectedGraph.isBalanced_iff_exists_switchVertices_not_isNegLink`,
  `SignedGraph.SignedBidirectedGraph.isBalanced_iff_exists_switchVertices_isPosLink`,
  `SignedGraph.SignedBidirectedGraph.isBalanced_iff_not_exists_isUnbalancedCircle`.
- **Pseudo-forests and signed circuits**: `SignedGraph.SignedBidirectedGraph.compEdges`,
  `SignedGraph.SignedBidirectedGraph.compEdgeSigmaEquiv`,
  `SignedGraph.SignedBidirectedGraph.compVertexSigmaEquiv`,
  `SignedGraph.SignedBidirectedGraph.induceComponent`,
  `SignedGraph.SignedBidirectedGraph.IsSignedTree`,
  `SignedGraph.SignedBidirectedGraph.IsHalfedgeTree`,
  `SignedGraph.SignedBidirectedGraph.IsLoopTree`,
  `SignedGraph.SignedBidirectedGraph.IsSignedPseudoTree`,
  `SignedGraph.SignedBidirectedGraph.isSignedPseudoTree_iff_exists_circle_deleteEdges_isTree`,
  `SignedGraph.SignedBidirectedGraph.IsSignedPseudoForest`,
  `SignedGraph.SignedBidirectedGraph.treeCompCount`,
  `SignedGraph.SignedBidirectedGraph.halfedgeTreeCompCount`,
  `SignedGraph.SignedBidirectedGraph.loopTreeCompCount`,
  `SignedGraph.SignedBidirectedGraph.pseudoTreeCompCount`,
  `SignedGraph.SignedBidirectedGraph.balancedCompCount`,
  `SignedGraph.SignedBidirectedGraph.card_eq_sub_treeCompCount`,
  `SignedGraph.SignedBidirectedGraph.IsSignedSpanning`,
  `SignedGraph.SignedBidirectedGraph.figureVertexSet`,
  `SignedGraph.SignedBidirectedGraph.IsUnbalancedFigure`,
  `SignedGraph.SignedBidirectedGraph.IsHandcuff`,
  `SignedGraph.SignedBidirectedGraph.IsSignedCircuit`.
- **Bias matroid and invariance**: `SignedGraph.SignedBidirectedGraph.biasMatroid`,
  `SignedGraph.SignedBidirectedGraph.signedMatroid`,
  `SignedGraph.SignedBidirectedGraph.biasMatroid_eq_of_orient`,
  `SignedGraph.SignedBidirectedGraph.biasMatroid_eq_signedMatroid`,
  `SignedGraph.SignedBidirectedGraph.biasMatroid_switchVertices`.

## References

* Eleon Bach, Matthias Beck, Sophie Rehberg, *Acyclotopes and Tocyclotopes*, arXiv:2409.15227
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Finset
open scoped Graph Matrix BigOperators

universe u v

/-! ### 1. Matrix Submatrix and Block-Diagonal Minor GCDs -/

namespace Matrix

section BlockMinorGcd

variable {α β γ δ R : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [Fintype δ] [CommRing R]

/-- Left row reindexing preserves `Matrix.minorGcd`. -/
theorem minorGcd_submatrix_equiv_left [NormalizedGCDMonoid R] (e : α ≃ β) (M : Matrix β γ R) :
    (M.submatrix e id).minorGcd = M.minorGcd := by
  refine dvd_antisymm_of_normalize_eq (normalize_minorGcd _) (normalize_minorGcd _) ?_ ?_
  · rw [dvd_minorGcd_iff]; intro f
    have hdvd := minorGcd_dvd (M.submatrix e id) (e.toEmbedding.trans f)
    have hsub : ((M.submatrix e id).submatrix id (e.toEmbedding.trans f)).submatrix
        e.symm e.symm = M.submatrix id f := by ext b₁ b₂; simp
    rw [← det_submatrix_equiv_self e.symm] at hdvd; rwa [hsub] at hdvd
  · rw [dvd_minorGcd_iff]; intro g
    have hdvd := minorGcd_dvd M (e.symm.toEmbedding.trans g)
    have hsub : (M.submatrix id (e.symm.toEmbedding.trans g)).submatrix e e =
        (M.submatrix e id).submatrix id g := by ext a₁ a₂; simp
    rw [← det_submatrix_equiv_self e] at hdvd; rwa [hsub] at hdvd

/-- Right column reindexing preserves `Matrix.minorGcd`. -/
theorem minorGcd_submatrix_equiv_right [NormalizedGCDMonoid R] (M : Matrix α γ R) (f : δ ≃ γ) :
    (M.submatrix id f).minorGcd = M.minorGcd := by
  refine dvd_antisymm_of_normalize_eq (normalize_minorGcd _) (normalize_minorGcd _) ?_ ?_
  · rw [dvd_minorGcd_iff]; intro g
    have hdvd := minorGcd_dvd (M.submatrix id f) (g.trans f.symm.toEmbedding)
    have hsub : (M.submatrix id f).submatrix id (g.trans f.symm.toEmbedding) =
        M.submatrix id g := by ext a₁ a₂; simp
    rwa [hsub] at hdvd
  · rw [dvd_minorGcd_iff]; intro g
    have hdvd := minorGcd_dvd M (g.trans f.toEmbedding)
    have hsub : M.submatrix id (g.trans f.toEmbedding) =
        (M.submatrix id f).submatrix id g := rfl
    rwa [hsub] at hdvd

/-- Simultaneous row and column reindexing preserves `Matrix.minorGcd`. -/
theorem minorGcd_submatrix_equiv [NormalizedGCDMonoid R] (e : α ≃ β) (f : δ ≃ γ)
    (M : Matrix β γ R) :
    (M.submatrix e f).minorGcd = M.minorGcd := by
  have h : M.submatrix e f = (M.submatrix e id).submatrix id f := rfl
  rw [h, minorGcd_submatrix_equiv_right, minorGcd_submatrix_equiv_left]

/-- A matrix with an empty row index type has `minorGcd` equal to `1`. -/
theorem minorGcd_isEmpty [NormalizedGCDMonoid R] [IsEmpty α] (M : Matrix α γ R) :
    M.minorGcd = 1 := by
  have hdvd : M.minorGcd ∣ (1 : R) := by
    have h := minorGcd_dvd M (Function.Embedding.ofIsEmpty : α ↪ γ)
    rwa [det_isEmpty] at h
  exact (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hdvd)).eq_of_normalized
    (normalize_minorGcd M) normalize_one

private lemma fromBlocks_submatrix_eq_zero_of_card_ne {r₁ r₂ c₁ c₂ : Type*}
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    (B₁ : Matrix r₁ c₁ R) (B₂ : Matrix r₂ c₂ R) (e : r₁ ⊕ r₂ ↪ c₁ ⊕ c₂)
    (hcard : Fintype.card {y : r₁ ⊕ r₂ // (e y).isLeft} ≠ Fintype.card r₁) :
    ((fromBlocks B₁ 0 0 B₂).submatrix id e).det = 0 := by
  classical
  rw [det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hnz : ∀ x : r₁ ⊕ r₂, (fromBlocks B₁ 0 0 B₂) (σ x) (e x) ≠ 0
  · exfalso
    have hL : ∀ a : r₁, (e (σ.symm (.inl a))).isLeft = true := fun a ↦ by
      have ha := hnz (σ.symm (.inl a))
      rw [σ.apply_symm_apply] at ha
      cases he : e (σ.symm (.inl a)) <;> simp_all
    have hR : ∀ b : r₂, ¬ (e (σ.symm (.inr b))).isLeft := fun b ↦ by
      have hb := hnz (σ.symm (.inr b))
      rw [σ.apply_symm_apply] at hb
      cases he : e (σ.symm (.inr b)) <;> simp_all
    let f₁ : r₁ → {y : r₁ ⊕ r₂ // (e y).isLeft} := fun a ↦ ⟨σ.symm (.inl a), hL a⟩
    let f₂ : r₂ → {y : r₁ ⊕ r₂ // ¬ (e y).isLeft} := fun b ↦ ⟨σ.symm (.inr b), hR b⟩
    have hle₁ : Fintype.card r₁ ≤ Fintype.card {y : r₁ ⊕ r₂ // (e y).isLeft} :=
      Fintype.card_le_of_injective f₁ fun _ _ h ↦
        Sum.inl.inj (σ.symm.injective (congrArg Subtype.val h))
    have hle₂ : Fintype.card r₂ ≤ Fintype.card {y : r₁ ⊕ r₂ // ¬ (e y).isLeft} :=
      Fintype.card_le_of_injective f₂ fun _ _ h ↦
        Sum.inr.inj (σ.symm.injective (congrArg Subtype.val h))
    have hcompl := Fintype.card_subtype_compl (fun y : r₁ ⊕ r₂ ↦ (e y).isLeft)
    have hsub := Fintype.card_subtype_le (fun y : r₁ ⊕ r₂ ↦ (e y).isLeft)
    rw [Fintype.card_sum] at hcompl hsub; omega
  · push Not at hnz; obtain ⟨x, hx⟩ := hnz
    have hprod : ∏ i : r₁ ⊕ r₂, ((fromBlocks B₁ 0 0 B₂).submatrix id e) (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) hx
    rw [hprod, mul_zero]

/-- **Two-block multiplicativity of `minorGcd`**: for rectangular matrices `B₁` and `B₂` over a
strong normalized GCD domain `R`, `(fromBlocks B₁ 0 0 B₂).minorGcd = B₁.minorGcd * B₂.minorGcd`. -/
theorem minorGcd_fromBlocks_zero [StrongNormalizedGCDMonoid R] {r₁ r₂ c₁ c₂ : Type*}
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    [Fintype c₁] [Fintype c₂] (B₁ : Matrix r₁ c₁ R) (B₂ : Matrix r₂ c₂ R) :
    (fromBlocks B₁ 0 0 B₂).minorGcd = B₁.minorGcd * B₂.minorGcd := by
  classical
  let M := fromBlocks B₁ 0 0 B₂
  refine dvd_antisymm_of_normalize_eq (normalize_minorGcd M)
      ((normalize_mul B₁.minorGcd B₂.minorGcd).trans
        (by rw [normalize_minorGcd, normalize_minorGcd])) ?_ ?_
  · have hdvd1 : ∀ e₁ : r₁ ↪ c₁, M.minorGcd ∣ (B₁.submatrix id e₁).det * B₂.minorGcd := by
      intro e₁
      have h2 : ∀ e₂ : r₂ ↪ c₂,
          M.minorGcd ∣ (B₁.submatrix id e₁).det * (B₂.submatrix id e₂).det := fun e₂ ↦ by
        let e₁₂ : r₁ ⊕ r₂ ↪ c₁ ⊕ c₂ := ⟨Sum.elim (Sum.inl ∘ e₁) (Sum.inr ∘ e₂), by
          rintro (a | b) (c | d) h <;> simp_all⟩
        have h := minorGcd_dvd M e₁₂
        have hsub : M.submatrix id e₁₂ =
            fromBlocks (B₁.submatrix id e₁) 0 0 (B₂.submatrix id e₂) := by
          ext (a | b) (c | d) <;> rfl
        rwa [hsub, det_fromBlocks_zero₁₂] at h
      have hgcd : M.minorGcd ∣
          Finset.univ.gcd (fun e₂ : r₂ ↪ c₂ ↦
            (B₁.submatrix id e₁).det * (B₂.submatrix id e₂).det) :=
        Finset.dvd_gcd fun e₂ _ ↦ h2 e₂
      rw [minorGcd_def B₂]
      exact hgcd.trans (Finset.gcd_mul_left' Finset.univ
        (fun e₂ : r₂ ↪ c₂ ↦ (B₂.submatrix id e₂).det) (B₁.submatrix id e₁).det).dvd
    have hgcd1 : M.minorGcd ∣
        Finset.univ.gcd (fun e₁ : r₁ ↪ c₁ ↦ (B₁.submatrix id e₁).det * B₂.minorGcd) :=
      Finset.dvd_gcd fun e₁ _ ↦ hdvd1 e₁
    rw [minorGcd_def B₁]
    exact hgcd1.trans (Finset.gcd_mul_right' Finset.univ
      (fun e₁ : r₁ ↪ c₁ ↦ (B₁.submatrix id e₁).det) B₂.minorGcd).dvd
  · rw [dvd_minorGcd_iff]; intro e
    by_cases hcard : Fintype.card {y : r₁ ⊕ r₂ // (e y).isLeft} = Fintype.card r₁
    · have hcard₂ : Fintype.card {y : r₁ ⊕ r₂ // ¬ (e y).isLeft} = Fintype.card r₂ := by
        have hcompl := Fintype.card_subtype_compl (fun y : r₁ ⊕ r₂ ↦ (e y).isLeft)
        have hsub := Fintype.card_subtype_le (fun y : r₁ ⊕ r₂ ↦ (e y).isLeft)
        rw [Fintype.card_sum] at hcompl hsub; omega
      let φ₁ : r₁ ≃ {y : r₁ ⊕ r₂ // (e y).isLeft} := Fintype.equivOfCardEq hcard.symm
      let φ₂ : r₂ ≃ {y : r₁ ⊕ r₂ // ¬ (e y).isLeft} := Fintype.equivOfCardEq hcard₂.symm
      let σ : Equiv.Perm (r₁ ⊕ r₂) :=
        (Equiv.sumCongr φ₁ φ₂).trans (Equiv.sumCompl (fun y : r₁ ⊕ r₂ ↦ (e y).isLeft))
      have hexL : ∀ a : r₁, ∃ c : c₁, e (σ (.inl a)) = .inl c := fun a ↦ by
        have ha : (e (φ₁ a).val).isLeft = true := (φ₁ a).property
        have hσ : σ (.inl a) = (φ₁ a).val := rfl
        cases he : e (σ (.inl a))
        · exact ⟨_, rfl⟩
        · rw [← hσ, he] at ha; simp at ha
      have hexR : ∀ b : r₂, ∃ d : c₂, e (σ (.inr b)) = .inr d := fun b ↦ by
        have hb : ¬ (e (φ₂ b).val).isLeft = true := (φ₂ b).property
        have hσ : σ (.inr b) = (φ₂ b).val := rfl
        cases he : e (σ (.inr b))
        · rw [← hσ, he] at hb; simp at hb
        · exact ⟨_, rfl⟩
      choose getL hgetL using hexL; choose getR hgetR using hexR
      let e₁ : r₁ ↪ c₁ := ⟨getL, fun a₁ a₂ h ↦
        Sum.inl.inj (σ.injective (e.injective (by rw [hgetL, hgetL, h])))⟩
      let e₂ : r₂ ↪ c₂ := ⟨getR, fun b₁ b₂ h ↦
        Sum.inr.inj (σ.injective (e.injective (by rw [hgetR, hgetR, h])))⟩
      have hsub : (M.submatrix id e).submatrix id σ =
          fromBlocks (B₁.submatrix id e₁) 0 0 (B₂.submatrix id e₂) := by
        ext (a | b) (c | d) <;>
          simp [M, submatrix_apply, hgetL, hgetR] <;> rfl
      have hperm := det_permute' σ (M.submatrix id e)
      rw [hsub, det_fromBlocks_zero₁₂] at hperm
      have hdet : (M.submatrix id e).det =
          (σ.sign : R) * ((B₁.submatrix id e₁).det * (B₂.submatrix id e₂).det) := by
        calc (M.submatrix id e).det
            = ((σ.sign : R) * (σ.sign : R)) * (M.submatrix id e).det := by
              rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
                Int.cast_one, one_mul]
          _ = (σ.sign : R) * ((σ.sign : R) * (M.submatrix id e).det) := by ring
          _ = _ := by rw [← hperm]
      rw [hdet]
      exact (mul_dvd_mul (minorGcd_dvd B₁ e₁) (minorGcd_dvd B₂ e₂)).mul_left _
    · rw [fromBlocks_submatrix_eq_zero_of_card_ne B₁ B₂ e hcard]; exact dvd_zero _

/-- Two-block multiplicativity of `minorGcd.natAbs` over `ℤ`. -/
theorem natAbs_minorGcd_fromBlocks_zero {r₁ r₂ c₁ c₂ : Type*}
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    [Fintype c₁] [Fintype c₂] (B₁ : Matrix r₁ c₁ ℤ) (B₂ : Matrix r₂ c₂ ℤ) :
    (fromBlocks B₁ 0 0 B₂).minorGcd.natAbs = B₁.minorGcd.natAbs * B₂.minorGcd.natAbs := by
  rw [minorGcd_fromBlocks_zero, Int.natAbs_mul]

/-- **Indexed block-diagonal multiplicativity of `minorGcd`**: if `M` vanishes between distinct
blocks of a `Sigma`-partition `(Σ i, α i) × (Σ i, β i)`, then `M.minorGcd` equals the product of
the diagonal block `minorGcd`s. -/
theorem minorGcd_sigma_block [StrongNormalizedGCDMonoid R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)]
    (M : Matrix (Σ i, α i) (Σ i, β i) R)
    (hblock : ∀ ⦃i j : ι⦄ (a : α i) (b : β j), i ≠ j → M ⟨i, a⟩ ⟨j, b⟩ = 0) :
    M.minorGcd = ∏ i : ι, (M.submatrix (fun a ↦ ⟨i, a⟩) (fun b ↦ ⟨i, b⟩)).minorGcd := by
  classical
  let subM : ∀ s : Finset ι, Matrix (Σ i : ↥s, α i.val) (Σ i : ↥s, β i.val) R :=
    fun s ↦ M.submatrix (fun p ↦ ⟨p.1.val, p.2⟩) (fun q ↦ ⟨q.1.val, q.2⟩)
  have hrec : ∀ s : Finset ι, (subM s).minorGcd =
      ∏ i ∈ s, (M.submatrix (fun a ↦ ⟨i, a⟩) (fun b ↦ ⟨i, b⟩)).minorGcd := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      have : IsEmpty (Σ i : ↥(∅ : Finset ι), α i.val) :=
          ⟨fun p ↦ Finset.notMem_empty p.1.val p.1.property⟩
      exact minorGcd_isEmpty (subM ∅)
    | @insert i s his ih =>
      rw [Finset.prod_insert his, ← ih]
      let eR : α i ⊕ (Σ j : ↥s, α j.val) ≃ (Σ j : ↥(insert i s), α j.val) :=
        { toFun := Sum.elim (fun a ↦ ⟨⟨i, Finset.mem_insert_self i s⟩, a⟩)
            (fun p ↦ ⟨⟨p.1.val, Finset.mem_insert_of_mem p.1.property⟩, p.2⟩)
          invFun := fun p ↦ if h : p.1.val = i then Sum.inl (h ▸ p.2)
            else Sum.inr ⟨⟨p.1.val, (Finset.mem_insert.mp p.1.property).resolve_left h⟩, p.2⟩
          left_inv := fun x ↦ by
            cases x with
            | inl a => simp
            | inr p => simp [show p.1.val ≠ i from fun h ↦ his (h ▸ p.1.property)]
          right_inv := fun p ↦ by
            by_cases h : p.1.val = i
            · rcases p with ⟨⟨j, hj⟩, x⟩; dsimp only at h; subst h; simp
            · simp [h] }
      let eC : β i ⊕ (Σ j : ↥s, β j.val) ≃ (Σ j : ↥(insert i s), β j.val) :=
        { toFun := Sum.elim (fun b ↦ ⟨⟨i, Finset.mem_insert_self i s⟩, b⟩)
            (fun q ↦ ⟨⟨q.1.val, Finset.mem_insert_of_mem q.1.property⟩, q.2⟩)
          invFun := fun q ↦ if h : q.1.val = i then Sum.inl (h ▸ q.2)
            else Sum.inr ⟨⟨q.1.val, (Finset.mem_insert.mp q.1.property).resolve_left h⟩, q.2⟩
          left_inv := fun x ↦ by
            cases x with
            | inl b => simp
            | inr q => simp [show q.1.val ≠ i from fun h ↦ his (h ▸ q.1.property)]
          right_inv := fun q ↦ by
            by_cases h : q.1.val = i
            · rcases q with ⟨⟨j, hj⟩, y⟩; dsimp only at h; subst h; simp
            · simp [h] }
      have hfrom : (subM (insert i s)).submatrix eR eC =
          fromBlocks (M.submatrix (fun a ↦ ⟨i, a⟩) (fun b ↦ ⟨i, b⟩)) 0 0 (subM s) := by
        ext (a | p) (b | q)
        · rfl
        · exact hblock a q.2 fun h ↦ his (h ▸ q.1.property)
        · exact hblock p.2 b fun h ↦ his (h ▸ p.1.property)
        · rfl
      rw [← minorGcd_submatrix_equiv eR eC (subM (insert i s)), hfrom, minorGcd_fromBlocks_zero]
  let eU₁ : (Σ i : ↥(Finset.univ : Finset ι), α i.val) ≃ Σ i : ι, α i :=
    ⟨fun p ↦ ⟨p.1.val, p.2⟩, fun p ↦ ⟨⟨p.1, Finset.mem_univ p.1⟩, p.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let eU₂ : (Σ i : ↥(Finset.univ : Finset ι), β i.val) ≃ Σ i : ι, β i :=
    ⟨fun q ↦ ⟨q.1.val, q.2⟩, fun q ↦ ⟨⟨q.1, Finset.mem_univ q.1⟩, q.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hU : subM Finset.univ = M.submatrix eU₁ eU₂ := rfl
  rw [← hrec Finset.univ, hU, minorGcd_submatrix_equiv]

/-- Over `ℤ`, indexed block-diagonal multiplicativity of `minorGcd.natAbs`. -/
theorem natAbs_minorGcd_sigma_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)]
    (M : Matrix (Σ i, α i) (Σ i, β i) ℤ)
    (hblock : ∀ ⦃i j : ι⦄ (a : α i) (b : β j), i ≠ j → M ⟨i, a⟩ ⟨j, b⟩ = 0) :
    M.minorGcd.natAbs =
      ∏ i : ι, (M.submatrix (fun a ↦ ⟨i, a⟩) (fun b ↦ ⟨i, b⟩)).minorGcd.natAbs := by
  rw [minorGcd_sigma_block M hblock, Int.natAbs_prod]

end BlockMinorGcd

end Matrix

/-! ### 2. Balance and the Switching–Balance Theorem -/

namespace SignedGraph

namespace SignedBidirectedGraph

section BalanceAndSwitching

variable {V E : Type*}

/-- `Γ.HasHalfedge` holds if `Γ` contains at least one halfedge. -/
def HasHalfedge (Γ : SignedBidirectedGraph V E) : Prop :=
  ∃ e : E, (Γ.edge e).isHalfedge = true

/-- Definitional unfolding of `SignedBidirectedGraph.HasHalfedge`. -/
theorem hasHalfedge_def (Γ : SignedBidirectedGraph V E) :
    Γ.HasHalfedge ↔ ∃ e : E, (Γ.edge e).isHalfedge = true := Iff.rfl

/-- `Γ.HasNegLoop` holds if `Γ` contains at least one negative loop. -/
def HasNegLoop (Γ : SignedBidirectedGraph V E) : Prop :=
  ∃ e : E, (Γ.edge e).isNegLoop = true

/-- Definitional unfolding of `SignedBidirectedGraph.HasNegLoop`. -/
theorem hasNegLoop_def (Γ : SignedBidirectedGraph V E) :
    Γ.HasNegLoop ↔ ∃ e : E, (Γ.edge e).isNegLoop = true := Iff.rfl

/-- `Γ.IsBalancedCircle C` holds when `C` is a circle of `Γ.toLinkGraph` containing an even
number of negative links. -/
def IsBalancedCircle (Γ : SignedBidirectedGraph V E) (C : Set E) : Prop :=
  Γ.toLinkGraph.IsCircle C ∧ Even {e ∈ C | (Γ.edge e).isNegLink = true}.ncard

/-- Definitional unfolding of `SignedBidirectedGraph.IsBalancedCircle`. -/
theorem isBalancedCircle_def (Γ : SignedBidirectedGraph V E) (C : Set E) :
    Γ.IsBalancedCircle C ↔
      Γ.toLinkGraph.IsCircle C ∧ Even {e ∈ C | (Γ.edge e).isNegLink = true}.ncard := Iff.rfl

/-- `Γ.IsUnbalancedCircle C` holds when `C` is a circle of `Γ.toLinkGraph` containing an odd
number of negative links. -/
def IsUnbalancedCircle (Γ : SignedBidirectedGraph V E) (C : Set E) : Prop :=
  Γ.toLinkGraph.IsCircle C ∧ Odd {e ∈ C | (Γ.edge e).isNegLink = true}.ncard

/-- Definitional unfolding of `SignedBidirectedGraph.IsUnbalancedCircle`. -/
theorem isUnbalancedCircle_def (Γ : SignedBidirectedGraph V E) (C : Set E) :
    Γ.IsUnbalancedCircle C ↔
      Γ.toLinkGraph.IsCircle C ∧ Odd {e ∈ C | (Γ.edge e).isNegLink = true}.ncard := Iff.rfl

/-- A circle is unbalanced if and only if it is a circle of `Γ.toLinkGraph` that is not balanced. -/
theorem isUnbalancedCircle_iff_not_isBalancedCircle (Γ : SignedBidirectedGraph V E) (C : Set E) :
    Γ.IsUnbalancedCircle C ↔ Γ.toLinkGraph.IsCircle C ∧ ¬ Γ.IsBalancedCircle C := by
  rw [isUnbalancedCircle_def, isBalancedCircle_def, ← Nat.not_even_iff_odd]
  exact ⟨fun ⟨hC, ho⟩ ↦ ⟨hC, fun ⟨_, he⟩ ↦ ho he⟩, fun ⟨hC, h⟩ ↦ ⟨hC, fun he ↦ h ⟨hC, he⟩⟩⟩

/-- `Γ.IsBalanced` holds when `Γ` has no halfedges, no negative loops, and every circle of
`Γ.toLinkGraph` is balanced. -/
def IsBalanced (Γ : SignedBidirectedGraph V E) : Prop :=
  ¬ Γ.HasHalfedge ∧ ¬ Γ.HasNegLoop ∧ ∀ C : Set E, Γ.toLinkGraph.IsCircle C → Γ.IsBalancedCircle C

/-- Definitional unfolding of `SignedBidirectedGraph.IsBalanced`. -/
theorem isBalanced_def (Γ : SignedBidirectedGraph V E) :
    Γ.IsBalanced ↔
      ¬ Γ.HasHalfedge ∧ ¬ Γ.HasNegLoop ∧
        ∀ C : Set E, Γ.toLinkGraph.IsCircle C → Γ.IsBalancedCircle C := Iff.rfl

/-- An edge subset `F : Set E` is balanced in `Γ` if the edge restriction `Γ.restrictEdges F` is
balanced. -/
def isBalancedEdgeSet (Γ : SignedBidirectedGraph V E) (F : Set E) : Prop :=
  (Γ.restrictEdges F).IsBalanced

/-- Definitional unfolding of `SignedBidirectedGraph.isBalancedEdgeSet`. -/
theorem isBalancedEdgeSet_def (Γ : SignedBidirectedGraph V E) (F : Set E) :
    Γ.isBalancedEdgeSet F ↔ (Γ.restrictEdges F).IsBalanced := Iff.rfl

private lemma switchVertices_edge_spec (Γ : SignedBidirectedGraph V E) (S : Set V) (e : E) :
    ((Γ.switchVertices S).edge e).isHalfedge = (Γ.edge e).isHalfedge ∧
      ((Γ.switchVertices S).edge e).isNegLoop = (Γ.edge e).isNegLoop ∧
      ((Γ.switchVertices S).edge e).isLink = (Γ.edge e).isLink ∧
      (∀ u v, Γ.edge e = .posLink u v →
        (((Γ.switchVertices S).edge e).isNegLink = true ↔ (u ∈ S ↔ v ∉ S))) ∧
      (∀ u v, Γ.edge e = .negLink u v →
        (((Γ.switchVertices S).edge e).isNegLink = true ↔ ¬ (u ∈ S ↔ v ∉ S))) := by
  classical
  have hsw_eq : (Γ.switchVertices S).edge e =
      match Γ.edge e with
      | .posLink u v =>
        @ite (SignedEdgeSpec V) (u ∈ S ↔ v ∉ S) (Classical.propDecidable _)
          (.negLink u v) (.posLink u v)
      | .negLink u v =>
        @ite (SignedEdgeSpec V) (u ∈ S ↔ v ∉ S) (Classical.propDecidable _)
          (.posLink u v) (.negLink u v)
      | .negLoop v => .negLoop v
      | .halfedge v => .halfedge v := rfl
  cases he : Γ.edge e with
  | posLink u v =>
    rw [hsw_eq, he]; dsimp only
    refine ⟨?_, ?_, ?_, fun u' v' h ↦ ?_, (fun _ _ h ↦ by cases h)⟩
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · cases h; split_ifs with hs
      · exact ⟨fun _ ↦ hs, fun _ ↦ rfl⟩
      · exact ⟨fun h' ↦ (by cases h'), fun h' ↦ absurd h' hs⟩
  | negLink u v =>
    rw [hsw_eq, he]; dsimp only
    refine ⟨?_, ?_, ?_, (fun _ _ h ↦ by cases h), fun u' v' h ↦ ?_⟩
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · cases h; split_ifs with hs
      · exact ⟨fun h' ↦ (by cases h'), fun h' ↦ absurd hs h'⟩
      · exact ⟨fun _ ↦ hs, fun _ ↦ rfl⟩
  | negLoop v | halfedge v =>
    rw [hsw_eq, he]
    exact ⟨rfl, rfl, rfl, (fun _ _ h ↦ by cases h), (fun _ _ h ↦ by cases h)⟩

/-- Vertex switching preserves `HasHalfedge`. -/
@[simp] theorem hasHalfedge_switchVertices (Γ : SignedBidirectedGraph V E) (S : Set V) :
    (Γ.switchVertices S).HasHalfedge ↔ Γ.HasHalfedge := by
  simp only [hasHalfedge_def, (switchVertices_edge_spec Γ S _).1]

/-- Vertex switching preserves `HasNegLoop`. -/
@[simp] theorem hasNegLoop_switchVertices (Γ : SignedBidirectedGraph V E) (S : Set V) :
    (Γ.switchVertices S).HasNegLoop ↔ Γ.HasNegLoop := by
  simp only [hasNegLoop_def, (switchVertices_edge_spec Γ S _).2.1]

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_ite_of_iff {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) :
    (if b = true then (1 : ZMod 2) else 0) = if P then 1 else 0 := by
  cases b <;> by_cases hP : P <;> simp_all

private lemma zmod_ite_iff_not (P Q : Prop) [Decidable P] [Decidable Q] :
    (if (P ↔ ¬ Q) then (1 : ZMod 2) else 0) =
      (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, ↓reduceIte,
    not_true_eq_false, not_false_eq_true, iff_true, iff_false] <;> decide

private lemma zmod_ite_not_iff_not (P Q : Prop) [Decidable P] [Decidable Q] :
    (if ¬ (P ↔ ¬ Q) then (1 : ZMod 2) else 0) =
      1 + ((if P then 1 else 0) + (if Q then 1 else 0)) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, ↓reduceIte,
    not_true_eq_false, not_false_eq_true, iff_true, iff_false] <;> decide

private lemma walk_negLink_zmod_switch (Γ : SignedBidirectedGraph V E) (S : Set V) :
    ∀ {u v : V} (p : Γ.toLinkGraph.Walk u v),
      (p.edges.map fun e ↦
          if ((Γ.switchVertices S).edge e).isNegLink then (1 : ZMod 2) else 0).sum =
        (p.edges.map fun e ↦ if (Γ.edge e).isNegLink then (1 : ZMod 2) else 0).sum +
          ((@ite (ZMod 2) (u ∈ S) (Classical.propDecidable _) 1 0) +
            (@ite (ZMod 2) (v ∈ S) (Classical.propDecidable _) 1 0)) := by
  classical
  intro u v p
  induction p with
  | nil =>
    simp only [Graph.Walk.edges_nil, List.map_nil, List.sum_nil, zero_add]
    split_ifs <;> decide
  | @cons a b c e hab p ih =>
    simp only [Graph.Walk.edges_cons, List.map_cons, List.sum_cons, ih]
    have hsw : (if ((Γ.switchVertices S).edge e).isNegLink = true then (1 : ZMod 2) else 0) =
        (if (Γ.edge e).isNegLink = true then (1 : ZMod 2) else 0) +
          ((if a ∈ S then (1 : ZMod 2) else 0) + (if b ∈ S then (1 : ZMod 2) else 0)) := by
      have hspec := switchVertices_edge_spec Γ S e
      rw [toLinkGraph_isLink] at hab
      rcases hab with (h0 | h0) | (h0 | h0)
      · have hn : (Γ.edge e).isNegLink = false := by rw [h0]; rfl
        rw [zmod_ite_of_iff (hspec.2.2.2.1 a b h0)]
        simp only [hn, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact zmod_ite_iff_not (a ∈ S) (b ∈ S)
      · have hn : (Γ.edge e).isNegLink = false := by rw [h0]; rfl
        rw [zmod_ite_of_iff (hspec.2.2.2.1 b a h0)]
        simp only [hn, Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [zmod_ite_iff_not (b ∈ S) (a ∈ S), add_comm]
      · have hn : (Γ.edge e).isNegLink = true := by rw [h0]; rfl
        rw [zmod_ite_of_iff (hspec.2.2.2.2 a b h0)]
        simp only [hn, ↓reduceIte]
        exact zmod_ite_not_iff_not (a ∈ S) (b ∈ S)
      · have hn : (Γ.edge e).isNegLink = true := by rw [h0]; rfl
        rw [zmod_ite_of_iff (hspec.2.2.2.2 b a h0)]
        simp only [hn, ↓reduceIte]
        rw [zmod_ite_not_iff_not (b ∈ S) (a ∈ S), add_comm (if b ∈ S then _ else _)]
    have hbc : (if b ∈ S then (1 : ZMod 2) else 0) +
        (if b ∈ S then (1 : ZMod 2) else 0) = 0 := by
      by_cases hb : b ∈ S <;> simp only [hb, ↓reduceIte] <;> decide
    calc (if ((Γ.switchVertices S).edge e).isNegLink then (1 : ZMod 2) else 0) +
          ((p.edges.map fun f ↦ if (Γ.edge f).isNegLink then (1 : ZMod 2) else 0).sum +
            ((if b ∈ S then (1 : ZMod 2) else 0) + (if c ∈ S then (1 : ZMod 2) else 0)))
        = (if (Γ.edge e).isNegLink then (1 : ZMod 2) else 0) +
            (p.edges.map fun f ↦ if (Γ.edge f).isNegLink then (1 : ZMod 2) else 0).sum +
            ((if a ∈ S then (1 : ZMod 2) else 0) +
              ((if b ∈ S then (1 : ZMod 2) else 0) + (if b ∈ S then (1 : ZMod 2) else 0)) +
              (if c ∈ S then (1 : ZMod 2) else 0)) := by rw [hsw]; ring
      _ = _ := by rw [hbc, add_zero]

private lemma zmod_sum_eq_ncard_filter {α : Type*} (L : List α) (hnd : L.Nodup)
    (P : α → Prop) [DecidablePred P] :
    (L.map fun a ↦ if P a then (1 : ZMod 2) else 0).sum =
      ({a ∈ ({x | x ∈ L} : Set α) | P a}.ncard : ZMod 2) := by
  classical
  have hS : {a ∈ ({x | x ∈ L} : Set α) | P a} = (L.toFinset.filter P : Set α) := by
    ext a; simp
  rw [hS, Set.ncard_coe_finset]
  clear hS
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have hcard : ((a :: rest).toFinset.filter P).card =
        (if P a then 1 else 0) + (rest.toFinset.filter P).card := by
      by_cases hP : P a
      · simp [List.toFinset_cons, Finset.filter_insert, hP, hnd.1, add_comm]
      · simp [List.toFinset_cons, Finset.filter_insert, hP]
    rw [List.map_cons, List.sum_cons, ih hnd.2, hcard, Nat.cast_add]
    by_cases hP : P a <;> simp [hP]

/-- Vertex switching preserves balancedness of every circle. -/
@[simp] theorem isBalancedCircle_switchVertices (Γ : SignedBidirectedGraph V E) (S : Set V)
    (C : Set E) : (Γ.switchVertices S).IsBalancedCircle C ↔ Γ.IsBalancedCircle C := by
  classical
  have hev : ∀ C : Set E, Γ.toLinkGraph.IsCircle C →
      (Even {e ∈ C | ((Γ.switchVertices S).edge e).isNegLink = true}.ncard ↔
        Even {e ∈ C | (Γ.edge e).isNegLink = true}.ncard) := fun C hC ↦ by
    obtain ⟨u, _, p, hp, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
    have hnd := (Graph.Walk.isTrail_def p).mp hp.isTrail
    have hwalk := walk_negLink_zmod_switch Γ S p
    have hu : (if u ∈ S then (1 : ZMod 2) else 0) +
        (if u ∈ S then (1 : ZMod 2) else 0) = 0 := by
      by_cases hu : u ∈ S <;> simp only [hu, ↓reduceIte] <;> decide
    rw [hu, add_zero] at hwalk
    have h1 := zmod_sum_eq_ncard_filter p.edges hnd
      (fun e ↦ ((Γ.switchVertices S).edge e).isNegLink = true)
    have h2 := zmod_sum_eq_ncard_filter p.edges hnd (fun e ↦ (Γ.edge e).isNegLink = true)
    have h1' : ({e ∈ {e | e ∈ p.edges} | ((Γ.switchVertices S).edge e).isNegLink = true}.ncard :
        ZMod 2) = ({e ∈ {e | e ∈ p.edges} | (Γ.edge e).isNegLink = true}.ncard : ZMod 2) := by
      simpa [h1, h2] using hwalk
    simp only [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, h1']
  simp only [isBalancedCircle_def, toLinkGraph_switchVertices]
  exact ⟨fun ⟨hC, he⟩ ↦ ⟨hC, (hev C hC).mp he⟩, fun ⟨hC, he⟩ ↦ ⟨hC, (hev C hC).mpr he⟩⟩

/-- Vertex switching preserves balance of `Γ`. -/
@[simp] theorem isBalanced_switchVertices (Γ : SignedBidirectedGraph V E) (S : Set V) :
    (Γ.switchVertices S).IsBalanced ↔ Γ.IsBalanced := by
  simp only [isBalanced_def, hasHalfedge_switchVertices, hasNegLoop_switchVertices,
    toLinkGraph_switchVertices, isBalancedCircle_switchVertices]

private lemma isCycle_of_nodup_tail_of_three_le {G : Graph V E} {u : V}
    (p : G.Walk u u) (h3 : 3 ≤ p.length) (hnodup : p.support.tail.Nodup) : p.IsCycle := by
  rcases p with _ | ⟨e₁, h₁, q₁⟩
  · simp at h3
  · have hq1_path : q₁.IsPath := by
      rw [Graph.Walk.isPath_def]; simpa only [Graph.Walk.support_cons, List.tail_cons] using hnodup
    rw [Graph.Walk.cons_isCycle_iff]; refine ⟨hq1_path, ?_⟩
    intro he₁
    obtain ⟨a, b, hab, r₁, r₂, hq1_eq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he₁
    have hq1_len : 2 ≤ q₁.length := by simp only [Graph.Walk.length_cons] at h3; omega
    have hq1_nodup : (r₁.append (.cons e₁ hab r₂)).support.Nodup :=
      hq1_eq ▸ hq1_path.support_nodup
    rw [Graph.Walk.support_append, Graph.Walk.support_cons, List.tail_cons,
      List.nodup_append] at hq1_nodup
    have ha_ne_u : a ≠ u := fun hau ↦
      hq1_nodup.2.2 a r₁.end_mem_support u r₂.end_mem_support hau
    rcases h₁.eq_and_eq_or_eq_and_eq hab with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact ha_ne_u rfl
    · have hr1_path : r₁.IsPath := (Graph.Walk.isPath_def r₁).mpr hq1_nodup.1
      have hr2_path : r₂.IsPath := (Graph.Walk.isPath_def r₂).mpr hq1_nodup.2.1
      have hr1_len0 : r₁.length = 0 :=
        Graph.Walk.length_eq_zero_iff.mpr (Graph.Walk.isPath_iff_nil.mp hr1_path)
      have hr2_len0 : r₂.length = 0 :=
        Graph.Walk.length_eq_zero_iff.mpr (Graph.Walk.isPath_iff_nil.mp hr2_path)
      have hlen_eq := congrArg Graph.Walk.length hq1_eq
      simp only [Graph.Walk.length_append, Graph.Walk.length_cons] at hlen_eq
      omega

private lemma odd_ncard_of_cycle_zmod_sum_eq_one (Γ : SignedBidirectedGraph V E) {u : V}
    (p : Γ.toLinkGraph.Walk u u) (hp : p.IsCycle)
    (hsum : (p.edges.map fun e ↦ if (Γ.edge e).isNegLink then (1 : ZMod 2) else 0).sum = 1) :
    Odd {e ∈ {e | e ∈ p.edges} | (Γ.edge e).isNegLink = true}.ncard := by
  classical
  have hz := zmod_sum_eq_ncard_filter p.edges ((Graph.Walk.isTrail_def p).mp hp.isTrail)
    (fun e ↦ (Γ.edge e).isNegLink = true)
  have hz' : ({e ∈ {e | e ∈ p.edges} | (Γ.edge e).isNegLink = true}.ncard : ZMod 2) = 1 := by
    simpa [hsum] using hz.symm
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, hz']
  decide

private lemma exists_isCircle_unbalanced_of_walk_odd (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] :
    ∀ n : ℕ, ∀ {u : V} (p : Γ.toLinkGraph.Walk u u), p.length = n →
      (p.edges.map fun e ↦ if (Γ.edge e).isNegLink then (1 : ZMod 2) else 0).sum = 1 →
      ∃ C : Set E, Γ.IsUnbalancedCircle C ∧ C ⊆ {e | e ∈ p.edges} := by
  classical
  have : Γ.toLinkGraph.Loopless := Γ.toLinkGraph_loopless
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u p hlen hsum
    have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [(Graph.Walk.length_eq_zero_iff.mp h0).eq_nil] at hsum; simp at hsum
    by_cases hnodup : p.support.tail.Nodup
    · by_cases h2 : p.length = 2
      · rcases p with _ | ⟨e₁, h₁, _ | ⟨e₂, h₂, _ | ⟨e₃, h₃, q⟩⟩⟩
        · simp at h2
        · simp at h2
        · by_cases he12 : e₁ = e₂
          · subst he12
            simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
            have h0 : (if (Γ.edge e₁).isNegLink then (1 : ZMod 2) else 0) +
                (if (Γ.edge e₁).isNegLink then (1 : ZMod 2) else 0) = 0 := by
              cases (Γ.edge e₁).isNegLink <;> decide
            rw [h0] at hsum; cases hsum
          · have hcyc : (Graph.Walk.cons e₁ h₁ (Graph.Walk.cons e₂ h₂ .nil)).IsCycle := by
              rw [Graph.Walk.cons_isCycle_iff]
              exact ⟨by rw [Graph.Walk.isPath_def]; simpa using hnodup, by simp [he12]⟩
            exact ⟨_, ⟨Graph.isCircle_iff_exists_isCycle.mpr ⟨u, Set.mem_univ u, _, hcyc, rfl⟩,
              odd_ncard_of_cycle_zmod_sum_eq_one Γ _ hcyc hsum⟩, Subset.rfl⟩
        · simp at h2
      · have hne1 : p.length ≠ 1 := fun h1 ↦ by
          rcases p with _ | ⟨e₁, h₁, _ | _⟩
          · simp at h1
          · exact Γ.toLinkGraph.not_isLoopAt e₁ u (Graph.isLink_self_iff.mp h₁)
          · simp at h1
        have hcyc := isCycle_of_nodup_tail_of_three_le p (by omega) hnodup
        exact ⟨_, ⟨Graph.isCircle_iff_exists_isCycle.mpr ⟨u, Set.mem_univ u, p, hcyc, rfl⟩,
          odd_ncard_of_cycle_zmod_sum_eq_one Γ p hcyc hsum⟩, Subset.rfl⟩
    · rcases p with _ | ⟨e₁, h₁, q⟩
      · simp at hpos
      have hqnot' : ¬ q.support.Nodup := by simpa using hnodup
      have hsplit : ∃ w, ∃ (q₁ : Γ.toLinkGraph.Walk _ w) (q₂ : Γ.toLinkGraph.Walk w w)
          (q₃ : Γ.toLinkGraph.Walk w u), 0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
        clear hlen hsum hpos hnodup e₁ h₁
        induction q with
        | nil => simp at hqnot'
        | @cons x y z e he r ihr =>
          rw [Graph.Walk.support_cons, List.nodup_cons] at hqnot'
          by_cases hxr : x ∈ r.support
          · refine ⟨x, .nil, .cons e he (r.takeUntil x hxr), r.dropUntil x hxr, by simp, ?_⟩
            simp [r.takeUntil_append_dropUntil hxr]
          · obtain ⟨w, r₁, r₂, r₃, hr₂, rfl⟩ := ihr fun hr ↦ hqnot' ⟨hxr, hr⟩
            exact ⟨w, .cons e he r₁, r₂, r₃, hr₂, by simp⟩
      obtain ⟨w, q₁, q₂, q₃, hq₂pos, rfl⟩ := hsplit
      let p' : Γ.toLinkGraph.Walk u u := Graph.Walk.cons e₁ h₁ (q₁.append q₃)
      have hsum_len : p'.length + q₂.length = n := by
        subst hlen; simp [p', Graph.Walk.length_cons, Graph.Walk.length_append]; omega
      have hlt₁ : p'.length < n := by omega
      have hp'pos : 0 < p'.length := by simp [p']
      have hlt₂ : q₂.length < n := by omega
      let f : E → ZMod 2 := fun e ↦ if (Γ.edge e).isNegLink then 1 else 0
      have hsum_add : (p'.edges.map f).sum + (q₂.edges.map f).sum = 1 := by
        rw [← hsum]; simp only [p', Graph.Walk.edges_cons, Graph.Walk.edges_append,
          List.map_cons, List.map_append, List.sum_cons, List.sum_append]; ring
      have hcases : (p'.edges.map f).sum = 1 ∨ (q₂.edges.map f).sum = 1 := by
        rcases zmod_two_cases (p'.edges.map f).sum with hp0 | hp1 <;>
          rcases zmod_two_cases (q₂.edges.map f).sum with hq0 | hq1 <;> simp_all
      rcases hcases with hp'1 | hq₂1
      · obtain ⟨C, hC, hCsub⟩ := ih p'.length hlt₁ p' rfl hp'1
        refine ⟨C, hC, fun e he ↦ ?_⟩
        have hep' := hCsub he
        simp only [p', Graph.Walk.edges_cons, Graph.Walk.edges_append, List.mem_cons,
          List.mem_append, Set.mem_ofPred_eq] at hep' ⊢
        tauto
      · obtain ⟨C, hC, hCsub⟩ := ih q₂.length hlt₂ q₂ rfl hq₂1
        refine ⟨C, hC, fun e he ↦ ?_⟩
        have heq₂ := hCsub he
        simp only [Graph.Walk.edges_cons, Graph.Walk.edges_append, List.mem_cons,
          List.mem_append, Set.mem_ofPred_eq] at heq₂ ⊢
        tauto

/-- **Harary–Zaslavsky Switching–Balance Theorem (Non-Negative Link Form)**: a loopless-links
signed bidirected graph `Γ` (without finiteness or connectedness assumptions) is balanced if and
only if it has no halfedges, no negative loops, and admits a vertex subset `S : Set V` whose vertex
switching has no negative links. -/
theorem isBalanced_iff_exists_switchVertices_not_isNegLink (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] :
    Γ.IsBalanced ↔
      ¬ Γ.HasHalfedge ∧ ¬ Γ.HasNegLoop ∧
        ∃ S : Set V, ∀ e : E, ((Γ.switchVertices S).edge e).isNegLink = false := by
  classical
  constructor
  · rintro ⟨hnoH, hnoL, hbalC⟩
    refine ⟨hnoH, hnoL, ?_⟩
    let w : E → ZMod 2 := fun e ↦ if (Γ.edge e).isNegLink then 1 else 0
    have hclosed : ∀ ⦃u : V⦄ (p : Γ.toLinkGraph.Walk u u), (p.edges.map w).sum = 0 := by
      intro u p; by_contra hnz
      have h1 : (p.edges.map w).sum = 1 :=
        (zmod_two_cases _).resolve_left hnz
      obtain ⟨C, hCu, -⟩ := exists_isCircle_unbalanced_of_walk_odd Γ p.length p rfl h1
      exact ((isUnbalancedCircle_iff_not_isBalancedCircle Γ C).mp hCu).2 (hbalC C hCu.1)
    let s : Setoid V := ⟨fun x y ↦ Γ.toLinkGraph.Reachable x y,
      ⟨fun x ↦ Graph.Reachable.refl (Set.mem_univ x),
       fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
    let r : V → V := fun x ↦ Quotient.out (Quotient.mk s x)
    have hr_reach : ∀ x : V, Γ.toLinkGraph.Reachable (r x) x := fun x ↦
      Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    have hr_eq : ∀ {x y : V}, Γ.toLinkGraph.Reachable x y → r x = r y := fun hxy ↦
      congrArg Quotient.out (Quotient.sound hxy)
    let S : Set V := {x : V | ∃ p : Γ.toLinkGraph.Walk (r x) x, (p.edges.map w).sum = 1}
    have hmem_S_iff : ∀ {x : V} (px : Γ.toLinkGraph.Walk (r x) x),
        x ∈ S ↔ (px.edges.map w).sum = 1 := fun {x} px ↦ by
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hp ↦ ⟨px, hp⟩⟩
      have hloop := hclosed (px.append q.reverse)
      have hrev : (q.reverse.edges.map w).sum = (q.edges.map w).sum := by
        rw [Graph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]
      rw [Graph.Walk.edges_append, List.map_append, List.sum_append, hrev, hq] at hloop
      rcases zmod_two_cases (px.edges.map w).sum with h0 | h1 <;> simp_all
    refine ⟨S, fun e ↦ ?_⟩
    cases he : Γ.edge e with
    | posLink u v =>
      obtain ⟨_, ⟨pu⟩⟩ := Graph.reachable_def.mp (hr_reach u)
      have huv : Γ.toLinkGraph.IsLink e u v := by
        rw [toLinkGraph_isLink, he]; exact Or.inl (Or.inl rfl)
      let pv : Γ.toLinkGraph.Walk (r v) v := (pu.append huv.toWalk).copy (hr_eq huv.reachable) rfl
      have hpv : (pv.edges.map w).sum = (pu.edges.map w).sum := by
        have hwe : w e = 0 := by dsimp [w]; rw [he]; rfl
        simp [pv, Graph.Walk.edges_append, hwe]
      have hiff : ¬ (u ∈ S ↔ v ∉ S) := by
        rw [hmem_S_iff pu, hmem_S_iff pv, hpv]; tauto
      exact Bool.eq_false_iff.mpr fun ht ↦
        hiff (((switchVertices_edge_spec Γ S e).2.2.2.1 u v he).mp ht)
    | negLink u v =>
      obtain ⟨_, ⟨pu⟩⟩ := Graph.reachable_def.mp (hr_reach u)
      have huv : Γ.toLinkGraph.IsLink e u v := by
        rw [toLinkGraph_isLink, he]; exact Or.inr (Or.inl rfl)
      let pv : Γ.toLinkGraph.Walk (r v) v := (pu.append huv.toWalk).copy (hr_eq huv.reachable) rfl
      have hpv : (pv.edges.map w).sum = (pu.edges.map w).sum + 1 := by
        have hwe : w e = 1 := by dsimp [w]; rw [he]; rfl
        simp [pv, Graph.Walk.edges_append, hwe]
      have hiff : u ∈ S ↔ v ∉ S := by
        rw [hmem_S_iff pu, hmem_S_iff pv, hpv]
        rcases zmod_two_cases (pu.edges.map w).sum with hpu | hpu <;> simp [hpu]
      exact Bool.eq_false_iff.mpr fun ht ↦
        (((switchVertices_edge_spec Γ S e).2.2.2.2 u v he).mp ht) hiff
    | negLoop v => exact False.elim (hnoL ⟨e, by rw [he]; rfl⟩)
    | halfedge v => exact False.elim (hnoH ⟨e, by rw [he]; rfl⟩)
  · rintro ⟨hnoH, hnoL, S, hS⟩
    refine ⟨hnoH, hnoL, fun C hC ↦ (isBalancedCircle_switchVertices Γ S C).mp ⟨?_, ?_⟩⟩
    · rwa [toLinkGraph_switchVertices]
    · have hempty : {e ∈ C | ((Γ.switchVertices S).edge e).isNegLink = true} = ∅ := by
        ext e; simp [hS e]
      rw [hempty, Set.ncard_empty]; exact Even.zero

/-- **Harary–Zaslavsky Switching–Balance Theorem (All-Positive Form)**: a loopless-links signed
bidirected graph `Γ` is balanced if and only if it admits a vertex switching `S : Set V` in which
every edge is a positive link. -/
theorem isBalanced_iff_exists_switchVertices_isPosLink (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] :
    Γ.IsBalanced ↔ ∃ S : Set V, ∀ e : E, ((Γ.switchVertices S).edge e).isPosLink = true := by
  rw [isBalanced_iff_exists_switchVertices_not_isNegLink]
  refine ⟨fun ⟨hnoH, hnoL, S, hS⟩ ↦ ⟨S, fun e ↦ ?_⟩, fun ⟨S, hS⟩ ↦ ⟨?_, ?_, S, fun e ↦ ?_⟩⟩
  · have hsp := switchVertices_edge_spec Γ S e
    have h1 : ((Γ.switchVertices S).edge e).isHalfedge = false := by
      rw [hsp.1]; cases h : Γ.edge e with
      | halfedge _ => exact absurd ⟨e, by rw [h]; rfl⟩ hnoH
      | _ => rfl
    have h2 : ((Γ.switchVertices S).edge e).isNegLoop = false := by
      rw [hsp.2.1]; cases h : Γ.edge e with
      | negLoop _ => exact absurd ⟨e, by rw [h]; rfl⟩ hnoL
      | _ => rfl
    have h3 := hS e
    rcases hs : (Γ.switchVertices S).edge e with ⟨u, v⟩ | ⟨u, v⟩ | ⟨v⟩ | ⟨v⟩
    · rfl
    · rw [hs] at h3; exact Bool.noConfusion h3
    · rw [hs] at h2; exact Bool.noConfusion h2
    · rw [hs] at h1; exact Bool.noConfusion h1
  · rintro ⟨e, he⟩; have h1 := (switchVertices_edge_spec Γ S e).1; rw [he] at h1
    have hpos := hS e
    rcases hs : (Γ.switchVertices S).edge e with ⟨u, v⟩ | ⟨u, v⟩ | ⟨v⟩ | ⟨v⟩ <;> rw [hs] at h1 hpos
    · exact Bool.noConfusion h1
    · exact Bool.noConfusion hpos
    · exact Bool.noConfusion hpos
    · exact Bool.noConfusion hpos
  · rintro ⟨e, he⟩; have h1 := (switchVertices_edge_spec Γ S e).2.1; rw [he] at h1
    have hpos := hS e
    rcases hs : (Γ.switchVertices S).edge e with ⟨u, v⟩ | ⟨u, v⟩ | ⟨v⟩ | ⟨v⟩ <;> rw [hs] at h1 hpos
    · exact Bool.noConfusion h1
    · exact Bool.noConfusion hpos
    · exact Bool.noConfusion hpos
    · exact Bool.noConfusion hpos
  · have hpos := hS e
    cases hs : (Γ.switchVertices S).edge e <;> rw [hs] at hpos <;> first | exact rfl | cases hpos

/-- A loopless-links signed bidirected graph `Γ` is balanced if and only if it has no halfedges,
no negative loops, and no unbalanced circles. -/
theorem isBalanced_iff_not_exists_isUnbalancedCircle (Γ : SignedBidirectedGraph V E) :
    Γ.IsBalanced ↔ ¬ Γ.HasHalfedge ∧ ¬ Γ.HasNegLoop ∧ ∀ C : Set E, ¬ Γ.IsUnbalancedCircle C := by
  simp only [isBalanced_def, isUnbalancedCircle_iff_not_isBalancedCircle]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun C ⟨hC, hnb⟩ ↦ hnb (h3 C hC)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun C hC ↦ by_contra fun hnb ↦ h3 C ⟨hC, hnb⟩⟩⟩

end BalanceAndSwitching

/-! ### 3. Connected Components, Signed Pseudo-Forests, and Signed Circuits -/

section ComponentsAndPseudoForests

variable {V E : Type*}

/-- The set of edges of `Γ` whose incident vertices all belong to the connected component `K` of
`Γ.toLinkGraph`. -/
def compEdges (Γ : SignedBidirectedGraph V E) (K : Γ.toLinkGraph.ConnectedComponent) : Set E :=
  {e : E | ∀ x : V, (Γ.edge e).IsIncident x → x ∈ V(K.val)}

/-- Definitional unfolding of `SignedBidirectedGraph.compEdges`. -/
theorem compEdges_def (Γ : SignedBidirectedGraph V E) (K : Γ.toLinkGraph.ConnectedComponent) :
    Γ.compEdges K = {e : E | ∀ x : V, (Γ.edge e).IsIncident x → x ∈ V(K.val)} := rfl

/-- An edge `e` belongs to `Γ.compEdges K` if and only if its canonical incident vertex
`(Γ.edge e).incVertex` belongs to `V(K.1)`. -/
@[simp] theorem mem_compEdges_iff_incVertex_mem (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) (e : E) :
    e ∈ Γ.compEdges K ↔ (Γ.edge e).incVertex ∈ V(K.val) := by
  refine ⟨fun h ↦ h _ (Γ.edge e).incVertex_isIncident, fun h x hx ↦ ?_⟩
  have hreach : Γ.toLinkGraph.Reachable (Γ.edge e).incVertex x := by
    rcases he : Γ.edge e with ⟨u, v⟩ | ⟨u, v⟩ | ⟨v⟩ | ⟨v⟩ <;> rw [he] at hx
    · rcases (hx : x = u ∨ x = v) with rfl | rfl
      · exact Graph.Reachable.refl (Set.mem_univ _)
      · exact (show Γ.toLinkGraph.IsLink e u x by rw [toLinkGraph_isLink, he]; tauto).reachable
    · rcases (hx : x = u ∨ x = v) with rfl | rfl
      · exact Graph.Reachable.refl (Set.mem_univ _)
      · exact (show Γ.toLinkGraph.IsLink e u x by rw [toLinkGraph_isLink, he]; tauto).reachable
    · cases (hx : x = v); exact Graph.Reachable.refl (Set.mem_univ _)
    · cases (hx : x = v); exact Graph.Reachable.refl (Set.mem_univ _)
  exact K.property.isClosedSubgraph.mem_vertexSet_of_reachable h hreach

/-- Component edge sets of distinct connected components of `Γ.toLinkGraph` are disjoint. -/
theorem compEdges_disjoint (Γ : SignedBidirectedGraph V E)
    {K₁ K₂ : Γ.toLinkGraph.ConnectedComponent} (hne : K₁ ≠ K₂) :
    Disjoint (Γ.compEdges K₁) (Γ.compEdges K₂) :=
  Set.disjoint_left.mpr fun e h1 h2 ↦ hne (Graph.ConnectedComponent.eq_of_mem_of_mem
    ((Γ.mem_compEdges_iff_incVertex_mem K₁ e).mp h1)
    ((Γ.mem_compEdges_iff_incVertex_mem K₂ e).mp h2))

/-- The component edge sets cover all edges `E`. -/
@[simp] theorem iUnion_compEdges (Γ : SignedBidirectedGraph V E) :
    (⋃ K : Γ.toLinkGraph.ConnectedComponent, Γ.compEdges K) = Set.univ := by
  ext e; simp only [Set.mem_iUnion, mem_compEdges_iff_incVertex_mem, Set.mem_univ, iff_true]
  exact ⟨Γ.toLinkGraph.connectedComponentOf _ (Set.mem_univ _),
    Graph.mem_vertexSet_connectedComponentOf_self _⟩

/-- Bijection between `(Σ K, Γ.compEdges K)` and `E`. -/
noncomputable def compEdgeSigmaEquiv (Γ : SignedBidirectedGraph V E) :
    (Σ K : Γ.toLinkGraph.ConnectedComponent, Γ.compEdges K) ≃ E where
  toFun p := p.2.val
  invFun e := ⟨Γ.toLinkGraph.connectedComponentOf (Γ.edge e).incVertex (Set.mem_univ _),
    ⟨e, (Γ.mem_compEdges_iff_incVertex_mem _ e).mpr
      (Graph.mem_vertexSet_connectedComponentOf_self _)⟩⟩
  left_inv p := by
    obtain ⟨K, ⟨e, he⟩⟩ := p
    have hK : Γ.toLinkGraph.connectedComponentOf (Γ.edge e).incVertex (Set.mem_univ _) = K :=
      Graph.ConnectedComponent.eq_of_mem_of_mem
        (Graph.mem_vertexSet_connectedComponentOf_self _)
        ((Γ.mem_compEdges_iff_incVertex_mem K e).mp he)
    subst hK; rfl
  right_inv _ := rfl

/-- Bijection between `(Σ K, V(K.1))` and `V`. -/
noncomputable def compVertexSigmaEquiv (Γ : SignedBidirectedGraph V E) :
    (Σ K : Γ.toLinkGraph.ConnectedComponent, V(K.val)) ≃ V where
  toFun p := p.2.val
  invFun v := ⟨Γ.toLinkGraph.connectedComponentOf v (Set.mem_univ _),
    ⟨v, Graph.mem_vertexSet_connectedComponentOf_self _⟩⟩
  left_inv p := by
    obtain ⟨K, ⟨v, hv⟩⟩ := p
    have hK : Γ.toLinkGraph.connectedComponentOf v (Set.mem_univ _) = K :=
      Graph.ConnectedComponent.eq_of_mem_of_mem
        (Graph.mem_vertexSet_connectedComponentOf_self _) hv
    subst hK; rfl
  right_inv _ := rfl

/-- Signed bidirected subgraph induced on a connected component `K` of `Γ.toLinkGraph`. -/
def induceComponent (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) :
    SignedBidirectedGraph V(K.val) (Γ.compEdges K) where
  edge e :=
    match h : Γ.edge e.val with
    | .posLink u v => .posLink ⟨u, e.property u (by rw [h]; exact Or.inl rfl)⟩
        ⟨v, e.property v (by rw [h]; exact Or.inr rfl)⟩
    | .negLink u v => .negLink ⟨u, e.property u (by rw [h]; exact Or.inl rfl)⟩
        ⟨v, e.property v (by rw [h]; exact Or.inr rfl)⟩
    | .negLoop v => .negLoop ⟨v, e.property v (by rw [h]; rfl)⟩
    | .halfedge v => .halfedge ⟨v, e.property v (by rw [h]; rfl)⟩

/-- Inducing on a connected component preserves `IsLooplessLinks`. -/
instance instIsLooplessLinksInduceComponent (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (K : Γ.toLinkGraph.ConnectedComponent) :
    IsLooplessLinks (Γ.induceComponent K) where
  ne_of_link e u v h := by
    dsimp [induceComponent] at h; split at h <;> rcases h with h | h <;> cases h
    · exact fun heq ↦ Γ.ne_of_posLink ‹_› (congrArg Subtype.val heq)
    · exact fun heq ↦ Γ.ne_of_negLink ‹_› (congrArg Subtype.val heq)

private lemma induceComponent_edge_spec (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) (e : Γ.compEdges K) :
    ((Γ.induceComponent K).edge e).isHalfedge = (Γ.edge e.val).isHalfedge ∧
      ((Γ.induceComponent K).edge e).isNegLoop = (Γ.edge e.val).isNegLoop ∧
      ((Γ.induceComponent K).edge e).isLink = (Γ.edge e.val).isLink := by
  dsimp [induceComponent]
  split <;> rename_i h <;> exact ⟨(congrArg SignedEdgeSpec.isHalfedge h).symm,
    (congrArg SignedEdgeSpec.isNegLoop h).symm, (congrArg SignedEdgeSpec.isLink h).symm⟩

private lemma induceComponent_isLink_iff (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) (e : Γ.compEdges K) (x y : V(K.val)) :
    (Γ.induceComponent K).toLinkGraph.IsLink e x y ↔ Γ.toLinkGraph.IsLink e.val x.val y.val := by
  simp only [toLinkGraph_isLink]
  dsimp [induceComponent]
  split <;> simp_all [Subtype.ext_iff]

private def embWalk {V₁ E₁ V₂ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (fV : V₁ → V₂) (fE : E₁ → E₂)
    (hlink : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y)) :
    ∀ {a b : V₁}, G₁.Walk a b → G₂.Walk (fV a) (fV b)
  | _, _, .nil => .nil
  | _, _, .cons e h w => .cons (fE e) (hlink e _ _ h) (embWalk fV fE hlink w)

private lemma embWalk_edges {V₁ E₁ V₂ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (fV : V₁ → V₂) (fE : E₁ → E₂)
    (hlink : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y)) :
    ∀ {a b : V₁} (p : G₁.Walk a b), (embWalk fV fE hlink p).edges = p.edges.map fE
  | _, _, .nil => by simp [embWalk]
  | _, _, .cons _ _ w => by simp [embWalk, embWalk_edges fV fE hlink w]

private lemma embWalk_support {V₁ E₁ V₂ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (fV : V₁ → V₂) (fE : E₁ → E₂)
    (hlink : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y)) :
    ∀ {a b : V₁} (p : G₁.Walk a b), (embWalk fV fE hlink p).support = p.support.map fV
  | _, _, .nil => by simp [embWalk]
  | _, _, .cons _ _ w => by simp [embWalk, embWalk_support fV fE hlink w]

private lemma embWalk_isCycle {V₁ E₁ V₂ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    {fV : V₁ → V₂} {fE : E₁ → E₂} (hfV : Function.Injective fV) (hfE : Function.Injective fE)
    (hlink : ∀ e x y, G₁.IsLink e x y → G₂.IsLink (fE e) (fV x) (fV y))
    {u : V₁} (p : G₁.Walk u u) :
    (embWalk fV fE hlink p).IsCycle ↔ p.IsCycle := by
  have hnil : embWalk fV fE hlink p = .nil ↔ p = .nil := by cases p <;> simp [embWalk]
  rw [Graph.Walk.isCycle_def, Graph.Walk.isCycle_def]
  simp only [ne_eq, hnil, embWalk_edges, embWalk_support, ← List.map_tail]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.of_map fE, h3.of_map fV⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.map hfE, h3.map hfV⟩⟩

/-- The link multigraph of every induced component `Γ.induceComponent K` is connected. -/
theorem induceComponent_toLinkGraph_connected (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) :
    (Γ.induceComponent K).toLinkGraph.Connected := by
  rw [toLinkGraph_connected_iff]
  obtain ⟨v₀, hv₀⟩ := K.property.nonempty
  refine ⟨⟨⟨v₀, hv₀⟩⟩, fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (K.property.connected.reachable ha hb)
  induction p with
  | nil => exact Graph.Reachable.refl (Set.mem_univ _)
  | @cons x y z e hab _ ih =>
    have hyK : y ∈ V(K.val) := hab.right_mem
    have hgl : Γ.toLinkGraph.IsLink e x y :=
      (K.property.isClosedSubgraph.isLink_congr (e := e) (x := x) (y := y) ha).mp hab
    have heK : e ∈ Γ.compEdges K := by
      rw [mem_compEdges_iff_incVertex_mem]
      rw [toLinkGraph_isLink] at hgl
      rcases hgl with (h | h) | (h | h) <;> rw [h] <;> first | exact ha | exact hyK
    have hlink' : (Γ.induceComponent K).toLinkGraph.IsLink ⟨e, heK⟩ ⟨x, ha⟩ ⟨y, hyK⟩ :=
      (induceComponent_isLink_iff Γ K ⟨e, heK⟩ ⟨x, ha⟩ ⟨y, hyK⟩).mpr hgl
    exact hlink'.reachable.trans (ih hyK hb hyK)

private def liftCompWalk (Γ : SignedBidirectedGraph V E) (K : Γ.toLinkGraph.ConnectedComponent) :
    ∀ {a b : V} (ha : a ∈ V(K.val)), K.val.Walk a b →
      PSigma fun (hb : b ∈ V(K.val)) ↦ (Γ.induceComponent K).toLinkGraph.Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, ha, .nil => ⟨ha, .nil⟩
  | a, _, ha, .cons e h q => by
    have hbK : _ ∈ V(K.val) := h.right_mem
    have hgl : Γ.toLinkGraph.IsLink e a _ := (K.property.isClosedSubgraph.isLink_congr ha).mp h
    have heK : e ∈ Γ.compEdges K := by
      rw [mem_compEdges_iff_incVertex_mem]
      rw [toLinkGraph_isLink] at hgl
      rcases hgl with (hl | hl) | (hl | hl) <;> rw [hl] <;> first | exact ha | exact hbK
    obtain ⟨hcK, q'⟩ := liftCompWalk Γ K hbK q
    exact ⟨hcK, .cons ⟨e, heK⟩ ((induceComponent_isLink_iff Γ K ⟨e, heK⟩ ⟨a, ha⟩ ⟨_, hbK⟩).mpr hgl)
      q'⟩

private lemma embWalk_liftCompWalk (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent)
    (hlink : ∀ (e : Γ.compEdges K) (x y : V(K.val)),
      (Γ.induceComponent K).toLinkGraph.IsLink e x y → K.val.IsLink e.val x.val y.val) :
    ∀ {a b : V} (ha : a ∈ V(K.val)) (q : K.val.Walk a b),
      embWalk Subtype.val Subtype.val hlink (liftCompWalk Γ K ha q).2 = q
  | _, _, _, .nil => rfl
  | _, _, ha, .cons _ h q => by
    simp [liftCompWalk, embWalk, embWalk_liftCompWalk Γ K hlink h.right_mem q]

/-- Forestness of `(Γ.induceComponent K).toLinkGraph` agrees with forestness of `K.1`. -/
theorem induceComponent_toLinkGraph_isForest_iff (Γ : SignedBidirectedGraph V E)
    (K : Γ.toLinkGraph.ConnectedComponent) :
    (Γ.induceComponent K).toLinkGraph.IsForest ↔ K.val.IsForest := by
  have hlink : ∀ (e : Γ.compEdges K) (x y : V(K.val)),
      (Γ.induceComponent K).toLinkGraph.IsLink e x y → K.val.IsLink e.val x.val y.val :=
          fun e x y h ↦
    (K.property.isClosedSubgraph.isLink_congr x.property).mpr
      ((induceComponent_isLink_iff Γ K e x y).mp h)
  rw [Graph.isForest_def, Graph.isForest_def]
  refine ⟨fun hF u p hp ↦ ?_, fun hF u p hp ↦
    hF (embWalk Subtype.val Subtype.val hlink p)
      ((embWalk_isCycle Subtype.val_injective Subtype.val_injective hlink p).mpr hp)⟩
  have huK : u ∈ V(K.val) :=
    p.support_subset_vertexSet_of_pos (Nat.pos_of_ne_zero fun h0 ↦
      hp.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)) u p.start_mem_support
  have hp_eq : embWalk Subtype.val Subtype.val hlink (liftCompWalk Γ K huK p).2 = p :=
    embWalk_liftCompWalk Γ K hlink huK p
  rw [← hp_eq] at hp
  exact hF _ ((embWalk_isCycle Subtype.val_injective Subtype.val_injective hlink _).mp hp)

/-- A signed bidirected graph `Γ` is a *signed tree* if `Γ.toLinkGraph` is connected and acyclic,
with no halfedges and no negative loops. -/
def IsSignedTree (Γ : SignedBidirectedGraph V E) : Prop :=
  Γ.toLinkGraph.Connected ∧ Γ.toLinkGraph.IsForest ∧ ¬ Γ.HasHalfedge ∧ ¬ Γ.HasNegLoop

/-- A signed bidirected graph `Γ` is a *halfedge tree* if `Γ.toLinkGraph` is a tree, `Γ` has
no negative loops, and `Γ` has a unique halfedge. -/
def IsHalfedgeTree (Γ : SignedBidirectedGraph V E) : Prop :=
  Γ.toLinkGraph.Connected ∧ Γ.toLinkGraph.IsForest ∧
    (∃! e : E, (Γ.edge e).isHalfedge = true) ∧ ¬ Γ.HasNegLoop

/-- A signed bidirected graph `Γ` is a *loop tree* if `Γ.toLinkGraph` is a tree, `Γ` has
no halfedges, and `Γ` has a unique negative loop. -/
def IsLoopTree (Γ : SignedBidirectedGraph V E) : Prop :=
  Γ.toLinkGraph.Connected ∧ Γ.toLinkGraph.IsForest ∧
    ¬ Γ.HasHalfedge ∧ (∃! e : E, (Γ.edge e).isNegLoop = true)

/-- A signed bidirected graph `Γ` is a *signed pseudo-tree* (unbalanced unicyclic component) if
`Γ.toLinkGraph` is connected, `Γ` has no halfedges or negative loops, `Γ.toLinkGraph` has a unique
circle, and that circle is unbalanced. -/
def IsSignedPseudoTree (Γ : SignedBidirectedGraph V E) : Prop :=
  Γ.toLinkGraph.Connected ∧ ¬ Γ.HasHalfedge ∧ ¬ Γ.HasNegLoop ∧
    (∃! C : Set E, Γ.toLinkGraph.IsCircle C) ∧
    ∀ C : Set E, Γ.toLinkGraph.IsCircle C → Γ.IsUnbalancedCircle C

private def liftDelWalk (Γ : SignedBidirectedGraph V E) (e : E) :
    ∀ {a b : V} (w : Γ.toLinkGraph.Walk a b),
      (∀ f ∈ w.edges, f ≠ e) → (Γ.restrictEdges {e}ᶜ).toLinkGraph.Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons f hf w, hw =>
    .cons ⟨f, hw f (by simp)⟩
      ((Γ.toLinkGraph_restrictEdges_isLink {e}ᶜ ⟨f, hw f (by simp)⟩ _ _).mpr hf)
      (liftDelWalk Γ e w fun g hg ↦ hw g (by simp [hg]))

private lemma embWalk_liftDelWalk (Γ : SignedBidirectedGraph V E) (e : E)
    (hproj : ∀ (f : ({e}ᶜ : Set E)) (u v : V),
      (Γ.restrictEdges {e}ᶜ).toLinkGraph.IsLink f u v → Γ.toLinkGraph.IsLink f.val u v) :
    ∀ {a b : V} (w : Γ.toLinkGraph.Walk a b) (hw : ∀ f ∈ w.edges, f ≠ e),
      embWalk id Subtype.val hproj (liftDelWalk Γ e w hw) = w
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _ w, hw => by simp [liftDelWalk, embWalk, embWalk_liftDelWalk Γ e hproj w _]

/-- Spanning-tree plus unbalanced-circle characterization of
`SignedBidirectedGraph.IsSignedPseudoTree`. -/
theorem isSignedPseudoTree_iff_exists_circle_deleteEdges_isTree
    (Γ : SignedBidirectedGraph V E) :
    Γ.IsSignedPseudoTree ↔
      ¬ Γ.HasHalfedge ∧ ¬ Γ.HasNegLoop ∧
        ∃ C : Set E, Γ.IsUnbalancedCircle C ∧
          ∀ e ∈ C, (Γ.restrictEdges {e}ᶜ).toLinkGraph.IsTree := by
  have hsub_conn : ∀ e : E,
      (Γ.toLinkGraph.deleteEdges {e}).Connected ↔ (Γ.restrictEdges {e}ᶜ).toLinkGraph.Connected := by
    intro e
    rw [toLinkGraph_restrictEdges_connected_iff]
    have heq : Γ.toLinkGraph.restrict ({e}ᶜ : Set E) = Γ.toLinkGraph.deleteEdges {e} := by
      ext <;> simp [and_comm]
    rw [heq]
  have hproj_link : ∀ (e : E) (f : ({e}ᶜ : Set E)) (u v : V),
      (Γ.restrictEdges {e}ᶜ).toLinkGraph.IsLink f u v → Γ.toLinkGraph.IsLink f.val u v :=
    fun e f u v h ↦ (Γ.toLinkGraph_restrictEdges_isLink {e}ᶜ f u v).mp h
  have hdel_isCircle : ∀ (e : E) (C' : Set E), Γ.toLinkGraph.IsCircle C' → e ∉ C' →
      ¬ (Γ.restrictEdges {e}ᶜ).toLinkGraph.IsTree := by
    intro e C' hC' heC' hT
    obtain ⟨u, _, p, hp, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hC'
    let p' := liftDelWalk Γ e p fun f hf hfe ↦ heC' (hfe ▸ hf)
    have hp_eq : embWalk id Subtype.val (hproj_link e) p' = p :=
      embWalk_liftDelWalk Γ e (hproj_link e) p _
    rw [← hp_eq] at hp
    exact Graph.isForest_def.mp hT.isForest p'
      ((embWalk_isCycle injective_id Subtype.val_injective (hproj_link e) p').mp hp)
  constructor
  · rintro ⟨hconn, hnoH, hnoL, ⟨C, hC, huniq⟩, hunbal⟩
    refine ⟨hnoH, hnoL, C, hunbal C hC, fun e heC ↦ (Graph.isTree_def _).mpr ⟨?_, ?_⟩⟩
    · rw [← hsub_conn]
      exact by_contra fun hnc ↦
        hC.not_isBridge_mem heC (hconn.isBridge_iff_not_connected_deleteEdges.mpr hnc)
    · refine Graph.isForest_def.mpr fun u p hp ↦ ?_
      have hp' := (embWalk_isCycle injective_id Subtype.val_injective (hproj_link e) p).mpr hp
      have hqC : Γ.toLinkGraph.IsCircle {f | f ∈ (embWalk id Subtype.val (hproj_link e) p).edges} :=
        Graph.isCircle_iff_exists_isCycle.mpr ⟨u, Set.mem_univ u, _, hp', rfl⟩
      have he_mem : e ∈ {f | f ∈ (embWalk id Subtype.val (hproj_link e) p).edges} :=
        (huniq _ hqC).symm ▸ heC
      rw [Set.mem_ofPred_eq, embWalk_edges, List.mem_map] at he_mem
      obtain ⟨f, -, hfe⟩ := he_mem; exact f.property hfe
  · rintro ⟨hnoH, hnoL, C, hCu, htree⟩
    obtain ⟨e₀, he₀C⟩ := hCu.1.nonempty
    have huniqC : ∀ C', Γ.toLinkGraph.IsCircle C' → C' = C := fun C' hC' ↦
      (hCu.1.eq_of_subset hC' fun e heC ↦
        by_contra fun heC' ↦ hdel_isCircle e C' hC' heC' (htree e heC)).symm
    have hconn : Γ.toLinkGraph.Connected := by
      have hc := (htree e₀ he₀C).connected
      rw [← hsub_conn e₀] at hc
      rw [Graph.connected_iff_forall_reachable] at hc ⊢
      exact ⟨by simpa using hc.1, fun x y hx hy ↦
        (hc.2 (by simp) (by simp)).mono Graph.deleteEdges_le⟩
    exact ⟨hconn, hnoH, hnoL, ⟨C, hCu.1, huniqC⟩, fun C' hC' ↦ huniqC C' hC' ▸ hCu⟩

/-- A signed bidirected graph `Γ` is a *signed pseudo-forest* if every connected component of
`Γ.toLinkGraph` induces a signed tree, halfedge tree, loop tree, or signed pseudo-tree. -/
def IsSignedPseudoForest (Γ : SignedBidirectedGraph V E) : Prop :=
  ∀ K : Γ.toLinkGraph.ConnectedComponent,
    (Γ.induceComponent K).IsSignedTree ∨
      (Γ.induceComponent K).IsHalfedgeTree ∨
      (Γ.induceComponent K).IsLoopTree ∨
      (Γ.induceComponent K).IsSignedPseudoTree

/-- Definitional unfolding of `SignedBidirectedGraph.IsSignedPseudoForest`. -/
theorem isSignedPseudoForest_def (Γ : SignedBidirectedGraph V E) :
    Γ.IsSignedPseudoForest ↔
      ∀ K : Γ.toLinkGraph.ConnectedComponent,
        (Γ.induceComponent K).IsSignedTree ∨
          (Γ.induceComponent K).IsHalfedgeTree ∨
          (Γ.induceComponent K).IsLoopTree ∨
          (Γ.induceComponent K).IsSignedPseudoTree := Iff.rfl

/-- Number of `IsSignedTree` connected components of `Γ`. -/
noncomputable def treeCompCount (Γ : SignedBidirectedGraph V E) : ℕ :=
  {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsSignedTree}.ncard

/-- Number of `IsHalfedgeTree` connected components of `Γ`. -/
noncomputable def halfedgeTreeCompCount (Γ : SignedBidirectedGraph V E) : ℕ :=
  {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsHalfedgeTree}.ncard

/-- Number of `IsLoopTree` connected components of `Γ`. -/
noncomputable def loopTreeCompCount (Γ : SignedBidirectedGraph V E) : ℕ :=
  {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsLoopTree}.ncard

/-- Number of `IsSignedPseudoTree` connected components of `Γ`. -/
noncomputable def pseudoTreeCompCount (Γ : SignedBidirectedGraph V E) : ℕ :=
  {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsSignedPseudoTree}.ncard

/-- Number of balanced connected components of `Γ`. -/
noncomputable def balancedCompCount (Γ : SignedBidirectedGraph V E) : ℕ :=
  {K : Γ.toLinkGraph.ConnectedComponent | (Γ.induceComponent K).IsBalanced}.ncard

private lemma isSignedTree_card_edge_add_one [Fintype V] [Fintype E]
    {Γ : SignedBidirectedGraph V E} (hT : Γ.IsSignedTree) :
    Fintype.card E + 1 = Fintype.card V := by
  have htree : Γ.toLinkGraph.IsTree := (Graph.isTree_def _).mpr ⟨hT.1, hT.2.1⟩
  have hcard := htree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  have hE : E(Γ.toLinkGraph) = Set.univ := by
    ext e; simp only [edgeSet_toLinkGraph, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases h : Γ.edge e with
    | posLink _ _ | negLink _ _ => simp
    | negLoop _ => exact False.elim (hT.2.2.2 ⟨e, by simp [h]⟩)
    | halfedge _ => exact False.elim (hT.2.2.1 ⟨e, by simp [h]⟩)
  rw [vertexSet_toLinkGraph, hE, Set.ncard_univ, Set.ncard_univ, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hcard
  exact hcard.symm

private lemma card_edge_eq_of_unique_nonlink [Fintype V] [Fintype E]
    {Γ : SignedBidirectedGraph V E} (hconn : Γ.toLinkGraph.Connected)
    (hfor : Γ.toLinkGraph.IsForest) (huniq : ∃! e₀ : E, (Γ.edge e₀).isLink = false) :
    Fintype.card E = Fintype.card V := by
  classical
  have hcard := ((Graph.isTree_def _).mpr ⟨hconn, hfor⟩).ncard_vertexSet_eq_ncard_edgeSet_add_one
  obtain ⟨e₀, he₀, hu⟩ := huniq
  have hE : E(Γ.toLinkGraph) = ({e₀}ᶜ : Set E) := by
    ext e
    simp only [edgeSet_toLinkGraph, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hfl hfe ↦ ?_, fun hne ↦ ?_⟩
    · subst hfe; rw [he₀] at hfl; cases hfl
    · cases hb : (Γ.edge e).isLink
      · exact absurd (hu e hb) hne
      · rfl
  rw [vertexSet_toLinkGraph, hE, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
  have hs := Set.ncard_compl_add_ncard ({e₀} : Set E)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hs; omega

private lemma isHalfedgeTree_card_edge_eq [Fintype V] [Fintype E]
    {Γ : SignedBidirectedGraph V E} (hH : Γ.IsHalfedgeTree) :
    Fintype.card E = Fintype.card V := by
  obtain ⟨e₀, he₀, hu⟩ := hH.2.2.1
  refine card_edge_eq_of_unique_nonlink hH.1 hH.2.1 ⟨e₀, ?_, fun e he ↦ hu e ?_⟩
  · cases h : Γ.edge e₀ <;> rw [h] at he₀ ⊢ <;> first | exact rfl | cases he₀
  · dsimp only at he
    cases h : Γ.edge e with
    | posLink _ _ | negLink _ _ => rw [h] at he; cases he
    | negLoop _ => exact False.elim (hH.2.2.2 ⟨e, by rw [h]; rfl⟩)
    | halfedge _ => rw [h]; rfl

private lemma isLoopTree_card_edge_eq [Fintype V] [Fintype E]
    {Γ : SignedBidirectedGraph V E} (hL : Γ.IsLoopTree) :
    Fintype.card E = Fintype.card V := by
  obtain ⟨e₀, he₀, hu⟩ := hL.2.2.2
  refine card_edge_eq_of_unique_nonlink hL.1 hL.2.1 ⟨e₀, ?_, fun e he ↦ hu e ?_⟩
  · cases h : Γ.edge e₀ <;> rw [h] at he₀ ⊢ <;> first | exact rfl | cases he₀
  · dsimp only at he
    cases h : Γ.edge e with
    | posLink _ _ | negLink _ _ => rw [h] at he; cases he
    | halfedge _ => exact False.elim (hL.2.2.1 ⟨e, by rw [h]; rfl⟩)
    | negLoop _ => rw [h]; rfl

private lemma isSignedPseudoTree_card_edge_eq [Fintype V] [Fintype E]
    {Γ : SignedBidirectedGraph V E} (hP : Γ.IsSignedPseudoTree) :
    Fintype.card E = Fintype.card V := by
  classical
  obtain ⟨hnoH, hnoL, C, hCu, htree⟩ :=
    (isSignedPseudoTree_iff_exists_circle_deleteEdges_isTree Γ).mp hP
  obtain ⟨e₀, he₀C⟩ := hCu.1.nonempty
  have hT₀ := htree e₀ he₀C
  have hcard := isSignedTree_card_edge_add_one ⟨hT₀.connected, hT₀.isForest,
    fun ⟨e, he⟩ ↦ hnoH ⟨e.val, he⟩, fun ⟨e, he⟩ ↦ hnoL ⟨e.val, he⟩⟩
  have hEpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
  have hsub : Fintype.card (({e₀}ᶜ : Set E)) + 1 = Fintype.card E := by
    rw [Fintype.card_compl_set]; simp; omega
  omega

/-- **Pseudo-Forest Edge-Counting Identity**: for any finite edge subset `F : Finset E` whose
restriction `Γ.restrictEdges F` is a signed pseudo-forest, `F.card` equals `Fintype.card V` minus
the number of signed-tree components of `Γ.restrictEdges F`. -/
theorem card_eq_sub_treeCompCount [Fintype V]
    (Γ : SignedBidirectedGraph V E) (F : Finset E)
    (hPF : (Γ.restrictEdges (F : Set E)).IsSignedPseudoForest) :
    F.card = Fintype.card V - treeCompCount (Γ.restrictEdges (F : Set E)) := by
  classical
  let Γ' := Γ.restrictEdges (F : Set E)
  let _ : Fintype Γ'.toLinkGraph.ConnectedComponent := Fintype.ofFinite _
  have hE : Fintype.card F =
      ∑ K : Γ'.toLinkGraph.ConnectedComponent, Fintype.card (Γ'.compEdges K) := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr Γ'.compEdgeSigmaEquiv.symm
  have hV : Fintype.card V =
      ∑ K : Γ'.toLinkGraph.ConnectedComponent, Fintype.card V(K.val) := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr Γ'.compVertexSigmaEquiv.symm
  have hcomp : ∀ K : Γ'.toLinkGraph.ConnectedComponent,
      Fintype.card (Γ'.compEdges K) + (if (Γ'.induceComponent K).IsSignedTree then 1 else 0) =
        Fintype.card V(K.val) := fun K ↦ by
    rcases hPF K with hT | hH | hL | hP
    · split_ifs with hT' <;> [exact isSignedTree_card_edge_add_one hT; exact absurd hT hT']
    · split_ifs with hT'
      · obtain ⟨e₀, he₀, _⟩ := hH.2.2.1; exact absurd ⟨e₀, he₀⟩ hT'.2.2.1
      · rw [add_zero]; exact isHalfedgeTree_card_edge_eq hH
    · split_ifs with hT'
      · obtain ⟨e₀, he₀, _⟩ := hL.2.2.2; exact absurd ⟨e₀, he₀⟩ hT'.2.2.2
      · rw [add_zero]; exact isLoopTree_card_edge_eq hL
    · split_ifs with hT'
      · obtain ⟨C, hC, _⟩ := hP.2.2.2.1
        obtain ⟨u, _, p, hp, _⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
        exact absurd hp (Graph.isForest_def.mp hT'.2.1 p)
      · rw [add_zero]; exact isSignedPseudoTree_card_edge_eq hP
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun K _ ↦ hcomp K)
  rw [Finset.sum_add_distrib, ← hE, ← hV, Fintype.card_coe] at hsum
  have htree_cnt : (∑ K : Γ'.toLinkGraph.ConnectedComponent,
      if (Γ'.induceComponent K).IsSignedTree then 1 else 0) = treeCompCount Γ' := by
    dsimp [treeCompCount]
    rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Set.ncard_def]
    rfl
  rw [htree_cnt] at hsum; dsimp [Γ'] at hsum; omega

/-- `F : Set E` is *signed spanning* in `Γ` when every balanced connected component of
`Γ.restrictEdges F` spans an entire connected component of `Γ.toLinkGraph`, and every unbalanced
component of `Γ.toLinkGraph` contains only unbalanced components of `Γ.restrictEdges F`. -/
def IsSignedSpanning (Γ : SignedBidirectedGraph V E) (F : Set E) : Prop :=
  (∀ K : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent,
    ((Γ.restrictEdges F).induceComponent K).IsBalanced →
      ∃ K' : Γ.toLinkGraph.ConnectedComponent, V(K.val) = V(K'.val)) ∧
  (∀ K' : Γ.toLinkGraph.ConnectedComponent,
    ¬ (Γ.induceComponent K').IsBalanced →
      ∀ K : (Γ.restrictEdges F).toLinkGraph.ConnectedComponent,
        V(K.val) ⊆ V(K'.val) → ¬ ((Γ.restrictEdges F).induceComponent K).IsBalanced)

/-- Set of vertices incident to at least one edge of `F : Set E`. -/
def figureVertexSet (Γ : SignedBidirectedGraph V E) (F : Set E) : Set V :=
  {v : V | ∃ e ∈ F, (Γ.edge e).IsIncident v}

/-- `F : Set E` is an *unbalanced figure* of `Γ` if `F` is an unbalanced circle, a singleton
halfedge, or a singleton negative loop. -/
def IsUnbalancedFigure (Γ : SignedBidirectedGraph V E) (F : Set E) : Prop :=
  Γ.IsUnbalancedCircle F ∨
    (∃ (e : E) (v : V), F = {e} ∧ Γ.edge e = .halfedge v) ∨
    (∃ (e : E) (v : V), F = {e} ∧ Γ.edge e = .negLoop v)

/-- `C : Set E` is a *handcuff* (tight when `u = v` and `p = .nil`, loose when `u ≠ v`) if `C` is
the union of two edge-disjoint unbalanced figures `F₁, F₂` meeting in at most the connecting
endpoints and a path `p` in `Γ.toLinkGraph` from `u ∈ Γ.figureVertexSet F₁` to
`v ∈ Γ.figureVertexSet F₂` whose internal vertices lie outside `Γ.figureVertexSet F₁ ∪
Γ.figureVertexSet F₂`. -/
def IsHandcuff (Γ : SignedBidirectedGraph V E) (C : Set E) : Prop :=
  ∃ (F₁ F₂ : Set E) (u v : V) (p : Γ.toLinkGraph.Walk u v),
    Γ.IsUnbalancedFigure F₁ ∧ Γ.IsUnbalancedFigure F₂ ∧ Disjoint F₁ F₂ ∧
    u ∈ Γ.figureVertexSet F₁ ∧ v ∈ Γ.figureVertexSet F₂ ∧
    (∀ z ∈ Γ.figureVertexSet F₁ ∩ Γ.figureVertexSet F₂, z = u ∧ z = v) ∧
    p.IsPath ∧ Disjoint {e | e ∈ p.edges} (F₁ ∪ F₂) ∧
    (∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ Γ.figureVertexSet F₁ ∪ Γ.figureVertexSet F₂) ∧
    C = F₁ ∪ F₂ ∪ {e | e ∈ p.edges}

/-- `C : Set E` is a *signed circuit* of `Γ` if `C` is an inclusion-minimal edge subset whose
restriction `Γ.restrictEdges C` is not a signed pseudo-forest. -/
def IsSignedCircuit (Γ : SignedBidirectedGraph V E) (C : Set E) : Prop :=
  Minimal (fun D : Set E ↦ ¬ (Γ.restrictEdges D).IsSignedPseudoForest) C

/-- Definitional unfolding of `SignedBidirectedGraph.IsSignedCircuit`. -/
theorem isSignedCircuit_def (Γ : SignedBidirectedGraph V E) (C : Set E) :
    Γ.IsSignedCircuit C ↔
      Minimal (fun D : Set E ↦ ¬ (Γ.restrictEdges D).IsSignedPseudoForest) C := Iff.rfl

end ComponentsAndPseudoForests

/-! ### 4. Zaslavsky's Bias Matroid and Invariance -/

section BiasMatroid

variable {V E : Type*} [DecidableEq V]

/-- Zaslavsky's **bias matroid** (signed graphic matroid) `M(Γ, τ)` on edge set `E` with respect to
a biorientation `τ : E → Bool`, represented over `ℚ` by the columns of `Γ.incidenceMatrix τ`. -/
noncomputable def biasMatroid (Γ : SignedBidirectedGraph V E) (τ : E → Bool) : Matroid E :=
  Matroid.vectorMatroid ℚ (fun e v ↦ (Γ.incidenceCol τ e v : ℚ)) Set.univ

/-- The biorientation-independent **signed graphic matroid** `M(Γ)` on `E`. -/
noncomputable def signedMatroid (Γ : SignedBidirectedGraph V E) : Matroid E :=
  Γ.biasMatroid (fun _ ↦ true)

/-- Changing the biorientation `τ` leaves `biasMatroid Γ τ` unchanged. -/
theorem biasMatroid_eq_of_orient (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ τ' : E → Bool) : Γ.biasMatroid τ = Γ.biasMatroid τ' := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  simp only [biasMatroid, Matroid.vectorMatroid_indep_iff, linearIndependent_iff']
  refine and_congr_right fun _ ↦ ?_
  let ε : E → ℚ := fun e ↦ if τ' e = τ e then 1 else -1
  have hcol : ∀ (e : E) (v : V),
      (Γ.incidenceCol τ' e v : ℚ) = ε e * (Γ.incidenceCol τ e v : ℚ) := fun e v ↦ by
    cases h : Γ.edge e with
    | posLink a b =>
      have hab : a ≠ b := Γ.ne_of_posLink h
      rw [incidenceCol_posLink _ _ h, incidenceCol_posLink _ _ h]
      by_cases hva : v = a <;> by_cases hvb : v = b <;>
        cases hτ : τ e <;> cases hτ' : τ' e <;> simp [ε, hτ, hτ', hva, hvb, hab, hab.symm]
    | negLink a b =>
      have hab : a ≠ b := Γ.ne_of_negLink h
      rw [incidenceCol_negLink _ _ h, incidenceCol_negLink _ _ h]
      by_cases hva : v = a <;> by_cases hvb : v = b <;>
        cases hτ : τ e <;> cases hτ' : τ' e <;> simp [ε, hτ, hτ', hva, hvb, hab, hab.symm]
    | negLoop a =>
      rw [incidenceCol_negLoop _ _ h, incidenceCol_negLoop _ _ h]
      by_cases hva : v = a <;> cases hτ : τ e <;> cases hτ' : τ' e <;> simp [ε, hτ, hτ', hva]
    | halfedge a =>
      rw [incidenceCol_halfedge _ _ h, incidenceCol_halfedge _ _ h]
      by_cases hva : v = a <;> cases hτ : τ e <;> cases hτ' : τ' e <;> simp [ε, hτ, hτ', hva]
  have hε_ne : ∀ e : E, ε e ≠ 0 := fun e ↦ by dsimp [ε]; split_ifs <;> norm_num
  refine ⟨fun h s g hsum i hi ↦ ?_, fun h s g hsum i hi ↦ ?_⟩
  · have hsum' : ∑ j ∈ s, (g j * ε j.val) • (fun v : V ↦ (Γ.incidenceCol τ j.val v : ℚ)) = 0 := by
      ext v; have hv := congrFun hsum v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv ⊢
      simpa only [hcol, mul_assoc] using hv
    exact (mul_eq_zero.mp (h s (fun j ↦ g j * ε j.val) hsum' i hi)).resolve_right (hε_ne i.val)
  · have hsum' : ∑ j ∈ s, (g j * ε j.val) • (fun v : V ↦ (Γ.incidenceCol τ' j.val v : ℚ)) = 0 := by
      ext v; have hv := congrFun hsum v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv ⊢
      have hmul : ∀ j : I, g j * ε j.val * (ε j.val * (Γ.incidenceCol τ j.val v : ℚ)) =
          g j * (Γ.incidenceCol τ j.val v : ℚ) := fun j ↦ by dsimp [ε]; split_ifs <;> ring
      simpa only [hcol, hmul] using hv
    exact (mul_eq_zero.mp (h s (fun j ↦ g j * ε j.val) hsum' i hi)).resolve_right (hε_ne i.val)

/-- Every biorientation `τ` yields the canonical `signedMatroid Γ`. -/
@[simp] theorem biasMatroid_eq_signedMatroid (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (τ : E → Bool) : Γ.biasMatroid τ = Γ.signedMatroid :=
  Γ.biasMatroid_eq_of_orient τ (fun _ ↦ true)

/-- Vertex switching preserves `biasMatroid Γ τ`. -/
theorem biasMatroid_switchVertices (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    (S : Set V) (τ : E → Bool) : (Γ.switchVertices S).biasMatroid τ = Γ.biasMatroid τ := by
  rw [← Γ.biasMatroid_eq_of_orient (Γ.switchOrient S τ) τ]
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  simp only [biasMatroid, Matroid.vectorMatroid_indep_iff, linearIndependent_iff']
  refine and_congr_right fun _ ↦ ?_
  have hdiag_ne : ∀ v : V, ((@ite ℤ (v ∈ S) (Classical.propDecidable _) (-1) 1) : ℚ) ≠ 0 :=
    fun v ↦ by split_ifs <;> norm_num
  have hsum_iff : ∀ (s : Finset I) (g : I → ℚ),
      (∑ j ∈ s, g j • (fun v : V ↦ ((Γ.switchVertices S).incidenceCol τ j.val v : ℚ))) = 0 ↔
        (∑ j ∈ s, g j • (fun v : V ↦ (Γ.incidenceCol (Γ.switchOrient S τ) j.val v : ℚ))) = 0 := by
    intro s g
    simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      incidenceCol_switchVertices, Int.cast_mul]
    refine forall_congr' fun v ↦ ?_
    have hmul : (∑ x ∈ s, g x * (((@ite ℤ (v ∈ S) (Classical.propDecidable _) (-1) 1) : ℚ) *
          (Γ.incidenceCol (Γ.switchOrient S τ) x.val v : ℚ))) =
        ((@ite ℤ (v ∈ S) (Classical.propDecidable _) (-1) 1) : ℚ) *
          (∑ x ∈ s, g x * (Γ.incidenceCol (Γ.switchOrient S τ) x.val v : ℚ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hmul, mul_eq_zero, or_iff_right_of_imp fun h ↦ absurd h (hdiag_ne v)]
  simp only [hsum_iff]

end BiasMatroid

end SignedBidirectedGraph

end SignedGraph
