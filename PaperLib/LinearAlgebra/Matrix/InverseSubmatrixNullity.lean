module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Fiedler–Markham Nullity Theorem and Block-Zero Submatrix Rank Bounds

This module proves the **Fiedler–Markham Nullity Theorem** relating the rank of an arbitrary
submatrix `(M⁻¹)_{A, B}` of the inverse of a nonsingular square matrix `M` over a field `K` to the
rank of the complementary submatrix `M_{Bᶜ, Aᶜ}` of `M`, together with the resulting upper bound
`rank ((M⁻¹)_{A, B}) ≤ |X|` whenever `S, X, Z` partition the vertex set `V`, `A ⊆ Z ∪ X`,
`B ⊆ S ∪ X`, and the off-diagonal block `M_{Z, S}` vanishes (even when the pivot `M_{Z, Z}` is
singular).

## Main declarations

* `Matrix.rank_inv_submatrix_add_card`: Fiedler–Markham nullity identity for `Set V` subsets
  `A B : Set V`:
  `(M⁻¹.submatrix Subtype.val Subtype.val).rank + Fintype.card V =`
  `Fintype.card A + Fintype.card B + (M.submatrix Subtype.val Subtype.val).rank` (on `Bᶜ` and `Aᶜ`).
* `Matrix.rank_inv_submatrix_finset_add_card`: `Finset V` formulation of Fiedler–Markham nullity.
* `Matrix.rank_inv_submatrix_union_eq_of_partition_eq_zero`: exact equality
  `(M⁻¹)_{Z ∪ X, S ∪ X}.rank = #X` for a partition `S ⊔ X ⊔ Z = Finset.univ` with `M_{Z, S} = 0`.
* `Matrix.rank_inv_submatrix_le_of_partition_eq_zero`: submatrix rank bound
  `(M⁻¹)_{A, B}.rank ≤ #X` for `A ⊆ Z ∪ X` and `B ⊆ S ∪ X`.
* `Matrix.rank_inv_submatrix_embedding_le_of_partition_eq_zero`: injective-embedding variant of the
  partition rank bound.
* `Matrix.exists_fin_three_rank_inv_submatrix_eq_of_singular_pivot` and
  `Matrix.exists_fin_three_rank_inv_submatrix_gt_of_partition_ne_zero`: `Fin 3` positive witness
  (with singular `M_{Z, Z} = 0` yet exact rank `#X = 1`) and hypothesis-sharpness witness when
  `M_{Z, S} ≠ 0`.

## References

* Antoine Legat, Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability
  -- Full Version*, arXiv:2110.00126 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open Finset

section FiedlerMarkham

private lemma extend_val_mem {V K : Type*} (S : Set V) (u : S → K) (d : V → K)
    {v : V} (hv : v ∈ S) :
    Function.extend Subtype.val u d v = u ⟨v, hv⟩ :=
  Subtype.val_injective.extend_apply u d ⟨v, hv⟩

private lemma extend_val_notMem {V K : Type*} (S : Set V) (u : S → K) (d : V → K)
    {v : V} (hv : v ∉ S) :
    Function.extend Subtype.val u d v = d v :=
  Function.extend_apply' u d v fun ⟨y, hy_eq⟩ ↦ hv (hy_eq ▸ y.property)

private lemma extend_val_add {V K : Type*} [AddCommMonoid K] (S : Set V) (u₁ u₂ : S → K) :
    Function.extend Subtype.val (u₁ + u₂) (0 : V → K) =
      Function.extend Subtype.val u₁ 0 + Function.extend Subtype.val u₂ 0 := by
  ext v
  by_cases hv : v ∈ S
  · simp [extend_val_mem S _ _ hv]
  · simp [extend_val_notMem S _ _ hv]

private lemma extend_val_smul {V K : Type*} [Semiring K] (S : Set V) (c : K) (u : S → K) :
    Function.extend Subtype.val (c • u) (0 : V → K) =
      c • Function.extend Subtype.val u 0 := by
  ext v
  by_cases hv : v ∈ S
  · simp [extend_val_mem S _ _ hv]
  · simp [extend_val_notMem S _ _ hv]

private lemma mulVec_extend_val_apply {K V : Type*} [CommSemiring K] [Fintype V]
    (N : Matrix V V K) (S : Set V) [Fintype S] (u : S → K) (x : V) :
    (N *ᵥ Function.extend Subtype.val u 0) x = ∑ s : S, N x s.val * u s := by
  classical
  have : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp (Equiv.Set.sumCompl S), Fintype.sum_sum_type]
  have h1 : ∑ a : S, N x ((Equiv.Set.sumCompl S) (Sum.inl a)) *
      Function.extend Subtype.val u 0 ((Equiv.Set.sumCompl S) (Sum.inl a)) =
      ∑ s : S, N x s.val * u s :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [Equiv.Set.sumCompl_apply_inl, extend_val_mem S u 0 s.property]
  have h2 : ∑ a : (Sᶜ : Set V), N x ((Equiv.Set.sumCompl S) (Sum.inr a)) *
      Function.extend Subtype.val u 0 ((Equiv.Set.sumCompl S) (Sum.inr a)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      simp [Equiv.Set.sumCompl_apply_inr, extend_val_notMem S u 0 s.property]
  rw [h1, h2, add_zero]

/-- **Fiedler–Markham Nullity Theorem** (`Set` form): for a nonsingular square matrix `M` over a
field `K` and vertex subsets `A, B : Set V` of a finite type `V`,
`(M⁻¹)_{A, B}.rank + |V| = |A| + |B| + M_{Bᶜ, Aᶜ}.rank`, equivalently
`nullity ((M⁻¹)_{A, B}) = nullity (M_{Bᶜ, Aᶜ})`. -/
theorem rank_inv_submatrix_add_card {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
    {M : Matrix V V K} (hM : IsUnit M.det) (A B : Set V)
    [Fintype A] [Fintype B] :
    (M⁻¹.submatrix (Subtype.val : A → V) (Subtype.val : B → V)).rank + Fintype.card V =
      Fintype.card A + Fintype.card B +
        (M.submatrix (Subtype.val : (Bᶜ : Set V) → V) (Subtype.val : (Aᶜ : Set V) → V)).rank := by
  classical
  have : Fintype (Aᶜ : Set V) := Fintype.ofFinite _
  have : Fintype (Bᶜ : Set V) := Fintype.ofFinite _
  let T₁ : (B → K) →ₗ[K] (A → K) :=
    (M⁻¹.submatrix (Subtype.val : A → V) (Subtype.val : B → V)).mulVecLin
  let T₂ : ((Aᶜ : Set V) → K) →ₗ[K] ((Bᶜ : Set V) → K) :=
    (M.submatrix (Subtype.val : (Bᶜ : Set V) → V) (Subtype.val : (Aᶜ : Set V) → V)).mulVecLin
  have hT₁_eq (u : B → K) (a : A) :
      T₁ u a = (M⁻¹ *ᵥ Function.extend Subtype.val u 0) a.val := by
    rw [mulVec_extend_val_apply]
    rfl
  have hT₂_eq (v : (Aᶜ : Set V) → K) (b : (Bᶜ : Set V)) :
      T₂ v b = (M *ᵥ Function.extend Subtype.val v 0) b.val := by
    rw [mulVec_extend_val_apply]
    rfl
  have hext_ker₁ (u : B → K) (hu : u ∈ LinearMap.ker T₁) :
      Function.extend Subtype.val
          (fun a : (Aᶜ : Set V) ↦ (M⁻¹ *ᵥ Function.extend Subtype.val u 0) a.val) 0 =
        M⁻¹ *ᵥ Function.extend Subtype.val u 0 := by
    ext x
    by_cases hx : x ∈ (Aᶜ : Set V)
    · rw [extend_val_mem (Aᶜ : Set V) _ _ hx]
    · have hxA : x ∈ A := by simpa [Set.mem_compl_iff] using hx
      rw [extend_val_notMem (Aᶜ : Set V) _ _ hx]
      have h0 : T₁ u ⟨x, hxA⟩ = 0 := congrFun (LinearMap.mem_ker.mp hu) ⟨x, hxA⟩
      rw [hT₁_eq] at h0
      exact h0.symm
  have hext_ker₂ (v : (Aᶜ : Set V) → K) (hv : v ∈ LinearMap.ker T₂) :
      Function.extend Subtype.val
          (fun b : B ↦ (M *ᵥ Function.extend Subtype.val v 0) b.val) 0 =
        M *ᵥ Function.extend Subtype.val v 0 := by
    ext x
    by_cases hx : x ∈ B
    · rw [extend_val_mem B _ _ hx]
    · have hxBc : x ∈ (Bᶜ : Set V) := hx
      rw [extend_val_notMem B _ _ hx]
      have h0 : T₂ v ⟨x, hxBc⟩ = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨x, hxBc⟩
      rw [hT₂_eq] at h0
      exact h0.symm
  let eKer : LinearMap.ker T₁ ≃ₗ[K] LinearMap.ker T₂ :=
    { toFun u :=
        ⟨fun a ↦ (M⁻¹ *ᵥ Function.extend Subtype.val u.val 0) a.val, by
          rw [LinearMap.mem_ker]; ext b
          rw [hT₂_eq, hext_ker₁ u.val u.property, mulVec_mulVec, mul_nonsing_inv M hM, one_mulVec]
          exact extend_val_notMem B u.val 0 b.property⟩
      invFun v :=
        ⟨fun b ↦ (M *ᵥ Function.extend Subtype.val v.val 0) b.val, by
          rw [LinearMap.mem_ker]; ext a
          rw [hT₁_eq, hext_ker₂ v.val v.property, mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec]
          exact extend_val_notMem (Aᶜ : Set V) v.val 0 (by simp)⟩
      left_inv u := by
        ext b
        dsimp
        rw [hext_ker₁ u.val u.property, mulVec_mulVec, mul_nonsing_inv M hM, one_mulVec,
          extend_val_mem B u.val 0 b.property]
      right_inv v := by
        ext a
        dsimp
        rw [hext_ker₂ v.val v.property, mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec,
          extend_val_mem (Aᶜ : Set V) v.val 0 a.property]
      map_add' u₁ u₂ := by
        ext a
        simp [extend_val_add, mulVec_add]
      map_smul' c u := by
        ext a
        simp [extend_val_smul, mulVec_smul] }
  have hker : Module.finrank K (LinearMap.ker T₁) = Module.finrank K (LinearMap.ker T₂) :=
    LinearEquiv.finrank_eq eKer
  have hr₁ := T₁.finrank_range_add_finrank_ker
  have hr₂ := T₂.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hr₁ hr₂
  have hcardA : Fintype.card A + Fintype.card (Aᶜ : Set V) = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.Set.sumCompl A)
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  change Module.finrank K (LinearMap.range T₁) + Fintype.card V =
    Fintype.card A + Fintype.card B + Module.finrank K (LinearMap.range T₂)
  omega

/-- **Fiedler–Markham Nullity Theorem** (`Finset` form): for a nonsingular square matrix `M` over
a field `K` and finite vertex subsets `A, B : Finset V`,
`(M⁻¹)_{A, B}.rank + |V| = #A + #B + M_{Bᶜ, Aᶜ}.rank`. -/
theorem rank_inv_submatrix_finset_add_card {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
    {M : Matrix V V K} (hM : IsUnit M.det) (A B : Finset V) :
    (M⁻¹.submatrix (Subtype.val : A → V) (Subtype.val : B → V)).rank + Fintype.card V =
      #A + #B +
        (M.submatrix (Subtype.val : (Bᶜ : Finset V) → V)
          (Subtype.val : (Aᶜ : Finset V) → V)).rank := by
  let eA : A ≃ ↥(A : Set V) := Equiv.subtypeEquivRight (by simp)
  let eB : B ≃ ↥(B : Set V) := Equiv.subtypeEquivRight (by simp)
  let eAc : (Aᶜ : Finset V) ≃ ↥((A : Set V)ᶜ : Set V) := Equiv.subtypeEquivRight (by simp)
  let eBc : (Bᶜ : Finset V) ≃ ↥((B : Set V)ᶜ : Set V) := Equiv.subtypeEquivRight (by simp)
  have hrank_inv :
      (M⁻¹.submatrix (Subtype.val : A → V) (Subtype.val : B → V)).rank =
        (M⁻¹.submatrix (Subtype.val : ↥(A : Set V) → V)
          (Subtype.val : ↥(B : Set V) → V)).rank := by
    have hsub : M⁻¹.submatrix (Subtype.val : A → V) (Subtype.val : B → V) =
        (M⁻¹.submatrix (Subtype.val : ↥(A : Set V) → V)
          (Subtype.val : ↥(B : Set V) → V)).submatrix eA eB := by
      ext a b
      rfl
    rw [hsub, rank_submatrix]
  have hrank_compl :
      (M.submatrix (Subtype.val : (Bᶜ : Finset V) → V) (Subtype.val : (Aᶜ : Finset V) → V)).rank =
        (M.submatrix (Subtype.val : ↥((B : Set V)ᶜ : Set V) → V)
          (Subtype.val : ↥((A : Set V)ᶜ : Set V) → V)).rank := by
    have hsub : M.submatrix (Subtype.val : (Bᶜ : Finset V) → V)
          (Subtype.val : (Aᶜ : Finset V) → V) =
        (M.submatrix (Subtype.val : ↥((B : Set V)ᶜ : Set V) → V)
          (Subtype.val : ↥((A : Set V)ᶜ : Set V) → V)).submatrix eBc eAc := by
      ext b a
      rfl
    rw [hsub, rank_submatrix]
  have hcardA : Fintype.card ↥(A : Set V) = #A := by
    rw [← Fintype.card_congr eA, Fintype.card_coe]
  have hcardB : Fintype.card ↥(B : Set V) = #B := by
    rw [← Fintype.card_congr eB, Fintype.card_coe]
  rw [hrank_inv, hrank_compl, ← hcardA, ← hcardB]
  exact rank_inv_submatrix_add_card hM (A : Set V) (B : Set V)

end FiedlerMarkham

section PartitionRankBounds

/-- **Exact block-rank identity under a zero complementary block**: if `S, X, Z : Finset V`
partition `Finset.univ` and `M_{Z, S} = 0` for an invertible matrix `M` over a field `K`, then
`(M⁻¹)_{Z ∪ X, S ∪ X}` has exact rank `#X`. -/
theorem rank_inv_submatrix_union_eq_of_partition_eq_zero {K V : Type*} [Field K] [Fintype V]
    [DecidableEq V] {M : Matrix V V K} (hM : IsUnit M.det) {S X Z : Finset V}
    (hSX : Disjoint S X) (hSZ : Disjoint S Z) (hXZ : Disjoint X Z)
    (hpart : S ∪ X ∪ Z = Finset.univ)
    (hzero : M.submatrix (Subtype.val : Z → V) (Subtype.val : S → V) = 0) :
    (M⁻¹.submatrix (Subtype.val : (Z ∪ X : Finset V) → V)
      (Subtype.val : (S ∪ X : Finset V) → V)).rank = #X := by
  have hZXc : ((Z ∪ X : Finset V)ᶜ : Finset V) = S := by
    ext v
    have hv : v ∈ S ∪ X ∪ Z := hpart ▸ Finset.mem_univ v
    simp only [Finset.mem_compl, Finset.mem_union] at hv ⊢
    constructor
    · intro hnot
      rcases hv with (hvS | hvX) | hvZ
      · exact hvS
      · exact (hnot (Or.inr hvX)).elim
      · exact (hnot (Or.inl hvZ)).elim
    · intro hvS h
      rcases h with hvZ | hvX
      · exact Finset.disjoint_left.mp hSZ hvS hvZ
      · exact Finset.disjoint_left.mp hSX hvS hvX
  have hSXc : ((S ∪ X : Finset V)ᶜ : Finset V) = Z := by
    ext v
    have hv : v ∈ S ∪ X ∪ Z := hpart ▸ Finset.mem_univ v
    simp only [Finset.mem_compl, Finset.mem_union] at hv ⊢
    constructor
    · intro hnot
      rcases hv with (hvS | hvX) | hvZ
      · exact (hnot (Or.inl hvS)).elim
      · exact (hnot (Or.inr hvX)).elim
      · exact hvZ
    · intro hvZ h
      rcases h with hvS | hvX
      · exact Finset.disjoint_left.mp hSZ hvS hvZ
      · exact Finset.disjoint_left.mp hXZ hvX hvZ
  have hfm := rank_inv_submatrix_finset_add_card hM (Z ∪ X) (S ∪ X)
  have hcompl_rank :
      (M.submatrix (Subtype.val : ((S ∪ X : Finset V)ᶜ : Finset V) → V)
        (Subtype.val : ((Z ∪ X : Finset V)ᶜ : Finset V) → V)).rank = 0 := by
    let eB : ((S ∪ X : Finset V)ᶜ : Finset V) ≃ Z :=
      Equiv.subtypeEquivRight fun v ↦ by rw [hSXc]
    let eA : ((Z ∪ X : Finset V)ᶜ : Finset V) ≃ S :=
      Equiv.subtypeEquivRight fun v ↦ by rw [hZXc]
    have hsub : M.submatrix (Subtype.val : ((S ∪ X : Finset V)ᶜ : Finset V) → V)
          (Subtype.val : ((Z ∪ X : Finset V)ᶜ : Finset V) → V) =
        (M.submatrix (Subtype.val : Z → V) (Subtype.val : S → V)).submatrix eB eA := by
      ext b a
      rfl
    rw [hsub, hzero]
    simp [Matrix.submatrix_zero]
  have hcard_univ : Fintype.card V = #S + #X + #Z := by
    rw [← Finset.card_univ, ← hpart, Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hSZ, hXZ⟩),
      Finset.card_union_of_disjoint hSX]
  have hcard_ZX : #(Z ∪ X) = #Z + #X := Finset.card_union_of_disjoint hXZ.symm
  have hcard_SX : #(S ∪ X) = #S + #X := Finset.card_union_of_disjoint hSX
  omega

/-- **Partition zero-block rank upper bound**: if `S, X, Z : Finset V` partition `Finset.univ`,
`A ⊆ Z ∪ X`, `B ⊆ S ∪ X`, `M` is invertible over `K`, and `M_{Z, S} = 0`, then
`(M⁻¹)_{A, B}.rank ≤ #X`. -/
theorem rank_inv_submatrix_le_of_partition_eq_zero {K V : Type*} [Field K] [Fintype V]
    [DecidableEq V] {M : Matrix V V K} (hM : IsUnit M.det) {S X Z A B : Finset V}
    (hSX : Disjoint S X) (hSZ : Disjoint S Z) (hXZ : Disjoint X Z)
    (hpart : S ∪ X ∪ Z = Finset.univ) (hA : A ⊆ Z ∪ X) (hB : B ⊆ S ∪ X)
    (hzero : M.submatrix (Subtype.val : Z → V) (Subtype.val : S → V) = 0) :
    (M⁻¹.submatrix (Subtype.val : A → V) (Subtype.val : B → V)).rank ≤ #X := by
  have hsub :
      M⁻¹.submatrix (Subtype.val : A → V) (Subtype.val : B → V) =
        (M⁻¹.submatrix (Subtype.val : (Z ∪ X : Finset V) → V)
          (Subtype.val : (S ∪ X : Finset V) → V)).submatrix
          (fun a : A ↦ ⟨a.val, hA a.property⟩) (fun b : B ↦ ⟨b.val, hB b.property⟩) := by
    ext a b
    rfl
  rw [hsub]
  exact (rank_submatrix_le _ _ _).trans_eq
    (rank_inv_submatrix_union_eq_of_partition_eq_zero hM hSX hSZ hXZ hpart hzero)

/-- **Embedding form of the partition zero-block rank bound**: if `ιA : α ↪ V` has range in
`Z ∪ X` and `ιB : β ↪ V` has range in `S ∪ X`, with `M_{Z, S} = 0` and `IsUnit M.det`, then
`(M⁻¹.submatrix ιA ιB).rank ≤ #X`. -/
theorem rank_inv_submatrix_embedding_le_of_partition_eq_zero {K V α β : Type*} [Field K]
    [Fintype V] [DecidableEq V] {M : Matrix V V K} (hM : IsUnit M.det)
    {S X Z : Finset V} (hSX : Disjoint S X) (hSZ : Disjoint S Z) (hXZ : Disjoint X Z)
    (hpart : S ∪ X ∪ Z = Finset.univ) (ιA : α ↪ V) (ιB : β ↪ V)
    (hA : ∀ a, ιA a ∈ Z ∪ X) (hB : ∀ b, ιB b ∈ S ∪ X)
    (hzero : M.submatrix (Subtype.val : Z → V) (Subtype.val : S → V) = 0) :
    (M⁻¹.submatrix ιA ιB).rank ≤ #X := by
  have : Finite β := Finite.of_injective ιB ιB.injective
  have hsub :
      M⁻¹.submatrix ιA ιB =
        (M⁻¹.submatrix (Subtype.val : (Z ∪ X : Finset V) → V)
          (Subtype.val : (S ∪ X : Finset V) → V)).submatrix
          (fun a : α ↦ ⟨ιA a, hA a⟩) (fun b : β ↦ ⟨ιB b, hB b⟩) := by
    ext a b
    rfl
  rw [hsub]
  exact (rank_submatrix_le _ _ _).trans_eq
    (rank_inv_submatrix_union_eq_of_partition_eq_zero hM hSX hSZ hXZ hpart hzero)

end PartitionRankBounds

section Witnesses

/-- **Positive `Fin 3` witness with singular pivot block**: over any field `K`, there exist a
matrix `M : Matrix (Fin 3) (Fin 3) K` with `IsUnit M.det` and a partition `S, X, Z` with
`#X = 1`, `M_{Z, S} = 0`, and `M_{Z, Z} = 0` (singular pivot block), yet `(M⁻¹)_{Z, S}` attains
rank `1 = #X`. -/
theorem exists_fin_three_rank_inv_submatrix_eq_of_singular_pivot (K : Type*) [Field K] :
    ∃ (M : Matrix (Fin 3) (Fin 3) K) (S X Z : Finset (Fin 3)),
      Disjoint S X ∧ Disjoint S Z ∧ Disjoint X Z ∧ S ∪ X ∪ Z = Finset.univ ∧
      IsUnit M.det ∧
      M.submatrix (Subtype.val : Z → Fin 3) (Subtype.val : S → Fin 3) = 0 ∧
      M.submatrix (Subtype.val : Z → Fin 3) (Subtype.val : Z → Fin 3) = 0 ∧
      (M⁻¹.submatrix (Subtype.val : Z → Fin 3) (Subtype.val : S → Fin 3)).rank = #X ∧
      #X = 1 := by
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 0 then -1
    else if i = 1 ∧ j = 1 then 1
    else if i = 2 ∧ j = 1 then -1
    else 0
  let Minv : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1
    else if i = 0 ∧ j = 2 then -1
    else if i = 1 ∧ j = 2 then -1
    else if i = 2 ∧ j = 0 then 1
    else 0
  have hmul : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [M]
  have hM : IsUnit M.det := by
    rw [hdet]
    exact isUnit_one
  have hMinv : M⁻¹ = Minv := Matrix.inv_eq_right_inv hmul
  refine ⟨M, {0}, {1}, {2}, by decide, by decide, by decide, by decide, hM, ?_, ?_, ?_, rfl⟩
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Finset.mem_singleton] at hi hj
    subst hi hj
    simp [M]
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Finset.mem_singleton] at hi hj
    subst hi hj
    simp [M]
  · let e1 : ({2} : Finset (Fin 3)) ≃ Fin 1 :=
      { toFun _ := 0
        invFun _ := ⟨2, by simp⟩
        left_inv := fun ⟨i, hi⟩ ↦ by simp only [Finset.mem_singleton] at hi; subst hi; rfl
        right_inv := fun j ↦ Fin.ext (by omega) }
    let e2 : ({0} : Finset (Fin 3)) ≃ Fin 1 :=
      { toFun _ := 0
        invFun _ := ⟨0, by simp⟩
        left_inv := fun ⟨i, hi⟩ ↦ by simp only [Finset.mem_singleton] at hi; subst hi; rfl
        right_inv := fun j ↦ Fin.ext (by omega) }
    have hsub : M⁻¹.submatrix (Subtype.val : ({2} : Finset (Fin 3)) → Fin 3)
        (Subtype.val : ({0} : Finset (Fin 3)) → Fin 3) =
        (1 : Matrix (Fin 1) (Fin 1) K).submatrix e1 e2 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Finset.mem_singleton] at hi hj
      subst hi hj
      simp [hMinv, Minv, e1, e2]
    rw [hsub, rank_submatrix, rank_one, Fintype.card_fin, Finset.card_singleton]

/-- **Hypothesis-sharpness `Fin 3` witness**: when `M_{Z, S} ≠ 0`, the upper bound
`(M⁻¹)_{Z ∪ X, S ∪ X}.rank ≤ #X` can fail strictly (`rank = 2 > 1 = #X`). -/
theorem exists_fin_three_rank_inv_submatrix_gt_of_partition_ne_zero (K : Type*) [Field K] :
    ∃ (M : Matrix (Fin 3) (Fin 3) K) (S X Z : Finset (Fin 3)),
      Disjoint S X ∧ Disjoint S Z ∧ Disjoint X Z ∧ S ∪ X ∪ Z = Finset.univ ∧
      IsUnit M.det ∧
      M.submatrix (Subtype.val : Z → Fin 3) (Subtype.val : S → Fin 3) ≠ 0 ∧
      #X < (M⁻¹.submatrix (Subtype.val : (Z ∪ X : Finset (Fin 3)) → Fin 3)
        (Subtype.val : (S ∪ X : Finset (Fin 3)) → Fin 3)).rank := by
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 1 then 1
    else if i = 2 ∧ j = 0 then 1
    else 0
  have hmul : M * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply]
  have hdet : M.det = -1 := by
    rw [Matrix.det_fin_three]
    simp [M]
  have hM : IsUnit M.det := by
    rw [hdet]
    exact isUnit_one.neg
  have hMinv : M⁻¹ = M := Matrix.inv_eq_right_inv hmul
  refine ⟨M, {0}, {1}, {2}, by decide, by decide, by decide, by decide, hM, ?_, ?_⟩
  · intro h0
    have hentry := congrFun (congrFun h0 ⟨2, by simp⟩) ⟨0, by simp⟩
    simp [M] at hentry
  · let eA : Fin 2 ≃ ({2} ∪ {1} : Finset (Fin 3)) :=
      { toFun x := if x = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        invFun x := if x.val = 1 then 0 else 1
        left_inv x := by fin_cases x <;> rfl
        right_inv x := by
          rcases x with ⟨x, hx⟩
          fin_cases x <;> simp at hx ⊢ }
    let eB : Fin 2 ≃ ({0} ∪ {1} : Finset (Fin 3)) :=
      { toFun x := if x = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
        invFun x := if x.val = 0 then 0 else 1
        left_inv x := by fin_cases x <;> rfl
        right_inv x := by
          rcases x with ⟨x, hx⟩
          fin_cases x <;> simp at hx ⊢ }
    have hreidx :
        (M⁻¹.submatrix (Subtype.val : ({2} ∪ {1} : Finset (Fin 3)) → Fin 3)
          (Subtype.val : ({0} ∪ {1} : Finset (Fin 3)) → Fin 3)).submatrix eA eB =
          Matrix.of fun i j : Fin 2 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 : K) else 0 := by
      ext i j
      have hA (x : Fin 2) : (eA x).val = if x = 0 then 1 else 2 := by fin_cases x <;> rfl
      have hB (x : Fin 2) : (eB x).val = if x = 0 then 0 else 1 := by fin_cases x <;> rfl
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hMinv, hA, hB]
      fin_cases i <;> fin_cases j <;> simp [M]
    have hdet2 :
        ((M⁻¹.submatrix (Subtype.val : ({2} ∪ {1} : Finset (Fin 3)) → Fin 3)
          (Subtype.val : ({0} ∪ {1} : Finset (Fin 3)) → Fin 3)).submatrix eA eB).det ≠ 0 := by
      rw [hreidx, Matrix.det_fin_two]
      simp
    have hrank2 :
        (M⁻¹.submatrix (Subtype.val : ({2} ∪ {1} : Finset (Fin 3)) → Fin 3)
          (Subtype.val : ({0} ∪ {1} : Finset (Fin 3)) → Fin 3)).rank = 2 := by
      rw [← rank_submatrix _ eA eB, rank_of_det_ne_zero hdet2, Fintype.card_fin]
    rw [hrank2, Finset.card_singleton]
    norm_num

end Witnesses

end Matrix
