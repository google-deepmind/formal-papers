module

public import PaperLib.Combinatorics.Additive.SubtensorRank.BoundedSubtensor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# High-Rank Disjoint Subtensors of High-Essential-Partition-Rank Tensors

Proves T. Karam's disjoint-subtensor theorem (2026, Theorem 1.5) in `TensorRank.DisjointSubtensor`:
every order-`d` tensor (`d ≥ 2`) over a field of sufficiently large `essentialPartitionRank` has
`disjointPartitionRank ≥ l` (`exists_essentialPartitionRank_bound_of_disjointPartitionRank`),
via vertex deletion (`essentialPartitionRank_le_delete_finset`) and Schur-complement disjoint
flattening (`essentialPartitionRank_le_of_disjoint_flattening`).
-/

@[expose] public section

open Finset Function PaperLib PaperLib.Function
open scoped BigOperators Matrix

universe u v

namespace TensorRank.DisjointSubtensor

/-! ### 1. Vertex-deletion and algebraic bounds for essential partition rank -/

private lemma partitionRank_le_of_vanish_off_finset {d : ℕ} (hd : 2 ≤ d) {K : Type u}
    [CommRing K] {α : Type v} [Finite α] (Z : Finset α)
    (E : (Fin d → α) → K) (hE : ∀ x : Fin d → α, (∀ i, x i ∉ Z) → E x = 0) :
    Function.partitionRank E ≤ d * Z.card := by
  classical
  have instFinA : Fintype α := Fintype.ofFinite α
  have hcard_d : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  let piece : Fin d → α → (Fin d → α) → K := fun i z x ↦
    (if x i = z then (1 : K) else 0) *
      (if ∀ j : {j : Fin d // j ≠ i}, j.val < i → x j.val ∉ Z then
        E (Function.insertCoord i z (fun j ↦ x j.val))
      else 0)
  have hpiece_pr : ∀ (i : Fin d) (z : α), Function.partitionRank (piece i z) ≤ 1 := fun i z ↦ by
    have hms : Function.IsModeSlice i (piece i z) :=
      ⟨fun xi ↦ if xi = z then 1 else 0,
        fun xrest ↦ if ∀ j : {j : Fin d // j ≠ i}, j.val < i → xrest j ∉ Z then
          E (Function.insertCoord i z xrest) else 0,
        fun _ ↦ rfl⟩
    exact (hms.isPartitionRankOne hcard_d).hasPartitionRankLe_one.partitionRank_le
  have hE_eq : E = ∑ i : Fin d, ∑ z ∈ Z, piece i z := by
    funext x
    simp only [Finset.sum_apply]
    by_cases hall : ∀ i : Fin d, x i ∉ Z
    · rw [hE x hall]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun z hz ↦ ?_
      have hne : x i ≠ z := fun heq ↦ hall i (heq ▸ hz)
      simp [piece, hne]
    · push Not at hall
      let Sx : Finset (Fin d) := Finset.univ.filter fun i ↦ x i ∈ Z
      have hSx_ne : Sx.Nonempty := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let imin : Fin d := Sx.min' hSx_ne
      have himin_Z : x imin ∈ Z := (Finset.mem_filter.mp (Finset.min'_mem Sx hSx_ne)).2
      have hlt_not_Z : ∀ j : Fin d, j < imin → x j ∉ Z := fun j hj hjZ ↦
        not_le_of_gt hj (Finset.min'_le Sx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjZ⟩))
      rw [Finset.sum_eq_single imin]
      · rw [Finset.sum_eq_single (x imin)]
        · have hcond : ∀ j : {j : Fin d // j ≠ imin}, j.val < imin → x j.val ∉ Z :=
            fun j hj ↦ hlt_not_Z j.val hj
          have hupd : Function.insertCoord imin (x imin) (fun j ↦ x j.val) = x := by
            rw [← Function.update_eq_insertCoord, Function.update_eq_self]
          dsimp only [piece]
          rw [ite_eq_left rfl, ite_eq_left hcond, one_mul, hupd]
        · intro z _ hzne
          simp [piece, hzne.symm]
        · intro hnot
          exact (hnot himin_Z).elim
      · intro i _ hine
        rcases lt_or_gt_of_ne hine with hlt | hgt
        · refine Finset.sum_eq_zero fun z hz ↦ ?_
          have hxi : x i ∉ Z := hlt_not_Z i hlt
          have hne : x i ≠ z := fun heq ↦ hxi (heq ▸ hz)
          simp [piece, hne]
        · refine Finset.sum_eq_zero fun z _ ↦ ?_
          have hnot_cond : ¬ ∀ j : {j : Fin d // j ≠ i}, j.val < i → x j.val ∉ Z := fun hc ↦
            hc ⟨imin, ne_of_lt hgt⟩ hgt himin_Z
          dsimp only [piece]
          rw [ite_eq_right hnot_cond, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ imin)).elim
  rw [hE_eq]
  calc Function.partitionRank (∑ i : Fin d, ∑ z ∈ Z, piece i z)
      ≤ ∑ i : Fin d, Function.partitionRank (∑ z ∈ Z, piece i z) :=
        Function.partitionRank_sum_le Finset.univ _
    _ ≤ ∑ i : Fin d, ∑ z ∈ Z, Function.partitionRank (piece i z) :=
        Finset.sum_le_sum fun i _ ↦ Function.partitionRank_sum_le Z _
    _ ≤ ∑ _i : Fin d, ∑ _z ∈ Z, 1 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun z _ ↦ hpiece_pr i z
    _ = d * Z.card := by simp

/-- **Vertex-deletion bound for essential partition rank**: deleting a finite vertex set
`Z : Finset α` from an order-`d` tensor (`d ≥ 2`) decreases `essentialPartitionRank` by at most
`d * Z.card`. -/
theorem essentialPartitionRank_le_delete_finset {d : ℕ} (hd : 2 ≤ d) {K : Type u} [Field K]
    {α : Type v} [Finite α] (Z : Finset α) (T : (Fin d → α) → K) :
    essentialPartitionRank T ≤
      essentialPartitionRank (fun y : Fin d → {a : α // a ∉ Z} ↦ T (fun i ↦ (y i).val)) +
        d * Z.card := by
  classical
  have instFinA : Fintype α := Fintype.ofFinite α
  let T_sub : (Fin d → {a : α // a ∉ Z}) → K := fun y ↦ T (fun i ↦ (y i).val)
  by_cases hex : ∃ a₀ : α, a₀ ∉ Z
  · obtain ⟨a₀, ha₀⟩ := hex
    obtain ⟨V_sub, hV_sub, hpr_sub⟩ :=
      essentialPartitionRank_le_iff.mp (le_refl (essentialPartitionRank T_sub))
    let ρ : α → {a : α // a ∉ Z} := fun a ↦ if ha : a ∉ Z then ⟨a, ha⟩ else ⟨a₀, ha₀⟩
    let V : (Fin d → α) → K := fun x ↦ if ∀ i, x i ∉ Z then V_sub (fun i ↦ ρ (x i)) else 0
    have hV_diag : IsDiagSupported V := isDiagSupported_iff.mpr fun x hx ↦ by
      change (if ∀ i, x i ∉ Z then V_sub (fun i ↦ ρ (x i)) else 0) = 0
      split_ifs with hall
      · refine isDiagSupported_iff.mp hV_sub (fun i ↦ ρ (x i)) fun i₁ i₂ heq ↦ hx ?_
        have h1 : (ρ (x i₁)).val = x i₁ := by simp [ρ, hall i₁]
        have h2 : (ρ (x i₂)).val = x i₂ := by simp [ρ, hall i₂]
        exact h1.symm.trans ((congrArg Subtype.val heq).trans h2)
      · rfl
    let U₀ : (Fin d → α) → K := fun x ↦ (T_sub + V_sub) (fun i ↦ ρ (x i))
    have hU₀_pr : Function.partitionRank U₀ ≤ essentialPartitionRank T_sub :=
      (Function.partitionRank_comp_le (T_sub + V_sub) (fun _ ↦ ρ)).trans hpr_sub
    let E : (Fin d → α) → K := T + V - U₀
    have hE_off : ∀ x : Fin d → α, (∀ i, x i ∉ Z) → E x = 0 := fun x hall ↦ by
      have hρ : (fun i ↦ (ρ (x i)).val) = x := funext fun i ↦ by simp [ρ, hall i]
      simp [E, V, U₀, T_sub, hall, hρ]
    have hE_pr : Function.partitionRank E ≤ d * Z.card :=
      partitionRank_le_of_vanish_off_finset hd Z E hE_off
    refine essentialPartitionRank_le_iff.mpr ⟨V, hV_diag, ?_⟩
    have hTV_eq : T + V = U₀ + E := funext fun x ↦ by simp [E]
    rw [hTV_eq]
    exact (Function.partitionRank_add_le U₀ E).trans (Nat.add_le_add hU₀_pr hE_pr)
  · push Not at hex
    have hZ_univ : Z = Finset.univ := Finset.eq_univ_iff_forall.mpr hex
    have hcard_Z : Fintype.card α = Z.card := by rw [hZ_univ, Finset.card_univ]
    have hcard_d : 2 ≤ Fintype.card (Fin d) := by simpa using hd
    let i0 : Fin d := ⟨0, by omega⟩
    have hflat_le : Function.modeFlatteningRank i0 T ≤ Fintype.card α := by
      rw [Function.modeFlatteningRank_eq_finrank_span_coordLine]
      exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card K)
    have hpr_le : Function.partitionRank T ≤ Z.card :=
      (Function.partitionRank_le_modeFlatteningRank hcard_d i0 T).trans
        (hflat_le.trans_eq hcard_Z)
    have hepr_le : essentialPartitionRank T ≤ Z.card :=
      (essentialPartitionRank_le_partitionRank T).trans hpr_le
    have hZ_le : Z.card ≤ d * Z.card := Nat.le_mul_of_pos_left Z.card (by omega)
    omega

private lemma essentialPartitionRank_zero_eq {d : ℕ} {K : Type u} [CommSemiring K]
    {α : Type v} : essentialPartitionRank (0 : (Fin d → α) → K) = 0 :=
  Nat.eq_zero_of_le_zero
    ((essentialPartitionRank_le_partitionRank 0).trans_eq Function.partitionRank_zero)

private lemma essentialPartitionRank_add_le {d : ℕ} {K : Type u} [CommSemiring K]
    {α : Type v} [Finite α] (S T : (Fin d → α) → K) :
    essentialPartitionRank (S + T) ≤ essentialPartitionRank S + essentialPartitionRank T := by
  obtain ⟨VS, hVS, hS⟩ := essentialPartitionRank_le_iff.mp (le_refl (essentialPartitionRank S))
  obtain ⟨VT, hVT, hT⟩ := essentialPartitionRank_le_iff.mp (le_refl (essentialPartitionRank T))
  refine essentialPartitionRank_le_iff.mpr ⟨VS + VT, isDiagSupported_iff.mpr fun x hx ↦ by
    simp [isDiagSupported_iff.mp hVS x hx, isDiagSupported_iff.mp hVT x hx], ?_⟩
  have hrew : S + T + (VS + VT) = (S + VS) + (T + VT) := add_add_add_comm S T VS VT
  rw [hrew]
  exact (Function.partitionRank_add_le _ _).trans (Nat.add_le_add hS hT)

private lemma essentialPartitionRank_smul_le {d : ℕ} (hd : 2 ≤ d) {K : Type u} [CommSemiring K]
    {α : Type v} [Finite α] (c : K) (T : (Fin d → α) → K) :
    essentialPartitionRank (c • T) ≤ essentialPartitionRank T := by
  obtain ⟨V, hV, hT⟩ := essentialPartitionRank_le_iff.mp (le_refl (essentialPartitionRank T))
  refine essentialPartitionRank_le_iff.mpr
    ⟨c • V, isDiagSupported_iff.mpr fun x hx ↦ by simp [isDiagSupported_iff.mp hV x hx], ?_⟩
  rw [← smul_add]
  exact (partitionRank_smul_le hd c (T + V)).trans hT

private lemma essentialPartitionRank_sub_le {d : ℕ} (hd : 2 ≤ d) {K : Type u} [CommRing K]
    {α : Type v} [Finite α] (S T : (Fin d → α) → K) :
    essentialPartitionRank (S - T) ≤ essentialPartitionRank S + essentialPartitionRank T := by
  have hneg : -T = (-1 : K) • T := funext fun x ↦ by simp
  rw [sub_eq_add_neg, hneg]
  exact (essentialPartitionRank_add_le S ((-1 : K) • T)).trans
    (Nat.add_le_add_left (essentialPartitionRank_smul_le hd (-1 : K) T) _)

private lemma essentialPartitionRank_comp_injective {d : ℕ} {K : Type u} [CommSemiring K]
    {α β : Type v} [Finite α] (φ : β → α) (hφ : Function.Injective φ)
    (T : (Fin d → α) → K) :
    essentialPartitionRank (fun y : Fin d → β ↦ T (fun i ↦ φ (y i))) ≤
      essentialPartitionRank T := by
  obtain ⟨V, hV, hT⟩ := essentialPartitionRank_le_iff.mp (le_refl (essentialPartitionRank T))
  refine essentialPartitionRank_le_iff.mpr ⟨fun y ↦ V (fun i ↦ φ (y i)),
    isDiagSupported_iff.mpr fun y hy ↦ isDiagSupported_iff.mp hV _ (hφ.comp hy), ?_⟩
  exact (Function.partitionRank_comp_le (T + V) (fun _ ↦ φ)).trans hT

private lemma essentialPartitionRank_delete_set_le {d : ℕ} (hd : 2 ≤ d) {K : Type u} [Field K]
    {α : Type v} [Finite α] (S : Set α) {B : ℕ}
    (hcard : ∀ [DecidableEq α] [Fintype S], S.toFinset.card ≤ B) (T : (Fin d → α) → K) :
    essentialPartitionRank T ≤
      essentialPartitionRank (fun y : Fin d → {a : α // a ∉ S} ↦ T (fun i ↦ (y i).val)) +
        d * B := by
  classical
  have instFinA : Fintype α := Fintype.ofFinite α
  let Z : Finset α := S.toFinset
  have hZcard : Z.card ≤ B := hcard
  have hdel := essentialPartitionRank_le_delete_finset hd Z T
  let φ : {a : α // a ∉ Z} → {a : α // a ∉ S} :=
    fun a ↦ ⟨a.val, fun haS ↦ a.property (S.mem_toFinset.mpr haS)⟩
  have hφ_inj : Function.Injective φ := fun a₁ a₂ heq ↦
    Subtype.ext (congrArg (Subtype.val : {a : α // a ∉ S} → α) heq)
  have hcomp := essentialPartitionRank_comp_injective φ hφ_inj
    (fun y : Fin d → {a : α // a ∉ S} ↦ T (fun i ↦ (y i).val))
  exact hdel.trans (Nat.add_le_add hcomp (Nat.mul_le_mul_left d hZcard))

/-! ### 2. Schur-complement disjoint flattening bound -/

/-- **Schur-complement disjoint flattening bound**: if an order-`d` tensor `T` (`d ≥ 2`) over a
field `K` satisfies `modeFlatteningRank 0 (T|_X) ≤ R` for every pairwise disjoint family
`X : Fin d → Finset α`, then `essentialPartitionRank T ≤ (d ^ 2 + 1) * R`. -/
theorem essentialPartitionRank_le_of_disjoint_flattening {d : ℕ} (hd : 2 ≤ d)
    {K : Type u} [Field K] {α : Type v} [Finite α] (R : ℕ) (T : (Fin d → α) → K)
    (hflat : ∀ X : Fin d → Finset α, Pairwise (Disjoint on X) →
      Function.modeFlatteningRank (⟨0, by omega⟩ : Fin d)
        (fun x : ∀ i, X i ↦ T (fun i ↦ (x i).val)) ≤ R) :
    essentialPartitionRank T ≤ (d ^ 2 + 1) * R := by
  classical
  have instFinA : Fintype α := Fintype.ofFinite α
  let i0 : Fin d := ⟨0, by omega⟩
  have hcard_d : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  let S : Finset (Fin d → Finset α) :=
    Finset.univ.filter fun X : Fin d → Finset α ↦ Pairwise (Disjoint on X)
  have hS_ne : S.Nonempty := ⟨fun _ ↦ ∅, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun _ _ _ ↦ Finset.disjoint_empty_left _⟩⟩
  obtain ⟨X0, hX0_mem, hmax⟩ := Finset.exists_max_image S
    (fun X ↦ Function.modeFlatteningRank i0 (fun x : ∀ i, X i ↦ T (fun i ↦ (x i).val))) hS_ne
  have hdisj0 : Pairwise (Disjoint on X0) := (Finset.mem_filter.mp hX0_mem).2
  let TX0 : (∀ i, X0 i) → K := fun x ↦ T (fun i ↦ (x i).val)
  let instFinRest0 : Fintype ((j : {j : Fin d // j ≠ i0}) → X0 j.val) := Fintype.ofFinite _
  let A0 : Matrix (X0 i0) ((j : {j : Fin d // j ≠ i0}) → X0 j.val) K :=
    Function.flatteningMatrix i0 TX0
  set r0 := A0.rank with hr0_def
  have hr0_eq : Function.modeFlatteningRank i0 TX0 = r0 :=
    Function.modeFlatteningRank_def i0 TX0
  have hr0_le : r0 ≤ R := hr0_eq ▸ hflat X0 hdisj0
  obtain ⟨f0, g0, hdet⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := A0) (p := r0).mp le_rfl
  let f : Fin r0 → α := fun u ↦ (f0 u).val
  let g : Fin r0 → (j : {j : Fin d // j ≠ i0}) → α := fun u j ↦ (g0 u j).val
  let instFinRest : Fintype ((j : {j : Fin d // j ≠ i0}) → α) := Fintype.ofFinite _
  let A : Matrix α ((j : {j : Fin d // j ≠ i0}) → α) K := Function.flatteningMatrix i0 T
  let M : Matrix (Fin r0) (Fin r0) K := A.submatrix f g
  have hM_eq_A0 : M = A0.submatrix f0 g0 := by
    ext u v
    simp only [M, A, A0, TX0, Matrix.submatrix_apply, Function.flatteningMatrix_apply]
    refine congrArg T (funext fun k ↦ ?_)
    by_cases hk : k = i0
    · subst hk
      simp [f]
    · simp [hk, g]
  have hM_det : M.det ≠ 0 := hM_eq_A0 ▸ hdet
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  let X' : Fin d → Finset α := fun i ↦
    if h : i = i0 then Finset.univ.image f
    else Finset.univ.image (fun u : Fin r0 ↦ g u ⟨i, h⟩)
  have hX'_sub : ∀ i : Fin d, X' i ⊆ X0 i := fun i a ha ↦ by
    dsimp only [X'] at ha
    split_ifs at ha with h
    · subst h
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      exact (f0 u).property
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      exact (g0 u ⟨i, h⟩).property
  have hdisj' : Pairwise (Disjoint on X') := fun i₁ i₂ hne ↦
    (hdisj0 hne).mono (hX'_sub i₁) (hX'_sub i₂)
  let Z : Finset α := Finset.univ.biUnion X'
  have hZ_card : Z.card ≤ d * R := by
    calc Z.card ≤ ∑ i : Fin d, (X' i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin d, R := Finset.sum_le_sum fun i _ ↦ by
          dsimp only [X']
          split_ifs with h
          · exact Finset.card_image_le.trans (by simpa using hr0_le)
          · exact Finset.card_image_le.trans (by simpa using hr0_le)
      _ = d * R := by simp
  let B_ten : (Fin d → α) → K := fun x ↦
    ∑ u : Fin r0, (A.submatrix id g * M⁻¹) (x i0) u * A (f u) (fun j ↦ x j.val)
  have hB_pr : Function.partitionRank B_ten ≤ R := by
    have hB_flat : Function.modeFlatteningRank i0 B_ten ≤ R := by
      rw [Function.modeFlatteningRank_le_iff_exists_sum_mul]
      exact ⟨r0, fun u xi ↦ (A.submatrix id g * M⁻¹) xi u,
        fun u xrest ↦ A (f u) xrest, hr0_le, fun _ ↦ rfl⟩
    exact (Function.partitionRank_le_modeFlatteningRank hcard_d i0 B_ten).trans hB_flat
  have hB_off : ∀ x : Fin d → α, Function.Injective x → (∀ i, x i ∉ Z) → B_ten x = T x := by
    intro x hx_inj hx_notZ
    let a : α := x i0
    let xrest : (j : {j : Fin d // j ≠ i0}) → α := fun j ↦ x j.val
    let X1 : Fin d → Finset α := fun i ↦ insert (x i) (X' i)
    have hdisj1 : Pairwise (Disjoint on X1) := fun i₁ i₂ hne ↦ by
      refine Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ ?_
      rcases Finset.mem_insert.mp hb₁ with rfl | hb₁'
      · rcases Finset.mem_insert.mp hb₂ with heq | hb₂'
        · exact hne (hx_inj heq)
        · exact hx_notZ i₁ (Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ i₂, hb₂'⟩)
      · rcases Finset.mem_insert.mp hb₂ with rfl | hb₂'
        · exact hx_notZ i₂ (Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ i₁, hb₁'⟩)
        · exact Finset.disjoint_left.mp (hdisj' hne) hb₁' hb₂'
    let TX1 : (∀ i, X1 i) → K := fun y ↦ T (fun i ↦ (y i).val)
    let instFinRest1 : Fintype ((j : {j : Fin d // j ≠ i0}) → X1 j.val) := Fintype.ofFinite _
    let r_emb : Fin r0 ⊕ Unit → X1 i0 :=
      Sum.elim (fun u ↦ ⟨f u, Finset.mem_insert_of_mem (by
        dsimp only [X']
        rw [dite_eq_left rfl]
        exact Finset.mem_image_of_mem f (Finset.mem_univ u))⟩)
      (fun _ ↦ ⟨a, Finset.mem_insert_self a (X' i0)⟩)
    let c_emb : Fin r0 ⊕ Unit → (j : {j : Fin d // j ≠ i0}) → X1 j.val :=
      Sum.elim (fun u j ↦ ⟨g u j, Finset.mem_insert_of_mem (by
        dsimp only [X']
        rw [dite_eq_right j.property]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩)
      (fun _ j ↦ ⟨xrest j, Finset.mem_insert_self (x j.val) (X' j.val)⟩)
    let N_mat : Matrix (Fin r0 ⊕ Unit) (Fin r0 ⊕ Unit) K :=
      Matrix.fromBlocks M (A.submatrix f (fun _ : Unit ↦ xrest))
        (A.submatrix (fun _ : Unit ↦ a) g) (A.submatrix (fun _ : Unit ↦ a) (fun _ : Unit ↦ xrest))
    have hN_eq : N_mat = (Function.flatteningMatrix i0 TX1).submatrix r_emb c_emb := by
      have hcoord : ∀ (r1 : X1 i0) (c1 : (j : {j : Fin d // j ≠ i0}) → X1 j.val),
          TX1 (Function.insertCoord i0 r1 c1) = A r1.val (fun j ↦ (c1 j).val) := fun r1 c1 ↦ by
        simp only [TX1, A, Function.flatteningMatrix_apply]
        refine congrArg T (funext fun k ↦ ?_)
        by_cases hk : k = i0
        · subst hk
          simp
        · simp [hk]
      ext p q
      cases p with
      | inl u =>
        cases q with
        | inl v => simp [N_mat, M, r_emb, c_emb, hcoord]
        | inr v => simp [N_mat, r_emb, c_emb, hcoord]
      | inr u =>
        cases q with
        | inl v => simp [N_mat, r_emb, c_emb, hcoord]
        | inr v => simp [N_mat, r_emb, c_emb, hcoord]
    have hN_rk : N_mat.rank ≤ r0 := by
      rw [hN_eq]
      have h1 := Matrix.rank_submatrix_le (Function.flatteningMatrix i0 TX1) r_emb c_emb
      have h2 := hmax X1 (Finset.mem_filter.mpr ⟨Finset.mem_univ X1, hdisj1⟩)
      exact (h1.trans_eq (Function.modeFlatteningRank_def i0 TX1).symm).trans
        (h2.trans_eq hr0_eq)
    have hN_det : N_mat.det = 0 := by
      by_contra hne
      have hfull := Matrix.rank_of_det_ne_zero hne
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hfull
      omega
    have instInvM : Invertible M := ((Matrix.isUnit_iff_isUnit_det M).mpr hM_unit).invertible
    have hschur := hN_det ▸ Matrix.det_fromBlocks₁₁ M (A.submatrix f (fun _ : Unit ↦ xrest))
      (A.submatrix (fun _ : Unit ↦ a) g) (A.submatrix (fun _ : Unit ↦ a) (fun _ : Unit ↦ xrest))
    have hdet_unit := (mul_eq_zero.mp hschur.symm).resolve_left hM_det
    rw [Matrix.det_unique, Matrix.sub_apply, Matrix.invOf_eq_nonsing_inv M] at hdet_unit
    have hAx : A a xrest = T x := by
      simp only [A, Function.flatteningMatrix_apply]
      refine congrArg T ?_
      rw [← Function.update_eq_insertCoord]
      exact Function.update_eq_self i0 x
    have hBx : (A.submatrix (fun _ : Unit ↦ a) g * M⁻¹ *
        A.submatrix f (fun _ : Unit ↦ xrest)) () () = B_ten x := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ ↦ congrArg₂ (· * ·) ?_ rfl
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rfl
    change A a xrest - (A.submatrix (fun _ : Unit ↦ a) g * M⁻¹ *
      A.submatrix f (fun _ : Unit ↦ xrest)) () () = 0 at hdet_unit
    rw [hAx, hBx] at hdet_unit
    exact (sub_eq_zero.mp hdet_unit).symm
  let V : (Fin d → α) → K := fun x ↦ if Function.Injective x then 0 else B_ten x - T x
  have hV_diag : IsDiagSupported V := isDiagSupported_iff.mpr fun x hx ↦ by simp [V, hx]
  let E : (Fin d → α) → K := T + V - B_ten
  have hE_off : ∀ x : Fin d → α, (∀ i, x i ∉ Z) → E x = 0 := fun x hx_notZ ↦ by
    by_cases hx_inj : Function.Injective x
    · have hBT := hB_off x hx_inj hx_notZ
      simp [E, V, hx_inj, hBT]
    · simp [E, V, hx_inj]
  have hE_pr : Function.partitionRank E ≤ d ^ 2 * R :=
    (partitionRank_le_of_vanish_off_finset hd Z E hE_off).trans
      ((Nat.mul_le_mul_left d hZ_card).trans_eq (by ring))
  refine essentialPartitionRank_le_iff.mpr ⟨V, hV_diag, ?_⟩
  have hTV_eq : T + V = B_ten + E := funext fun x ↦ by simp [E]
  rw [hTV_eq]
  calc Function.partitionRank (B_ten + E)
      ≤ Function.partitionRank B_ten + Function.partitionRank E :=
        Function.partitionRank_add_le B_ten E
    _ ≤ R + d ^ 2 * R := Nat.add_le_add hB_pr hE_pr
    _ = (d ^ 2 + 1) * R := by ring

/-! ### 3. Disjoint slice monotonicity and simultaneous disjoint sub-boxes -/

private lemma subTensorSlice_comp_dep {d : ℕ} {K : Type u}
    {X₁ X₂ : Fin d → Type v} (g : ∀ i, X₁ i → X₂ i) (W : (∀ i, X₂ i) → K)
    (J : Finset (Fin d)) (y : ∀ j : ↥Jᶜ, X₁ j.val)
    (z : ∀ k : Fin J.card, X₁ (J.orderIsoOfFin rfl k).val) :
    subTensorSlice (fun x : ∀ i, X₁ i ↦ W (fun i ↦ g i (x i))) J y z =
      subTensorSlice W J (fun j ↦ g j.val (y j))
        (fun k ↦ g (J.orderIsoOfFin rfl k).val (z k)) := by
  simp only [subTensorSlice_apply]
  refine congrArg W (funext fun i ↦ ?_)
  by_cases hi : i ∈ J
  · let k := (J.orderIsoOfFin rfl).symm ⟨i, hi⟩
    have hk : (J.orderIsoOfFin rfl k).val = i :=
      congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
    rw [← hk]
    have h1 := subTensorMerge_orderIso (X := X₁) J y z k
    have h2 := subTensorMerge_orderIso (X := X₂) J (fun j ↦ g j.val (y j))
      (fun k0 ↦ g (J.orderIsoOfFin rfl k0).val (z k0)) k
    rw [h1, h2]
  · have hic : i ∈ Jᶜ := Finset.mem_compl.mpr hi
    have h1 := subTensorMerge_compl (X := X₁) J y z ⟨i, hic⟩
    have h2 := subTensorMerge_compl (X := X₂) J (fun j ↦ g j.val (y j))
      (fun k0 ↦ g (J.orderIsoOfFin rfl k0).val (z k0)) ⟨i, hic⟩
    exact (congrArg (g i) h1).trans h2.symm

private lemma subTensorSlice_comp_map {d : ℕ} {K : Type u} {α β : Type v}
    (φ : β → α) (W : (Fin d → α) → K) (J : Finset (Fin d))
    (y : ↥Jᶜ → β) (z : Fin J.card → β) :
    subTensorSlice (fun x : Fin d → β ↦ W (fun i ↦ φ (x i))) J y z =
      subTensorSlice W J (fun j ↦ φ (y j)) (fun k ↦ φ (z k)) :=
  subTensorSlice_comp_dep (fun _ ↦ φ) W J y z

private lemma partitionRank_subBox_mono_disj {k : ℕ} {K : Type u} [CommSemiring K]
    {β : Type v} {Y₁ Y₂ : Fin k → Finset β} (hsub : ∀ i, Y₁ i ⊆ Y₂ i)
    (U : (Fin k → β) → K) :
    Function.partitionRank (fun y : ∀ i, Y₁ i ↦ U (fun i ↦ (y i).val)) ≤
      Function.partitionRank (fun y : ∀ i, Y₂ i ↦ U (fun i ↦ (y i).val)) :=
  Function.partitionRank_comp_le
    (fun y : ∀ i, Y₂ i ↦ U (fun i ↦ (y i).val))
    (fun i (y : Y₁ i) ↦ ⟨y.val, hsub i y.property⟩)

private lemma partitionRank_subTensorSlice_disjoint_le {d : ℕ} {K : Type u} [CommSemiring K]
    {α : Type v} [Finite α] (W : (Fin d → α) → K)
    {Y : Fin d → Finset α} (hY_disj : Pairwise (Disjoint on Y))
    (J : Finset (Fin d)) (y : ∀ j : ↥Jᶜ, Y j.val) :
    Function.Injective (fun j : ↥Jᶜ ↦ (y j).val) ∧
      Function.partitionRank
        (subTensorSlice (fun x : ∀ i, Y i ↦ W (fun i ↦ (x i).val)) J y) ≤
      essentialPartitionRank
        (fun z : Fin J.card → {a : α // a ∉ Set.range (fun j : ↥Jᶜ ↦ (y j).val)} ↦
          subTensorSlice W J (fun j ↦ (y j).val) (fun k ↦ (z k).val)) := by
  classical
  have instFinA : Fintype α := Fintype.ofFinite α
  let y_val : ↥Jᶜ → α := fun j ↦ (y j).val
  have hy_inj : Function.Injective y_val := fun j₁ j₂ heq ↦ by
    by_contra hne
    have hne_val : j₁.val ≠ j₂.val := fun hv ↦ hne (Subtype.ext hv)
    have h1 : (y j₁).val ∈ Y j₁.val := (y j₁).property
    have h2 : (y j₁).val ∈ Y j₂.val := by
      change y_val j₁ ∈ Y j₂.val
      rw [heq]
      exact (y j₂).property
    exact Finset.disjoint_left.mp (hY_disj hne_val) h1 h2
  refine ⟨hy_inj, ?_⟩
  let α_rem := {a : α // a ∉ Set.range y_val}
  have instFinRem : Fintype α_rem := Fintype.ofFinite _
  have hnot_range : ∀ (k : Fin J.card) (a : α),
      a ∈ Y (J.orderIsoOfFin rfl k).val → a ∉ Set.range y_val := by
    rintro k a ha ⟨j, rfl⟩
    have hne_idx : (J.orderIsoOfFin rfl k).val ≠ j.val := fun heq ↦
      Finset.mem_compl.mp j.property (heq ▸ (J.orderIsoOfFin rfl k).property)
    exact Finset.disjoint_left.mp (hY_disj hne_idx) ha (y j).property
  let Z_J : Fin J.card → Finset α_rem := fun k ↦
    (Y (J.orderIsoOfFin rfl k).val).attach.image fun u ↦ ⟨u.val, hnot_range k u.val u.property⟩
  have hZJ_disj : Pairwise (Disjoint on Z_J) := fun k₁ k₂ hkne ↦ by
    refine Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ ?_
    obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.mp hb₁
    obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp hb₂
    have hval_eq : u₁.val = u₂.val :=
      (congrArg Subtype.val hu₁).trans (congrArg Subtype.val hu₂).symm
    have hidx_ne : (J.orderIsoOfFin rfl k₁).val ≠ (J.orderIsoOfFin rfl k₂).val := fun heq ↦
      hkne ((J.orderIsoOfFin rfl).injective (Subtype.ext heq))
    exact Finset.disjoint_left.mp (hY_disj hidx_ne) u₁.property (hval_eq ▸ u₂.property)
  let U_rem : (Fin J.card → α_rem) → K :=
    fun z ↦ subTensorSlice W J y_val (fun k ↦ (z k).val)
  have hpull : subTensorSlice (fun x : ∀ i, Y i ↦ W (fun i ↦ (x i).val)) J y =
      fun z : ∀ k : Fin J.card, Y (J.orderIsoOfFin rfl k).val ↦
        (fun w : ∀ k : Fin J.card, Z_J k ↦ U_rem (fun k ↦ (w k).val))
          (fun k ↦ ⟨⟨(z k).val, hnot_range k (z k).val (z k).property⟩,
            Finset.mem_image_of_mem _ (Finset.mem_attach _ (z k))⟩) :=
    funext fun z ↦ subTensorSlice_comp_dep (fun (i : Fin d) (u : Y i) ↦ u.val) W J y z
  rw [hpull]
  have h1 := Function.partitionRank_comp_le
    (fun w : ∀ k : Fin J.card, Z_J k ↦ U_rem (fun k ↦ (w k).val))
    (fun k (z : Y (J.orderIsoOfFin rfl k).val) ↦
      ⟨⟨z.val, hnot_range k z.val z.property⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ z)⟩)
  have h2 : Function.partitionRank
      (fun w : ∀ k : Fin J.card, Z_J k ↦ U_rem (fun k ↦ (w k).val)) ≤
      disjointPartitionRank U_rem :=
    le_disjointPartitionRank_iff.mpr ⟨Z_J, hZJ_disj, le_rfl⟩
  exact h1.trans (h2.trans (disjointPartitionRank_le_essentialPartitionRank U_rem))

private lemma exists_simultaneous_disjoint_subbox {k : ℕ} (hk : 2 ≤ k) (Λk : ℕ → ℕ)
    (hIHk : ∀ {K : Type u} [Field K] {β : Type v} [Fintype β] (l' : ℕ) (U : (Fin k → β) → K),
      Λk l' ≤ essentialPartitionRank U → l' ≤ disjointPartitionRank U)
    (t q : ℕ) (hq : 1 ≤ q) :
    ∃ G B : ℕ, ∀ {K : Type u} [Field K] {β : Type v} [Fintype β]
      {m : ℕ} (_ : m ≤ t) (A : Fin m → (Fin k → β) → K),
      (∀ c : Fin m → K, c ≠ 0 → G ≤ essentialPartitionRank (∑ u : Fin m, c u • A u)) →
      ∃ Y : Fin k → Finset β, Pairwise (Disjoint on Y) ∧ (∀ i, (Y i).card ≤ B) ∧
        ∀ c : Fin m → K, c ≠ 0 →
          q ≤ Function.partitionRank
            (fun y : ∀ i, Y i ↦ (∑ u : Fin m, c u • A u) (fun i ↦ (y i).val)) := by
  induction t with
  | zero =>
    refine ⟨0, 0, fun {K} _ {β} _ {m} hm _ _ ↦
      ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.disjoint_empty_left _, fun _ ↦ by simp, fun c hc ↦ ?_⟩⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact (hc (Subsingleton.elim c 0)).elim
  | succ t ih =>
    obtain ⟨G₀, B₀, hG₀⟩ := ih
    obtain ⟨F_bd, S_bd, hBounded⟩ :=
      BoundedSubtensor.exists_bounded_subtensor_partitionRank_ge.{u, v} hk ((t + 1) * q)
    let G₁ : ℕ := G₀ + k * (k * S_bd)
    let G : ℕ := max 1 (max G₁ (Λk F_bd))
    let B : ℕ := S_bd + B₀
    refine ⟨G, B, fun {K} _ {β} _ {m} hm A hA ↦ ?_⟩
    classical
    rcases lt_or_eq_of_le hm with hlt | rfl
    · have hm_le : m ≤ t := by omega
      obtain ⟨Y₀, hY₀_disj, hY₀_card, hY₀_rk⟩ := hG₀ hm_le A fun c hc ↦
        ((Nat.le_add_right G₀ _).trans
          ((le_max_left G₁ _).trans (le_max_right 1 _))).trans (hA c hc)
      exact ⟨Y₀, hY₀_disj, fun i ↦ (hY₀_card i).trans (Nat.le_add_left B₀ _), hY₀_rk⟩
    · have hA_li : LinearIndependent K A := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        by_contra hnot
        have hc_ne : c ≠ 0 := fun h0 ↦ hnot fun i ↦ by simp [h0]
        have h1 : 1 ≤ G := le_max_left 1 _
        have h2 := hA c hc_ne
        rw [hc, essentialPartitionRank_zero_eq] at h2
        omega
      let c0 : Fin (t + 1) → K := Pi.single 0 1
      have hc0_ne : c0 ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (by simpa [c0] using congrFun h0 0)
      have hA0_epr : Λk F_bd ≤ essentialPartitionRank (A 0) := by
        have h2 := hA c0 hc0_ne
        have hsum0 : (∑ u : Fin (t + 1), c0 u • A u) = A 0 := by simp [c0, Pi.single_apply]
        rw [hsum0] at h2
        exact ((le_max_right G₁ _).trans (le_max_right 1 _)).trans h2
      obtain ⟨X₁, hX₁_disj, hX₁_rk⟩ := le_disjointPartitionRank_iff.mp (hIHk F_bd (A 0) hA0_epr)
      obtain ⟨Y₁', hY₁'_card, hY₁'_rk⟩ :=
        hBounded (fun x : ∀ i, X₁ i ↦ A 0 (fun i ↦ (x i).val)) hX₁_rk
      let Y₁ : Fin k → Finset β := fun i ↦ (Y₁' i).image Subtype.val
      have hY₁_sub : ∀ i : Fin k, Y₁ i ⊆ X₁ i := fun i b hb ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
        exact u.property
      have hY₁_disj : Pairwise (Disjoint on Y₁) := fun i₁ i₂ hne ↦
        (hX₁_disj hne).mono (hY₁_sub i₁) (hY₁_sub i₂)
      have hY₁_card : ∀ i : Fin k, (Y₁ i).card ≤ S_bd :=
        fun i ↦ Finset.card_image_le.trans (hY₁'_card i)
      have hY₁_rk : (t + 1) * q ≤
          Function.partitionRank (fun y : ∀ i, Y₁ i ↦ A 0 (fun i ↦ (y i).val)) :=
        hY₁'_rk.trans (Function.partitionRank_comp_le
          (fun y : ∀ i, Y₁ i ↦ A 0 (fun i ↦ (y i).val))
          (fun i (u : Y₁' i) ↦ ⟨u.val.val, Finset.mem_image_of_mem Subtype.val u.property⟩))
      let s := Fintype.card (Fin k → β)
      let eZ : Fin s ≃ (Fin k → β) := (Fintype.equivFin (Fin k → β)).symm
      let eLin : ((Fin k → β) → K) ≃ₗ[K] (Fin s → K) :=
        { toFun := fun U k0 ↦ U (eZ k0)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun w z ↦ w (eZ.symm z)
          left_inv := fun U ↦ funext fun z ↦ congrArg U (eZ.apply_symm_apply z)
          right_inv := fun w ↦ funext fun k0 ↦ congrArg w (eZ.symm_apply_apply k0) }
      let v : Fin (t + 1) → Fin s → K := fun u ↦ eLin (A u)
      have hv_li : LinearIndependent K v := hA_li.map' eLin.toLinearMap eLin.ker
      let rk : (Fin s → K) → ℕ := fun x ↦
        Function.partitionRank (fun y : ∀ i, Y₁ i ↦ (eLin.symm x) (fun i ↦ (y i).val))
      have hrk0 : rk 0 = 0 := Function.partitionRank_zero
      have hrk_add : ∀ x y, rk (x + y) ≤ rk x + rk y := fun x y ↦ by
        change Function.partitionRank
          ((fun z : ∀ i, Y₁ i ↦ (eLin.symm x) (fun i ↦ (z i).val)) +
            (fun z : ∀ i, Y₁ i ↦ (eLin.symm y) (fun i ↦ (z i).val))) ≤ rk x + rk y
        exact Function.partitionRank_add_le _ _
      have hrk_smul : ∀ (a : K) x, rk (a • x) ≤ rk x := fun a x ↦ by
        change Function.partitionRank
          (a • fun z : ∀ i, Y₁ i ↦ (eLin.symm x) (fun i ↦ (z i).val)) ≤ rk x
        exact partitionRank_smul_le hk a _
      have hhigh : (t + 1) * q ≤ rk (v 0) := by
        have hv0 : eLin.symm (v 0) = A 0 := eLin.symm_apply_apply (A 0)
        simpa [rk, hv0] using hY₁_rk
      obtain ⟨r, hr_le, w, hw_li, hw_span, hw_cov⟩ :=
        BlockElimination.exists_linIndep_covering_bad_locus hv_li rk hrk0 hrk_add hrk_smul
          hhigh hq
      let A' : Fin r → (Fin k → β) → K := fun j ↦ eLin.symm (w j)
      have hA'_li : LinearIndependent K A' :=
        hw_li.map' eLin.symm.toLinearMap eLin.symm.ker
      have hex_v : ∀ x ∈ Submodule.span K (Set.range v),
          ∃ c : Fin (t + 1) → K, eLin.symm x = ∑ u : Fin (t + 1), c u • A u := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨u, rfl⟩
          exact ⟨Pi.single u 1, by simp [v, eLin.symm_apply_apply, Pi.single_apply]⟩
        · exact ⟨0, by simp⟩
        · rintro x₁ x₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
          exact ⟨c₁ + c₂, by simp [map_add, hc₁, hc₂, add_smul, Finset.sum_add_distrib]⟩
        · rintro a x₁ _ ⟨c₁, hc₁⟩
          exact ⟨a • c₁, by simp [map_smul, hc₁, mul_smul, Finset.smul_sum]⟩
      let Z₁ : Finset β := Finset.univ.biUnion Y₁
      have hZ₁_card : Z₁.card ≤ k * S_bd := by
        calc Z₁.card ≤ ∑ i : Fin k, (Y₁ i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin k, S_bd := Finset.sum_le_sum fun i _ ↦ hY₁_card i
          _ = k * S_bd := by simp
      let β' := {b : β // b ∉ Z₁}
      let A'_sub : Fin r → (Fin k → β') → K := fun j y ↦ A' j (fun i ↦ (y i).val)
      have hA'_sub_high : ∀ γ : Fin r → K, γ ≠ 0 →
          G₀ ≤ essentialPartitionRank (∑ j : Fin r, γ j • A'_sub j) := fun γ hγ ↦ by
        have hsum_mem : (∑ j : Fin r, γ j • w j) ∈ Submodule.span K (Set.range v) :=
          Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (γ j) (hw_span j)
        obtain ⟨c, hc_eq⟩ := hex_v _ hsum_mem
        have hmap_eq : eLin.symm (∑ j : Fin r, γ j • w j) = ∑ j : Fin r, γ j • A' j := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ map_smul eLin.symm (γ j) (w j)
        rw [hmap_eq] at hc_eq
        have hsum_ne : (∑ j : Fin r, γ j • A' j) ≠ 0 := fun h0 ↦ hγ <| by
          ext j
          exact Fintype.linearIndependent_iff.mp hA'_li γ h0 j
        have hc_ne : c ≠ 0 := fun hc0 ↦ hsum_ne (by simp [hc_eq, hc0])
        have hbig : G₁ ≤ essentialPartitionRank (∑ j : Fin r, γ j • A' j) := by
          rw [hc_eq]
          exact ((le_max_left G₁ _).trans (le_max_right 1 _)).trans (hA c hc_ne)
        have hdel := essentialPartitionRank_le_delete_finset hk Z₁ (∑ j : Fin r, γ j • A' j)
        have hres_eq : (fun y : Fin k → β' ↦ (∑ j : Fin r, γ j • A' j) (fun i ↦ (y i).val)) =
            ∑ j : Fin r, γ j • A'_sub j := by
          funext y
          simp [A'_sub, Finset.sum_apply]
        rw [hres_eq] at hdel
        have hmul_le : k * Z₁.card ≤ k * (k * S_bd) := Nat.mul_le_mul_left k hZ₁_card
        omega
      obtain ⟨Y₂', hY₂'_disj, hY₂'_card, hY₂'_rk⟩ := hG₀ hr_le A'_sub hA'_sub_high
      let Y₂ : Fin k → Finset β := fun i ↦ (Y₂' i).image Subtype.val
      let Y : Fin k → Finset β := fun i ↦ Y₁ i ∪ Y₂ i
      have hY_disj : Pairwise (Disjoint on Y) := fun i₁ i₂ hne ↦ by
        refine Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ ?_
        rcases Finset.mem_union.mp hb₁ with hb₁_1 | hb₁_2
        · rcases Finset.mem_union.mp hb₂ with hb₂_1 | hb₂_2
          · exact Finset.disjoint_left.mp (hY₁_disj hne) hb₁_1 hb₂_1
          · obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hb₂_2
            exact u₂.property (Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ i₁, hb₁_1⟩)
        · obtain ⟨u₁, hu₁_mem, rfl⟩ := Finset.mem_image.mp hb₁_2
          rcases Finset.mem_union.mp hb₂ with hb₂_1 | hb₂_2
          · exact u₁.property (Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ i₂, hb₂_1⟩)
          · obtain ⟨u₂, hu₂_mem, hu_eq⟩ := Finset.mem_image.mp hb₂_2
            have hu12 : u₁ = u₂ := Subtype.ext hu_eq.symm
            exact Finset.disjoint_left.mp (hY₂'_disj hne) hu₁_mem (hu12 ▸ hu₂_mem)
      have hY_card : ∀ i : Fin k, (Y i).card ≤ B := fun i ↦
        (Finset.card_union_le (Y₁ i) (Y₂ i)).trans
          (Nat.add_le_add (hY₁_card i) (Finset.card_image_le.trans (hY₂'_card i)))
      refine ⟨Y, hY_disj, hY_card, fun c hc ↦ ?_⟩
      let Uc : (Fin k → β) → K := ∑ u : Fin (t + 1), c u • A u
      have hUc_ne : Uc ≠ 0 := fun h0 ↦ hc <| by
        ext u
        exact Fintype.linearIndependent_iff.mp hA_li c h0 u
      have hv_sum : eLin.symm (∑ u : Fin (t + 1), c u • v u) = Uc := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_smul]
        exact congrArg (c u • ·) (eLin.symm_apply_apply (A u))
      by_cases hbad : rk (∑ u : Fin (t + 1), c u • v u) < q
      · obtain ⟨γ, hγ_eq⟩ := hw_cov c hbad
        have hUc_eq : Uc = ∑ j : Fin r, γ j • A' j := by
          rw [← hv_sum, hγ_eq, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul]
        have hγ_ne : γ ≠ 0 := fun hγ0 ↦ hUc_ne (by simp [hUc_eq, hγ0])
        have h1 := hY₂'_rk γ hγ_ne
        have hpull₂ : (fun y : ∀ i, Y₂' i ↦ (∑ j : Fin r, γ j • A'_sub j) (fun i ↦ (y i).val)) =
            fun y : ∀ i, Y₂' i ↦
              (fun z : ∀ i, Y₂ i ↦ Uc (fun i ↦ (z i).val))
                (fun i ↦ ⟨(y i).val.val, Finset.mem_image_of_mem Subtype.val (y i).property⟩) := by
          funext y
          simp [hUc_eq, A'_sub, Finset.sum_apply]
        rw [hpull₂] at h1
        have h2 := h1.trans (Function.partitionRank_comp_le
          (fun z : ∀ i, Y₂ i ↦ Uc (fun i ↦ (z i).val))
          (fun i (y : Y₂' i) ↦ ⟨y.val.val, Finset.mem_image_of_mem Subtype.val y.property⟩))
        exact h2.trans (partitionRank_subBox_mono_disj (fun i ↦ Finset.subset_union_right) Uc)
      · have hge : q ≤ rk (∑ u : Fin (t + 1), c u • v u) := by omega
        have hge_q : q ≤ Function.partitionRank (fun y : ∀ i, Y₁ i ↦ Uc (fun i ↦ (y i).val)) := by
          simpa [rk, hv_sum] using hge
        exact hge_q.trans (partitionRank_subBox_mono_disj (fun i ↦ Finset.subset_union_left) Uc)

/-! ### 4. Backwards-propagated greedy slice elimination for disjoint subtensors -/

private def HasDisjointSliceInv {d : ℕ} (hd : 3 ≤ d) {K : Type u} [CommSemiring K]
    {α : Type v} (W : (Fin d → α) → K)
    (k : ℕ) (doneSet : Finset (Finset (Fin d))) (M L : ℕ) : Prop :=
  disjointPartitionRank W ≤ M ∧
  (∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J → k < J.card → J.card ≤ d - 1 →
    ∀ y : ↥Jᶜ → α, Function.Injective y →
      essentialPartitionRank
        (fun z : Fin J.card → {a : α // a ∉ Set.range y} ↦
          subTensorSlice W J y (fun k0 ↦ (z k0).val)) ≤ L) ∧
  (∀ J ∈ doneSet, ∀ y : ↥Jᶜ → α, Function.Injective y →
    essentialPartitionRank
      (fun z : Fin J.card → {a : α // a ∉ Set.range y} ↦
        subTensorSlice W J y (fun k0 ↦ (z k0).val)) ≤ L)

private lemma eliminate_single_slice_disjoint {d : ℕ} (hd : 3 ≤ d)
    {I : Finset (Fin d)} (hiI : (⟨0, by omega⟩ : Fin d) ∈ I)
    (hI2 : 2 ≤ I.card) (hId : I.card ≤ d - 1)
    (ΛI : ℕ → ℕ)
    (hIHI : ∀ {K : Type u} [Field K] {β : Type v} [Fintype β] (l' : ℕ)
      (U : (Fin I.card → β) → K),
      ΛI l' ≤ essentialPartitionRank U → l' ≤ disjointPartitionRank U)
    (doneSet : Finset (Finset (Fin d)))
    (hdone_0 : ∀ J ∈ doneSet, (⟨0, by omega⟩ : Fin d) ∈ J)
    (hdone_card : ∀ J ∈ doneSet, J.card = I.card)
    (hI_not_done : I ∉ doneSet)
    (M_cur L_cur : ℕ) :
    ∃ M_next L_next E_add : ℕ,
      ∀ {E_next : ℕ},
        (∀ {K : Type u} [Field K] {β : Type v} [Fintype β] (W' : (Fin d → β) → K),
          HasDisjointSliceInv hd W' I.card (insert I doneSet) M_next L_next →
          essentialPartitionRank W' ≤ E_next) →
        ∀ {K : Type u} [Field K] {α : Type v} [Fintype α] (W : (Fin d → α) → K),
          HasDisjointSliceInv hd W I.card doneSet M_cur L_cur →
          essentialPartitionRank W ≤ E_next + E_add := by
  let N : ℕ := BlockElimination.contractionBound (d - I.card - 1) M_cur L_cur
  let q_tgt : ℕ := N * (N + 1) + 1
  obtain ⟨G_base, _B_sim, hSim⟩ :=
    exists_simultaneous_disjoint_subbox hI2 ΛI hIHI (N + 1) q_tgt (by omega)
  let G_at : ℕ → ℕ := fun r ↦ G_base + (N + 1 - r) * (d * d)
  let M_next : ℕ := M_cur + N
  let L_next : ℕ := max (G_at 0) (L_cur + N)
  let E_add : ℕ := N * (d ^ 2 + 1)
  refine ⟨M_next, L_next, E_add, fun {E_next} hNext {K} _ {α} _ W hInv ↦ ?_⟩
  classical
  obtain ⟨hW_dpr, hW_gt, hW_done⟩ := hInv
  have hno_N1 : ¬ ∃ w : Fin (N + 1) → ↥Iᶜ → α,
      (∀ t, Function.Injective (w t)) ∧
      Pairwise (fun t₁ t₂ ↦ Disjoint (Set.range (w t₁)) (Set.range (w t₂))) ∧
      ∀ c : Fin (N + 1) → K, c ≠ 0 →
        G_at (N + 1) ≤ essentialPartitionRank
          (fun z : Fin I.card → {a : α // a ∉ ⋃ t : Fin (N + 1), Set.range (w t)} ↦
            (∑ t : Fin (N + 1), c t • subTensorSlice W I (w t)) (fun k ↦ (z k).val)) := by
    rintro ⟨w, hw_inj, hw_disj, hw_high⟩
    let α_rem := {a : α // a ∉ ⋃ t : Fin (N + 1), Set.range (w t)}
    have instFinRem : Fintype α_rem := Fintype.ofFinite _
    let A_sl : Fin (N + 1) → (Fin I.card → α_rem) → K :=
      fun t z ↦ subTensorSlice W I (w t) (fun k ↦ (z k).val)
    have hA_high : ∀ c : Fin (N + 1) → K, c ≠ 0 →
        G_base ≤ essentialPartitionRank (∑ t : Fin (N + 1), c t • A_sl t) := fun c hc ↦ by
      have hG_eq : G_at (N + 1) = G_base := by simp [G_at]
      have hfun_eq : (∑ t : Fin (N + 1), c t • A_sl t) =
          fun z : Fin I.card → α_rem ↦
            (∑ t : Fin (N + 1), c t • subTensorSlice W I (w t)) (fun k ↦ (z k).val) := by
        funext z
        simp [A_sl, Finset.sum_apply]
      rw [hfun_eq, ← hG_eq]
      exact hw_high c hc
    obtain ⟨Y_I, hYI_disj, _, hYI_rk⟩ := hSim le_rfl A_sl hA_high
    let Y : Fin d → Finset α := fun i ↦
      if hi : i ∈ I then
        (Y_I ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)).image Subtype.val
      else
        Finset.univ.image (fun t : Fin (N + 1) ↦ w t ⟨i, Finset.mem_compl.mpr hi⟩)
    have hY_disj : Pairwise (Disjoint on Y) := fun i₁ i₂ hne ↦ by
      refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
      dsimp only [Y] at ha₁ ha₂
      by_cases hi₁ : i₁ ∈ I
      · rw [dite_eq_left hi₁] at ha₁
        obtain ⟨u₁, hu₁_mem, rfl⟩ := Finset.mem_image.mp ha₁
        by_cases hi₂ : i₂ ∈ I
        · rw [dite_eq_left hi₂] at ha₂
          obtain ⟨u₂, hu₂_mem, hu_eq⟩ := Finset.mem_image.mp ha₂
          have hu12 : u₁ = u₂ := Subtype.ext hu_eq.symm
          have hkne : (I.orderIsoOfFin rfl).symm ⟨i₁, hi₁⟩ ≠
              (I.orderIsoOfFin rfl).symm ⟨i₂, hi₂⟩ := fun heq ↦
            hne (congrArg Subtype.val ((I.orderIsoOfFin rfl).symm.injective heq))
          exact Finset.disjoint_left.mp (hYI_disj hkne) hu₁_mem (hu12 ▸ hu₂_mem)
        · rw [dite_eq_right hi₂] at ha₂
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp ha₂
          exact u₁.property (Set.mem_iUnion.mpr ⟨t, ⟨i₂, Finset.mem_compl.mpr hi₂⟩, ht⟩)
      · rw [dite_eq_right hi₁] at ha₁
        obtain ⟨t₁, _, ht₁⟩ := Finset.mem_image.mp ha₁
        by_cases hi₂ : i₂ ∈ I
        · rw [dite_eq_left hi₂] at ha₂
          obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp ha₂
          exact u₂.property
            (Set.mem_iUnion.mpr ⟨t₁, ⟨i₁, Finset.mem_compl.mpr hi₁⟩, ht₁.trans hu₂.symm⟩)
        · rw [dite_eq_right hi₂] at ha₂
          obtain ⟨t₂, _, ht₂⟩ := Finset.mem_image.mp ha₂
          by_cases ht12 : t₁ = t₂
          · subst ht12
            exact hne (congrArg Subtype.val (hw_inj t₁ (ht₁.trans ht₂.symm)))
          · exact Set.disjoint_left.mp (hw_disj ht12)
              ⟨⟨i₁, Finset.mem_compl.mpr hi₁⟩, rfl⟩
              ⟨⟨i₂, Finset.mem_compl.mpr hi₂⟩, ht₂.trans ht₁.symm⟩
    let WY : (∀ i, Y i) → K := fun y ↦ W (fun i ↦ (y i).val)
    have hWY_pr : Function.partitionRank WY ≤ M_cur := by
      have h1 : Function.partitionRank WY ≤ disjointPartitionRank W :=
        le_disjointPartitionRank_iff.mpr ⟨Y, hY_disj, le_rfl⟩
      exact h1.trans hW_dpr
    have hWY_slice : ∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J →
        I.card < J.card → J.card ≤ d - 1 →
        ∀ y : ∀ j : ↥Jᶜ, Y j.val, Function.partitionRank (subTensorSlice WY J y) ≤ L_cur := by
      intro J hiJ hIJ hJd y
      obtain ⟨hy_inj, hle⟩ := partitionRank_subTensorSlice_disjoint_le W hY_disj J y
      exact hle.trans (hW_gt J hiJ hIJ hJd _ hy_inj)
    let wY : Fin (N + 1) → ∀ j : ↥Iᶜ, Y j.val := fun t j ↦
      ⟨w t j, by
        have hnj : j.val ∉ I := Finset.mem_compl.mp j.property
        dsimp only [Y]
        rw [dite_eq_right hnj]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
    obtain ⟨c, hc_ne, hc_le⟩ :=
      BlockElimination.contraction_linear_combination_partitionRank hd hiI hI2 hId
        WY hWY_pr hWY_slice wY
    have hYI_sub : ∀ k : Fin I.card,
        (Y_I k).image Subtype.val ⊆ Y (I.orderIsoOfFin rfl k).val := fun k a ha ↦ by
      have hp : (I.orderIsoOfFin rfl k).val ∈ I := (I.orderIsoOfFin rfl k).property
      dsimp only [Y]
      rw [dite_eq_left hp]
      have hk_eq : (I.orderIsoOfFin rfl).symm ⟨(I.orderIsoOfFin rfl k).val, hp⟩ = k :=
        (I.orderIsoOfFin rfl).symm_apply_apply k
      rwa [hk_eq]
    have hpull_eq : (fun z : ∀ k : Fin I.card, Y_I k ↦
          (∑ t : Fin (N + 1), c t • A_sl t) (fun k ↦ (z k).val)) =
        fun z : ∀ k : Fin I.card, Y_I k ↦
          (∑ t : Fin (N + 1), c t • subTensorSlice WY I (wY t))
            (fun k ↦ ⟨(z k).val.val,
              hYI_sub k (Finset.mem_image_of_mem Subtype.val (z k).property)⟩) := by
      funext z
      simp only [A_sl, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (c t • ·) ?_
      exact (subTensorSlice_comp_dep (fun (i : Fin d) (u : Y i) ↦ u.val) W I (wY t)
        (fun k0 : Fin I.card ↦
          (⟨(z k0).val.val, hYI_sub k0 (Finset.mem_image_of_mem Subtype.val (z k0).property)⟩ :
            Y (I.orderIsoOfFin rfl k0).val))).symm
    have hlow : Function.partitionRank
        (fun z : ∀ k : Fin I.card, Y_I k ↦
          (∑ t : Fin (N + 1), c t • A_sl t) (fun k ↦ (z k).val)) ≤ N * (N + 1) := by
      rw [hpull_eq]
      exact (Function.partitionRank_comp_le _
        (fun k (z : Y_I k) ↦
          ⟨z.val.val, hYI_sub k (Finset.mem_image_of_mem Subtype.val z.property)⟩)).trans hc_le
    have hhigh_c := hYI_rk c hc_ne
    omega
  have hgreedy : ∀ (rem r : ℕ), rem + r = N + 1 →
      ∀ (w : Fin r → ↥Iᶜ → α),
        (∀ u, Function.Injective (w u)) →
        Pairwise (fun u₁ u₂ ↦ Disjoint (Set.range (w u₁)) (Set.range (w u₂))) →
        (∀ c : Fin r → K, c ≠ 0 →
          G_at r ≤ essentialPartitionRank
            (fun z : Fin I.card → {a : α // a ∉ ⋃ u : Fin r, Set.range (w u)} ↦
              (∑ u : Fin r, c u • subTensorSlice W I (w u)) (fun k ↦ (z k).val))) →
        ∃ (r' : ℕ) (_ : r' ≤ N) (w' : Fin r' → ↥Iᶜ → α),
          (∀ y' : ↥Iᶜ → {a : α // a ∉ ⋃ u : Fin r', Set.range (w' u)},
            Function.Injective y' →
            ∃ f_y : Fin r' → K,
              essentialPartitionRank
                (fun z : Fin I.card →
                    {b : {a : α // a ∉ ⋃ u : Fin r', Set.range (w' u)} // b ∉ Set.range y'} ↦
                  (subTensorSlice W I (fun j ↦ (y' j).val) -
                    ∑ u : Fin r', f_y u • subTensorSlice W I (w' u))
                    (fun k ↦ (z k).val.val)) ≤ G_at 0) := by
    intro rem
    induction rem with
    | zero =>
      intro r hr_eq w hw_inj hw_disj hw_high
      obtain rfl : r = N + 1 := by omega
      exact (hno_N1 ⟨w, hw_inj, hw_disj, hw_high⟩).elim
    | succ rem ih =>
      intro r hr_eq w hw_inj hw_disj hw_high
      have hr_le : r ≤ N := by omega
      by_cases hex : ∃ y : ↥Iᶜ → α, Function.Injective y ∧
          Disjoint (Set.range y) (⋃ u : Fin r, Set.range (w u)) ∧
          ∀ c : Fin (r + 1) → K, c ≠ 0 →
            G_at (r + 1) ≤ essentialPartitionRank
              (fun z : Fin I.card →
                  {a : α // a ∉ ⋃ u : Fin (r + 1), Set.range (Fin.lastCases y w u)} ↦
                (∑ u : Fin (r + 1),
                  c u • subTensorSlice W I (Fin.lastCases y w u)) (fun k ↦ (z k).val))
      · obtain ⟨y, hy_inj, hy_disj, hy_high⟩ := hex
        have hlast_w : Fin.lastCases (motive := fun _ ↦ ↥Iᶜ → α) y w (Fin.last r) = y :=
          Fin.lastCases_last
        have hcast_w : ∀ i0 : Fin r, Fin.lastCases (motive := fun _ ↦ ↥Iᶜ → α)
            y w i0.castSucc = w i0 := Fin.lastCases_castSucc
        have hw'_inj : ∀ u : Fin (r + 1), Function.Injective (Fin.lastCases y w u) := by
          intro u
          refine Fin.lastCases ?_ (fun i0 ↦ ?_) u
          · rw [hlast_w]
            exact hy_inj
          · rw [hcast_w i0]
            exact hw_inj i0
        have hw'_disj : Pairwise fun u₁ u₂ : Fin (r + 1) ↦
            Disjoint (Set.range (Fin.lastCases y w u₁)) (Set.range (Fin.lastCases y w u₂)) := by
          change ∀ u₁ u₂ : Fin (r + 1), u₁ ≠ u₂ →
            Disjoint (Set.range (Fin.lastCases y w u₁)) (Set.range (Fin.lastCases y w u₂))
          intro u₁ u₂
          refine Fin.lastCases ?_ (fun i₁ ↦ ?_) u₁
          · refine Fin.lastCases (fun hne ↦ (hne rfl).elim) (fun i₂ _ ↦ ?_) u₂
            rw [hlast_w, hcast_w i₂]
            exact hy_disj.mono_right (Set.subset_iUnion (fun u ↦ Set.range (w u)) i₂)
          · refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ hne' ↦ ?_) u₂
            · rw [hcast_w i₁, hlast_w]
              exact (hy_disj.mono_right (Set.subset_iUnion (fun u ↦ Set.range (w u)) i₁)).symm
            · rw [hcast_w i₁, hcast_w i₂]
              exact hw_disj fun heq ↦ hne' (congrArg Fin.castSucc heq)
        exact ih (r + 1) (by omega) (Fin.lastCases y w) hw'_inj hw'_disj hy_high
      · refine ⟨r, hr_le, w, fun y' hy'_inj ↦ ?_⟩
        let y : ↥Iᶜ → α := fun j ↦ (y' j).val
        have hlast_w : Fin.lastCases (motive := fun _ ↦ ↥Iᶜ → α) y w (Fin.last r) = y :=
          Fin.lastCases_last
        have hcast_w : ∀ u0 : Fin r, Fin.lastCases (motive := fun _ ↦ ↥Iᶜ → α)
            y w u0.castSucc = w u0 := Fin.lastCases_castSucc
        have hy_inj : Function.Injective y := fun _ _ heq ↦ hy'_inj (Subtype.ext heq)
        have hy_disj : Disjoint (Set.range y) (⋃ u : Fin r, Set.range (w u)) := by
          refine Set.disjoint_left.mpr fun a ⟨j, hj⟩ hmem ↦ ?_
          have hj' : (y' j).val = a := hj
          rw [← hj'] at hmem
          exact (y' j).property hmem
        push Not at hex
        obtain ⟨c, hc_ne, hc_lt⟩ := hex y hy_inj hy_disj
        let α_r := {a : α // a ∉ ⋃ u : Fin r, Set.range (w u)}
        have instFinAr : Fintype α_r := Fintype.ofFinite _
        let φ_sub : {b : α_r // b ∉ Set.range y'} →
            {a : α // a ∉ ⋃ u : Fin (r + 1), Set.range (Fin.lastCases y w u)} :=
          fun b ↦ ⟨b.val.val, fun hmem ↦ by
            obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hmem
            refine Fin.lastCases ?_ (fun u0 ↦ ?_) u hu
            · rw [hlast_w]
              exact fun ⟨j, hj⟩ ↦ b.property ⟨j, Subtype.ext hj⟩
            · rw [hcast_w u0]
              exact fun hc0 ↦ b.val.property (Set.mem_iUnion.mpr ⟨u0, hc0⟩)⟩
        have hφ_sub_inj : Function.Injective φ_sub := fun _ _ heq ↦
          Subtype.ext (Subtype.ext (congrArg
            (Subtype.val : {a : α // a ∉ ⋃ u : Fin (r + 1),
              Set.range (Fin.lastCases y w u)} → α) heq))
        have hlast_ne : c (Fin.last r) ≠ 0 := fun hlast0 ↦ by
          let c' : Fin r → K := fun u ↦ c u.castSucc
          have hc'_ne : c' ≠ 0 := fun hc'0 ↦ hc_ne <|
            funext (Fin.lastCases hlast0 fun u0 ↦ congrFun hc'0 u0)
          have hsum_eq : (∑ u : Fin (r + 1),
                c u • subTensorSlice W I (Fin.lastCases y w u)) =
              ∑ u : Fin r, c' u • subTensorSlice W I (w u) := by
            rw [Fin.sum_univ_castSucc]
            simp only [hlast_w, hcast_w, c', hlast0, zero_smul, add_zero]
          have hcomp_lt : essentialPartitionRank
              (fun z : Fin I.card → {b : α_r // b ∉ Set.range y'} ↦
                (∑ u : Fin r, c' u • subTensorSlice W I (w u)) (fun k ↦ (z k).val.val)) <
              G_at (r + 1) := by
            have h1 := essentialPartitionRank_comp_injective φ_sub hφ_sub_inj
              (fun z ↦ (∑ u : Fin (r + 1),
                c u • subTensorSlice W I (Fin.lastCases y w u)) (fun k ↦ (z k).val))
            rw [hsum_eq] at h1 hc_lt
            exact h1.trans_lt hc_lt
          have hdel_ar := essentialPartitionRank_delete_set_le hI2 (Set.range y') (B := d)
            (fun {_} {_} ↦ by
              have htoFin : (Set.range y').toFinset = Finset.univ.image y' :=
                Finset.ext fun b ↦ by simp
              rw [htoFin]
              exact Finset.card_image_le.trans ((Finset.card_univ.trans_le
                (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans_eq
                (Fintype.card_fin d)))
            (fun z : Fin I.card → α_r ↦
              (∑ u : Fin r, c' u • subTensorSlice W I (w u)) (fun k ↦ (z k).val))
          have hmul_dd : I.card * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
          have hG_step : G_at r = G_at (r + 1) + d * d := by
            simp only [G_at]
            have hsub_step : N + 1 - r = (N + 1 - (r + 1)) + 1 := by omega
            rw [hsub_step, add_mul, one_mul, add_assoc]
          have hge_ar : G_at r ≤ essentialPartitionRank
              (fun z : Fin I.card → α_r ↦
                (∑ u : Fin r, c' u • subTensorSlice W I (w u)) (fun k ↦ (z k).val)) :=
            hw_high c' hc'_ne
          exact lt_irrefl (G_at r) <|
            (hge_ar.trans (hdel_ar.trans (Nat.add_le_add_left hmul_dd _))).trans_lt
              ((Nat.add_lt_add_right hcomp_lt (d * d)).trans_eq hG_step.symm)
        let a0 : K := (c (Fin.last r))⁻¹
        let f_y : Fin r → K := fun u ↦ -(a0 * c u.castSucc)
        refine ⟨f_y, ?_⟩
        have hcomb_eq : subTensorSlice W I y - ∑ u : Fin r, f_y u • subTensorSlice W I (w u) =
            a0 • ∑ u : Fin (r + 1), c u • subTensorSlice W I (Fin.lastCases y w u) := by
          rw [Fin.sum_univ_castSucc, smul_add, Finset.smul_sum, sub_eq_add_neg,
            ← Finset.sum_neg_distrib]
          conv_rhs => rw [add_comm]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [hlast_w, smul_smul, inv_mul_cancel₀ hlast_ne, one_smul]
          · refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hcast_w u]
            simp only [f_y, neg_smul, neg_neg, mul_smul]
        have heval_eq : (fun z : Fin I.card → {b : α_r // b ∉ Set.range y'} ↦
              (subTensorSlice W I y - ∑ u : Fin r, f_y u • subTensorSlice W I (w u))
                (fun k ↦ (z k).val.val)) =
            a0 • fun z : Fin I.card → {b : α_r // b ∉ Set.range y'} ↦
              (∑ u : Fin (r + 1), c u • subTensorSlice W I (Fin.lastCases y w u))
                (fun k ↦ (φ_sub (z k)).val) :=
          funext fun z ↦ congrFun hcomb_eq (fun k ↦ (z k).val.val)
        have instFinSub : Fintype {b : α_r // b ∉ Set.range y'} := Fintype.ofFinite _
        rw [heval_eq]
        have h2 := essentialPartitionRank_comp_injective φ_sub hφ_sub_inj
          (fun z ↦ (∑ u : Fin (r + 1),
            c u • subTensorSlice W I (Fin.lastCases y w u)) (fun k ↦ (z k).val))
        have hG_le : G_at (r + 1) ≤ G_at 0 := by
          simp only [G_at]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right (d * d) (by omega)) G_base
        exact ((essentialPartitionRank_smul_le hI2 a0 _).trans h2).trans
          ((Nat.le_of_lt hc_lt).trans hG_le)
  obtain ⟨r, hr_le, w, hw_stop⟩ := hgreedy (N + 1) 0 (Nat.add_zero (N + 1)) Fin.elim0
    (fun u ↦ Fin.elim0 u) (fun u ↦ Fin.elim0 u)
    (fun c hc ↦ (hc (Subsingleton.elim c 0)).elim)
  let S_del : Set α := ⋃ u : Fin r, Set.range (w u)
  let β := {a : α // a ∉ S_del}
  have instFinB : Fintype β := Fintype.ofFinite _
  let f_coef : Fin r → (↥Iᶜ → β) → K := fun u y' ↦
    if hy' : Function.Injective y' then (Classical.choose (hw_stop y' hy')) u else 0
  let termP : Fin r → (Fin d → β) → K := fun u x ↦
    f_coef u (fun j ↦ x j.val) *
      subTensorSlice W I (w u) (fun k ↦ (x (I.orderIsoOfFin rfl k).val).val)
  let P' : (Fin d → β) → K := ∑ u : Fin r, termP u
  let W_res : (Fin d → β) → K := fun x ↦ W (fun i ↦ (x i).val)
  let W' : (Fin d → β) → K := W_res - P'
  have htermP_one : ∀ u : Fin r, Function.IsPartitionRankOne (termP u) := fun u ↦ by
    rw [isPartitionRankOne_fin_iff]
    have hIprop : I ≠ Finset.univ := fun huniv ↦ by
      have hc : I.card = d := by rw [huniv, Finset.card_univ, Fintype.card_fin]
      omega
    exact ⟨I, ⟨⟨0, by omega⟩, hiI⟩, hIprop,
      fun z ↦ subTensorSlice W I (w u) (fun k ↦ (z (I.orderIsoOfFin rfl k)).val),
      f_coef u, fun _ ↦ mul_comm _ _⟩
  have hP'_pr : Function.partitionRank P' ≤ N :=
    Function.HasPartitionRankLe.partitionRank_le ⟨r, termP, hr_le, htermP_one, rfl⟩
  have hslice_P'_other : ∀ (J : Finset (Fin d)), (⟨0, by omega⟩ : Fin d) ∈ J →
      I.card ≤ J.card → J.card ≤ d - 1 → J ≠ I → ∀ y : ↥Jᶜ → β,
      Function.partitionRank (subTensorSlice P' J y) ≤ N := by
    intro J hiJ hIJ hJd hne y
    have hsum_eq : subTensorSlice P' J y = ∑ u : Fin r, subTensorSlice (termP u) J y :=
      funext fun z ↦ by
        rw [Finset.sum_apply]
        simp only [P', subTensorSlice_apply, Finset.sum_apply]
    rw [hsum_eq]
    calc Function.partitionRank (∑ u : Fin r, subTensorSlice (termP u) J y)
        ≤ ∑ u : Fin r, Function.partitionRank (subTensorSlice (termP u) J y) :=
          Function.partitionRank_sum_le Finset.univ _
      _ ≤ ∑ _u : Fin r, 1 := Finset.sum_le_sum fun u _ ↦
          (BlockElimination.split_slice_partitionRank_le_one (X := fun _ ↦ β) (by omega)
            hiI hiJ hId (by omega) hIJ hne (f_coef u)
            (fun z ↦ subTensorSlice W I (w u) (fun k ↦ (z k).val))).2 y
      _ = r := by simp
      _ ≤ N := hr_le
  have hother_inv : ∀ (J : Finset (Fin d)), (⟨0, by omega⟩ : Fin d) ∈ J →
      I.card ≤ J.card → J.card ≤ d - 1 → J ≠ I →
      (∀ y : ↥Jᶜ → α, Function.Injective y →
        essentialPartitionRank
          (fun z : Fin J.card → {a : α // a ∉ Set.range y} ↦
            subTensorSlice W J y (fun k0 ↦ (z k0).val)) ≤ L_cur) →
      ∀ y' : ↥Jᶜ → β, Function.Injective y' →
        essentialPartitionRank
          (fun z : Fin J.card → {b : β // b ∉ Set.range y'} ↦
            subTensorSlice W' J y' (fun k0 ↦ (z k0).val)) ≤ L_next := by
    intro J hiJ hIJ hJd hne hJ_cur y' hy'_inj
    let y_val : ↥Jᶜ → α := fun j ↦ (y' j).val
    have hy_val_inj : Function.Injective y_val := fun j₁ j₂ heq ↦ hy'_inj (Subtype.ext heq)
    let ψ : {b : β // b ∉ Set.range y'} → {a : α // a ∉ Set.range y_val} :=
      fun b ↦ ⟨b.val.val, fun ⟨j, hj⟩ ↦ b.property ⟨j, Subtype.ext hj⟩⟩
    have hψ_inj : Function.Injective ψ := fun b₁ b₂ heq ↦
      Subtype.ext (Subtype.ext (congrArg
        (Subtype.val : {a : α // a ∉ Set.range y_val} → α) heq))
    have instFinSubB : Fintype {b : β // b ∉ Set.range y'} := Fintype.ofFinite _
    have hW_sl_eq : (fun z : Fin J.card → {b : β // b ∉ Set.range y'} ↦
          subTensorSlice W_res J y' (fun k ↦ (z k).val)) =
        fun z : Fin J.card → {b : β // b ∉ Set.range y'} ↦
          subTensorSlice W J y_val (fun k ↦ (ψ (z k)).val) :=
      funext fun z ↦ subTensorSlice_comp_map Subtype.val W J y' (fun k ↦ (z k).val)
    have hW_epr : essentialPartitionRank
        (fun z : Fin J.card → {b : β // b ∉ Set.range y'} ↦
          subTensorSlice W_res J y' (fun k ↦ (z k).val)) ≤ L_cur := by
      rw [hW_sl_eq]
      exact (essentialPartitionRank_comp_injective ψ hψ_inj _).trans (hJ_cur y_val hy_val_inj)
    have hP_epr : essentialPartitionRank
        (fun z : Fin J.card → {b : β // b ∉ Set.range y'} ↦
          subTensorSlice P' J y' (fun k ↦ (z k).val)) ≤ N :=
      (essentialPartitionRank_le_partitionRank _).trans <|
        (Function.partitionRank_comp_le (subTensorSlice P' J y')
          (fun (_ : Fin J.card) (u : {b : β // b ∉ Set.range y'}) ↦ u.val)).trans
          (hslice_P'_other J hiJ hIJ hJd hne y')
    have hsub_sl : (fun z : Fin J.card → {b : β // b ∉ Set.range y'} ↦
          subTensorSlice W' J y' (fun k ↦ (z k).val)) =
        (fun z ↦ subTensorSlice W_res J y' (fun k ↦ (z k).val)) -
          (fun z ↦ subTensorSlice P' J y' (fun k ↦ (z k).val)) :=
      funext fun z ↦ by
        rw [Pi.sub_apply]
        simp only [W', subTensorSlice_apply, Pi.sub_apply]
    rw [hsub_sl]
    exact ((essentialPartitionRank_sub_le (by omega) _ _).trans
      (Nat.add_le_add hW_epr hP_epr)).trans (le_max_right (G_at 0) _)
  have hInv' : HasDisjointSliceInv hd W' I.card (insert I doneSet) M_next L_next := by
    refine ⟨?_, ?_, ?_⟩
    · rw [disjointPartitionRank_def]
      refine csSup_le ⟨_, fun _ ↦ ∅, fun _ _ _ ↦ Finset.disjoint_empty_left _, rfl⟩ ?_
      rintro _ ⟨Y', hY'_disj, rfl⟩
      let Y : Fin d → Finset α := fun i ↦ (Y' i).image Subtype.val
      have hY_disj : Pairwise (Disjoint on Y) := fun i₁ i₂ hne ↦ by
        refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
        obtain ⟨u₁, hu₁_mem, rfl⟩ := Finset.mem_image.mp ha₁
        obtain ⟨u₂, hu₂_mem, hu_eq⟩ := Finset.mem_image.mp ha₂
        have hu12 : u₁ = u₂ := Subtype.ext hu_eq.symm
        exact Finset.disjoint_left.mp (hY'_disj hne) hu₁_mem (hu12 ▸ hu₂_mem)
      have hWY'_le : Function.partitionRank (fun y : ∀ i, Y' i ↦ W_res (fun i ↦ (y i).val)) ≤
          M_cur := by
        have hp : Function.partitionRank (fun y : ∀ i, Y' i ↦ W_res (fun i ↦ (y i).val)) ≤
            Function.partitionRank (fun y : ∀ i, Y i ↦ W (fun i ↦ (y i).val)) :=
          Function.partitionRank_comp_le (fun y : ∀ i, Y i ↦ W (fun i ↦ (y i).val))
            (fun i (u : Y' i) ↦ ⟨u.val.val, Finset.mem_image_of_mem Subtype.val u.property⟩)
        have hdpr : Function.partitionRank (fun y : ∀ i, Y i ↦ W (fun i ↦ (y i).val)) ≤
            disjointPartitionRank W :=
          le_disjointPartitionRank_iff.mpr ⟨Y, hY_disj, le_rfl⟩
        exact hp.trans (hdpr.trans hW_dpr)
      have hPY'_le : Function.partitionRank (fun y : ∀ i, Y' i ↦ P' (fun i ↦ (y i).val)) ≤ N :=
        (Function.partitionRank_comp_le P' (fun i (u : Y' i) ↦ u.val)).trans hP'_pr
      have hsub_eq : (fun y : ∀ i, Y' i ↦ W' (fun i ↦ (y i).val)) =
          (fun y : ∀ i, Y' i ↦ W_res (fun i ↦ (y i).val)) -
            (fun y : ∀ i, Y' i ↦ P' (fun i ↦ (y i).val)) := rfl
      rw [hsub_eq]
      exact (partitionRank_sub_le _ _).trans (Nat.add_le_add hWY'_le hPY'_le)
    · intro J hiJ hIJ hJd y' hy'_inj
      exact hother_inv J hiJ (by omega) hJd
        (fun heq ↦ (ne_of_gt hIJ) (congrArg Finset.card heq)) (hW_gt J hiJ hIJ hJd) y' hy'_inj
    · intro J hJmem
      rcases Finset.mem_insert.mp hJmem with hJI | hJdone
      · rw [hJI]
        intro y' hy'_inj
        have instFinSubB : Fintype {b : β // b ∉ Set.range y'} := Fintype.ofFinite _
        have hspec := Classical.choose_spec (hw_stop y' hy'_inj)
        have hsl_eq : (fun z : Fin I.card → {b : β // b ∉ Set.range y'} ↦
              subTensorSlice W' I y' (fun k ↦ (z k).val)) =
            fun z : Fin I.card → {b : β // b ∉ Set.range y'} ↦
              (subTensorSlice W I (fun j ↦ (y' j).val) -
                ∑ u : Fin r, (Classical.choose (hw_stop y' hy'_inj)) u •
                  subTensorSlice W I (w u))
                (fun k ↦ (z k).val.val) := by
          funext z
          have h1 := subTensorSlice_comp_map Subtype.val W I y' (fun k ↦ (z k).val)
          rw [subTensorSlice_apply] at h1
          rw [subTensorSlice_apply]
          simp only [W', P', termP, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine congrArg₂ (· - ·) h1 ?_
          refine Finset.sum_congr rfl fun u _ ↦ congrArg₂ (· * ·) ?_ ?_
          · have hy'_eq : (fun j : ↥Iᶜ ↦
                subTensorMerge (X := fun _ ↦ β) I y' (fun k ↦ (z k).val) j.val) = y' :=
              funext fun j ↦ subTensorMerge_compl (X := fun _ ↦ β) I y' (fun k ↦ (z k).val) j
            rw [hy'_eq]
            simp [f_coef, hy'_inj]
          · refine congrArg (subTensorSlice W I (w u)) (funext fun k ↦ ?_)
            exact congrArg Subtype.val
              (subTensorMerge_orderIso (X := fun _ ↦ β) I y' (fun k0 ↦ (z k0).val) k)
        rw [hsl_eq]
        exact hspec.trans (le_max_left (G_at 0) _)
      · intro y' hy'_inj
        have hiJ : (⟨0, by omega⟩ : Fin d) ∈ J := hdone_0 J hJdone
        have hJcard : J.card = I.card := hdone_card J hJdone
        have hne : J ≠ I := fun heq ↦ hI_not_done (heq ▸ hJdone)
        exact hother_inv J hiJ (by omega) (by omega) hne (hW_done J hJdone) y' hy'_inj
  have hW'_epr : essentialPartitionRank W' ≤ E_next := hNext W' hInv'
  have hWres_epr : essentialPartitionRank W_res ≤ E_next + N := by
    have heq : W_res = W' + P' := (sub_add_cancel W_res P').symm
    rw [heq]
    have hP'_epr : essentialPartitionRank P' ≤ N :=
      (essentialPartitionRank_le_partitionRank P').trans hP'_pr
    exact (essentialPartitionRank_add_le W' P').trans (Nat.add_le_add hW'_epr hP'_epr)
  have hS_del_card : ∀ [DecidableEq α] [Fintype S_del], S_del.toFinset.card ≤ N * d := by
    intro _ _
    have hsub : S_del.toFinset ⊆ Finset.univ.biUnion fun u : Fin r ↦ Finset.univ.image (w u) := by
      intro a ha
      rw [Set.mem_toFinset] at ha
      obtain ⟨u, j, rfl⟩ := Set.mem_iUnion.mp ha
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
        Finset.mem_image_of_mem (w u) (Finset.mem_univ j)⟩
    calc S_del.toFinset.card
        ≤ (Finset.univ.biUnion fun u : Fin r ↦ Finset.univ.image (w u)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u : Fin r, (Finset.univ.image (w u)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin r, d := Finset.sum_le_sum fun u _ ↦
          Finset.card_image_le.trans ((Finset.card_univ.trans_le
            (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans_eq
            (Fintype.card_fin d))
      _ = r * d := by simp
      _ ≤ N * d := Nat.mul_le_mul_right d hr_le
  have hdel_W := essentialPartitionRank_delete_set_le (by omega) S_del (B := N * d) hS_del_card W
  calc essentialPartitionRank W
      ≤ essentialPartitionRank W_res + d * (N * d) := hdel_W
    _ ≤ (E_next + N) + d * (N * d) := Nat.add_le_add_right hWres_epr _
    _ = E_next + E_add := by
        dsimp only [E_add]
        ring

private lemma eliminate_subset_disjoint {d : ℕ} (hd : 3 ≤ d)
    {k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1)
    (Λk : ℕ → ℕ)
    (hIHk : ∀ {K : Type u} [Field K] {β : Type v} [Fintype β] (l' : ℕ) (U : (Fin k → β) → K),
      Λk l' ≤ essentialPartitionRank U → l' ≤ disjointPartitionRank U)
    (todo doneSet : Finset (Finset (Fin d)))
    (hdisj : Disjoint todo doneSet)
    (htodo_0 : ∀ J ∈ todo, (⟨0, by omega⟩ : Fin d) ∈ J)
    (htodo_card : ∀ J ∈ todo, J.card = k)
    (hdone_0 : ∀ J ∈ doneSet, (⟨0, by omega⟩ : Fin d) ∈ J)
    (hdone_card : ∀ J ∈ doneSet, J.card = k)
    (M_cur L_cur : ℕ) :
    ∃ M_next L_next E_add : ℕ,
      ∀ {E_next : ℕ},
        (∀ {K : Type u} [Field K] {β : Type v} [Fintype β] (W' : (Fin d → β) → K),
          HasDisjointSliceInv hd W' k (todo ∪ doneSet) M_next L_next →
          essentialPartitionRank W' ≤ E_next) →
        ∀ {K : Type u} [Field K] {α : Type v} [Fintype α] (W : (Fin d → α) → K),
          HasDisjointSliceInv hd W k doneSet M_cur L_cur →
          essentialPartitionRank W ≤ E_next + E_add := by
  classical
  induction todo using Finset.induction_on generalizing doneSet M_cur L_cur with
  | empty =>
    refine ⟨M_cur, L_cur, 0, fun {E_next} hNext {K} _ {α} _ W hInv ↦ ?_⟩
    rw [Nat.add_zero]
    exact hNext W (by simpa using hInv)
  | insert I todo' hI_not_todo ih =>
    have hiI : (⟨0, by omega⟩ : Fin d) ∈ I := htodo_0 I (Finset.mem_insert_self I todo')
    have hIcard : I.card = k := htodo_card I (Finset.mem_insert_self I todo')
    have hI_not_done : I ∉ doneSet :=
      Finset.disjoint_left.mp hdisj (Finset.mem_insert_self I todo')
    have hIHI : ∀ {K : Type u} [Field K] {β : Type v} [Fintype β] (l' : ℕ)
        (U : (Fin I.card → β) → K),
        Λk l' ≤ essentialPartitionRank U → l' ≤ disjointPartitionRank U := by
      cases hIcard
      exact hIHk
    obtain ⟨M₁, L₁, Eadd₁, hStep₁⟩ :=
      eliminate_single_slice_disjoint hd hiI (hIcard ▸ hk2) (hIcard ▸ hkd) Λk hIHI
        doneSet hdone_0 (fun J hJ ↦ (hdone_card J hJ).trans hIcard.symm) hI_not_done M_cur L_cur
    have hdisj' : Disjoint todo' (insert I doneSet) :=
      Finset.disjoint_insert_right.mpr
        ⟨hI_not_todo, Finset.disjoint_of_subset_left (Finset.subset_insert I todo') hdisj⟩
    have htodo'_0 : ∀ J ∈ todo', (⟨0, by omega⟩ : Fin d) ∈ J :=
      fun J hJ ↦ htodo_0 J (Finset.mem_insert_of_mem hJ)
    have htodo'_card : ∀ J ∈ todo', J.card = k :=
      fun J hJ ↦ htodo_card J (Finset.mem_insert_of_mem hJ)
    have hdone'_0 : ∀ J ∈ insert I doneSet, (⟨0, by omega⟩ : Fin d) ∈ J := fun J hJ ↦ by
      rcases Finset.mem_insert.mp hJ with hJI | hJd
      · exact hJI ▸ hiI
      · exact hdone_0 J hJd
    have hdone'_card : ∀ J ∈ insert I doneSet, J.card = k := fun J hJ ↦ by
      rcases Finset.mem_insert.mp hJ with hJI | hJd
      · exact hJI ▸ hIcard
      · exact hdone_card J hJd
    obtain ⟨M₂, L₂, Eadd₂, hStep₂⟩ :=
      ih (insert I doneSet) hdisj' htodo'_0 htodo'_card hdone'_0 hdone'_card M₁ L₁
    refine ⟨M₂, L₂, Eadd₂ + Eadd₁, fun {E_next} hNext {K} _ {α} _ W hInv ↦ ?_⟩
    have hunion_eq : todo' ∪ insert I doneSet = insert I todo' ∪ doneSet :=
      Finset.ext fun J ↦ by simp
    have hMid : ∀ {K₁ : Type u} [Field K₁] {β₁ : Type v} [Fintype β₁] (W₁ : (Fin d → β₁) → K₁),
        HasDisjointSliceInv hd W₁ I.card (insert I doneSet) M₁ L₁ →
        essentialPartitionRank W₁ ≤ E_next + Eadd₂ := fun W₁ hInv₁ ↦ by
      refine hStep₂ (fun W₂ hInv₂ ↦ hNext W₂ (hunion_eq ▸ hInv₂)) W₁ ?_
      exact ⟨hInv₁.1, fun J hiJ hIJ hJd ↦ hInv₁.2.1 J hiJ (hIcard.symm ▸ hIJ) hJd, hInv₁.2.2⟩
    have hTop := hStep₁ hMid W
      ⟨hInv.1, fun J hiJ hIJ hJd ↦ hInv.2.1 J hiJ (hIcard ▸ hIJ) hJd, hInv.2.2⟩
    omega

private lemma eliminate_all_layers_disjoint {d : ℕ} (hd : 3 ≤ d)
    (Λ_ih : ℕ → ℕ → ℕ)
    (hIH : ∀ {k : ℕ}, 2 ≤ k → k < d →
      ∀ {K : Type u} [Field K] {β : Type v} [Fintype β] (l' : ℕ) (U : (Fin k → β) → K),
        Λ_ih k l' ≤ essentialPartitionRank U → l' ≤ disjointPartitionRank U)
    (M_init : ℕ) (s : ℕ) (hs : s ≤ d - 2) :
    ∃ M_out L_out E_add : ℕ,
      ∀ {E_next : ℕ},
        (∀ {K : Type u} [Field K] {β : Type v} [Fintype β] (W' : (Fin d → β) → K),
          disjointPartitionRank W' ≤ M_out →
          (∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J →
            d - s ≤ J.card → J.card ≤ d - 1 →
            ∀ y : ↥Jᶜ → β, Function.Injective y →
              essentialPartitionRank
                (fun z : Fin J.card → {a : β // a ∉ Set.range y} ↦
                  subTensorSlice W' J y (fun k0 ↦ (z k0).val)) ≤ L_out) →
          essentialPartitionRank W' ≤ E_next) →
        ∀ {K : Type u} [Field K] {α : Type v} [Fintype α] (T : (Fin d → α) → K),
          disjointPartitionRank T ≤ M_init →
          essentialPartitionRank T ≤ E_next + E_add := by
  classical
  induction s with
  | zero =>
    refine ⟨M_init, 0, 0, fun {E_next} hNext {K} _ {α} _ T hT ↦ ?_⟩
    rw [Nat.add_zero]
    exact hNext T hT fun J _ hJge hJle ↦ by omega
  | succ s ih =>
    obtain ⟨M₁, L₁, Eadd₁, hPrev⟩ := ih (by omega)
    let k : ℕ := d - (s + 1)
    have hk2 : 2 ≤ k := by omega
    have hkd : k ≤ d - 1 := by omega
    let layerSet : Finset (Finset (Fin d)) :=
      Finset.univ.filter fun J : Finset (Fin d) ↦ (⟨0, by omega⟩ : Fin d) ∈ J ∧ J.card = k
    obtain ⟨M₂, L₂, Eadd₂, hLayer⟩ :=
      eliminate_subset_disjoint hd hk2 hkd (Λ_ih k) (hIH hk2 (by omega))
        layerSet ∅ (Finset.disjoint_empty_right _)
        (fun J hJ ↦ (Finset.mem_filter.mp hJ).2.1)
        (fun J hJ ↦ (Finset.mem_filter.mp hJ).2.2)
        (fun _ h ↦ (Finset.notMem_empty _ h).elim)
        (fun _ h ↦ (Finset.notMem_empty _ h).elim)
        M₁ L₁
    refine ⟨M₂, L₂, Eadd₂ + Eadd₁, fun {E_next} hNext {K} _ {α} _ T hT ↦ ?_⟩
    have hMid : ∀ {K₁ : Type u} [Field K₁] {β₁ : Type v} [Fintype β₁] (W₁ : (Fin d → β₁) → K₁),
        disjointPartitionRank W₁ ≤ M₁ →
        (∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J →
          d - s ≤ J.card → J.card ≤ d - 1 →
          ∀ y : ↥Jᶜ → β₁, Function.Injective y →
            essentialPartitionRank
              (fun z : Fin J.card → {a : β₁ // a ∉ Set.range y} ↦
                subTensorSlice W₁ J y (fun k0 ↦ (z k0).val)) ≤ L₁) →
        essentialPartitionRank W₁ ≤ E_next + Eadd₂ := fun W₁ hW₁_dpr hW₁_gt ↦ by
      refine hLayer (fun W₂ hInv₂ ↦ hNext W₂ hInv₂.1 fun J hiJ hJge hJle y hy ↦ ?_) W₁
        ⟨hW₁_dpr, fun J hiJ hIJ hJd y hy ↦ hW₁_gt J hiJ (by omega) hJd y hy,
          fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      rcases eq_or_lt_of_le hJge with hJeq | hJgt
      · have hmem : J ∈ layerSet ∪ ∅ := Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hiJ, hJeq.symm⟩)
        exact hInv₂.2.2 J hmem y hy
      · exact hInv₂.2.1 J hiJ hJgt hJle y hy
    have hTop := hPrev hMid T hT
    omega

/-! ### 5. Main disjoint-subtensor theorem (Karam 2026, Theorem 1.5) -/

/-- **High-rank disjoint subtensors from essential partition rank (Karam 2026, Theorem 1.5)**:
for every order `d ≥ 2`, there exists a monotone growth function `Λ : ℕ → ℕ` such that for every
field `K`, every finite index type `α`, every target rank `l : ℕ`, and every tensor
`T : (Fin d → α) → K`, if `Λ l ≤ essentialPartitionRank T`, then `l ≤ disjointPartitionRank T`. -/
theorem exists_essentialPartitionRank_bound_of_disjointPartitionRank {d : ℕ} (hd : 2 ≤ d) :
    ∃ Λ : ℕ → ℕ, Monotone Λ ∧
      ∀ {K : Type u} [Field K] {α : Type v} [Fintype α] (l : ℕ) (T : (Fin d → α) → K),
        Λ l ≤ essentialPartitionRank T → l ≤ disjointPartitionRank T := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases eq_or_lt_of_le hd with rfl | hd_gt2
    · refine ⟨fun l ↦ 3 * l, fun a b hab ↦ Nat.mul_le_mul_left 3 hab,
        fun l T h ↦ disjointRankMinors_two l T h⟩
    · have hd3 : 3 ≤ d := hd_gt2
      let Λ_ih : ℕ → ℕ → ℕ := fun k l' ↦
        if hk : 2 ≤ k ∧ k < d then Classical.choose (ih k hk.2 hk.1) l' else 0
      have hIH : ∀ {k : ℕ}, 2 ≤ k → k < d →
          ∀ {K : Type u} [Field K] {β : Type v} [Fintype β] (l' : ℕ) (U : (Fin k → β) → K),
            Λ_ih k l' ≤ essentialPartitionRank U → l' ≤ disjointPartitionRank U := by
        intro k hk2 hkd K instK β instB l' U
        have hk : 2 ≤ k ∧ k < d := ⟨hk2, hkd⟩
        dsimp only [Λ_ih]
        rw [dite_eq_left hk]
        exact (Classical.choose_spec (ih k hkd hk2)).2 l' U
      have hraw : ∀ l : ℕ, ∃ E : ℕ,
          ∀ {K : Type u} [Field K] {α : Type v} [Fintype α] (T : (Fin d → α) → K),
            E ≤ essentialPartitionRank T → l ≤ disjointPartitionRank T := fun l ↦ by
        obtain ⟨M_out, L_out, E_add, hElim⟩ :=
          eliminate_all_layers_disjoint hd3 Λ_ih hIH l (d - 2) le_rfl
        let L_star : ℕ := max 1 (max M_out L_out)
        let R : ℕ := (2 * L_star) ^ (2 ^ (d - 2))
        let E_base : ℕ := (d ^ 2 + 1) * R
        refine ⟨E_base + E_add + 1, fun {K} _ {α} _ T hT_high ↦ ?_⟩
        by_contra hlt
        have hdpr_le : disjointPartitionRank T ≤ l := by omega
        have hEnd : ∀ {K₁ : Type u} [Field K₁] {β₁ : Type v} [Fintype β₁]
            (W' : (Fin d → β₁) → K₁),
            disjointPartitionRank W' ≤ M_out →
            (∀ J : Finset (Fin d), (⟨0, by omega⟩ : Fin d) ∈ J →
              d - (d - 2) ≤ J.card → J.card ≤ d - 1 →
              ∀ y : ↥Jᶜ → β₁, Function.Injective y →
                essentialPartitionRank
                  (fun z : Fin J.card → {a : β₁ // a ∉ Set.range y} ↦
                    subTensorSlice W' J y (fun k0 ↦ (z k0).val)) ≤ L_out) →
            essentialPartitionRank W' ≤ E_base := by
          intro K₁ _ β₁ _ W' hW'_dpr hW'_sl
          refine essentialPartitionRank_le_of_disjoint_flattening (by omega) R W' fun X hX ↦ ?_
          have hWX_pr : Function.partitionRank (fun x : ∀ i, X i ↦ W' (fun i ↦ (x i).val)) ≤
              L_star := by
            have h1 : Function.partitionRank (fun x : ∀ i, X i ↦ W' (fun i ↦ (x i).val)) ≤
                disjointPartitionRank W' :=
              le_disjointPartitionRank_iff.mpr ⟨X, hX, le_rfl⟩
            exact (h1.trans hW'_dpr).trans ((le_max_left M_out L_out).trans (le_max_right 1 _))
          have hWX_sl : ∀ (J : Finset (Fin d)), (⟨0, by omega⟩ : Fin d) ∈ J →
              2 ≤ J.card → J.card ≤ d - 1 →
              ∀ y : ∀ j : ↥Jᶜ, X j.val,
                Function.partitionRank
                  (subTensorSlice (fun x : ∀ i, X i ↦ W' (fun i ↦ (x i).val)) J y) ≤ L_star := by
            intro J hiJ hJ2 hJd y
            obtain ⟨hy_inj, hle⟩ := partitionRank_subTensorSlice_disjoint_le W' hX J y
            have h2 := hW'_sl J hiJ (by omega) hJd _ hy_inj
            exact (hle.trans h2).trans ((le_max_right M_out L_out).trans (le_max_right 1 _))
          exact BlockElimination.zero_anchored_flattening_bound (by omega)
            (fun x : ∀ i, X i ↦ W' (fun i ↦ (x i).val)) (le_max_left 1 _) hWX_pr hWX_sl
        have hT_epr : essentialPartitionRank T ≤ E_base + E_add := hElim hEnd T hdpr_le
        omega
      choose rawE hrawE using hraw
      let Λ : ℕ → ℕ := fun l ↦ ∑ m ∈ Finset.range (l + 1), rawE m
      have hΛ_mono : Monotone Λ := fun a b hab ↦ by
        induction hab with
        | refl => exact le_rfl
        | step _ ih_le =>
          dsimp only [Λ] at ih_le ⊢
          conv_rhs => rw [Finset.sum_range_succ]
          exact ih_le.trans (Nat.le_add_right _ _)
      refine ⟨Λ, hΛ_mono, fun {K} _ {α} _ l T hT ↦ ?_⟩
      have hle_Λ : rawE l ≤ Λ l := by
        dsimp only [Λ]
        rw [Finset.sum_range_succ]
        exact Nat.le_add_left (rawE l) _
      exact hrawE l T (hle_Λ.trans hT)

end TensorRank.DisjointSubtensor
