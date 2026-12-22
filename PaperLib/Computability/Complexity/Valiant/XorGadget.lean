module

public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Permanent Block Factoring and Valiant XOR / Clause Gadgets

Provides reusable universe-polymorphic block-diagonal factoring and gadget-elimination lemmas for
`Matrix.permanent` together with the explicit `4 × 4` XOR coupling gadget `valiantXorMatrix` and
`3 × 3` OR clause gadget `valiantClauseMatrix` over any commutative ring `R`.

## Main declarations

- **Reindexing and block factoring**: `Computability.permanent_reindex`,
  `Computability.permanent_eq_sum_row`, `Computability.permanent_blockDiag`,
  `Computability.permanent_finBlockDiag`.
- **Single-edge and XOR gadget elimination**: `Computability.permanent_elimSingleEdgeGadget`,
  `Computability.valiantXorMatrix`, `Computability.valiantClauseMatrix`,
  `Computability.valiantClauseCollapsed`, `Computability.valiantClauseCollapsed_permanent`,
  `Computability.permanent_elimXorGadget`.
-/

public section

namespace Computability

/-! ### Section 1: Reindexing, Row Sums, and Block-Diagonal Permanent Factoring -/

/-- Reindexing both dimensions of a square matrix by an equivalence `e : α ≃ β` preserves
`Matrix.permanent`. -/
theorem permanent_reindex {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    (e : α ≃ β) (M : Matrix α α R) :
    (M.reindex e e).permanent = M.permanent := by
  refine Fintype.sum_equiv (Equiv.permCongr e).symm _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e.symm _ _ fun x ↦ ?_
  simp

/-- Row-oriented expansion of `Matrix.permanent`:
`M.permanent = ∑ σ : Equiv.Perm α, ∏ i : α, M i (σ i)`. -/
theorem permanent_eq_sum_row {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (M : Matrix α α R) :
    M.permanent = ∑ σ : Equiv.Perm α, ∏ i : α, M i (σ i) := by
  rw [← Matrix.permanent_transpose M, Matrix.permanent]
  rfl

private lemma perm_sum_maps_inl_of_cross_zero {α β : Type*} [Finite α] [Finite β]
    (σ : Equiv.Perm (α ⊕ β)) (hIn : ∀ a : α, ∃ a' : α, σ (Sum.inl a) = Sum.inl a') :
    ∃ (τ : Equiv.Perm α) (π : Equiv.Perm β), σ = Equiv.Perm.sumCongr τ π := by
  classical
  choose f hf using hIn
  have hfInj : Function.Injective f := fun a₁ a₂ h ↦ by
    apply @Sum.inl.inj α β
    exact σ.injective (by rw [hf a₁, hf a₂, h])
  have hfBij : Function.Bijective f := Finite.injective_iff_bijective.mp hfInj
  let τ : Equiv.Perm α := Equiv.ofBijective f hfBij
  have hOut : ∀ b : β, ∃ b' : β, σ (Sum.inr b) = Sum.inr b' := fun b ↦ by
    cases hsb : σ (Sum.inr b) with
    | inl a' =>
      obtain ⟨a, ha⟩ := hfBij.2 a'
      have heq : σ (Sum.inr b) = σ (Sum.inl a) := by rw [hsb, hf a, ha]
      have hbad := σ.injective heq
      cases hbad
    | inr b' => exact ⟨b', rfl⟩
  choose g hg using hOut
  have hgInj : Function.Injective g := fun b₁ b₂ h ↦ by
    apply @Sum.inr.inj α β
    exact σ.injective (by rw [hg b₁, hg b₂, h])
  have hgBij : Function.Bijective g := Finite.injective_iff_bijective.mp hgInj
  let π : Equiv.Perm β := Equiv.ofBijective g hgBij
  refine ⟨τ, π, Equiv.ext fun z ↦ ?_⟩
  cases z with
  | inl a => exact hf a
  | inr b => exact hg b

/-- Block-diagonal factoring for `Matrix.permanent` on a disjoint sum `α ⊕ β`. -/
theorem permanent_blockDiag {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    (M : Matrix (α ⊕ β) (α ⊕ β) R)
    (h12 : ∀ a b, M (Sum.inl a) (Sum.inr b) = 0) :
    M.permanent =
      (M.submatrix Sum.inl Sum.inl).permanent * (M.submatrix Sum.inr Sum.inr).permanent := by
  rw [permanent_eq_sum_row M, permanent_eq_sum_row (M.submatrix Sum.inl Sum.inl),
    permanent_eq_sum_row (M.submatrix Sum.inr Sum.inr)]
  let embed : Equiv.Perm α × Equiv.Perm β → Equiv.Perm (α ⊕ β) :=
    fun p ↦ Equiv.Perm.sumCongr p.1 p.2
  have hembedInj : Function.Injective embed := fun p₁ p₂ h ↦ by
    ext x
    · have hx := congrFun (congrArg DFunLike.coe h) (Sum.inl x)
      exact @Sum.inl.inj α β _ _ (by simpa [embed] using hx)
    · have hx := congrFun (congrArg DFunLike.coe h) (Sum.inr x)
      exact @Sum.inr.inj α β _ _ (by simpa [embed] using hx)
  have hsum : (∑ σ : Equiv.Perm (α ⊕ β), ∏ z : α ⊕ β, M z (σ z)) =
      ∑ p : Equiv.Perm α × Equiv.Perm β, ∏ z : α ⊕ β, M z (embed p z) := by
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed))
        fun σ _ hnot ↦ ?_).symm.trans ?_
    · rw [Finset.mem_image] at hnot
      by_contra hnz
      have hIn : ∀ a : α, ∃ a' : α, σ (Sum.inl a) = Sum.inl a' := fun a ↦ by
        cases hsa : σ (Sum.inl a) with
        | inl a' => exact ⟨a', rfl⟩
        | inr b =>
          exfalso
          apply hnz
          refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)) ?_
          rw [hsa, h12]
      obtain ⟨τ, π, rfl⟩ := perm_sum_maps_inl_of_cross_zero σ hIn
      exact hnot ⟨(τ, π), Finset.mem_univ _, rfl⟩
    · exact Finset.sum_image fun p₁ _ p₂ _ h ↦ hembedInj h
  rw [hsum, Fintype.sum_prod_type]
  have hprod : ∀ τ : Equiv.Perm α, ∀ π : Equiv.Perm β,
      (∏ z : α ⊕ β, M z (embed (τ, π) z)) =
        (∏ a : α, M (Sum.inl a) (Sum.inl (τ a))) *
          (∏ b : β, M (Sum.inr b) (Sum.inr (π b))) := fun τ π ↦ by
    rw [Fintype.prod_sum_type]
    rfl
  simp_rw [hprod]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum]
  rfl

/-- Block-diagonal permanent factoring across `k` disjoint blocks indexed by `Fin k × α`. -/
theorem permanent_finBlockDiag {k : ℕ} {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (M : Matrix (Fin k × α) (Fin k × α) R)
    (hcross : ∀ i j : Fin k, ∀ x y : α, i ≠ j → M (i, x) (j, y) = 0) :
    M.permanent = ∏ i : Fin k, (Matrix.of fun x y : α ↦ M (i, x) (i, y)).permanent := by
  induction k with
  | zero =>
    rw [Matrix.permanent_isEmpty, Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    let e : (Fin (k + 1) × α) ≃ α ⊕ (Fin k × α) :=
      { toFun := fun ⟨i, a⟩ ↦ Fin.cases (Sum.inl a) (fun j ↦ Sum.inr (j, a)) i
        invFun := Sum.elim (fun a ↦ (0, a)) (fun ⟨j, a⟩ ↦ (j.succ, a))
        left_inv := fun ⟨i, a⟩ ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun z ↦ by cases z <;> rfl }
    have hsplit : M.permanent = (M.reindex e e).permanent :=
      (permanent_reindex e M).symm
    have he0 : ∀ x : α, e.symm (Sum.inl x) = (0, x) := fun _ ↦ rfl
    have heS : ∀ i : Fin k, ∀ x : α, e.symm (Sum.inr (i, x)) = (i.succ, x) := fun _ _ ↦ rfl
    rw [hsplit, permanent_blockDiag (M.reindex e e) fun x p ↦ by
      cases p with
      | mk i y =>
        simp only [Matrix.reindex_apply]
        exact hcross 0 i.succ x y fun h ↦ absurd (congrArg Fin.val h.symm) (Nat.succ_ne_zero i.val)]
    rw [Fin.prod_univ_succ]
    have hhead : ((M.reindex e e).submatrix Sum.inl Sum.inl).permanent =
        (Matrix.of fun x y : α ↦ M (0, x) (0, y)).permanent := rfl
    have hm : ∀ i : Fin k,
        (Matrix.of fun x y : α ↦ ((M.reindex e e).submatrix Sum.inr Sum.inr) (i, x) (i, y)) =
          Matrix.of fun x y : α ↦ M (i.succ, x) (i.succ, y) := fun i ↦ by
      ext x y; simp [heS]
    have hih := ih (M := (M.reindex e e).submatrix Sum.inr Sum.inr) fun i j x y hij ↦ by
      simp only [Matrix.submatrix_apply, Matrix.reindex_apply, heS]
      exact hcross i.succ j.succ x y (fun h ↦ hij (Fin.succ_injective k h))
    have htail : ((M.reindex e e).submatrix Sum.inr Sum.inr).permanent =
        ∏ i : Fin k, (Matrix.of fun x y : α ↦ M (i.succ, x) (i.succ, y)).permanent := by
      rw [hih]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hm i]
    rw [hhead, htail]

/-! ### Section 2: Boundary Conservation, Swap Conjugation, and Gadget Elimination -/

private lemma card_perm_out_eq_in {α β : Type*} [Fintype β] (σ : Equiv.Perm (α ⊕ β)) :
    (Finset.univ.filter fun i : β ↦ (σ (Sum.inr i)).isLeft).card =
      (Finset.univ.filter fun j : β ↦ (σ.symm (Sum.inr j)).isLeft).card := by
  classical
  let P1 : β → Prop := fun i ↦ ¬ (σ (Sum.inr i)).isLeft
  let P2 : β → Prop := fun j ↦ ¬ (σ.symm (Sum.inr j)).isLeft
  have hstay : (Finset.univ.filter P1).card = (Finset.univ.filter P2).card := by
    refine Finset.card_nbij' (fun i ↦ (σ (Sum.inr i)).elim (fun _ ↦ i) id)
      (fun j ↦ (σ.symm (Sum.inr j)).elim (fun _ ↦ j) id) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P1] at hi ⊢
      cases hs : σ (Sum.inr i) with
      | inl _ => simp [hs] at hi
      | inr j =>
        have hsym : σ.symm (Sum.inr j) = Sum.inr i := σ.symm_apply_eq.mpr hs.symm
        simp [P2, hsym]
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P2] at hj ⊢
      cases hs : σ.symm (Sum.inr j) with
      | inl _ => simp [hs] at hj
      | inr i =>
        have hfwd : σ (Sum.inr i) = Sum.inr j := (σ.symm_apply_eq.mp hs).symm
        simp [P1, hfwd]
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P1] at hi
      cases hs : σ (Sum.inr i) with
      | inl _ => simp [hs] at hi
      | inr j =>
        have hsym : σ.symm (Sum.inr j) = Sum.inr i := σ.symm_apply_eq.mpr hs.symm
        simp [hs, hsym]
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P2] at hj
      cases hs : σ.symm (Sum.inr j) with
      | inl _ => simp [hs] at hj
      | inr i =>
        have hfwd : σ (Sum.inr i) = Sum.inr j := (σ.symm_apply_eq.mp hs).symm
        simp [hs, hfwd]
  have h1 : (Finset.univ.filter fun i : β ↦ (σ (Sum.inr i)).isLeft).card +
      (Finset.univ.filter P1).card = Fintype.card β := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl fun i : β ↦ (σ (Sum.inr i)).isLeft)
  have h2 : (Finset.univ.filter fun j : β ↦ (σ.symm (Sum.inr j)).isLeft).card +
      (Finset.univ.filter P2).card = Fintype.card β := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl fun j : β ↦ (σ.symm (Sum.inr j)).isLeft)
  omega

private lemma sum_ite_eq_sum_subtype {γ R : Type*} [Fintype γ] [AddCommMonoid R]
    (P : γ → Prop) [DecidablePred P] (h : γ → R) :
    (∑ x : γ, if P x then h x else 0) = ∑ x : {x : γ // P x}, h x := by
  rw [← Fintype.sum_subtype_add_sum_subtype P fun x ↦ if P x then h x else 0]
  have h1 : (∑ x : {x : γ // P x}, if P x then h x else 0) = ∑ x : {x : γ // P x}, h x :=
    Finset.sum_congr rfl fun x _ ↦ ite_eq_left x.property
  have h2 : (∑ x : {x : γ // ¬ P x}, if P x then h x else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right x.property
  rw [h1, h2, add_zero]

private lemma sum_perm_swap_factor {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    (Pα : Equiv.Perm α → Prop) [DecidablePred Pα]
    (Pβ : Equiv.Perm β → Prop) [DecidablePred Pβ]
    (s : Equiv.Perm (α ⊕ β)) (hs : s * s = 1)
    (Pσ : Equiv.Perm (α ⊕ β) → Prop) [DecidablePred Pσ]
    (hchar : ∀ σ : Equiv.Perm (α ⊕ β), Pσ σ ↔
      ∃ (τ : Equiv.Perm α) (π : Equiv.Perm β),
        Pα τ ∧ Pβ π ∧ σ = (Equiv.Perm.sumCongr τ π).trans s)
    (f : Equiv.Perm (α ⊕ β) → R) (fα : Equiv.Perm α → R) (fβ : Equiv.Perm β → R)
    (hprod : ∀ (τ : Equiv.Perm α) (π : Equiv.Perm β), Pα τ → Pβ π →
      f ((Equiv.Perm.sumCongr τ π).trans s) = fα τ * fβ π) :
    (∑ σ : Equiv.Perm (α ⊕ β), if Pσ σ then f σ else 0) =
      (∑ τ : Equiv.Perm α, if Pα τ then fα τ else 0) *
        (∑ π : Equiv.Perm β, if Pβ π then fβ π else 0) := by
  let g : {p : Equiv.Perm α × Equiv.Perm β // Pα p.1 ∧ Pβ p.2} →
      {σ : Equiv.Perm (α ⊕ β) // Pσ σ} :=
    fun ⟨⟨τ, π⟩, hτ, hπ⟩ ↦ ⟨(Equiv.Perm.sumCongr τ π).trans s,
      (hchar _).mpr ⟨τ, π, hτ, hπ, rfl⟩⟩
  have hgBij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨τ₁, π₁⟩, h₁⟩ ⟨⟨τ₂, π₂⟩, h₂⟩ h
      have hsc : Equiv.Perm.sumCongr τ₁ π₁ = Equiv.Perm.sumCongr τ₂ π₂ := by
        have heq := congrArg Subtype.val h
        change (Equiv.Perm.sumCongr τ₁ π₁).trans s = (Equiv.Perm.sumCongr τ₂ π₂).trans s at heq
        have heq2 : s * Equiv.Perm.sumCongr τ₁ π₁ = s * Equiv.Perm.sumCongr τ₂ π₂ := heq
        calc
          Equiv.Perm.sumCongr τ₁ π₁ = 1 * Equiv.Perm.sumCongr τ₁ π₁ := (one_mul _).symm
          _ = (s * s) * Equiv.Perm.sumCongr τ₁ π₁ := by rw [hs]
          _ = s * (s * Equiv.Perm.sumCongr τ₁ π₁) := mul_assoc _ _ _
          _ = s * (s * Equiv.Perm.sumCongr τ₂ π₂) := by rw [heq2]
          _ = (s * s) * Equiv.Perm.sumCongr τ₂ π₂ := (mul_assoc _ _ _).symm
          _ = Equiv.Perm.sumCongr τ₂ π₂ := by rw [hs, one_mul]
      ext x
      · have hx := congrFun (congrArg DFunLike.coe hsc) (Sum.inl x)
        exact @Sum.inl.inj α β _ _ (by simpa using hx)
      · have hx := congrFun (congrArg DFunLike.coe hsc) (Sum.inr x)
        exact @Sum.inr.inj α β _ _ (by simpa using hx)
    · rintro ⟨σ, hσ⟩
      obtain ⟨τ, π, hτ, hπ, rfl⟩ := (hchar σ).mp hσ
      exact ⟨⟨(τ, π), hτ, hπ⟩, rfl⟩
  rw [sum_ite_eq_sum_subtype Pσ f, sum_ite_eq_sum_subtype Pα fα, sum_ite_eq_sum_subtype Pβ fβ]
  have heq : (∑ x : {σ : Equiv.Perm (α ⊕ β) // Pσ σ}, f x.val) =
      ∑ p : {p : Equiv.Perm α × Equiv.Perm β // Pα p.1 ∧ Pβ p.2}, fα p.val.1 * fβ p.val.2 :=
    (Fintype.sum_equiv (Equiv.ofBijective g hgBij)
      (fun p ↦ fα p.val.1 * fβ p.val.2) (fun x ↦ f x.val) fun ⟨⟨τ, π⟩, hτ, hπ⟩ ↦
        (hprod τ π hτ hπ).symm).symm
  rw [heq]
  have hpair :
      (∑ p : {τ : Equiv.Perm α // Pα τ} × {π : Equiv.Perm β // Pβ π}, fα p.1 * fβ p.2) =
        ∑ p : {p : Equiv.Perm α × Equiv.Perm β // Pα p.1 ∧ Pβ p.2}, fα p.val.1 * fβ p.val.2 :=
    Fintype.sum_equiv
      { toFun := fun ⟨⟨τ, hτ⟩, ⟨π, hπ⟩⟩ ↦ ⟨(τ, π), hτ, hπ⟩
        invFun := fun ⟨⟨τ, π⟩, hτ, hπ⟩ ↦ ⟨⟨τ, hτ⟩, ⟨π, hπ⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
      _ _ fun _ ↦ rfl
  rw [← hpair, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum]

private lemma exists_perm_of_swap_preserves {α β : Type*} [Finite α] [Finite β]
    (σ s : Equiv.Perm (α ⊕ β)) (hs : s * s = 1)
    (hL : ∀ x : α, ∃ x' : α, s (σ (Sum.inl x)) = Sum.inl x') :
    ∃ (τ : Equiv.Perm α) (π : Equiv.Perm β), σ = (Equiv.Perm.sumCongr τ π).trans s := by
  let σ' : Equiv.Perm (α ⊕ β) := σ.trans s
  obtain ⟨τ, π, htp⟩ := perm_sum_maps_inl_of_cross_zero σ' hL
  have hσeq : σ = (Equiv.Perm.sumCongr τ π).trans s := by
    have heq : s * σ = Equiv.Perm.sumCongr τ π := htp
    calc
      σ = 1 * σ := (one_mul _).symm
      _ = (s * s) * σ := by rw [hs]
      _ = s * (s * σ) := mul_assoc _ _ _
      _ = s * Equiv.Perm.sumCongr τ π := by rw [heq]
  exact ⟨τ, π, hσeq⟩

/-- Eliminating a single-entry, single-exit gadget `β` coupled across `(u → inV)` and `(outV → v)`
from `Matrix.permanent` on `α ⊕ β`. -/
theorem permanent_elimSingleEdgeGadget {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    (M : Matrix (α ⊕ β) (α ⊕ β) R) (u v : α) (inV outV : β)
    (h_in : ∀ x j, M (Sum.inl x) (Sum.inr j) = if x = u ∧ j = inV then 1 else 0)
    (h_out : ∀ i y, M (Sum.inr i) (Sum.inl y) = if i = outV ∧ y = v then 1 else 0) :
    M.permanent =
      (M.submatrix Sum.inl Sum.inl).permanent * (M.submatrix Sum.inr Sum.inr).permanent +
      (Matrix.of fun x y : α ↦
        if x = u ∧ y = v then 1 else if x = u ∨ y = v then 0 else
          M (Sum.inl x) (Sum.inl y)).permanent *
        (∑ π : Equiv.Perm β, if π outV = inV then
          ∏ i ∈ Finset.univ.erase outV, M (Sum.inr i) (Sum.inr (π i)) else 0) := by
  classical
  rw [permanent_eq_sum_row M]
  let P0 : Equiv.Perm (α ⊕ β) → Prop := fun σ ↦
    (∀ x, ∃ x', σ (Sum.inl x) = Sum.inl x') ∧ (∀ i, ∃ i', σ (Sum.inr i) = Sum.inr i')
  let P1 : Equiv.Perm (α ⊕ β) → Prop := fun σ ↦
    σ (Sum.inl u) = Sum.inr inV ∧ σ (Sum.inr outV) = Sum.inl v ∧
    (∀ x ≠ u, ∃ x', σ (Sum.inl x) = Sum.inl x') ∧
    (∀ i ≠ outV, ∃ i', σ (Sum.inr i) = Sum.inr i')
  have hdisj : ∀ σ, ¬ (P0 σ ∧ P1 σ) := fun σ ⟨h0, h1⟩ ↦ by
    obtain ⟨x', hx'⟩ := h0.1 u
    rw [h1.1] at hx'
    cases hx'
  have hsplit : (∑ σ : Equiv.Perm (α ⊕ β), ∏ z : α ⊕ β, M z (σ z)) =
      (∑ σ : Equiv.Perm (α ⊕ β), if P0 σ then ∏ z : α ⊕ β, M z (σ z) else 0) +
      (∑ σ : Equiv.Perm (α ⊕ β), if P1 σ then ∏ z : α ⊕ β, M z (σ z) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h0 : P0 σ
    · have hn1 : ¬ P1 σ := fun h1 ↦ hdisj σ ⟨h0, h1⟩
      simp [h0, hn1]
    · by_cases h1 : P1 σ
      · simp [h0, h1]
      · simp only [h0, h1, ↓reduceIte, add_zero]
        by_contra hnz
        have hmem : ∀ z, M z (σ z) ≠ 0 := fun z hz ↦
          hnz (Finset.prod_eq_zero (Finset.mem_univ z) hz)
        have hOutSub : ∀ i : β, (σ (Sum.inr i)).isLeft →
            i = outV ∧ σ (Sum.inr i) = Sum.inl v := by
          intro i hi
          cases hs : σ (Sum.inr i) with
          | inr j => simp [hs] at hi
          | inl y =>
            have hm := hmem (Sum.inr i)
            rw [hs, h_out] at hm
            by_cases hc : i = outV ∧ y = v
            · exact ⟨hc.1, by rw [hc.2]⟩
            · exact False.elim (hm (ite_eq_right hc))
        have hInSub : ∀ j : β, (σ.symm (Sum.inr j)).isLeft →
            j = inV ∧ σ.symm (Sum.inr j) = Sum.inl u := by
          intro j hj
          cases hs : σ.symm (Sum.inr j) with
          | inr i => simp [hs] at hj
          | inl x =>
            have hfwd : σ (Sum.inl x) = Sum.inr j := (σ.symm_apply_eq.mp hs).symm
            have hm := hmem (Sum.inl x)
            rw [hfwd, h_in] at hm
            by_cases hc : x = u ∧ j = inV
            · exact ⟨hc.2, by rw [hc.1]⟩
            · exact False.elim (hm (ite_eq_right hc))
        have hcard := card_perm_out_eq_in σ
        by_cases hOut : (σ (Sum.inr outV)).isLeft
        · have hOutEq : (Finset.univ.filter fun i : β ↦ (σ (Sum.inr i)).isLeft) = {outV} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun hi ↦ (hOutSub i hi).1, fun hi ↦ hi ▸ hOut⟩
          rw [hOutEq, Finset.card_singleton] at hcard
          have hInCard : (Finset.univ.filter fun j : β ↦ (σ.symm (Sum.inr j)).isLeft).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨j, hj⟩ := hInCard
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjin := hInSub j hj
          have hfwd : σ (Sum.inl u) = Sum.inr inV := by
            rw [← hjin.1, ← hjin.2]
            exact σ.apply_symm_apply _
          apply h1
          refine ⟨hfwd, (hOutSub outV hOut).2, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
          · cases hsx : σ (Sum.inl x) with
            | inl x' => exact ⟨x', rfl⟩
            | inr j' =>
              exfalso
              have hsym : σ.symm (Sum.inr j') = Sum.inl x := σ.symm_apply_eq.mpr hsx.symm
              exact hx (@Sum.inl.inj α β _ _ (hsym.symm.trans (hInSub j' (by simp [hsym])).2))
          · cases hsi : σ (Sum.inr i) with
            | inr i' => exact ⟨i', rfl⟩
            | inl y' =>
              exfalso
              exact hi (hOutSub i (by simp [hsi])).1
        · have hOutEmpty : (Finset.univ.filter fun i : β ↦ (σ (Sum.inr i)).isLeft) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hi
            exact hOut ((hOutSub i hi).1 ▸ hi)
          rw [hOutEmpty, Finset.card_empty] at hcard
          have hInEmpty : (Finset.univ.filter fun j : β ↦ (σ.symm (Sum.inr j)).isLeft) = ∅ :=
            Finset.card_eq_zero.mp hcard.symm
          apply h0
          refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
          · cases hsx : σ (Sum.inl x) with
            | inl x' => exact ⟨x', rfl⟩
            | inr j' =>
              exfalso
              have hsym : σ.symm (Sum.inr j') = Sum.inl x := σ.symm_apply_eq.mpr hsx.symm
              have hmemE : j' ∈ Finset.univ.filter fun j : β ↦ (σ.symm (Sum.inr j)).isLeft := by
                simp [hsym]
              rw [hInEmpty] at hmemE
              exact Finset.notMem_empty _ hmemE
          · cases hsi : σ (Sum.inr i) with
            | inr i' => exact ⟨i', rfl⟩
            | inl y' =>
              exfalso
              have hmemE : i ∈ Finset.univ.filter fun i : β ↦ (σ (Sum.inr i)).isLeft := by
                simp [hsi]
              rw [hOutEmpty] at hmemE
              exact Finset.notMem_empty _ hmemE
  rw [hsplit]
  congr 1
  · rw [permanent_eq_sum_row (M.submatrix Sum.inl Sum.inl),
      permanent_eq_sum_row (M.submatrix Sum.inr Sum.inr)]
    exact (sum_perm_swap_factor (fun _ ↦ True) (fun _ ↦ True) 1 (mul_one 1) P0
      (fun σ ↦ ⟨fun h ↦ by
        obtain ⟨τ, π, rfl⟩ := perm_sum_maps_inl_of_cross_zero σ h.1
        exact ⟨τ, π, trivial, trivial, rfl⟩,
        fun ⟨τ, π, _, _, h⟩ ↦ by subst h; exact ⟨fun x ↦ ⟨τ x, rfl⟩, fun i ↦ ⟨π i, rfl⟩⟩⟩)
      (fun σ ↦ ∏ z : α ⊕ β, M z (σ z))
      (fun τ ↦ ∏ a : α, M (Sum.inl a) (Sum.inl (τ a)))
      (fun π ↦ ∏ b : β, M (Sum.inr b) (Sum.inr (π b)))
      (fun τ π _ _ ↦ by rw [Fintype.prod_sum_type]; rfl)).trans (by simp)
  · let s : Equiv.Perm (α ⊕ β) := Equiv.swap (Sum.inl v) (Sum.inr inV)
    have hs : s * s = 1 := Equiv.swap_mul_self _ _
    let M1 : Matrix α α R := Matrix.of fun x y : α ↦
      if x = u ∧ y = v then 1 else if x = u ∨ y = v then 0 else M (Sum.inl x) (Sum.inl y)
    have hsum1 : (∑ σ : Equiv.Perm (α ⊕ β), if P1 σ then ∏ z : α ⊕ β, M z (σ z) else 0) =
        (∑ τ : Equiv.Perm α,
          if τ u = v then ∏ x ∈ Finset.univ.erase u, M (Sum.inl x) (Sum.inl (τ x)) else 0) *
        (∑ π : Equiv.Perm β, if π outV = inV then
          ∏ i ∈ Finset.univ.erase outV, M (Sum.inr i) (Sum.inr (π i)) else 0) := by
      refine sum_perm_swap_factor (fun τ ↦ τ u = v) (fun π ↦ π outV = inV) s hs P1
        (fun σ ↦ ?_) (fun σ ↦ ∏ z : α ⊕ β, M z (σ z)) _ _ (fun τ π hτ hπ ↦ ?_)
      · constructor
        · intro h
          refine exists_perm_of_swap_preserves σ s hs (fun x ↦ ?_) |>.elim
            fun τ hrest ↦ hrest.elim fun π hσ ↦ ?_
          · by_cases hxu : x = u
            · subst hxu; rw [h.1]; exact ⟨v, Equiv.swap_apply_right _ _⟩
            · obtain ⟨x', hx'⟩ := h.2.2.1 x hxu
              have hxne : x' ≠ v := fun heqv ↦ by
                have hinj := σ.injective (hx'.trans (heqv ▸ h.2.1.symm))
                cases hinj
              exact ⟨x', by
                rw [hx']
                exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxne (@Sum.inl.inj α β _ _ h))
                  (by simp)⟩
          · refine ⟨τ, π, ?_, ?_, hσ⟩
            · have hsu : σ (Sum.inl u) = s (Sum.inl (τ u)) := by rw [hσ]; rfl
              rw [h.1] at hsu
              exact @Sum.inl.inj α β _ _
                (s.injective (hsu.symm.trans (Equiv.swap_apply_left _ _).symm))
            · have hso : σ (Sum.inr outV) = s (Sum.inr (π outV)) := by rw [hσ]; rfl
              rw [h.2.1] at hso
              exact @Sum.inr.inj α β _ _
                (s.injective (hso.symm.trans (Equiv.swap_apply_right _ _).symm))
        · rintro ⟨τ, π, hτ, hπ, rfl⟩
          refine ⟨?_, ?_, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
          · change s (Sum.inl (τ u)) = Sum.inr inV
            rw [hτ]; exact Equiv.swap_apply_left _ _
          · change s (Sum.inr (π outV)) = Sum.inl v
            rw [hπ]; exact Equiv.swap_apply_right _ _
          · have hne : τ x ≠ v := fun h ↦ hx (τ.injective (h.trans hτ.symm))
            exact ⟨τ x, show s (Sum.inl (τ x)) = Sum.inl (τ x) from
              Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (@Sum.inl.inj α β _ _ h)) (by simp)⟩
          · have hne : π i ≠ inV := fun h ↦ hi (π.injective (h.trans hπ.symm))
            exact ⟨π i, show s (Sum.inr (π i)) = Sum.inr (π i) from
              Equiv.swap_apply_of_ne_of_ne (by simp) (fun h ↦ hne (@Sum.inr.inj α β _ _ h))⟩
      · change (∏ z : α ⊕ β, M z (s (Equiv.Perm.sumCongr τ π z))) = _
        rw [Fintype.prod_sum_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ outV)]
        have hu : M (Sum.inl u) (s (Sum.inl (τ u))) = 1 := by
          rw [hτ, show s (Sum.inl v) = Sum.inr inV from Equiv.swap_apply_left _ _, h_in]
          simp
        have ho : M (Sum.inr outV) (s (Sum.inr (π outV))) = 1 := by
          rw [hπ, show s (Sum.inr inV) = Sum.inl v from Equiv.swap_apply_right _ _, h_out]
          simp
        have hA : (∏ x ∈ Finset.univ.erase u,
            M (Sum.inl x) (s (Sum.inl (τ x)))) =
            ∏ x ∈ Finset.univ.erase u, M (Sum.inl x) (Sum.inl (τ x)) := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hne : τ x ≠ v := fun h ↦ (Finset.mem_erase.mp hx).1 (τ.injective (h.trans hτ.symm))
          rw [show s (Sum.inl (τ x)) = Sum.inl (τ x) from
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (@Sum.inl.inj α β _ _ h)) (by simp)]
        have hB : (∏ i ∈ Finset.univ.erase outV,
            M (Sum.inr i) (s (Sum.inr (π i)))) =
            ∏ i ∈ Finset.univ.erase outV, M (Sum.inr i) (Sum.inr (π i)) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : π i ≠ inV := fun h ↦ (Finset.mem_erase.mp hi).1 (π.injective (h.trans hπ.symm))
          rw [show s (Sum.inr (π i)) = Sum.inr (π i) from
            Equiv.swap_apply_of_ne_of_ne (by simp) (fun h ↦ hne (@Sum.inr.inj α β _ _ h))]
        dsimp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
        rw [hu, ho, hA, hB, one_mul, one_mul]
    rw [hsum1]
    congr 1
    rw [permanent_eq_sum_row M1]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : τ u = v
    · simp only [hτ, ↓reduceIte]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
      have h1 : M1 u (τ u) = 1 := by simp [M1, hτ]
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
      have hxv : τ x ≠ v := fun h ↦ hxu (τ.injective (h.trans hτ.symm))
      simp [M1, hxu, hxv]
    · simp only [hτ, ↓reduceIte]
      refine (Finset.prod_eq_zero (Finset.mem_univ u) ?_).symm
      simp [M1, hτ]

/-! ### Section 3: Valiant `4 × 4` XOR Matrix, `3 × 3` Clause Matrix, and XOR Elimination -/

/-- Canonical `4 × 4` XOR coupling gadget matrix over a ring `R`, with external ports
`(in₁ = 0, out₁ = 1)` and `(in₂ = 2, out₂ = 3)`. -/
@[expose]
def valiantXorMatrix (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 1, 0, -1; 0, 1, 0, 1; 0, 1, 1, 1; 0, -1, 0, 1]

@[simp]
lemma valiantXorMatrix_apply {R : Type*} [Ring R] (r c : Fin 4) :
    valiantXorMatrix R r c =
      (![![1, 1, 0, -1], ![0, 1, 0, 1], ![0, 1, 1, 1], ![0, -1, 0, 1]] :
        Fin 4 → Fin 4 → R) r c :=
  rfl

/-- Canonical `3 × 3` OR clause gadget matrix over a ring `R`. -/
@[expose]
def valiantClauseMatrix (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 1; 1, 1, 0; 0, -1, 1]

@[simp]
lemma valiantClauseMatrix_apply {R : Type*} [Ring R] (r c : Fin 3) :
    valiantClauseMatrix R r c =
      (![![1, 0, 1], ![1, 1, 0], ![0, -1, 1]] : Fin 3 → Fin 3 → R) r c :=
  rfl

/-- Collapsed `3 × 3` OR clause matrix parameterized by active-literal flags `b₀ b₁ b₂ : Bool`
(`false` isolates vertex `k` to its forced self-loop `k ↦ k`). -/
@[expose]
def valiantClauseCollapsed (R : Type*) [Ring R] (b₀ b₁ b₂ : Bool) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r c ↦
    let act : Fin 3 → Bool := ![b₀, b₁, b₂]
    if !act r && !act c then if r = c then 1 else 0
    else if !act r || !act c then 0
    else valiantClauseMatrix R r c

lemma valiantClauseCollapsed_apply {R : Type*} [Ring R] (b₀ b₁ b₂ : Bool) (r c : Fin 3) :
    valiantClauseCollapsed R b₀ b₁ b₂ r c =
      let act : Fin 3 → Bool := ![b₀, b₁, b₂]
      if !act r && !act c then if r = c then 1 else 0
      else if !act r || !act c then 0
      else valiantClauseMatrix R r c :=
  rfl

private lemma sum_perm_fin3 {R : Type*} [AddCommMonoid R] (f : Equiv.Perm (Fin 3) → R) :
    ∑ π : Equiv.Perm (Fin 3), f π =
      ∑ a : Fin 3, ∑ b : Fin 2,
        f (Equiv.Perm.decomposeFin.symm (a, Equiv.Perm.decomposeFin.symm (b, 1))) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm
    (fun e ↦ f (Equiv.Perm.decomposeFin.symm (a, e))), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact Fintype.sum_unique _

private lemma sum_perm_fin4 {R : Type*} [AddCommMonoid R] (f : Equiv.Perm (Fin 4) → R) :
    ∑ π : Equiv.Perm (Fin 4), f π =
      ∑ a : Fin 4, ∑ b : Fin 3, ∑ c : Fin 2,
        f (Equiv.Perm.decomposeFin.symm (a, Equiv.Perm.decomposeFin.symm (b,
          Equiv.Perm.decomposeFin.symm (c, 1)))) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm
    (fun e ↦ f (Equiv.Perm.decomposeFin.symm (a, e))), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm
    (fun e ↦ f (Equiv.Perm.decomposeFin.symm (a, Equiv.Perm.decomposeFin.symm (b, e)))),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact Fintype.sum_unique _

private lemma valiantClauseMatrix_int_eq {R : Type*} [Ring R] (r c : Fin 3) :
    ((valiantClauseMatrix ℤ r c : ℤ) : R) = valiantClauseMatrix R r c := by
  fin_cases r <;> fin_cases c <;> simp

private lemma valiantClauseCollapsed_int_eq {R : Type*} [Ring R] (b₀ b₁ b₂ : Bool)
    (r c : Fin 3) :
    ((valiantClauseCollapsed ℤ b₀ b₁ b₂ r c : ℤ) : R) =
      valiantClauseCollapsed R b₀ b₁ b₂ r c := by
  simp only [valiantClauseCollapsed_apply]
  split_ifs <;> first | exact valiantClauseMatrix_int_eq r c | simp

private lemma valiantXorMatrix_int_eq {R : Type*} [Ring R] (r c : Fin 4) :
    ((valiantXorMatrix ℤ r c : ℤ) : R) = valiantXorMatrix R r c := by
  fin_cases r <;> fin_cases c <;> simp

private lemma perm_fin3_prod_int (M : Matrix (Fin 3) (Fin 3) ℤ) (a : Fin 3) (b : Fin 2) :
    (∏ i : Fin 3, M i ((Equiv.Perm.decomposeFin.symm
        (a, Equiv.Perm.decomposeFin.symm (b, 1))) i)) =
      M 0 a * M 1 (Equiv.swap 0 a b.succ) *
        M 2 (Equiv.swap 0 a (Equiv.swap 0 b 1).succ) := by
  rw [Fin.prod_univ_three]
  simp only [Equiv.Perm.decomposeFin_symm_of_one,
    Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_one,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_left]

private lemma valiantClauseCollapsed_permanent_int (b₀ b₁ b₂ : Bool) :
    (valiantClauseCollapsed ℤ b₀ b₁ b₂).permanent = if b₀ && b₁ && b₂ then 0 else 1 := by
  rw [permanent_eq_sum_row, sum_perm_fin3]
  simp_rw [perm_fin3_prod_int]
  rw [Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_two]
  fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> decide

/-- Exact permanent of the collapsed `3 × 3` OR clause gadget matrix: `0` if all three literals
are inactive/unsatisfied (`b₀ && b₁ && b₂ = true`), and `1` otherwise. -/
@[simp]
theorem valiantClauseCollapsed_permanent {R : Type*} [CommRing R] (b₀ b₁ b₂ : Bool) :
    (valiantClauseCollapsed R b₀ b₁ b₂).permanent = if b₀ && b₁ && b₂ then 0 else 1 := by
  have hcast : ((valiantClauseCollapsed ℤ b₀ b₁ b₂).permanent : R) =
      (valiantClauseCollapsed R b₀ b₁ b₂).permanent := by
    rw [permanent_eq_sum_row, permanent_eq_sum_row, Int.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Int.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ valiantClauseCollapsed_int_eq b₀ b₁ b₂ i (σ i)
  rw [← hcast, valiantClauseCollapsed_permanent_int]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp

private lemma perm_fin4_apply_zero (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    (Equiv.Perm.decomposeFin.symm (a, Equiv.Perm.decomposeFin.symm (b,
      Equiv.Perm.decomposeFin.symm (c, 1)))) 0 = a :=
  Equiv.Perm.decomposeFin_symm_apply_zero _ _

private lemma perm_fin4_apply_one (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    (Equiv.Perm.decomposeFin.symm (a, Equiv.Perm.decomposeFin.symm (b,
      Equiv.Perm.decomposeFin.symm (c, 1)))) 1 = Equiv.swap 0 a b.succ := by
  rw [Equiv.Perm.decomposeFin_symm_apply_one, Equiv.Perm.decomposeFin_symm_apply_zero]

private lemma perm_fin4_apply_two (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    (Equiv.Perm.decomposeFin.symm (a, Equiv.Perm.decomposeFin.symm (b,
      Equiv.Perm.decomposeFin.symm (c, 1)))) 2 =
      Equiv.swap 0 a (Equiv.swap 0 b c.succ).succ := by
  rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.Perm.decomposeFin_symm_apply_one,
    Equiv.Perm.decomposeFin_symm_apply_zero]

private lemma perm_fin4_apply_three (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    (Equiv.Perm.decomposeFin.symm (a, Equiv.Perm.decomposeFin.symm (b,
      Equiv.Perm.decomposeFin.symm (c, 1)))) 3 =
      Equiv.swap 0 a (Equiv.swap 0 b (Equiv.swap 0 c 1).succ).succ := by
  rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    Equiv.Perm.decomposeFin_symm_apply_succ,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.Perm.decomposeFin_symm_of_one]

private lemma perm_fin4_prod_int (M : Matrix (Fin 4) (Fin 4) ℤ) (a : Fin 4) (b : Fin 3)
    (c : Fin 2) :
    (∏ i : Fin 4, M i ((Equiv.Perm.decomposeFin.symm
        (a, Equiv.Perm.decomposeFin.symm (b, Equiv.Perm.decomposeFin.symm (c, 1)))) i)) =
      M 0 a * M 1 (Equiv.swap 0 a b.succ) *
        M 2 (Equiv.swap 0 a (Equiv.swap 0 b c.succ).succ) *
        M 3 (Equiv.swap 0 a (Equiv.swap 0 b (Equiv.swap 0 c 1).succ).succ) := by
  rw [Fin.prod_univ_four, perm_fin4_apply_zero, perm_fin4_apply_one, perm_fin4_apply_two,
    perm_fin4_apply_three]

private lemma valiantXorMatrix_permanent_int :
    (valiantXorMatrix ℤ).permanent = 0 := by
  rw [permanent_eq_sum_row, sum_perm_fin4]
  simp_rw [perm_fin4_prod_int]
  rw [Fin.sum_univ_four]
  simp_rw [Fin.sum_univ_three, Fin.sum_univ_two]
  decide

private lemma valiantXorMatrix_permanent {R : Type*} [CommRing R] :
    (valiantXorMatrix R).permanent = 0 := by
  have hcast : ((valiantXorMatrix ℤ).permanent : R) = (valiantXorMatrix R).permanent := by
    rw [permanent_eq_sum_row, permanent_eq_sum_row, Int.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Int.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ valiantXorMatrix_int_eq i (σ i)
  rw [← hcast, valiantXorMatrix_permanent_int, Int.cast_zero]

private lemma erase_fin4_one :
    (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide

private lemma erase_fin4_three :
    (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide

private lemma xor_minor_1_0_int :
    (∑ π : Equiv.Perm (Fin 4), if π 1 = 0 then
      ∏ i ∈ Finset.univ.erase 1, valiantXorMatrix ℤ i (π i) else 0) = 2 := by
  rw [sum_perm_fin4, erase_fin4_one]
  simp_rw [perm_fin4_apply_one, Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset _)),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset _)), Finset.prod_singleton,
    perm_fin4_apply_zero, perm_fin4_apply_two, perm_fin4_apply_three]
  rw [Fin.sum_univ_four]
  simp_rw [Fin.sum_univ_three, Fin.sum_univ_two]
  decide

private lemma xor_minor_3_2_int :
    (∑ π : Equiv.Perm (Fin 4), if π 3 = 2 then
      ∏ i ∈ Finset.univ.erase 3, valiantXorMatrix ℤ i (π i) else 0) = 2 := by
  rw [sum_perm_fin4, erase_fin4_three]
  simp_rw [perm_fin4_apply_three,
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset _)),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset _)), Finset.prod_singleton,
    perm_fin4_apply_zero, perm_fin4_apply_one, perm_fin4_apply_two]
  rw [Fin.sum_univ_four]
  simp_rw [Fin.sum_univ_three, Fin.sum_univ_two]
  decide

private lemma xor_minor_3_0_int :
    (∑ π : Equiv.Perm (Fin 4), if π 3 = 0 then
      ∏ i ∈ Finset.univ.erase 3, valiantXorMatrix ℤ i (π i) else 0) = 0 := by
  rw [sum_perm_fin4, erase_fin4_three]
  simp_rw [perm_fin4_apply_three,
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset _)),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset _)), Finset.prod_singleton,
    perm_fin4_apply_zero, perm_fin4_apply_one, perm_fin4_apply_two]
  rw [Fin.sum_univ_four]
  simp_rw [Fin.sum_univ_three, Fin.sum_univ_two]
  decide

private lemma xor_minor_1_2_int :
    (∑ π : Equiv.Perm (Fin 4), if π 1 = 2 then
      ∏ i ∈ Finset.univ.erase 1, valiantXorMatrix ℤ i (π i) else 0) = 0 := by
  rw [sum_perm_fin4, erase_fin4_one]
  simp_rw [perm_fin4_apply_one,
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset _)),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset _)), Finset.prod_singleton,
    perm_fin4_apply_zero, perm_fin4_apply_two, perm_fin4_apply_three]
  rw [Fin.sum_univ_four]
  simp_rw [Fin.sum_univ_three, Fin.sum_univ_two]
  decide

private lemma xor_minor_cast {R : Type*} [CommRing R] (outV inV : Fin 4) :
    ((∑ π : Equiv.Perm (Fin 4), if π outV = inV then
        ∏ i ∈ Finset.univ.erase outV, valiantXorMatrix ℤ i (π i) else 0 : ℤ) : R) =
      ∑ π : Equiv.Perm (Fin 4), if π outV = inV then
        ∏ i ∈ Finset.univ.erase outV, valiantXorMatrix R i (π i) else 0 := by
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs
  · rw [Int.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ valiantXorMatrix_int_eq i (π i)
  · simp

private lemma xor_single_branch_sum {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix (α ⊕ Fin 4) (α ⊕ Fin 4) R) (u w : α) (inV outV : Fin 4)
    (h_xor : M.submatrix Sum.inr Sum.inr = valiantXorMatrix R)
    (huin : M (Sum.inl u) (Sum.inr inV) = 1) (how : M (Sum.inr outV) (Sum.inl w) = 1) :
    (∑ σ : Equiv.Perm (α ⊕ Fin 4),
      if σ (Sum.inl u) = Sum.inr inV ∧ σ (Sum.inr outV) = Sum.inl w ∧
          (∀ x ≠ u, ∃ x', σ (Sum.inl x) = Sum.inl x') ∧
          (∀ i ≠ outV, ∃ i', σ (Sum.inr i) = Sum.inr i')
      then ∏ z : α ⊕ Fin 4, M z (σ z) else 0) =
      (Matrix.of fun x y : α ↦
        if x = u ∧ y = w then 1
        else if x = u ∨ y = w then 0 else M (Sum.inl x) (Sum.inl y)).permanent *
        (∑ π : Equiv.Perm (Fin 4), if π outV = inV then
          ∏ i ∈ Finset.univ.erase outV, valiantXorMatrix R i (π i) else 0) := by
  classical
  let s : Equiv.Perm (α ⊕ Fin 4) := Equiv.swap (Sum.inl w) (Sum.inr inV)
  have hs : s * s = 1 := Equiv.swap_mul_self _ _
  let Pσ : Equiv.Perm (α ⊕ Fin 4) → Prop := fun σ ↦
    σ (Sum.inl u) = Sum.inr inV ∧ σ (Sum.inr outV) = Sum.inl w ∧
      (∀ x ≠ u, ∃ x', σ (Sum.inl x) = Sum.inl x') ∧
      (∀ i ≠ outV, ∃ i', σ (Sum.inr i) = Sum.inr i')
  let M₁ : Matrix α α R := Matrix.of fun x y : α ↦
    if x = u ∧ y = w then 1 else if x = u ∨ y = w then 0 else M (Sum.inl x) (Sum.inl y)
  have hsum1 : (∑ σ : Equiv.Perm (α ⊕ Fin 4), if Pσ σ then ∏ z : α ⊕ Fin 4, M z (σ z) else 0) =
      (∑ τ : Equiv.Perm α,
        if τ u = w then ∏ x ∈ Finset.univ.erase u, M (Sum.inl x) (Sum.inl (τ x)) else 0) *
      (∑ π : Equiv.Perm (Fin 4), if π outV = inV then
        ∏ i ∈ Finset.univ.erase outV, valiantXorMatrix R i (π i) else 0) := by
    refine sum_perm_swap_factor (fun τ ↦ τ u = w) (fun π ↦ π outV = inV) s hs Pσ
      (fun σ ↦ ?_) (fun σ ↦ ∏ z : α ⊕ Fin 4, M z (σ z)) _ _ (fun τ π hτ hπ ↦ ?_)
    · constructor
      · intro h
        refine exists_perm_of_swap_preserves σ s hs (fun x ↦ ?_) |>.elim
          fun τ hrest ↦ hrest.elim fun π hσ ↦ ?_
        · by_cases hxu : x = u
          · subst hxu; rw [h.1]; exact ⟨w, Equiv.swap_apply_right _ _⟩
          · obtain ⟨x', hx'⟩ := h.2.2.1 x hxu
            have hxne : x' ≠ w := fun heqv ↦ by
              have hinj := σ.injective (hx'.trans (heqv ▸ h.2.1.symm))
              cases hinj
            exact ⟨x', by
              change s (σ (Sum.inl x)) = Sum.inl x'
              rw [hx']
              exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxne (@Sum.inl.inj α (Fin 4) _ _ h))
                (by simp)⟩
        · refine ⟨τ, π, ?_, ?_, hσ⟩
          · have hsu : σ (Sum.inl u) = s (Sum.inl (τ u)) := by rw [hσ]; rfl
            rw [h.1] at hsu
            exact @Sum.inl.inj α (Fin 4) _ _
              (s.injective (hsu.symm.trans (Equiv.swap_apply_left _ _).symm))
          · have hso : σ (Sum.inr outV) = s (Sum.inr (π outV)) := by rw [hσ]; rfl
            rw [h.2.1] at hso
            exact @Sum.inr.inj α (Fin 4) _ _
              (s.injective (hso.symm.trans (Equiv.swap_apply_right _ _).symm))
      · rintro ⟨τ, π, hτ, hπ, rfl⟩
        refine ⟨?_, ?_, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
        · change s (Sum.inl (τ u)) = Sum.inr inV
          rw [hτ]; exact Equiv.swap_apply_left _ _
        · change s (Sum.inr (π outV)) = Sum.inl w
          rw [hπ]; exact Equiv.swap_apply_right _ _
        · have hne : τ x ≠ w := fun h ↦ hx (τ.injective (h.trans hτ.symm))
          exact ⟨τ x, show s (Sum.inl (τ x)) = Sum.inl (τ x) from
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (@Sum.inl.inj α (Fin 4) _ _ h)) (by simp)⟩
        · have hne : π i ≠ inV := fun h ↦ hi (π.injective (h.trans hπ.symm))
          exact ⟨π i, show s (Sum.inr (π i)) = Sum.inr (π i) from
            Equiv.swap_apply_of_ne_of_ne (by simp) (fun h ↦ hne (@Sum.inr.inj α (Fin 4) _ _ h))⟩
    · change (∏ z : α ⊕ Fin 4, M z (s (Equiv.Perm.sumCongr τ π z))) = _
      rw [Fintype.prod_sum_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ outV)]
      have hu : M (Sum.inl u) (s (Sum.inl (τ u))) = 1 := by
        rw [hτ, show s (Sum.inl w) = Sum.inr inV from Equiv.swap_apply_left _ _, huin]
      have ho : M (Sum.inr outV) (s (Sum.inr (π outV))) = 1 := by
        rw [hπ, show s (Sum.inr inV) = Sum.inl w from Equiv.swap_apply_right _ _, how]
      have hA : (∏ x ∈ Finset.univ.erase u,
          M (Sum.inl x) (s (Sum.inl (τ x)))) =
          ∏ x ∈ Finset.univ.erase u, M (Sum.inl x) (Sum.inl (τ x)) := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hne : τ x ≠ w := fun h ↦ (Finset.mem_erase.mp hx).1 (τ.injective (h.trans hτ.symm))
        rw [show s (Sum.inl (τ x)) = Sum.inl (τ x) from
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne (@Sum.inl.inj α (Fin 4) _ _ h)) (by simp)]
      have hB : (∏ i ∈ Finset.univ.erase outV,
          M (Sum.inr i) (s (Sum.inr (π i)))) =
          ∏ i ∈ Finset.univ.erase outV, valiantXorMatrix R i (π i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : π i ≠ inV := fun h ↦ (Finset.mem_erase.mp hi).1 (π.injective (h.trans hπ.symm))
        rw [show s (Sum.inr (π i)) = Sum.inr (π i) from
          Equiv.swap_apply_of_ne_of_ne (by simp) (fun h ↦ hne (@Sum.inr.inj α (Fin 4) _ _ h))]
        exact congrFun (congrFun h_xor i) (π i)
      dsimp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      rw [hu, ho, hA, hB, one_mul, one_mul]
  rw [hsum1]
  congr 1
  rw [permanent_eq_sum_row M₁]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : τ u = w
  · simp only [hτ, ↓reduceIte]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    have h1 : M₁ u (τ u) = 1 := by simp [M₁, hτ]
    rw [h1, one_mul]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
    have hxv : τ x ≠ w := fun h ↦ hxu (τ.injective (h.trans hτ.symm))
    simp [M₁, hxu, hxv]
  · simp only [hτ, ↓reduceIte]
    refine (Finset.prod_eq_zero (Finset.mem_univ u) ?_).symm
    simp [M₁, hτ]

/-- Eliminating one `4 × 4` XOR coupling gadget coupled at `(u₁ → 0, 1 → w₁)` and
`(u₂ → 2, 3 → w₂)` produces `2 * perm(M₁) + 2 * perm(M₂)`, where `M₁` forces `u₁ ↦ w₁` and `M₂`
forces `u₂ ↦ w₂`. -/
theorem permanent_elimXorGadget {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix (α ⊕ Fin 4) (α ⊕ Fin 4) R) (u₁ w₁ u₂ w₂ : α)
    (h_xor : M.submatrix Sum.inr Sum.inr = valiantXorMatrix R)
    (h_in : ∀ x j, M (Sum.inl x) (Sum.inr j) =
      if (x = u₁ ∧ j = 0) ∨ (x = u₂ ∧ j = 2) then 1 else 0)
    (h_out : ∀ i y, M (Sum.inr i) (Sum.inl y) =
      if (i = 1 ∧ y = w₁) ∨ (i = 3 ∧ y = w₂) then 1 else 0) :
    M.permanent =
      2 * (Matrix.of fun x y : α ↦
        if x = u₁ ∧ y = w₁ then 1 else if x = u₁ ∨ y = w₁ then 0 else
          M (Sum.inl x) (Sum.inl y)).permanent +
      2 * (Matrix.of fun x y : α ↦
        if x = u₂ ∧ y = w₂ then 1 else if x = u₂ ∨ y = w₂ then 0 else
          M (Sum.inl x) (Sum.inl y)).permanent := by
  classical
  rw [permanent_eq_sum_row M]
  let P00 : Equiv.Perm (α ⊕ Fin 4) → Prop := fun σ ↦
    (∀ x, ∃ x', σ (Sum.inl x) = Sum.inl x') ∧ (∀ i, ∃ i', σ (Sum.inr i) = Sum.inr i')
  let P11 : Equiv.Perm (α ⊕ Fin 4) → Prop := fun σ ↦
    σ (Sum.inl u₁) = Sum.inr 0 ∧ σ (Sum.inr 1) = Sum.inl w₁ ∧
      (∀ x ≠ u₁, ∃ x', σ (Sum.inl x) = Sum.inl x') ∧
      (∀ i ≠ 1, ∃ i', σ (Sum.inr i) = Sum.inr i')
  let P22 : Equiv.Perm (α ⊕ Fin 4) → Prop := fun σ ↦
    σ (Sum.inl u₂) = Sum.inr 2 ∧ σ (Sum.inr 3) = Sum.inl w₂ ∧
      (∀ x ≠ u₂, ∃ x', σ (Sum.inl x) = Sum.inl x') ∧
      (∀ i ≠ 3, ∃ i', σ (Sum.inr i) = Sum.inr i')
  let P12 : Equiv.Perm (α ⊕ Fin 4) → Prop := fun σ ↦
    σ (Sum.inl u₁) = Sum.inr 0 ∧ σ (Sum.inr 3) = Sum.inl w₂ ∧
      (∀ x ≠ u₁, ∃ x', σ (Sum.inl x) = Sum.inl x') ∧
      (∀ i ≠ 3, ∃ i', σ (Sum.inr i) = Sum.inr i')
  let P21 : Equiv.Perm (α ⊕ Fin 4) → Prop := fun σ ↦
    σ (Sum.inl u₂) = Sum.inr 2 ∧ σ (Sum.inr 1) = Sum.inl w₁ ∧
      (∀ x ≠ u₂, ∃ x', σ (Sum.inl x) = Sum.inl x') ∧
      (∀ i ≠ 1, ∃ i', σ (Sum.inr i) = Sum.inr i')
  let Pboth : Equiv.Perm (α ⊕ Fin 4) → Prop := fun σ ↦
    (∀ i : Fin 4, (σ (Sum.inr i)).isLeft ↔ i = 1 ∨ i = 3) ∧
      (∀ j : Fin 4, (σ.symm (Sum.inr j)).isLeft ↔ j = 0 ∨ j = 2)
  have hsplit : (∑ σ : Equiv.Perm (α ⊕ Fin 4), ∏ z : α ⊕ Fin 4, M z (σ z)) =
      (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P00 σ then ∏ z, M z (σ z) else 0) +
      (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P11 σ then ∏ z, M z (σ z) else 0) +
      (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P22 σ then ∏ z, M z (σ z) else 0) +
      (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P12 σ then ∏ z, M z (σ z) else 0) +
      (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P21 σ then ∏ z, M z (σ z) else 0) +
      (∑ σ : Equiv.Perm (α ⊕ Fin 4), if Pboth σ then ∏ z, M z (σ z) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h00 : P00 σ
    · have h11 : ¬ P11 σ := fun h ↦ by obtain ⟨x', hx'⟩ := h00.1 u₁; rw [h.1] at hx'; cases hx'
      have h22 : ¬ P22 σ := fun h ↦ by obtain ⟨x', hx'⟩ := h00.1 u₂; rw [h.1] at hx'; cases hx'
      have h12 : ¬ P12 σ := fun h ↦ by obtain ⟨x', hx'⟩ := h00.1 u₁; rw [h.1] at hx'; cases hx'
      have h21 : ¬ P21 σ := fun h ↦ by obtain ⟨x', hx'⟩ := h00.1 u₂; rw [h.1] at hx'; cases hx'
      have hB : ¬ Pboth σ := fun h ↦ by
        obtain ⟨i', hi'⟩ := h00.2 1
        have hl := (h.1 1).mpr (Or.inl rfl)
        rw [hi'] at hl; simp at hl
      simp [h00, h11, h22, h12, h21, hB]
    · by_cases h11 : P11 σ
      · have h22 : ¬ P22 σ := fun h ↦ by
          obtain ⟨i', hi'⟩ := h11.2.2.2 3 (by decide)
          rw [h.2.1] at hi'; cases hi'
        have h12 : ¬ P12 σ := fun h ↦ by
          obtain ⟨i', hi'⟩ := h11.2.2.2 3 (by decide)
          rw [h.2.1] at hi'; cases hi'
        have h21 : ¬ P21 σ := fun h ↦ by
          have heq := h.1.symm.trans (by
            by_cases hu : u₂ = u₁
            · rw [hu, h11.1]
            · obtain ⟨x', hx'⟩ := h11.2.2.1 u₂ hu
              exact absurd (hx'.symm.trans h.1) (by intro hx; cases hx))
          cases heq
        have hB : ¬ Pboth σ := fun h ↦ by
          obtain ⟨i', hi'⟩ := h11.2.2.2 3 (by decide)
          have hl := (h.1 3).mpr (Or.inr rfl)
          rw [hi'] at hl; simp at hl
        simp [h00, h11, h22, h12, h21, hB]
      · by_cases h22 : P22 σ
        · have h12 : ¬ P12 σ := fun h ↦ by
            by_cases hu : u₁ = u₂
            · have heq := h.1.symm.trans (hu ▸ h22.1)
              cases heq
            · obtain ⟨x', hx'⟩ := h22.2.2.1 u₁ hu
              have heq := hx'.symm.trans h.1
              cases heq
          have h21 : ¬ P21 σ := fun h ↦ by
            obtain ⟨i', hi'⟩ := h22.2.2.2 1 (by decide)
            rw [h.2.1] at hi'; cases hi'
          have hB : ¬ Pboth σ := fun h ↦ by
            obtain ⟨i', hi'⟩ := h22.2.2.2 1 (by decide)
            have hl := (h.1 1).mpr (Or.inl rfl)
            rw [hi'] at hl; simp at hl
          simp [h00, h11, h22, h12, h21, hB]
        · by_cases h12 : P12 σ
          · have h21 : ¬ P21 σ := fun h ↦ by
              obtain ⟨i', hi'⟩ := h12.2.2.2 1 (by decide)
              rw [h.2.1] at hi'; cases hi'
            have hB : ¬ Pboth σ := fun h ↦ by
              obtain ⟨i', hi'⟩ := h12.2.2.2 1 (by decide)
              have hl := (h.1 1).mpr (Or.inl rfl)
              rw [hi'] at hl; simp at hl
            simp [h00, h11, h22, h12, h21, hB]
          · by_cases h21 : P21 σ
            · have hB : ¬ Pboth σ := fun h ↦ by
                obtain ⟨i', hi'⟩ := h21.2.2.2 3 (by decide)
                have hl := (h.1 3).mpr (Or.inr rfl)
                rw [hi'] at hl; simp at hl
              simp [h00, h11, h22, h12, h21, hB]
            · by_cases hB : Pboth σ
              · simp [h00, h11, h22, h12, h21, hB]
              · simp only [h00, h11, h22, h12, h21, hB, ↓reduceIte, add_zero]
                by_contra hnz
                have hmem : ∀ z, M z (σ z) ≠ 0 := fun z hz ↦
                  hnz (Finset.prod_eq_zero (Finset.mem_univ z) hz)
                have hOutSub : ∀ i : Fin 4, (σ (Sum.inr i)).isLeft →
                    (i = 1 ∧ σ (Sum.inr i) = Sum.inl w₁) ∨
                      (i = 3 ∧ σ (Sum.inr i) = Sum.inl w₂) := fun i hi ↦ by
                  cases hs : σ (Sum.inr i) with
                  | inr j => simp [hs] at hi
                  | inl y =>
                    have hm := hmem (Sum.inr i)
                    rw [hs, h_out] at hm
                    by_cases hc : (i = 1 ∧ y = w₁) ∨ (i = 3 ∧ y = w₂)
                    · rcases hc with ⟨hi1, hy⟩ | ⟨hi3, hy⟩
                      · exact Or.inl ⟨hi1, by rw [hy]⟩
                      · exact Or.inr ⟨hi3, by rw [hy]⟩
                    · exact False.elim (hm (ite_eq_right hc))
                have hInSub : ∀ j : Fin 4, (σ.symm (Sum.inr j)).isLeft →
                    (j = 0 ∧ σ.symm (Sum.inr j) = Sum.inl u₁) ∨
                      (j = 2 ∧ σ.symm (Sum.inr j) = Sum.inl u₂) := fun j hj ↦ by
                  cases hs : σ.symm (Sum.inr j) with
                  | inr i => simp [hs] at hj
                  | inl x =>
                    have hfwd : σ (Sum.inl x) = Sum.inr j := (σ.symm_apply_eq.mp hs).symm
                    have hm := hmem (Sum.inl x)
                    rw [hfwd, h_in] at hm
                    by_cases hc : (x = u₁ ∧ j = 0) ∨ (x = u₂ ∧ j = 2)
                    · rcases hc with ⟨hx, hj0⟩ | ⟨hx, hj2⟩
                      · exact Or.inl ⟨hj0, by rw [hx]⟩
                      · exact Or.inr ⟨hj2, by rw [hx]⟩
                    · exact False.elim (hm (ite_eq_right hc))
                have hcard := card_perm_out_eq_in σ
                let SOut := Finset.univ.filter fun i : Fin 4 ↦ (σ (Sum.inr i)).isLeft
                let SIn := Finset.univ.filter fun j : Fin 4 ↦ (σ.symm (Sum.inr j)).isLeft
                have hOut_sub : ∀ i ∈ SOut, i = 1 ∨ i = 3 := fun i hi ↦ by
                  simp only [SOut, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  exact (hOutSub i hi).elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)
                have hIn_sub : ∀ j ∈ SIn, j = 0 ∨ j = 2 := fun j hj ↦ by
                  simp only [SIn, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact (hInSub j hj).elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)
                have hOneIn : ∀ (u : α) (j₀ : Fin 4), SIn = {j₀} →
                    σ.symm (Sum.inr j₀) = Sum.inl u →
                    σ (Sum.inl u) = Sum.inr j₀ ∧
                      ∀ x ≠ u, ∃ x', σ (Sum.inl x) = Sum.inl x' := by
                  intro u j₀ hS hs0
                  refine ⟨(σ.symm_apply_eq.mp hs0).symm, fun x hx ↦ ?_⟩
                  cases hsx : σ (Sum.inl x) with
                  | inl x' => exact ⟨x', rfl⟩
                  | inr j' =>
                    exfalso
                    have hsym : σ.symm (Sum.inr j') = Sum.inl x := σ.symm_apply_eq.mpr hsx.symm
                    have hmemS : j' ∈ SIn := by simp [SIn, hsym]
                    rw [hS, Finset.mem_singleton] at hmemS
                    subst hmemS
                    exact hx (@Sum.inl.inj α (Fin 4) _ _ (hsym.symm.trans hs0))
                have hOneOut : ∀ (i₀ : Fin 4) (w : α), SOut = {i₀} →
                    σ (Sum.inr i₀) = Sum.inl w →
                    σ (Sum.inr i₀) = Sum.inl w ∧
                      ∀ i ≠ i₀, ∃ i', σ (Sum.inr i) = Sum.inr i' := by
                  intro i₀ w hS hso
                  refine ⟨hso, fun i hi ↦ ?_⟩
                  cases hsi : σ (Sum.inr i) with
                  | inr i' => exact ⟨i', rfl⟩
                  | inl y' =>
                    exfalso
                    have hmemS : i ∈ SOut := by simp [SOut, hsi]
                    rw [hS, Finset.mem_singleton] at hmemS
                    exact hi hmemS
                by_cases h1 : (1 : Fin 4) ∈ SOut <;> by_cases h3 : (3 : Fin 4) ∈ SOut
                · have hSOut : SOut = {1, 3} := by
                    ext i; constructor
                    · intro hi
                      exact (hOut_sub i hi).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
                    · intro hi; rcases Finset.mem_insert.mp hi with rfl | hi
                      · exact h1
                      · rw [Finset.mem_singleton.mp hi]; exact h3
                  have hcard2 : SIn.card = 2 := by
                    change SOut.card = SIn.card at hcard
                    rw [hSOut, Finset.card_pair (by decide)] at hcard
                    exact hcard.symm
                  have hSInSub : SIn ⊆ ({0, 2} : Finset (Fin 4)) := fun j hj ↦ by
                    rcases hIn_sub j hj with rfl | rfl <;> simp
                  have hSIn : SIn = {0, 2} :=
                    Finset.eq_of_subset_of_card_le hSInSub (by rw [hcard2]; decide)
                  apply hB
                  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
                  · have hi : i ∈ SOut ↔ i = 1 ∨ i = 3 := by rw [hSOut]; simp
                    simpa [SOut] using hi
                  · have hj : j ∈ SIn ↔ j = 0 ∨ j = 2 := by rw [hSIn]; simp
                    simpa [SIn] using hj
                · have hSOut : SOut = {1} := by
                    ext i; constructor
                    · intro hi; rcases hOut_sub i hi with rfl | rfl
                      · exact Finset.mem_singleton_self _
                      · exact absurd hi h3
                    · intro hi; rw [Finset.mem_singleton.mp hi]; exact h1
                  have ho1 : σ (Sum.inr 1) = Sum.inl w₁ := by
                    have h1' : (σ (Sum.inr 1)).isLeft := (Finset.mem_filter.mp h1).2
                    rcases hOutSub 1 h1' with ⟨_, hw⟩ | ⟨hbad, _⟩
                    · exact hw
                    · cases hbad
                  have hcard1 : SIn.card = 1 := by
                    change SOut.card = SIn.card at hcard
                    rw [hSOut, Finset.card_singleton] at hcard
                    exact hcard.symm
                  by_cases h0 : (0 : Fin 4) ∈ SIn
                  · have hSIn : SIn = {0} :=
                      Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun j hj ↦ by
                        rcases hIn_sub j hj with rfl | rfl
                        · rfl
                        · exfalso
                          have h2sub : ({0, 2} : Finset (Fin 4)) ⊆ SIn := fun z hz ↦ by
                            rcases Finset.mem_insert.mp hz with rfl | hz
                            · exact h0
                            · rw [Finset.mem_singleton.mp hz]; exact hj
                          have := Finset.card_le_card h2sub
                          rw [Finset.card_pair (by decide)] at this
                          omega⟩
                    have hin0 : σ.symm (Sum.inr 0) = Sum.inl u₁ := by
                      have h0' : (σ.symm (Sum.inr 0)).isLeft := (Finset.mem_filter.mp h0).2
                      rcases hInSub 0 h0' with ⟨_, hu⟩ | ⟨hbad, _⟩
                      · exact hu
                      · cases hbad
                    have p1 := hOneIn u₁ 0 hSIn hin0
                    have p2 := hOneOut 1 w₁ hSOut ho1
                    exact h11 ⟨p1.1, p2.1, p1.2, p2.2⟩
                  · have hne : SIn.Nonempty := Finset.card_pos.mp (by omega)
                    obtain ⟨j₀, hj₀⟩ := hne
                    have hj2 : j₀ = 2 := (hIn_sub j₀ hj₀).resolve_left (fun h ↦ h0 (h ▸ hj₀))
                    subst hj2
                    have hSIn : SIn = {2} := by
                      ext j; constructor
                      · intro hj; rcases hIn_sub j hj with rfl | rfl
                        · exact absurd hj h0
                        · exact Finset.mem_singleton_self _
                      · intro hj; rw [Finset.mem_singleton.mp hj]; exact hj₀
                    have hin2 : σ.symm (Sum.inr 2) = Sum.inl u₂ := by
                      have h2' : (σ.symm (Sum.inr 2)).isLeft := (Finset.mem_filter.mp hj₀).2
                      rcases hInSub 2 h2' with ⟨hbad, _⟩ | ⟨_, hu⟩
                      · cases hbad
                      · exact hu
                    have p1 := hOneIn u₂ 2 hSIn hin2
                    have p2 := hOneOut 1 w₁ hSOut ho1
                    exact h21 ⟨p1.1, p2.1, p1.2, p2.2⟩
                · have hSOut : SOut = {3} := by
                    ext i; constructor
                    · intro hi; rcases hOut_sub i hi with rfl | rfl
                      · exact absurd hi h1
                      · exact Finset.mem_singleton_self _
                    · intro hi; rw [Finset.mem_singleton.mp hi]; exact h3
                  have ho3 : σ (Sum.inr 3) = Sum.inl w₂ := by
                    have h3' : (σ (Sum.inr 3)).isLeft := (Finset.mem_filter.mp h3).2
                    rcases hOutSub 3 h3' with ⟨hbad, _⟩ | ⟨_, hw⟩
                    · cases hbad
                    · exact hw
                  have hcard1 : SIn.card = 1 := by
                    change SOut.card = SIn.card at hcard
                    rw [hSOut, Finset.card_singleton] at hcard
                    exact hcard.symm
                  by_cases h0 : (0 : Fin 4) ∈ SIn
                  · have hSIn : SIn = {0} :=
                      Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun j hj ↦ by
                        rcases hIn_sub j hj with rfl | rfl
                        · rfl
                        · exfalso
                          have h2sub : ({0, 2} : Finset (Fin 4)) ⊆ SIn := fun z hz ↦ by
                            rcases Finset.mem_insert.mp hz with rfl | hz
                            · exact h0
                            · rw [Finset.mem_singleton.mp hz]; exact hj
                          have := Finset.card_le_card h2sub
                          rw [Finset.card_pair (by decide)] at this
                          omega⟩
                    have hin0 : σ.symm (Sum.inr 0) = Sum.inl u₁ := by
                      have h0' : (σ.symm (Sum.inr 0)).isLeft := (Finset.mem_filter.mp h0).2
                      rcases hInSub 0 h0' with ⟨_, hu⟩ | ⟨hbad, _⟩
                      · exact hu
                      · cases hbad
                    have p1 := hOneIn u₁ 0 hSIn hin0
                    have p2 := hOneOut 3 w₂ hSOut ho3
                    exact h12 ⟨p1.1, p2.1, p1.2, p2.2⟩
                  · have hne : SIn.Nonempty := Finset.card_pos.mp (by omega)
                    obtain ⟨j₀, hj₀⟩ := hne
                    have hj2 : j₀ = 2 := (hIn_sub j₀ hj₀).resolve_left (fun h ↦ h0 (h ▸ hj₀))
                    subst hj2
                    have hSIn : SIn = {2} := by
                      ext j; constructor
                      · intro hj; rcases hIn_sub j hj with rfl | rfl
                        · exact absurd hj h0
                        · exact Finset.mem_singleton_self _
                      · intro hj; rw [Finset.mem_singleton.mp hj]; exact hj₀
                    have hin2 : σ.symm (Sum.inr 2) = Sum.inl u₂ := by
                      have h2' : (σ.symm (Sum.inr 2)).isLeft := (Finset.mem_filter.mp hj₀).2
                      rcases hInSub 2 h2' with ⟨hbad, _⟩ | ⟨_, hu⟩
                      · cases hbad
                      · exact hu
                    have p1 := hOneIn u₂ 2 hSIn hin2
                    have p2 := hOneOut 3 w₂ hSOut ho3
                    exact h22 ⟨p1.1, p2.1, p1.2, p2.2⟩
                · have hSOut : SOut = ∅ := by
                    ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
                    rcases hOut_sub i hi with rfl | rfl
                    · exact h1 hi
                    · exact h3 hi
                  have hcard0 : SIn.card = 0 := by
                    change SOut.card = SIn.card at hcard
                    rw [hSOut, Finset.card_empty] at hcard
                    exact hcard.symm
                  have hSIn : SIn = ∅ := Finset.card_eq_zero.mp hcard0
                  apply h00
                  refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
                  · cases hsx : σ (Sum.inl x) with
                    | inl x' => exact ⟨x', rfl⟩
                    | inr j' =>
                      exfalso
                      have hsym : σ.symm (Sum.inr j') = Sum.inl x := σ.symm_apply_eq.mpr hsx.symm
                      have hmemE : j' ∈ SIn := by simp [SIn, hsym]
                      rw [hSIn] at hmemE; exact Finset.notMem_empty _ hmemE
                  · cases hsi : σ (Sum.inr i) with
                    | inr i' => exact ⟨i', rfl⟩
                    | inl y' =>
                      exfalso
                      have hmemE : i ∈ SOut := by simp [SOut, hsi]
                      rw [hSOut] at hmemE; exact Finset.notMem_empty _ hmemE
  rw [hsplit]
  have hp00 : (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P00 σ then ∏ z, M z (σ z) else 0) = 0 := by
    have hfac : (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P00 σ then ∏ z, M z (σ z) else 0) =
        (∑ τ : Equiv.Perm α, ∏ a : α, M (Sum.inl a) (Sum.inl (τ a))) *
          (∑ π : Equiv.Perm (Fin 4), ∏ i : Fin 4, M (Sum.inr i) (Sum.inr (π i))) := by
      exact (sum_perm_swap_factor (fun _ ↦ True) (fun _ ↦ True) 1 (mul_one 1) P00
        (fun σ ↦ ⟨fun h ↦ by
          obtain ⟨τ, π, rfl⟩ := perm_sum_maps_inl_of_cross_zero σ h.1
          exact ⟨τ, π, trivial, trivial, rfl⟩,
          fun ⟨τ, π, _, _, h⟩ ↦ by subst h; exact ⟨fun x ↦ ⟨τ x, rfl⟩, fun i ↦ ⟨π i, rfl⟩⟩⟩)
        (fun σ ↦ ∏ z : α ⊕ Fin 4, M z (σ z))
        (fun τ ↦ ∏ a : α, M (Sum.inl a) (Sum.inl (τ a)))
        (fun π ↦ ∏ i : Fin 4, M (Sum.inr i) (Sum.inr (π i)))
        (fun τ π _ _ ↦ by rw [Fintype.prod_sum_type]; rfl)).trans (by simp)
    rw [hfac]
    have hperm0 : (∑ π : Equiv.Perm (Fin 4), ∏ i : Fin 4, M (Sum.inr i) (Sum.inr (π i))) = 0 := by
      have hm : (∑ π : Equiv.Perm (Fin 4), ∏ i : Fin 4, M (Sum.inr i) (Sum.inr (π i))) =
          (valiantXorMatrix R).permanent := by
        rw [permanent_eq_sum_row (valiantXorMatrix R)]
        refine Finset.sum_congr rfl fun π _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        exact congrFun (congrFun h_xor i) (π i)
      rw [hm, valiantXorMatrix_permanent]
    rw [hperm0, mul_zero]
  have hp11 : (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P11 σ then ∏ z, M z (σ z) else 0) =
      2 * (Matrix.of fun x y : α ↦
        if x = u₁ ∧ y = w₁ then 1 else if x = u₁ ∨ y = w₁ then 0 else
          M (Sum.inl x) (Sum.inl y)).permanent := by
    rw [xor_single_branch_sum M u₁ w₁ 0 1 h_xor
      (by rw [h_in]; simp) (by rw [h_out]; simp)]
    rw [← xor_minor_cast (R := R) 1 0, xor_minor_1_0_int]
    simp [mul_comm]
  have hp22 : (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P22 σ then ∏ z, M z (σ z) else 0) =
      2 * (Matrix.of fun x y : α ↦
        if x = u₂ ∧ y = w₂ then 1 else if x = u₂ ∨ y = w₂ then 0 else
          M (Sum.inl x) (Sum.inl y)).permanent := by
    rw [xor_single_branch_sum M u₂ w₂ 2 3 h_xor
      (by rw [h_in]; simp) (by rw [h_out]; simp)]
    rw [← xor_minor_cast (R := R) 3 2, xor_minor_3_2_int]
    simp [mul_comm]
  have hp12 : (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P12 σ then ∏ z, M z (σ z) else 0) = 0 := by
    rw [xor_single_branch_sum M u₁ w₂ 0 3 h_xor
      (by rw [h_in]; simp) (by rw [h_out]; simp)]
    rw [← xor_minor_cast (R := R) 3 0, xor_minor_3_0_int]
    simp
  have hp21 : (∑ σ : Equiv.Perm (α ⊕ Fin 4), if P21 σ then ∏ z, M z (σ z) else 0) = 0 := by
    rw [xor_single_branch_sum M u₂ w₁ 2 1 h_xor
      (by rw [h_in]; simp) (by rw [h_out]; simp)]
    rw [← xor_minor_cast (R := R) 1 2, xor_minor_1_2_int]
    simp
  have hpboth : (∑ σ : Equiv.Perm (α ⊕ Fin 4), if Pboth σ then ∏ z, M z (σ z) else 0) = 0 := by
    let sw : Equiv.Perm (α ⊕ Fin 4) := Equiv.swap (Sum.inr 0) (Sum.inr 2)
    let ι : Equiv.Perm (α ⊕ Fin 4) → Equiv.Perm (α ⊕ Fin 4) := fun σ ↦ σ * sw
    have hsw_inr : ∀ k : Fin 4, sw (Sum.inr k) = Sum.inr (Equiv.swap (0 : Fin 4) 2 k) := by
      intro k
      fin_cases k
      · exact Equiv.swap_apply_left _ _
      · exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      · exact Equiv.swap_apply_right _ _
      · exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    have hι_inv : ∀ σ, ι (ι σ) = σ := fun σ ↦ by
      dsimp only [ι]
      rw [mul_assoc, show sw * sw = 1 from Equiv.swap_mul_self _ _, mul_one]
    have hι_ne : ∀ σ, ι σ ≠ σ := fun σ heq ↦ by
      have h0 : (ι σ) (Sum.inr 0) = σ (Sum.inr 0) := congrFun (congrArg DFunLike.coe heq) _
      change σ (sw (Sum.inr 0)) = σ (Sum.inr 0) at h0
      rw [show sw (Sum.inr 0) = Sum.inr 2 from Equiv.swap_apply_left _ _] at h0
      have hbad := @Sum.inr.inj α (Fin 4) _ _ (σ.injective h0)
      cases hbad
    have hι_Pboth : ∀ σ, Pboth (ι σ) ↔ Pboth σ := fun σ ↦ by
      have h1 : (∀ i : Fin 4, ((ι σ) (Sum.inr i)).isLeft ↔ i = 1 ∨ i = 3) ↔
          (∀ i : Fin 4, (σ (Sum.inr i)).isLeft ↔ i = 1 ∨ i = 3) := by
        constructor <;> intro h i
        · have h' := h (Equiv.swap 0 2 i)
          have hsw : sw (Sum.inr (Equiv.swap (0 : Fin 4) 2 i)) = Sum.inr i := by
            rw [hsw_inr, Equiv.swap_apply_self]
          have hιeq : (ι σ) (Sum.inr (Equiv.swap (0 : Fin 4) 2 i)) = σ (Sum.inr i) := by
            change σ (sw (Sum.inr (Equiv.swap (0 : Fin 4) 2 i))) = σ (Sum.inr i)
            rw [hsw]
          rw [hιeq] at h'
          simpa [show ∀ i : Fin 4, (Equiv.swap (0 : Fin 4) 2 i = 1 ∨
              Equiv.swap (0 : Fin 4) 2 i = 3) ↔ i = 1 ∨ i = 3 by decide] using h'
        · have hsw : ∃ i' : Fin 4,
              sw (Sum.inr i) = Sum.inr i' ∧ (i' = 1 ∨ i' = 3 ↔ i = 1 ∨ i = 3) := by
            refine ⟨Equiv.swap 0 2 i, hsw_inr i, ?_⟩
            fin_cases i <;> decide
          obtain ⟨i', hi', hiff⟩ := hsw
          change (σ (sw (Sum.inr i))).isLeft ↔ i = 1 ∨ i = 3
          rw [hi', h i', hiff]
      have h2 : (∀ j : Fin 4, ((ι σ).symm (Sum.inr j)).isLeft ↔ j = 0 ∨ j = 2) ↔
          (∀ j : Fin 4, (σ.symm (Sum.inr j)).isLeft ↔ j = 0 ∨ j = 2) := by
        refine forall_congr' fun j ↦ ?_
        have hsym : ((ι σ).symm (Sum.inr j)).isLeft = (σ.symm (Sum.inr j)).isLeft := by
          change (sw.symm (σ.symm (Sum.inr j))).isLeft = (σ.symm (Sum.inr j)).isLeft
          cases σ.symm (Sum.inr j) with
          | inl x =>
            rw [show sw.symm = sw from Equiv.symm_swap _ _,
              show sw (Sum.inl x) = Sum.inl x from
                Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
          | inr k =>
            rw [show sw.symm = sw from Equiv.symm_swap _ _, hsw_inr k]
            simp
        rw [hsym]
      exact ⟨fun h ↦ ⟨h1.mp h.1, h2.mp h.2⟩, fun h ↦ ⟨h1.mpr h.1, h2.mpr h.2⟩⟩
    have hneg : ∀ σ, Pboth σ →
        (∏ z : α ⊕ Fin 4, M z ((ι σ) z)) = - ∏ z : α ⊕ Fin 4, M z (σ z) := fun σ hσ ↦ by
      have h02 : ∀ (j : Fin 4), σ (Sum.inr 0) = Sum.inr j → j = 1 ∨ j = 3 := fun j hj ↦ by
        by_contra hnot
        have hj02 : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
        have hsym : σ.symm (Sum.inr j) = Sum.inr 0 := σ.symm_apply_eq.mpr hj.symm
        have hl := (hσ.2 j).mpr hj02
        rw [hsym] at hl
        simp at hl
      have h22 : ∀ (j : Fin 4), σ (Sum.inr 2) = Sum.inr j → j = 1 ∨ j = 3 := fun j hj ↦ by
        by_contra hnot
        have hj02 : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
        have hsym : σ.symm (Sum.inr j) = Sum.inr 2 := σ.symm_apply_eq.mpr hj.symm
        have hl := (hσ.2 j).mpr hj02
        rw [hsym] at hl
        simp at hl
      have h0r : ∃ j₀ : Fin 4, σ (Sum.inr 0) = Sum.inr j₀ ∧ (j₀ = 1 ∨ j₀ = 3) := by
        cases h : σ (Sum.inr 0) with
        | inl _ => exfalso; have hl := (hσ.1 0).mp (by simp [h]); cases hl <;> cases ‹_›
        | inr j => exact ⟨j, rfl, h02 j h⟩
      have h2r : ∃ j₂ : Fin 4, σ (Sum.inr 2) = Sum.inr j₂ ∧ (j₂ = 1 ∨ j₂ = 3) := by
        cases h : σ (Sum.inr 2) with
        | inl _ => exfalso; have hl := (hσ.1 2).mp (by simp [h]); cases hl <;> cases ‹_›
        | inr j => exact ⟨j, rfl, h22 j h⟩
      obtain ⟨j₀, hj₀, hj₀_mem⟩ := h0r
      obtain ⟨j₂, hj₂, hj₂_mem⟩ := h2r
      have hjne : j₀ ≠ j₂ := fun heq ↦ by
        have hbad := @Sum.inr.inj α (Fin 4) _ _ (σ.injective (hj₀.trans (heq ▸ hj₂.symm)))
        cases hbad
      let p₀ : α ⊕ Fin 4 := Sum.inr 0
      let p₂ : α ⊕ Fin 4 := Sum.inr 2
      have hp02 : p₂ ∈ (Finset.univ : Finset (α ⊕ Fin 4)).erase p₀ :=
        Finset.mem_erase.mpr ⟨(by simp [p₀, p₂]), Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀),
        ← Finset.mul_prod_erase _ _ hp02]
      conv_rhs =>
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀),
          ← Finset.mul_prod_erase _ _ hp02]
      have hrest : (∏ z ∈ ((Finset.univ : Finset (α ⊕ Fin 4)).erase p₀).erase p₂, M z ((ι σ) z)) =
          ∏ z ∈ ((Finset.univ : Finset (α ⊕ Fin 4)).erase p₀).erase p₂, M z (σ z) := by
        refine Finset.prod_congr rfl fun z hz ↦ ?_
        have hnz2 : z ≠ p₂ := (Finset.mem_erase.mp hz).1
        have hnz0 : z ≠ p₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        change M z (σ (sw z)) = M z (σ z)
        rw [Equiv.swap_apply_of_ne_of_ne hnz0 hnz2]
      have hι0 : (ι σ) p₀ = Sum.inr j₂ := by
        change σ (sw (Sum.inr 0)) = Sum.inr j₂
        rw [show sw (Sum.inr 0) = Sum.inr 2 from Equiv.swap_apply_left _ _, hj₂]
      have hι2 : (ι σ) p₂ = Sum.inr j₀ := by
        change σ (sw (Sum.inr 2)) = Sum.inr j₀
        rw [show sw (Sum.inr 2) = Sum.inr 0 from Equiv.swap_apply_right _ _, hj₀]
      have h0j0 : M p₀ (σ p₀) = valiantXorMatrix R 0 j₀ := by
        change M (Sum.inr 0) (σ (Sum.inr 0)) = valiantXorMatrix R 0 j₀
        rw [hj₀]
        exact congrFun (congrFun h_xor 0) j₀
      have h2j2 : M p₂ (σ p₂) = valiantXorMatrix R 2 j₂ := by
        change M (Sum.inr 2) (σ (Sum.inr 2)) = valiantXorMatrix R 2 j₂
        rw [hj₂]
        exact congrFun (congrFun h_xor 2) j₂
      have h0j2 : M p₀ ((ι σ) p₀) = valiantXorMatrix R 0 j₂ := by
        change M (Sum.inr 0) ((ι σ) p₀) = valiantXorMatrix R 0 j₂
        rw [hι0]
        exact congrFun (congrFun h_xor 0) j₂
      have h2j0 : M p₂ ((ι σ) p₂) = valiantXorMatrix R 2 j₀ := by
        change M (Sum.inr 2) ((ι σ) p₂) = valiantXorMatrix R 2 j₀
        rw [hι2]
        exact congrFun (congrFun h_xor 2) j₀
      rw [hrest, h0j0, h2j2, h0j2, h2j0]
      have hsign : valiantXorMatrix R 0 j₂ * valiantXorMatrix R 2 j₀ =
          -(valiantXorMatrix R 0 j₀ * valiantXorMatrix R 2 j₂) := by
        rcases hj₀_mem with rfl | rfl <;> rcases hj₂_mem with rfl | rfl
        · exact absurd rfl hjne
        · simp
        · simp
        · exact absurd rfl hjne
      calc
        valiantXorMatrix R 0 j₂ *
            (valiantXorMatrix R 2 j₀ *
              ∏ z ∈ ((Finset.univ : Finset (α ⊕ Fin 4)).erase p₀).erase p₂, M z (σ z))
          = (valiantXorMatrix R 0 j₂ * valiantXorMatrix R 2 j₀) *
              ∏ z ∈ ((Finset.univ : Finset (α ⊕ Fin 4)).erase p₀).erase p₂, M z (σ z) := by ring
        _ = -(valiantXorMatrix R 0 j₀ * valiantXorMatrix R 2 j₂) *
              ∏ z ∈ ((Finset.univ : Finset (α ⊕ Fin 4)).erase p₀).erase p₂, M z (σ z) := by
              rw [hsign]
        _ = -(valiantXorMatrix R 0 j₀ *
              (valiantXorMatrix R 2 j₂ *
                ∏ z ∈ ((Finset.univ : Finset (α ⊕ Fin 4)).erase p₀).erase p₂, M z (σ z))) := by
              ring
    exact Finset.sum_involution (fun σ _ ↦ ι σ)
      (fun σ _ ↦ by
        by_cases hσ : Pboth σ
        · have hσ' : Pboth (ι σ) := (hι_Pboth σ).mpr hσ
          simp only [hσ, hσ', ↓reduceIte, hneg σ hσ, add_neg_cancel]
        · have hσ' : ¬ Pboth (ι σ) := fun h ↦ hσ ((hι_Pboth σ).mp h)
          simp [hσ, hσ'])
      (fun σ _ _ ↦ hι_ne σ)
      (fun σ _ ↦ Finset.mem_univ _)
      (fun σ _ ↦ hι_inv σ)
  rw [hp00, hp11, hp22, hp12, hp21, hpboth]
  ring

end Computability
