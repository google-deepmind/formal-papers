module

public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import TauCeti.Algebra.Lie.AlternatingMap

import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Alternating.Alternatization
import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# Characteristic-free paired wedge products and Cartan calculus for alternating maps

Given a commutative semiring `R`, an `R`-module `M`, target `R`-modules `N₁`, `N₂`, `N₃` whose
underlying additive monoids are abelian groups, and an `R`-bilinear pairing
`B : N₁ →ₗ[R] N₂ →ₗ[R] N₃`, this module constructs the characteristic-free paired wedge
`AlternatingMap.pairedWedge B φ ψ : M [⋀^Fin (k + l)]→ₗ[R] N₃` of `φ : M [⋀^Fin k]→ₗ[R] N₁`
and `ψ : M [⋀^Fin l]→ₗ[R] N₂` by reindexing `φ.domCoprod ψ` along `finSumFinEquiv` and
applying `TensorProduct.lift B`. Summing over `Equiv.Perm.ModSumCongr (Fin k) (Fin l)` avoids
dividing by `k! l!`, requiring no factorial invertibility in `R`.

## Main declarations

* `AlternatingMap.pairedWedge`, `AlternatingMap.pairedWedge_def`,
  `AlternatingMap.pairedWedgeBilin`, `AlternatingMap.pairedWedgeBilin_apply`: paired wedge product
  on `Fin k` and `Fin l` along `B` and its `R`-bilinear bundling, with `@[simp]` linearity API.
* `AlternatingMap.pairedWedge_compLinearMap`, `AlternatingMap.compAlternatingMap_pairedWedge`:
  pullback functoriality and intertwining coefficient naturality.
* `AlternatingMap.pairedWedge_alternatization`,
  `AlternatingMap.nsmul_factorial_pairedWedge_eq_alternatization`,
  `AlternatingMap.nsmul_factorial_pairedWedge_apply`: alternatization bridges and factorial-scaled
  full permutation sum formula.
* `AlternatingMap.pairedWedge_zero_deg_right`, `AlternatingMap.pairedWedge_zero_deg_right_apply`,
  `AlternatingMap.pairedWedge_zero_deg_left`, `AlternatingMap.pairedWedge_zero_deg_left_apply`,
  `AlternatingMap.pairedWedge_one_one_apply`: low-degree evaluation formulas.
* `AlternatingMap.curryLeft_pairedWedge`, `AlternatingMap.curryLeft_pairedWedge_zero_right`,
  `AlternatingMap.curryLeft_pairedWedge_zero_left`: interior-product graded Leibniz antiderivation.
* `AlternatingMap.curryLeft_domDomCongr_finCongr`, `AlternatingMap.domDomCongr_finCongr_trans`,
  `AlternatingMap.pairedWedge_domDomCongr_finCongr_left`,
  `AlternatingMap.pairedWedge_domDomCongr_finCongr_right`: `finCongr` domain-reindexing
  compatibility lemmas for `curryLeft`, iterated `domDomCongr`, and `pairedWedge`.
* `AlternatingMap.pairedWedge_flip`, `AlternatingMap.pairedWedge_flip_apply`,
  `AlternatingMap.pairedWedge_comm_of_symm`, `AlternatingMap.pairedWedge_anticomm_of_skew`: Koszul
  graded flip, commutativity, and anticommutativity laws.
* `AlternatingMap.pairedWedge_assoc`, `AlternatingMap.pairedWedge_assoc_apply`: associativity of
  iterated paired wedge products.
* `LinearMap.alternatingDerivation_pairedWedge`, `AlternatingMap.lie_pairedWedge`: degree-zero
  Leibniz derivation rules for endomorphism derivations and Lie algebra actions.
* `AlternatingMap.exists_pairedWedge_ne_zero`, `AlternatingMap.exists_pairedWedge_not_comm`:
  non-vacuity and non-commutativity witnesses on `ℤ × ℤ`.

## References

* R. Azuaje, *Contact canonoid maps and their conserved and dissipated quantities*,
  arXiv:2609.18661 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct
open Equiv

namespace AlternatingMap
/-! ### Private combinatorial infrastructure on shuffle cosets -/
section Combinatorics

private lemma modSumCongr_eq_one_of_isEmpty_right {α β : Type*} [IsEmpty β]
    (q : Perm.ModSumCongr α β) : q = Quotient.mk'' 1 := by
  induction q using Quotient.inductionOn with | h σ =>
  apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
  refine ⟨((Equiv.sumEmpty α β).permCongr σ⁻¹, 1), ?_⟩
  ext (a | b)
  · rcases h : σ⁻¹ (.inl a) with a' | b'; · simp [Equiv.permCongr_apply, h]
    exact isEmptyElim b'
  · exact isEmptyElim b

private lemma modSumCongr_eq_one_of_isEmpty_left {α β : Type*} [IsEmpty α]
    (q : Perm.ModSumCongr α β) : q = Quotient.mk'' 1 := by
  induction q using Quotient.inductionOn with | h σ =>
  apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
  refine ⟨(1, (Equiv.emptySum α β).permCongr σ⁻¹), ?_⟩
  ext (a | b); · exact isEmptyElim a
  rcases h : σ⁻¹ (.inr b) with a' | b'; · exact isEmptyElim a'
  simp [Equiv.permCongr_apply, h]

private def sumSuccEquivLeft (k l : ℕ) : Fin (k + 1) ⊕ Fin l ≃ Option (Fin k ⊕ Fin l) where
  toFun | .inl i => (finSuccEquiv k i).map Sum.inl | .inr j => some (.inr j)
  invFun | none => .inl 0 | some (.inl i) => .inl i.succ | some (.inr j) => .inr j
  left_inv | .inl i => by cases i using Fin.cases <;> simp | .inr _ => rfl
  right_inv | none => rfl | some (.inl i) => by simp | some (.inr _) => rfl

private def sumSuccEquivRight (k l : ℕ) : Fin k ⊕ Fin (l + 1) ≃ Option (Fin k ⊕ Fin l) where
  toFun | .inl i => some (.inl i) | .inr j => (finSuccEquiv l j).map Sum.inr
  invFun | none => .inr 0 | some (.inl i) => .inl i | some (.inr j) => .inr j.succ
  left_inv | .inl _ => rfl | .inr j => by cases j using Fin.cases <;> simp
  right_inv | none => rfl | some (.inl _) => rfl | some (.inr j) => by simp

private def liftPermLeft {k l : ℕ} : Perm (Fin k ⊕ Fin l) →* Perm (Fin (k + 1) ⊕ Fin l) where
  toFun τ := (sumSuccEquivLeft k l).symm.permCongr τ.optionCongr
  map_one' := by ext x; simp [Equiv.permCongr_apply]
  map_mul' τ₁ τ₂ := by ext x; simp [Equiv.permCongr_apply, Perm.mul_apply, Option.map_map]

private def liftPermRight {k l : ℕ} : Perm (Fin k ⊕ Fin l) →* Perm (Fin k ⊕ Fin (l + 1)) where
  toFun τ := (sumSuccEquivRight k l).symm.permCongr τ.optionCongr
  map_one' := by ext x; simp [Equiv.permCongr_apply]
  map_mul' τ₁ τ₂ := by ext x; simp [Equiv.permCongr_apply, Perm.mul_apply, Option.map_map]

private theorem liftPermLeft_inl_zero {k l : ℕ} (τ : Perm (Fin k ⊕ Fin l)) :
    liftPermLeft τ (.inl 0) = .inl 0 := by simp [liftPermLeft, sumSuccEquivLeft, permCongr_apply]

private theorem liftPermRight_inl {k l : ℕ} (τ : Perm (Fin k ⊕ Fin l)) (i : Fin k) :
    liftPermRight τ (.inl i) = (sumSuccEquivRight k l).symm (some (τ (.inl i))) := by
  simp [liftPermRight, sumSuccEquivRight, permCongr_apply]

private theorem liftPermRight_inr_zero {k l : ℕ} (τ : Perm (Fin k ⊕ Fin l)) :
    liftPermRight τ (.inr 0) = .inr 0 := by simp [liftPermRight, sumSuccEquivRight, permCongr_apply]

private theorem liftPermRight_inr_succ {k l : ℕ} (τ : Perm (Fin k ⊕ Fin l)) (j : Fin l) :
    liftPermRight τ (.inr j.succ) = (sumSuccEquivRight k l).symm (some (τ (.inr j))) := by
  simp [liftPermRight, sumSuccEquivRight, permCongr_apply]

private theorem liftPermLeft_sumCongr {k l : ℕ} (tl : Perm (Fin k)) (tr : Perm (Fin l)) :
    liftPermLeft (Perm.sumCongr tl tr) =
      Perm.sumCongr ((finSuccEquiv k).symm.permCongr tl.optionCongr) tr := by
  ext (i | j); · cases i using Fin.cases <;> simp [liftPermLeft, sumSuccEquivLeft, permCongr_apply]
  simp [liftPermLeft, sumSuccEquivLeft, permCongr_apply]

private theorem liftPermRight_sumCongr {k l : ℕ} (tl : Perm (Fin k)) (tr : Perm (Fin l)) :
    liftPermRight (Perm.sumCongr tl tr) =
      Perm.sumCongr tl ((finSuccEquiv l).symm.permCongr tr.optionCongr) := by
  ext (i | j); · simp [liftPermRight, sumSuccEquivRight, permCongr_apply]
  cases j using Fin.cases <;> simp [liftPermRight, sumSuccEquivRight, permCongr_apply]

private theorem liftPermLeft_mem_range_iff {k l : ℕ} {τ : Perm (Fin k ⊕ Fin l)} :
    liftPermLeft τ ∈ (Perm.sumCongrHom (Fin (k + 1)) (Fin l)).range ↔
      τ ∈ (Perm.sumCongrHom (Fin k) (Fin l)).range := by
  refine ⟨?_, fun ⟨⟨tl, tr⟩, h⟩ ↦
    h ▸ ⟨((finSuccEquiv k).symm.permCongr tl.optionCongr, tr), (liftPermLeft_sumCongr tl tr).symm⟩⟩
  rintro ⟨⟨sl, sr⟩, h⟩
  have h0 : sl 0 = 0 := by simpa [liftPermLeft_inl_zero] using congr($h (.inl 0))
  refine ⟨(removeNone ((finSuccEquiv k).permCongr sl), sr),
    optionCongr_injective <| (sumSuccEquivLeft k l).symm.permCongr.injective ?_⟩
  change liftPermLeft _ = liftPermLeft τ
  rw [← h, Perm.sumCongrHom_apply, liftPermLeft_sumCongr]; congr 1
  apply (finSuccEquiv k).permCongr.injective; ext y; simp [h0, Perm.mul_apply]

private theorem liftPermRight_mem_range_iff {k l : ℕ} {τ : Perm (Fin k ⊕ Fin l)} :
    liftPermRight τ ∈ (Perm.sumCongrHom (Fin k) (Fin (l + 1))).range ↔
      τ ∈ (Perm.sumCongrHom (Fin k) (Fin l)).range := by
  refine ⟨?_, fun ⟨⟨tl, tr⟩, h⟩ ↦
    h ▸ ⟨(tl, (finSuccEquiv l).symm.permCongr tr.optionCongr), (liftPermRight_sumCongr tl tr).symm⟩⟩
  rintro ⟨⟨sl, sr⟩, h⟩
  have h0 : sr 0 = 0 := by simpa [liftPermRight_inr_zero] using congr($h (.inr 0))
  refine ⟨(sl, removeNone ((finSuccEquiv l).permCongr sr)),
    optionCongr_injective <| (sumSuccEquivRight k l).symm.permCongr.injective ?_⟩
  change liftPermRight _ = liftPermRight τ
  rw [← h, Perm.sumCongrHom_apply, liftPermRight_sumCongr]; congr 1
  apply (finSuccEquiv l).permCongr.injective; ext y; simp [h0, Perm.mul_apply]

private def shiftCycle (k l : ℕ) : Perm (Fin (k + 1) ⊕ Fin (l + 1)) :=
  finSumFinEquiv.symm.permCongr (Fin.cycleRange (finSumFinEquiv (.inr 0)))

private theorem sign_shiftCycle (k l : ℕ) :
    Perm.sign (shiftCycle k l) = (-1) ^ (k + 1) := by simp [shiftCycle]

private theorem shiftCycle_inr_zero (k l : ℕ) :
    shiftCycle k l (.inr 0) = .inl 0 := by
  have : NeZero (k + 1 + (l + 1)) := ⟨by omega⟩
  simp only [shiftCycle, Equiv.permCongr_apply, Equiv.symm_symm, Fin.cycleRange_self]
  exact finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))

private theorem finSumFinEquiv_shiftCycle_inl {k l : ℕ} (i : Fin (k + 1)) :
    finSumFinEquiv (shiftCycle k l (.inl i)) = Fin.succ (Fin.castAdd l i) := by
  simp only [shiftCycle, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  ext; rw [Fin.coe_cycleRange_of_lt]; · simp
  · simpa [Fin.lt_def] using i.isLt

private theorem finSumFinEquiv_shiftCycle_inr_succ {k l : ℕ} (j : Fin l) :
    finSumFinEquiv (shiftCycle k l (.inr j.succ)) = Fin.succ (Fin.natAdd (k + 1) j) := by
  simp only [shiftCycle, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    finSumFinEquiv_apply_right]
  ext; rw [Fin.cycleRange_of_gt]; · simp; omega
  · simp [Fin.lt_def]

private def modSumIsLeft {k l : ℕ} (q : Perm.ModSumCongr (Fin (k + 1)) (Fin (l + 1))) : Bool :=
  Quotient.liftOn' q (fun σ ↦ (σ⁻¹ (.inl 0)).isLeft) fun σ₁ σ₂ h ↦ by
    rw [QuotientGroup.leftRel_apply] at h
    obtain ⟨⟨sl, sr⟩, h⟩ := h
    have happ := congr($(inv_mul_eq_iff_eq_mul.mp h.symm)⁻¹ (.inl 0))
    simp only [mul_inv_rev, Perm.coe_mul, Function.comp_apply] at happ
    rw [happ]
    rcases σ₁⁻¹ (.inl 0) with a | b <;> simp [Perm.sumCongrHom_apply, ← Perm.inv_def]

private def modLeftEmb (k l : ℕ) :
    Perm.ModSumCongr (Fin k) (Fin (l + 1)) ↪ Perm.ModSumCongr (Fin (k + 1)) (Fin (l + 1)) where
  toFun := Quotient.map' liftPermLeft fun τ₁ τ₂ h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rwa [← map_inv, ← map_mul, liftPermLeft_mem_range_iff]
  inj' q₁ q₂ h := by
    induction q₁ using Quotient.inductionOn with | h τ₁ =>
    induction q₂ using Quotient.inductionOn with | h τ₂ =>
    apply Quotient.sound'; have h' := Quotient.exact' h
    rw [QuotientGroup.leftRel_apply] at h' ⊢
    rwa [← map_inv, ← map_mul, liftPermLeft_mem_range_iff] at h'

private theorem shiftCycle_liftPermRight_rel_iff {k l : ℕ}
    {τ₁ τ₂ : Perm (Fin (k + 1) ⊕ Fin l)} :
    QuotientGroup.leftRel (Perm.sumCongrHom (Fin (k + 1)) (Fin (l + 1))).range
        (shiftCycle k l * liftPermRight τ₁) (shiftCycle k l * liftPermRight τ₂) ↔
      QuotientGroup.leftRel (Perm.sumCongrHom (Fin (k + 1)) (Fin l)).range τ₁ τ₂ := by
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left, ← map_inv, ← map_mul, liftPermRight_mem_range_iff]

private def modRightEmb (k l : ℕ) :
    Perm.ModSumCongr (Fin (k + 1)) (Fin l) ↪ Perm.ModSumCongr (Fin (k + 1)) (Fin (l + 1)) where
  toFun := Quotient.map' (fun τ ↦ shiftCycle k l * liftPermRight τ) fun _ _ h ↦
    shiftCycle_liftPermRight_rel_iff.mpr h
  inj' q₁ q₂ h := by
    induction q₁ using Quotient.inductionOn with | h τ₁ =>
    induction q₂ using Quotient.inductionOn with | h τ₂ =>
    exact Quotient.sound' (shiftCycle_liftPermRight_rel_iff.mp (Quotient.exact' h))

private theorem modSumIsLeft_modLeftEmb {k l : ℕ}
    (q : Perm.ModSumCongr (Fin k) (Fin (l + 1))) :
    modSumIsLeft (modLeftEmb k l q) = true := by
  induction q using Quotient.inductionOn with | h τ =>
  change ((liftPermLeft τ)⁻¹ (.inl 0)).isLeft = true
  rw [Perm.inv_eq_iff_eq.mpr (liftPermLeft_inl_zero τ).symm]; rfl

private theorem modSumIsLeft_modRightEmb {k l : ℕ}
    (q : Perm.ModSumCongr (Fin (k + 1)) (Fin l)) :
    modSumIsLeft (modRightEmb k l q) = false := by
  induction q using Quotient.inductionOn with | h τ =>
  change ((shiftCycle k l * liftPermRight τ)⁻¹ (.inl 0)).isLeft = false
  have h0 : (shiftCycle k l * liftPermRight τ) (.inr 0) = .inl 0 := by
    rw [Perm.mul_apply, liftPermRight_inr_zero, shiftCycle_inr_zero]
  rw [Perm.inv_eq_iff_eq.mpr h0.symm]; rfl

private theorem map_modLeftEmb_eq_filter {k l : ℕ} :
    Finset.univ.map (modLeftEmb k l) =
      Finset.univ.filter (fun q ↦ modSumIsLeft q = true) := by
  ext q; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ modSumIsLeft_modLeftEmb p, fun hq ↦ ?_⟩
  induction q using Quotient.inductionOn with | h σ =>
  change (σ⁻¹ (.inl 0)).isLeft = true at hq
  rcases h0 : σ⁻¹ (.inl 0) with i₀ | j₀
  · let σ' := σ * Perm.sumCongrHom (Fin (k + 1)) (Fin (l + 1)) (swap 0 i₀, 1)
    have hfix : σ' (.inl 0) = .inl 0 := by
      simpa [σ', Perm.mul_apply] using (Perm.inv_eq_iff_eq.mp h0).symm
    let τ := removeNone ((sumSuccEquivLeft k (l + 1)).permCongr σ')
    refine ⟨Quotient.mk'' τ, Quotient.sound' ?_⟩; rw [QuotientGroup.leftRel_apply]
    have hτ : liftPermLeft τ = σ' := by
      apply (sumSuccEquivLeft k (l + 1)).permCongr.injective
      have hnone : ((sumSuccEquivLeft k (l + 1)).permCongr σ') none = none := by
        simp [Equiv.permCongr_apply, sumSuccEquivLeft, hfix]
      ext y; simp [liftPermLeft, τ, hnone, Perm.mul_apply]
    change (liftPermLeft τ)⁻¹ * σ ∈ _
    exact hτ ▸ ⟨((swap 0 i₀)⁻¹, 1), by simp [σ', mul_assoc]⟩
  · simp [h0] at hq

private theorem map_modRightEmb_eq_filter {k l : ℕ} :
    Finset.univ.map (modRightEmb k l) =
      Finset.univ.filter (fun q ↦ modSumIsLeft q = false) := by
  ext q; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ modSumIsLeft_modRightEmb p, fun hq ↦ ?_⟩
  induction q using Quotient.inductionOn with | h σ =>
  change (σ⁻¹ (.inl 0)).isLeft = false at hq
  rcases h0 : σ⁻¹ (.inl 0) with i₀ | j₀
  · simp [h0] at hq
  · let σ' := (shiftCycle k l)⁻¹ *
      (σ * Perm.sumCongrHom (Fin (k + 1)) (Fin (l + 1)) (1, swap 0 j₀))
    have hfix : σ' (.inr 0) = .inr 0 := by
      simp only [σ', Perm.mul_apply, Perm.sumCongrHom_apply, Perm.sumCongr_apply, Sum.map_inr,
        swap_apply_left]
      rw [(Perm.inv_eq_iff_eq.mp h0).symm, Perm.inv_eq_iff_eq, shiftCycle_inr_zero]
    let τ := removeNone ((sumSuccEquivRight (k + 1) l).permCongr σ')
    refine ⟨Quotient.mk'' τ, Quotient.sound' ?_⟩; rw [QuotientGroup.leftRel_apply]
    have hτ : liftPermRight τ = σ' := by
      apply (sumSuccEquivRight (k + 1) l).permCongr.injective
      have hnone : ((sumSuccEquivRight (k + 1) l).permCongr σ') none = none := by
        simp [Equiv.permCongr_apply, sumSuccEquivRight, hfix]
      ext y; simp [liftPermRight, τ, hnone, Perm.mul_apply]
    change (shiftCycle k l * liftPermRight τ)⁻¹ * σ ∈ _
    exact hτ ▸ ⟨(1, (swap 0 j₀)⁻¹), by simp [σ', mul_assoc]⟩

private theorem vecCons_finSumFinEquiv_liftPermLeft {M : Type*} {k l : ℕ} (x : M)
    (w : Fin (k + 1 + l) → M) (y : Fin k ⊕ Fin (l + 1)) :
    Matrix.vecCons x w (finSumFinEquiv ((sumSuccEquivLeft k (l + 1)).symm (some y))) =
      w (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (finSumFinEquiv y)) := by
  have hk : k + (l + 1) = k + 1 + l := by omega
  rcases y with i | j
  · rw [show finSumFinEquiv ((sumSuccEquivLeft k (l + 1)).symm (some (.inl i))) =
      Fin.succ (Fin.cast hk (Fin.castAdd (l + 1) i)) from Fin.ext (by simp [sumSuccEquivLeft]),
      Matrix.cons_val_succ, finSumFinEquiv_apply_left]
  · rw [show finSumFinEquiv ((sumSuccEquivLeft k (l + 1)).symm (some (.inr j))) =
      Fin.succ (Fin.cast hk (Fin.natAdd k j)) from Fin.ext (by simp [sumSuccEquivLeft]; omega),
      Matrix.cons_val_succ, finSumFinEquiv_apply_right]

private theorem vecCons_finSumFinEquiv_shiftCycle_liftPermRight {M : Type*} {k l : ℕ}
    (x : M) (w : Fin (k + 1 + l) → M) (y : Fin (k + 1) ⊕ Fin l) :
    Matrix.vecCons x w
        (finSumFinEquiv (shiftCycle k l ((sumSuccEquivRight (k + 1) l).symm (some y)))) =
      w (finSumFinEquiv y) := by
  rcases y with i | j
  · rw [show finSumFinEquiv (shiftCycle k l ((sumSuccEquivRight (k + 1) l).symm (some (.inl i)))) =
      Fin.succ (Fin.castAdd l i) from finSumFinEquiv_shiftCycle_inl i,
      Matrix.cons_val_succ, finSumFinEquiv_apply_left]
  · rw [show finSumFinEquiv (shiftCycle k l ((sumSuccEquivRight (k + 1) l).symm (some (.inr j)))) =
      Fin.succ (Fin.natAdd (k + 1) j) from finSumFinEquiv_shiftCycle_inr_succ j,
      Matrix.cons_val_succ, finSumFinEquiv_apply_right]
end Combinatorics
/-! ### Characteristic-free paired wedge product, bilinearity, and functoriality -/
section CommSemiring

variable {R M N₁ N₂ N₃ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup N₃] [Module R N₃]

/-- The characteristic-free paired wedge product of `φ : M [⋀^Fin k]→ₗ[R] N₁` and
`ψ : M [⋀^Fin l]→ₗ[R] N₂` along `B : N₁ →ₗ[R] N₂ →ₗ[R] N₃`, via `AlternatingMap.domCoprod`
over shuffle cosets without dividing by `k! l!`. -/
def pairedWedge {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) : M [⋀^Fin (k + l)]→ₗ[R] N₃ :=
  (TensorProduct.lift B).compAlternatingMap ((φ.domCoprod ψ).domDomCongr finSumFinEquiv)

/-- Unfolding characterization of `AlternatingMap.pairedWedge` via `AlternatingMap.domCoprod`,
`finSumFinEquiv`, and `TensorProduct.lift B`. -/
theorem pairedWedge_def {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B φ ψ =
      (TensorProduct.lift B).compAlternatingMap ((φ.domCoprod ψ).domDomCongr finSumFinEquiv) :=
  (rfl)

/-- The paired wedge product along `B`, bundled as an `R`-bilinear map in its two alternating
arguments. -/
def pairedWedgeBilin {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) :
    (M [⋀^Fin k]→ₗ[R] N₁) →ₗ[R] (M [⋀^Fin l]→ₗ[R] N₂) →ₗ[R]
      (M [⋀^Fin (k + l)]→ₗ[R] N₃) :=
  LinearMap.mk₂ R (pairedWedge B)
    (fun _ _ _ ↦ by
      simp only [pairedWedge_def, ← domCoprod'_apply, TensorProduct.add_tmul, map_add,
        domDomCongr_add, LinearMap.compAlternatingMap_add])
    (fun _ _ _ ↦ by
      rw [pairedWedge_def, ← domCoprod'_apply, ← TensorProduct.smul_tmul', LinearMap.map_smul,
        domDomCongr_smul, LinearMap.compAlternatingMap_smul, domCoprod'_apply, ← pairedWedge_def])
    (fun _ _ _ ↦ by
      simp only [pairedWedge_def, ← domCoprod'_apply, TensorProduct.tmul_add, map_add,
        domDomCongr_add, LinearMap.compAlternatingMap_add])
    (fun _ _ _ ↦ by
      rw [pairedWedge_def, ← domCoprod'_apply, TensorProduct.tmul_smul, LinearMap.map_smul,
        domDomCongr_smul, LinearMap.compAlternatingMap_smul, domCoprod'_apply, ← pairedWedge_def])

/-- Evaluation of the bilinear map `AlternatingMap.pairedWedgeBilin B` equals
`AlternatingMap.pairedWedge B`. -/
@[simp, grind =] theorem pairedWedgeBilin_apply {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedgeBilin B φ ψ = pairedWedge B φ ψ := (rfl)

/-- Left annihilation of `AlternatingMap.pairedWedge` by `0`. -/
@[simp] theorem pairedWedge_zero_left {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (ψ : M [⋀^Fin l]→ₗ[R] N₂) : pairedWedge B (0 : M [⋀^Fin k]→ₗ[R] N₁) ψ = 0 :=
  LinearMap.map_zero₂ (pairedWedgeBilin B) ψ

/-- Right annihilation of `AlternatingMap.pairedWedge` by `0`. -/
@[simp] theorem pairedWedge_zero_right {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) : pairedWedge B φ (0 : M [⋀^Fin l]→ₗ[R] N₂) = 0 :=
  _root_.map_zero (pairedWedgeBilin B φ)

/-- Paired wedge product along the zero bilinear pairing vanishes. -/
@[simp] theorem zero_pairedWedge {k l : ℕ}
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge (0 : N₁ →ₗ[R] N₂ →ₗ[R] N₃) φ ψ = 0 := by
  rw [pairedWedge_def, show TensorProduct.lift (0 : N₁ →ₗ[R] N₂ →ₗ[R] N₃) = 0 from
    TensorProduct.ext' fun _ _ ↦ rfl, LinearMap.zero_compAlternatingMap]

/-- Left additivity of `AlternatingMap.pairedWedge`. -/
@[simp] theorem pairedWedge_add_left {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ₁ φ₂ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B (φ₁ + φ₂) ψ = pairedWedge B φ₁ ψ + pairedWedge B φ₂ ψ :=
  LinearMap.map_add₂ (pairedWedgeBilin B) φ₁ φ₂ ψ

/-- Right additivity of `AlternatingMap.pairedWedge`. -/
@[simp] theorem pairedWedge_add_right {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ₁ ψ₂ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B φ (ψ₁ + ψ₂) = pairedWedge B φ ψ₁ + pairedWedge B φ ψ₂ :=
  _root_.map_add (pairedWedgeBilin B φ) ψ₁ ψ₂

/-- Additivity of `AlternatingMap.pairedWedge` in the bilinear pairing `B`. -/
@[simp] theorem add_pairedWedge {k l : ℕ} (B₁ B₂ : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge (B₁ + B₂) φ ψ = pairedWedge B₁ φ ψ + pairedWedge B₂ φ ψ := by
  rw [pairedWedge_def, show TensorProduct.lift (B₁ + B₂) =
    TensorProduct.lift B₁ + TensorProduct.lift B₂ from TensorProduct.ext' fun _ _ ↦ rfl,
    LinearMap.add_compAlternatingMap, ← pairedWedge_def, ← pairedWedge_def]

/-- Left `R`-linearity of `AlternatingMap.pairedWedge` with respect to scalar multiplication. -/
@[simp] theorem pairedWedge_smul_left {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (c : R)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B (c • φ) ψ = c • pairedWedge B φ ψ :=
  LinearMap.map_smul₂ (pairedWedgeBilin B) c φ ψ

/-- Right `R`-linearity of `AlternatingMap.pairedWedge` with respect to scalar multiplication. -/
@[simp] theorem pairedWedge_smul_right {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (c : R)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B φ (c • ψ) = c • pairedWedge B φ ψ :=
  _root_.map_smul (pairedWedgeBilin B φ) c ψ

/-- `R`-linearity of `AlternatingMap.pairedWedge` in the bilinear pairing `B`. -/
@[simp] theorem smul_pairedWedge {k l : ℕ} (c : R) (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge (c • B) φ ψ = c • pairedWedge B φ ψ := by
  rw [pairedWedge_def, show TensorProduct.lift (c • B) = c • TensorProduct.lift B from
    TensorProduct.ext' fun _ _ ↦ rfl, LinearMap.smul_compAlternatingMap, ← pairedWedge_def]

/-- Left negation compatibility of `AlternatingMap.pairedWedge`. -/
@[simp] theorem pairedWedge_neg_left {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B (-φ) ψ = -pairedWedge B φ ψ :=
  LinearMap.map_neg₂ (pairedWedgeBilin B) φ ψ

/-- Right negation compatibility of `AlternatingMap.pairedWedge`. -/
@[simp] theorem pairedWedge_neg_right {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B φ (-ψ) = -pairedWedge B φ ψ :=
  _root_.map_neg (pairedWedgeBilin B φ) ψ

/-- Negation compatibility of `AlternatingMap.pairedWedge` in the bilinear pairing `B`. -/
@[simp] theorem neg_pairedWedge {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge (-B) φ ψ = -pairedWedge B φ ψ := by
  ext v; simp [pairedWedge_def, show TensorProduct.lift (-B) = -TensorProduct.lift B from
    TensorProduct.ext' fun _ _ ↦ rfl]

/-- Left subtraction compatibility of `AlternatingMap.pairedWedge`. -/
@[simp] theorem pairedWedge_sub_left {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ₁ φ₂ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B (φ₁ - φ₂) ψ = pairedWedge B φ₁ ψ - pairedWedge B φ₂ ψ :=
  LinearMap.map_sub₂ (pairedWedgeBilin B) φ₁ φ₂ ψ

/-- Right subtraction compatibility of `AlternatingMap.pairedWedge`. -/
@[simp] theorem pairedWedge_sub_right {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ₁ ψ₂ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B φ (ψ₁ - ψ₂) = pairedWedge B φ ψ₁ - pairedWedge B φ ψ₂ :=
  _root_.map_sub (pairedWedgeBilin B φ) ψ₁ ψ₂

/-- Subtraction compatibility of `AlternatingMap.pairedWedge` in the bilinear pairing `B`. -/
@[simp] theorem sub_pairedWedge {k l : ℕ} (B₁ B₂ : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge (B₁ - B₂) φ ψ = pairedWedge B₁ φ ψ - pairedWedge B₂ φ ψ := by
  rw [sub_eq_add_neg, add_pairedWedge, neg_pairedWedge, ← sub_eq_add_neg]

private theorem pairedWedge_zsmul_left {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (n : ℤ)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B (n • φ) ψ = n • pairedWedge B φ ψ :=
  congr($(_root_.map_zsmul (pairedWedgeBilin B) n φ) ψ)

private theorem pairedWedge_zsmul_right {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (n : ℤ)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B φ (n • ψ) = n • pairedWedge B φ ψ :=
  _root_.map_zsmul (pairedWedgeBilin B φ) n ψ

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] in
/-- Precomposing a paired wedge product with an `R`-linear map `f : M' →ₗ[R] M` pulls back both
alternating factors along `f`. -/
@[simp]
theorem pairedWedge_compLinearMap {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) (f : M' →ₗ[R] M) :
    (pairedWedge B φ ψ).compLinearMap f =
      pairedWedge B (φ.compLinearMap f) (ψ.compLinearMap f) := by
  ext v
  simp only [pairedWedge_def, compLinearMap_apply, LinearMap.compAlternatingMap_apply,
    domDomCongr_apply, domCoprod_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | h σ =>
  simp only [domCoprod.summand_mk'', smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, coe_multilinearMap, Function.comp_apply,
    LinearMap.map_smul_of_tower, TensorProduct.lift.tmul, compLinearMap_apply]

variable {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [Module R G₁]
  [AddCommGroup G₂] [Module R G₂] [AddCommGroup G₃] [Module R G₃] in
/-- Coefficient naturality of `AlternatingMap.pairedWedge`: if linear maps `L₁`, `L₂`, and `L`
intertwine `B` and `B'` via `L (B x y) = B' (L₁ x) (L₂ y)`, then postcomposing the paired wedge
by `L` equals the paired wedge of the postcomposed forms along `B'`. -/
theorem compAlternatingMap_pairedWedge {k l : ℕ}
    (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (B' : G₁ →ₗ[R] G₂ →ₗ[R] G₃)
    (L₁ : N₁ →ₗ[R] G₁) (L₂ : N₂ →ₗ[R] G₂) (L : N₃ →ₗ[R] G₃)
    (hL : ∀ x y, L (B x y) = B' (L₁ x) (L₂ y))
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    L.compAlternatingMap (pairedWedge B φ ψ) =
      pairedWedge B' (L₁.compAlternatingMap φ) (L₂.compAlternatingMap ψ) := by
  ext v
  simp only [pairedWedge_def, LinearMap.compAlternatingMap_apply, domDomCongr_apply,
    domCoprod_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | h σ =>
  simp only [domCoprod.summand_mk'', smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, coe_multilinearMap, Function.comp_apply,
    LinearMap.map_smul_of_tower, TensorProduct.lift.tmul, LinearMap.compAlternatingMap_apply, hL]

/-! ### Alternatization bridges and low-degree evaluation formulas -/

/-- The paired wedge of the alternatizations of two multilinear maps `f` and `g` equals the
alternatization of their paired multilinear tensor product, with no factorial factors. -/
theorem pairedWedge_alternatization {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) N₁)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin l ↦ M) N₂) :
    pairedWedge B f.alternatization g.alternatization =
      ((TensorProduct.lift B).compMultilinearMap
        ((f.domCoprod g).domDomCongr finSumFinEquiv)).alternatization := by
  rw [pairedWedge_def, ← MultilinearMap.domCoprod_alternatization,
    ← MultilinearMap.alternatization_domDomCongr, LinearMap.compMultilinearMap_alternatization]

/-- Scaling `AlternatingMap.pairedWedge B φ ψ` by `k! * l!` recovers the full alternatization of
the underlying paired multilinear map over `Equiv.Perm (Fin (k + l))`. -/
theorem nsmul_factorial_pairedWedge_eq_alternatization {k l : ℕ}
    (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    (k.factorial * l.factorial) • pairedWedge B φ ψ =
      ((TensorProduct.lift B).compMultilinearMap
        (((φ : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) N₁).domCoprod
          (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin l ↦ M) N₂)).domDomCongr
            finSumFinEquiv)).alternatization := by
  rw [LinearMap.compMultilinearMap_alternatization, MultilinearMap.alternatization_domDomCongr,
    MultilinearMap.domCoprod_alternatization_eq, Fintype.card_fin, Fintype.card_fin,
    domDomCongr_smul, LinearMap.compAlternatingMap_smul, ← pairedWedge_def]

/-- Pointwise evaluation of `(k! * l!) • pairedWedge B φ ψ` as the signed sum over all
permutations in `Equiv.Perm (Fin (k + l))`. -/
theorem nsmul_factorial_pairedWedge_apply {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) (v : Fin (k + l) → M) :
    ((k.factorial * l.factorial) • pairedWedge B φ ψ) v =
      ∑ σ : Perm (Fin (k + l)), Perm.sign σ •
        B (φ fun i ↦ v (σ (Fin.castAdd l i))) (ψ fun j ↦ v (σ (Fin.natAdd k j))) := by
  rw [nsmul_factorial_pairedWedge_eq_alternatization, MultilinearMap.alternatization_apply]
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, coe_multilinearMap, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, TensorProduct.lift.tmul]

/-- Wedging a degree-`k` alternating map `φ` on the right with a degree-`0` alternating map `ψ`
acts on values by `x ↦ B x (ψ 0)`. -/
@[simp]
theorem pairedWedge_zero_deg_right {k : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin 0]→ₗ[R] N₂) :
    pairedWedge B φ ψ = (B.flip (ψ 0)).compAlternatingMap φ := by
  ext v
  have hsum : ∑ x : Perm.ModSumCongr (Fin k) (Fin 0),
      (TensorProduct.lift B) ((domCoprod.summand φ ψ x) (v ∘ ⇑finSumFinEquiv)) =
      (TensorProduct.lift B)
        ((domCoprod.summand φ ψ (Quotient.mk'' 1)) (v ∘ ⇑finSumFinEquiv)) :=
    Finset.sum_eq_single (Quotient.mk'' 1)
      (fun q _ hq ↦ (hq (modSumCongr_eq_one_of_isEmpty_right q)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
  rw [pairedWedge_def, LinearMap.compAlternatingMap_apply, domDomCongr_apply, domCoprod_apply,
    sum_apply, map_sum, hsum]
  simp only [domCoprod.summand_mk'', Perm.sign_one, one_smul, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, coe_multilinearMap, Perm.coe_one, id_eq,
    TensorProduct.lift.tmul, LinearMap.compAlternatingMap_apply, LinearMap.flip_apply]
  exact congrArg (B (φ v)) (congrArg ψ (Subsingleton.elim _ _))

/-- Pointwise evaluation of a paired wedge with a degree-`0` map on the right. -/
theorem pairedWedge_zero_deg_right_apply {k : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin 0]→ₗ[R] N₂) (v : Fin k → M) :
    pairedWedge B φ ψ v = B (φ v) (ψ 0) := by simp

/-- Pointwise evaluation of a paired wedge with a degree-`0` map on the left. -/
@[simp]
theorem pairedWedge_zero_deg_left_apply {l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin 0]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) (v : Fin (0 + l) → M) :
    pairedWedge B φ ψ v = B (φ 0) (ψ (v ∘ Fin.natAdd 0)) := by
  have hsum : ∑ x : Perm.ModSumCongr (Fin 0) (Fin l),
      (TensorProduct.lift B) ((domCoprod.summand φ ψ x) (v ∘ ⇑finSumFinEquiv)) =
      (TensorProduct.lift B)
        ((domCoprod.summand φ ψ (Quotient.mk'' 1)) (v ∘ ⇑finSumFinEquiv)) :=
    Finset.sum_eq_single (Quotient.mk'' 1)
      (fun q _ hq ↦ (hq (modSumCongr_eq_one_of_isEmpty_left q)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
  rw [pairedWedge_def, LinearMap.compAlternatingMap_apply, domDomCongr_apply, domCoprod_apply,
    sum_apply, map_sum, hsum]
  simp only [domCoprod.summand_mk'', Perm.sign_one, one_smul, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, coe_multilinearMap, Perm.coe_one, id_eq,
    TensorProduct.lift.tmul]
  exact congrArg (fun a ↦ B a _) (congrArg φ (Subsingleton.elim _ _))

/-- Wedging a degree-`0` alternating map `φ` on the left with a degree-`l` alternating map `ψ`,
reindexed along `finCongr (Nat.zero_add l)`, acts on values by `y ↦ B (φ 0) y`. -/
theorem pairedWedge_zero_deg_left {l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin 0]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    (pairedWedge B φ ψ).domDomCongr (finCongr (Nat.zero_add l)) =
      (B (φ 0)).compAlternatingMap ψ := by
  ext v; simp only [domDomCongr_apply, pairedWedge_zero_deg_left_apply,
    LinearMap.compAlternatingMap_apply]; congr 2; ext i; simp

/-- Characteristic-free evaluation of the paired wedge of two `1`-forms on a pair `![x, y]`. -/
@[simp]
theorem pairedWedge_one_one_apply (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin 1]→ₗ[R] N₁) (ψ : M [⋀^Fin 1]→ₗ[R] N₂) (x y : M) :
    pairedWedge B φ ψ ![x, y] = B (φ ![x]) (ψ ![y]) - B (φ ![y]) (ψ ![x]) := by
  have h := nsmul_factorial_pairedWedge_apply B φ ψ ![x, y]
  simp only [Nat.factorial_one, mul_one, one_smul] at h
  rw [h, Perm.univ_fin_two, Finset.sum_insert (by decide), Finset.sum_singleton,
    Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp [Fin.fin_one_eq_zero, Matrix.cons_fin_one, sub_eq_add_neg]

/-! ### Interior-product graded Leibniz antiderivation law -/

private theorem summand_modLeftEmb {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin (k + 1)]→ₗ[R] N₁) (ψ : M [⋀^Fin (l + 1)]→ₗ[R] N₂) (x : M)
    (w : Fin (k + 1 + l) → M) (p : Perm.ModSumCongr (Fin k) (Fin (l + 1))) :
    TensorProduct.lift B
        (domCoprod.summand φ ψ (modLeftEmb k l p) (Matrix.vecCons x w ∘ finSumFinEquiv)) =
      TensorProduct.lift B
        (domCoprod.summand (φ.curryLeft x) ψ p
          ((w ∘ Fin.cast (show k + (l + 1) = k + 1 + l by omega)) ∘ finSumFinEquiv)) := by
  induction p using Quotient.inductionOn with | h τ =>
  change TensorProduct.lift B
      (domCoprod.summand φ ψ (Quotient.mk'' (liftPermLeft τ))
        (Matrix.vecCons x w ∘ finSumFinEquiv)) = _
  rw [domCoprod.summand_mk'', domCoprod.summand_mk'']
  simp only [smul_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    coe_multilinearMap, LinearMap.map_smul_of_tower, TensorProduct.lift.tmul]
  rw [show Perm.sign (liftPermLeft τ) = Perm.sign τ by simp [liftPermLeft]]
  congr 1
  have hk : k + (l + 1) = k + 1 + l := by omega
  have hleft : (fun i : Fin (k + 1) ↦
      (Matrix.vecCons x w ∘ finSumFinEquiv) (liftPermLeft τ (.inl i))) =
      Matrix.vecCons x
        (fun i : Fin k ↦ ((w ∘ Fin.cast hk) ∘ finSumFinEquiv) (τ (.inl i))) := by
    ext i; cases i using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, liftPermLeft_inl_zero, finSumFinEquiv_apply_left,
        Matrix.cons_val_zero]
      exact Matrix.cons_val_zero x w
    | succ i => exact vecCons_finSumFinEquiv_liftPermLeft x w (τ (.inl i))
  have hright : (fun j : Fin (l + 1) ↦
      (Matrix.vecCons x w ∘ finSumFinEquiv) (liftPermLeft τ (.inr j))) =
      fun j : Fin (l + 1) ↦ ((w ∘ Fin.cast hk) ∘ finSumFinEquiv) (τ (.inr j)) :=
    funext fun j ↦ vecCons_finSumFinEquiv_liftPermLeft x w (τ (.inr j))
  rw [hleft, hright, ← curryLeft_apply_apply]

private theorem summand_modRightEmb {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin (k + 1)]→ₗ[R] N₁) (ψ : M [⋀^Fin (l + 1)]→ₗ[R] N₂) (x : M)
    (w : Fin (k + 1 + l) → M) (p : Perm.ModSumCongr (Fin (k + 1)) (Fin l)) :
    TensorProduct.lift B
        (domCoprod.summand φ ψ (modRightEmb k l p) (Matrix.vecCons x w ∘ finSumFinEquiv)) =
      (-1 : ℤ) ^ (k + 1) • TensorProduct.lift B
        (domCoprod.summand φ (ψ.curryLeft x) p (w ∘ finSumFinEquiv)) := by
  induction p using Quotient.inductionOn with | h τ =>
  change TensorProduct.lift B
      (domCoprod.summand φ ψ (Quotient.mk'' (shiftCycle k l * liftPermRight τ))
        (Matrix.vecCons x w ∘ finSumFinEquiv)) = _
  rw [domCoprod.summand_mk'', domCoprod.summand_mk'']
  simp only [smul_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    coe_multilinearMap, LinearMap.map_smul_of_tower, TensorProduct.lift.tmul]
  rw [show Perm.sign (shiftCycle k l * liftPermRight τ) = (-1) ^ (k + 1) * Perm.sign τ by
      simp [Perm.sign_mul, sign_shiftCycle, liftPermRight],
    mul_smul, Units.smul_def ((-1) ^ (k + 1)), Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]
  congr 2
  have hleft : (fun i : Fin (k + 1) ↦
      (Matrix.vecCons x w ∘ finSumFinEquiv) ((shiftCycle k l * liftPermRight τ) (.inl i))) =
      fun i : Fin (k + 1) ↦ (w ∘ finSumFinEquiv) (τ (.inl i)) :=
    funext fun i ↦ by
      simp only [Function.comp_apply, Perm.mul_apply, liftPermRight_inl]
      exact vecCons_finSumFinEquiv_shiftCycle_liftPermRight x w (τ (.inl i))
  have hright : (fun j : Fin (l + 1) ↦
      (Matrix.vecCons x w ∘ finSumFinEquiv) ((shiftCycle k l * liftPermRight τ) (.inr j))) =
      Matrix.vecCons x (fun j : Fin l ↦ (w ∘ finSumFinEquiv) (τ (.inr j))) := by
    ext j; cases j using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, Perm.mul_apply, liftPermRight_inr_zero, shiftCycle_inr_zero,
        finSumFinEquiv_apply_left, Matrix.cons_val_zero]
      exact Matrix.cons_val_zero x w
    | succ j =>
      simp only [Function.comp_apply, Perm.mul_apply, liftPermRight_inr_succ, Matrix.cons_val_succ]
      exact vecCons_finSumFinEquiv_shiftCycle_liftPermRight x w (τ (.inr j))
  rw [hleft, hright, ← curryLeft_apply_apply]

/-- **Graded Leibniz antiderivation rule for interior products.** Contracting the paired wedge of
`φ` (degree `k + 1`) and `ψ` (degree `l + 1`) in the first slot with `x : M` satisfies
`ι_x (φ ∧_B ψ) = (ι_x φ ∧_B ψ) + (-1)^(k + 1) • (φ ∧_B ι_x ψ)`. -/
theorem curryLeft_pairedWedge {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin (k + 1)]→ₗ[R] N₁) (ψ : M [⋀^Fin (l + 1)]→ₗ[R] N₂) (x : M) :
    (pairedWedge B φ ψ).curryLeft x =
      (pairedWedge B (φ.curryLeft x) ψ).domDomCongr (finCongr (by omega)) +
        (-1 : ℤ) ^ (k + 1) • pairedWedge B φ (ψ.curryLeft x) := by
  ext w
  simp only [curryLeft_apply_apply, add_apply, domDomCongr_apply, smul_apply, pairedWedge_def,
    LinearMap.compAlternatingMap_apply, domCoprod_apply, sum_apply, map_sum, Finset.smul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q ↦ modSumIsLeft q = true)]
  simp only [Bool.not_eq_true]
  rw [← map_modLeftEmb_eq_filter, ← map_modRightEmb_eq_filter, Finset.sum_map, Finset.sum_map]
  congr 1
  · exact Finset.sum_congr rfl fun p _ ↦ summand_modLeftEmb B φ ψ x w p
  · exact Finset.sum_congr rfl fun p _ ↦ summand_modRightEmb B φ ψ x w p

/-- Specialization of interior contraction on `pairedWedge B φ ψ` when `ψ` has degree `0`. -/
theorem curryLeft_pairedWedge_zero_right {k : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin (k + 1)]→ₗ[R] N₁) (ψ : M [⋀^Fin 0]→ₗ[R] N₂) (x : M) :
    (pairedWedge B φ ψ).curryLeft x = pairedWedge B (φ.curryLeft x) ψ := by simp

/-- Specialization of interior contraction on `pairedWedge B φ ψ` when `φ` has degree `0`. -/
theorem curryLeft_pairedWedge_zero_left {l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin 0]→ₗ[R] N₁) (ψ : M [⋀^Fin (l + 1)]→ₗ[R] N₂) (x : M) :
    ((pairedWedge B φ ψ).domDomCongr (finCongr (Nat.zero_add (l + 1)))).curryLeft x =
      (pairedWedge B φ (ψ.curryLeft x)).domDomCongr (finCongr (Nat.zero_add l)) := by
  rw [pairedWedge_zero_deg_left, pairedWedge_zero_deg_left, curryLeft_compAlternatingMap]

/-! ### Koszul graded commutativity and associativity -/

/-- Reindexing an alternating map along `finCongr h` commutes with interior contraction
`AlternatingMap.curryLeft` by reindexing the contracted map along `finCongr (Nat.succ.inj h)`. -/
theorem curryLeft_domDomCongr_finCongr {N : Type*} [AddCommMonoid N] [Module R N]
    {a b : ℕ} (h : a + 1 = b + 1) (f : M [⋀^Fin (a + 1)]→ₗ[R] N) (x : M) :
    (f.domDomCongr (finCongr h)).curryLeft x =
      (f.curryLeft x).domDomCongr (finCongr (Nat.succ.inj h)) := by
  cases Nat.succ.inj h; rfl

/-- Reindexing the left factor of `AlternatingMap.pairedWedge` along `finCongr h` equals
reindexing the paired wedge along `finCongr`. -/
theorem pairedWedge_domDomCongr_finCongr_left {a b l : ℕ} (h : a = b)
    (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (φ : M [⋀^Fin a]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    pairedWedge B (φ.domDomCongr (finCongr h)) ψ =
      (pairedWedge B φ ψ).domDomCongr (finCongr (by omega)) := by subst h; rfl

/-- Reindexing the right factor of `AlternatingMap.pairedWedge` along `finCongr h` equals
reindexing the paired wedge along `finCongr`. -/
theorem pairedWedge_domDomCongr_finCongr_right {k a b : ℕ} (h : a = b)
    (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin a]→ₗ[R] N₂) :
    pairedWedge B φ (ψ.domDomCongr (finCongr h)) =
      (pairedWedge B φ ψ).domDomCongr (finCongr (by omega)) := by subst h; rfl

/-- Composing two `finCongr` domain reindexings on an alternating map collapses to reindexing
along `finCongr (h₁.trans h₂)`. -/
theorem domDomCongr_finCongr_trans {N : Type*} [AddCommMonoid N] [Module R N]
    {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (f : M [⋀^Fin a]→ₗ[R] N) :
    (f.domDomCongr (finCongr h₁)).domDomCongr (finCongr h₂) =
      f.domDomCongr (finCongr (h₁.trans h₂)) := by subst h₁; subst h₂; rfl

/-- **Koszul graded flip law.** Exchanging `φ` (degree `k`) and `ψ` (degree `l`) while flipping
the coefficient pairing `B` introduces the Koszul sign `(-1)^(k * l)`. -/
theorem pairedWedge_flip {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    (pairedWedge B.flip ψ φ).domDomCongr (finCongr (Nat.add_comm l k)) =
      (-1 : ℤ) ^ (k * l) • pairedWedge B φ ψ := by
  suffices h : ∀ (n : ℕ) {a b : ℕ}, a + b = n → ∀ (φ' : M [⋀^Fin a]→ₗ[R] N₁)
      (ψ' : M [⋀^Fin b]→ₗ[R] N₂),
      (pairedWedge B.flip ψ' φ').domDomCongr (finCongr (Nat.add_comm b a)) =
        (-1 : ℤ) ^ (a * b) • pairedWedge B φ' ψ' from
    h (k + l) rfl φ ψ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab φ' ψ'
    cases a with
    | zero =>
      ext v
      simp only [domDomCongr_apply, pairedWedge_zero_deg_right, LinearMap.compAlternatingMap_apply,
        LinearMap.flip_apply, Nat.zero_mul, pow_zero, one_smul, pairedWedge_zero_deg_left_apply]
      exact congrArg (B (φ' 0)) (congrArg ψ'
        (funext fun i ↦ congrArg v (Fin.ext (Nat.zero_add i.val).symm)))
    | succ a =>
      cases b with
      | zero =>
        rw [Nat.mul_zero, pow_zero, one_smul, pairedWedge_zero_deg_right, pairedWedge_zero_deg_left]
      | succ b =>
        apply curryLeft_injective
        ext x : 1
        have ih1 := congrArg (domDomCongr (finCongr (show a + (b + 1) = (a + 1) + b by omega)))
          (ih (a + (b + 1)) (by omega) rfl (φ'.curryLeft x) ψ')
        rw [domDomCongr_finCongr_trans, domDomCongr_smul] at ih1
        have ih2 := ih ((a + 1) + b) (by omega) rfl φ' (ψ'.curryLeft x)
        have hcs : ((-1 : ℤ) ^ ((a + 1) * (b + 1)) • pairedWedge B φ' ψ').curryLeft x =
            (-1 : ℤ) ^ ((a + 1) * (b + 1)) • (pairedWedge B φ' ψ').curryLeft x := by ext; simp
        rw [curryLeft_domDomCongr_finCongr (Nat.add_comm (b + 1) (a + 1)), hcs,
          curryLeft_pairedWedge, curryLeft_pairedWedge]
        simp only [domDomCongr_add, domDomCongr_smul, domDomCongr_finCongr_trans, ih2, ih1,
          smul_add, smul_smul]
        have hs1 : (-1 : ℤ) ^ (b + 1) * (-1 : ℤ) ^ (a * (b + 1)) =
            (-1 : ℤ) ^ ((a + 1) * (b + 1)) := by rw [← pow_add]; congr 1; ring
        have hs2 : (-1 : ℤ) ^ ((a + 1) * (b + 1)) * (-1 : ℤ) ^ (a + 1) =
            (-1 : ℤ) ^ ((a + 1) * b) := by
          rw [← pow_add, show (a + 1) * (b + 1) + (a + 1) = (a + 1) * b + 2 * (a + 1) by ring,
            pow_add, pow_mul]
          simp
        rw [hs1, hs2]
        abel

/-- Pointwise form of the Koszul graded flip law `AlternatingMap.pairedWedge_flip`. -/
theorem pairedWedge_flip_apply {k l : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) (v : Fin (k + l) → M) :
    pairedWedge B.flip ψ φ (v ∘ finCongr (Nat.add_comm l k)) =
      (-1 : ℤ) ^ (k * l) • pairedWedge B φ ψ v :=
  congr($(pairedWedge_flip B φ ψ) v)

/-- Graded commutativity of `AlternatingMap.pairedWedge` along a symmetric bilinear pairing `B`. -/
theorem pairedWedge_comm_of_symm {k l : ℕ} {B : N₁ →ₗ[R] N₁ →ₗ[R] N₃}
    (hB : ∀ a b, B a b = B b a) (φ : M [⋀^Fin k]→ₗ[R] N₁)
    (ψ : M [⋀^Fin l]→ₗ[R] N₁) :
    (pairedWedge B ψ φ).domDomCongr (finCongr (Nat.add_comm l k)) =
      (-1 : ℤ) ^ (k * l) • pairedWedge B φ ψ := by
  have hflip : B.flip = B := LinearMap.ext₂ fun a b ↦ hB b a
  simpa [hflip] using pairedWedge_flip B φ ψ

/-- Graded anticommutativity of `AlternatingMap.pairedWedge` along a skew-symmetric bilinear
pairing `B` (`B a b = -B b a`). -/
theorem pairedWedge_anticomm_of_skew {k l : ℕ} {B : N₁ →ₗ[R] N₁ →ₗ[R] N₃}
    (hB : ∀ a b, B a b = -B b a) (φ : M [⋀^Fin k]→ₗ[R] N₁)
    (ψ : M [⋀^Fin l]→ₗ[R] N₁) :
    (pairedWedge B ψ φ).domDomCongr (finCongr (Nat.add_comm l k)) =
      -((-1 : ℤ) ^ (k * l) • pairedWedge B φ ψ) := by
  have hflip : B.flip = -B := LinearMap.ext₂ fun a b ↦ by simp [hB b a]
  have h := pairedWedge_flip B φ ψ
  rw [hflip, neg_pairedWedge] at h
  exact neg_eq_iff_eq_neg.mp h

/-- **Associativity of paired wedge products.** Whenever pairings `B₁₂`, `B₁₂₃`, `B₂₃`, and
`B₁₂₃'` satisfy `B₁₂₃ (B₁₂ a b) c = B₁₂₃' a (B₂₃ b c)`, their iterated paired wedge products
associate up to `finCongr (Nat.add_assoc k l m)`. -/
theorem pairedWedge_assoc {k l m : ℕ} {N₁₂ N₂₃ G : Type*}
    [AddCommGroup N₁₂] [Module R N₁₂] [AddCommGroup N₂₃] [Module R N₂₃]
    [AddCommGroup G] [Module R G]
    (B₁₂ : N₁ →ₗ[R] N₂ →ₗ[R] N₁₂) (B₁₂₃ : N₁₂ →ₗ[R] N₃ →ₗ[R] G)
    (B₂₃ : N₂ →ₗ[R] N₃ →ₗ[R] N₂₃) (B₁₂₃' : N₁ →ₗ[R] N₂₃ →ₗ[R] G)
    (hB : ∀ a b c, B₁₂₃ (B₁₂ a b) c = B₁₂₃' a (B₂₃ b c))
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂)
    (χ : M [⋀^Fin m]→ₗ[R] N₃) :
    (pairedWedge B₁₂₃ (pairedWedge B₁₂ φ ψ) χ).domDomCongr
        (finCongr (Nat.add_assoc k l m)) =
      pairedWedge B₁₂₃' φ (pairedWedge B₂₃ ψ χ) := by
  suffices h : ∀ (n : ℕ) {a b c : ℕ}, a + b + c = n →
      ∀ (φ' : M [⋀^Fin a]→ₗ[R] N₁) (ψ' : M [⋀^Fin b]→ₗ[R] N₂)
        (χ' : M [⋀^Fin c]→ₗ[R] N₃),
      (pairedWedge B₁₂₃ (pairedWedge B₁₂ φ' ψ') χ').domDomCongr
        (finCongr (Nat.add_assoc a b c)) =
        pairedWedge B₁₂₃' φ' (pairedWedge B₂₃ ψ' χ') from
    h (k + l + m) rfl φ ψ χ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c habc φ' ψ' χ'
    cases a with
    | zero =>
      apply (domDomCongrEquiv (finCongr (Nat.zero_add (b + c)))).injective
      have h2 : pairedWedge B₁₂ φ' ψ' =
          ((B₁₂ (φ' 0)).compAlternatingMap ψ').domDomCongr
            (finCongr (Nat.zero_add b).symm) := by
        have h1 := congrArg (domDomCongr (finCongr (Nat.zero_add b).symm))
          (pairedWedge_zero_deg_left B₁₂ φ' ψ')
        rwa [domDomCongr_finCongr_trans, finCongr_refl, domDomCongr_refl] at h1
      change ((pairedWedge B₁₂₃ (pairedWedge B₁₂ φ' ψ') χ').domDomCongr
          (finCongr (Nat.add_assoc 0 b c))).domDomCongr (finCongr (Nat.zero_add (b + c))) =
        (pairedWedge B₁₂₃' φ' (pairedWedge B₂₃ ψ' χ')).domDomCongr
          (finCongr (Nat.zero_add (b + c)))
      rw [h2, pairedWedge_domDomCongr_finCongr_left, domDomCongr_finCongr_trans,
        domDomCongr_finCongr_trans, finCongr_refl, domDomCongr_refl, pairedWedge_zero_deg_left,
        compAlternatingMap_pairedWedge B₂₃ B₁₂₃ (B₁₂ (φ' 0)) LinearMap.id
          (B₁₂₃' (φ' 0)) (fun y z ↦ (hB (φ' 0) y z).symm) ψ' χ']
      rfl
    | succ a =>
      cases b with
      | zero =>
        have h2' : pairedWedge B₂₃ ψ' χ' =
            ((B₂₃ (ψ' 0)).compAlternatingMap χ').domDomCongr
              (finCongr (Nat.zero_add c).symm) := by
          have h2 := congrArg (domDomCongr (finCongr (Nat.zero_add c).symm))
            (pairedWedge_zero_deg_left B₂₃ ψ' χ')
          rwa [domDomCongr_finCongr_trans, finCongr_refl, domDomCongr_refl] at h2
        rw [pairedWedge_zero_deg_right B₁₂ φ' ψ', h2', pairedWedge_domDomCongr_finCongr_right]
        apply (domDomCongrEquiv (finCongr (show a + 1 + (0 + c) = a + 1 + c by omega))).injective
        change
          ((pairedWedge B₁₂₃ ((B₁₂.flip (ψ' 0)).compAlternatingMap φ') χ').domDomCongr
            (finCongr _)).domDomCongr (finCongr _) =
          ((pairedWedge B₁₂₃' φ' ((B₂₃ (ψ' 0)).compAlternatingMap χ')).domDomCongr
            (finCongr _)).domDomCongr (finCongr _)
        rw [domDomCongr_finCongr_trans, domDomCongr_finCongr_trans, finCongr_refl,
          domDomCongr_refl, domDomCongr_refl]
        let B' := LinearMap.mk₂ R (fun x z ↦ B₁₂₃ (B₁₂ x (ψ' 0)) z)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        exact (compAlternatingMap_pairedWedge B' B₁₂₃ (B₁₂.flip (ψ' 0)) .id .id
          (fun _ _ ↦ rfl) φ' χ').symm.trans (compAlternatingMap_pairedWedge B' B₁₂₃' .id
          (B₂₃ (ψ' 0)) .id (fun x z ↦ hB x (ψ' 0) z) φ' χ')
      | succ b =>
        cases c with
        | zero =>
          rw [pairedWedge_zero_deg_right, pairedWedge_zero_deg_right, finCongr_refl,
            domDomCongr_refl]
          exact compAlternatingMap_pairedWedge B₁₂ B₁₂₃' LinearMap.id
            (B₂₃.flip (χ' 0)) (B₁₂₃.flip (χ' 0)) (fun x y ↦ hB x y (χ' 0)) φ' ψ'
        | succ c =>
          apply curryLeft_injective
          ext x : 1
          have ih1 := ih (a + (b + 1) + (c + 1)) (by omega) rfl (φ'.curryLeft x) ψ' χ'
          have ih2 := ih ((a + 1) + b + (c + 1)) (by omega) rfl φ' (ψ'.curryLeft x) χ'
          have ih3 := ih ((a + 1) + (b + 1) + c) (by omega) rfl φ' ψ' (χ'.curryLeft x)
          rw [curryLeft_domDomCongr_finCongr (Nat.add_assoc (a + 1) (b + 1) (c + 1)),
            curryLeft_pairedWedge, curryLeft_pairedWedge, curryLeft_pairedWedge,
            curryLeft_pairedWedge]
          simp only [pairedWedge_add_left, pairedWedge_zsmul_left, pairedWedge_add_right,
            pairedWedge_zsmul_right, pairedWedge_domDomCongr_finCongr_left,
            pairedWedge_domDomCongr_finCongr_right, domDomCongr_add, domDomCongr_smul,
            domDomCongr_finCongr_trans, smul_add, smul_smul, ← pow_add, ← ih1, ← ih2, ← ih3]
          exact add_assoc _ _ _

/-- Pointwise form of `AlternatingMap.pairedWedge_assoc`. -/
theorem pairedWedge_assoc_apply {k l m : ℕ} {N₁₂ N₂₃ G : Type*}
    [AddCommGroup N₁₂] [Module R N₁₂] [AddCommGroup N₂₃] [Module R N₂₃]
    [AddCommGroup G] [Module R G]
    (B₁₂ : N₁ →ₗ[R] N₂ →ₗ[R] N₁₂) (B₁₂₃ : N₁₂ →ₗ[R] N₃ →ₗ[R] G)
    (B₂₃ : N₂ →ₗ[R] N₃ →ₗ[R] N₂₃) (B₁₂₃' : N₁ →ₗ[R] N₂₃ →ₗ[R] G)
    (hB : ∀ a b c, B₁₂₃ (B₁₂ a b) c = B₁₂₃' a (B₂₃ b c))
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂)
    (χ : M [⋀^Fin m]→ₗ[R] N₃) (v : Fin (k + (l + m)) → M) :
    pairedWedge B₁₂₃ (pairedWedge B₁₂ φ ψ) χ (v ∘ finCongr (Nat.add_assoc k l m)) =
      pairedWedge B₁₂₃' φ (pairedWedge B₂₃ ψ χ) v :=
  congr($(pairedWedge_assoc B₁₂ B₁₂₃ B₂₃ B₁₂₃' hB φ ψ χ) v)

end CommSemiring
end AlternatingMap

/-! ### Endomorphism and Lie-module derivation Leibniz rules -/

namespace LinearMap
section CommSemiring

variable {R M N₁ N₂ N₃ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup N₃] [Module R N₃]

/-- **Endomorphism derivation Leibniz rule.** For any endomorphism `f : M →ₗ[R] M` and
bilinear pairing `B`, `f.alternatingDerivation` acts as an unsigned degree-`0` derivation on
`AlternatingMap.pairedWedge B`. -/
theorem alternatingDerivation_pairedWedge {k l : ℕ} (f : M →ₗ[R] M)
    (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (φ : M [⋀^Fin k]→ₗ[R] N₁)
    (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    f.alternatingDerivation (AlternatingMap.pairedWedge B φ ψ) =
      AlternatingMap.pairedWedge B (f.alternatingDerivation φ) ψ +
        AlternatingMap.pairedWedge B φ (f.alternatingDerivation ψ) := by
  suffices h : ∀ (n : ℕ) {a b : ℕ}, a + b = n →
      ∀ (φ' : M [⋀^Fin a]→ₗ[R] N₁) (ψ' : M [⋀^Fin b]→ₗ[R] N₂),
      f.alternatingDerivation (AlternatingMap.pairedWedge B φ' ψ') =
        AlternatingMap.pairedWedge B (f.alternatingDerivation φ') ψ' +
          AlternatingMap.pairedWedge B φ' (f.alternatingDerivation ψ') from
    h (k + l) rfl φ ψ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab φ' ψ'
    cases a with
    | zero =>
      have h0 : f.alternatingDerivation φ' = 0 := by ext; simp [alternatingDerivation_apply]
      rw [h0, AlternatingMap.pairedWedge_zero_left B ψ',
        _root_.zero_add (AlternatingMap.pairedWedge B φ' _)]
      have heq {c : ℕ} (hc : c = b) (ω : M [⋀^Fin c]→ₗ[R] N₃) :
          (f.alternatingDerivation ω).domDomCongr (finCongr hc) =
            f.alternatingDerivation (ω.domDomCongr (finCongr hc)) := by subst hc; rfl
      apply (AlternatingMap.domDomCongrEquiv (finCongr (Nat.zero_add b))).injective
      change (f.alternatingDerivation (AlternatingMap.pairedWedge B φ' ψ')).domDomCongr
          (finCongr (Nat.zero_add b)) =
        (AlternatingMap.pairedWedge B φ' (f.alternatingDerivation ψ')).domDomCongr
          (finCongr (Nat.zero_add b))
      rw [heq, AlternatingMap.pairedWedge_zero_deg_left, AlternatingMap.pairedWedge_zero_deg_left,
        f.alternatingDerivation_compAlternatingMap]
    | succ a =>
      cases b with
      | zero =>
        have h0 : f.alternatingDerivation ψ' = 0 := by ext; simp [alternatingDerivation_apply]
        rw [h0, AlternatingMap.pairedWedge_zero_right B φ',
          _root_.add_zero (AlternatingMap.pairedWedge B _ ψ'),
          AlternatingMap.pairedWedge_zero_deg_right, AlternatingMap.pairedWedge_zero_deg_right,
          f.alternatingDerivation_compAlternatingMap]
      | succ b =>
        apply AlternatingMap.curryLeft_injective
        ext x : 1
        have hdom {a' b' : ℕ} (hab' : a' = b') (ω : M [⋀^Fin a']→ₗ[R] N₃) :
            f.alternatingDerivation (ω.domDomCongr (finCongr hab')) =
              (f.alternatingDerivation ω).domDomCongr (finCongr hab') := by subst hab'; rfl
        rw [f.curryLeft_alternatingDerivation]
        simp only [AlternatingMap.curryLeft_add, LinearMap.add_apply,
          AlternatingMap.curryLeft_pairedWedge, map_add, LinearMap.map_smul_of_tower, hdom,
          ih (a + (b + 1)) (by omega) rfl (φ'.curryLeft x) ψ',
          ih ((a + 1) + b) (by omega) rfl φ' (ψ'.curryLeft x),
          f.curryLeft_alternatingDerivation, AlternatingMap.pairedWedge_add_left,
          AlternatingMap.pairedWedge_add_right, AlternatingMap.domDomCongr_add, smul_add]
        abel

end CommSemiring
end LinearMap

namespace AlternatingMap
section LieModule

variable {R L M N₁ N₂ N₃ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N₁] [Module R N₁] [LieRingModule L N₁] [LieModule R L N₁]
  [AddCommGroup N₂] [Module R N₂] [LieRingModule L N₂] [LieModule R L N₂]
  [AddCommGroup N₃] [Module R N₃] [LieRingModule L N₃] [LieModule R L N₃]

/-- **Lie module derivation Leibniz rule.** If `x : L` acts as a derivation across `B` via
`⁅x, B a b⁆ = B ⁅x, a⁆ b + B a ⁅x, b⁆`, the induced Lie action on alternating maps satisfies
`⁅x, pairedWedge B φ ψ⁆ = pairedWedge B ⁅x, φ⁆ ψ + pairedWedge B φ ⁅x, ψ⁆`. -/
theorem lie_pairedWedge {k l : ℕ} {B : N₁ →ₗ[R] N₂ →ₗ[R] N₃} (x : L)
    (hB : ∀ a b, ⁅x, B a b⁆ = B ⁅x, a⁆ b + B a ⁅x, b⁆)
    (φ : M [⋀^Fin k]→ₗ[R] N₁) (ψ : M [⋀^Fin l]→ₗ[R] N₂) :
    ⁅x, pairedWedge B φ ψ⁆ = pairedWedge B ⁅x, φ⁆ ψ + pairedWedge B φ ⁅x, ψ⁆ := by
  have hval :
      (LieModule.toEnd R L N₃ x).compAlternatingMap (pairedWedge B φ ψ) =
        pairedWedge B ((LieModule.toEnd R L N₁ x).compAlternatingMap φ) ψ +
          pairedWedge B φ ((LieModule.toEnd R L N₂ x).compAlternatingMap ψ) := by
    ext v
    simp only [pairedWedge_def, LinearMap.compAlternatingMap_apply, domDomCongr_apply,
      domCoprod_apply, sum_apply, map_sum, add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using Quotient.inductionOn with | h σ =>
    simp [domCoprod.summand_mk'', smul_apply, hB, smul_add]
  simp only [lie_def, LinearMap.compAlternatingMapₗ_apply, hval,
    LinearMap.alternatingDerivation_pairedWedge, pairedWedge_sub_left, pairedWedge_sub_right]
  abel

end LieModule
/-! ### Non-vacuity and non-commutativity witnesses -/

/-- Non-vacuity witness on `ℤ × ℤ`: the paired wedge `e₁* ∧ e₂*` of coordinate `1`-forms along
integer multiplication is nonzero. -/
theorem exists_pairedWedge_ne_zero :
    ∃ φ ψ : (ℤ × ℤ) [⋀^Fin 1]→ₗ[ℤ] ℤ,
      pairedWedge (LinearMap.mul ℤ ℤ) φ ψ ≠ 0 := by
  let e₁ := ofSubsingleton ℤ (ℤ × ℤ) ℤ (0 : Fin 1) (LinearMap.fst ℤ ℤ ℤ)
  let e₂ := ofSubsingleton ℤ (ℤ × ℤ) ℤ (0 : Fin 1) (LinearMap.snd ℤ ℤ ℤ)
  refine ⟨e₁, e₂, fun h ↦ ?_⟩
  have heval := congr($h ![(1, 0), (0, 1)])
  rw [pairedWedge_one_one_apply, zero_apply] at heval
  simp [e₁, e₂] at heval

/-- Non-commutativity witness on `ℤ × ℤ`: the paired wedge of coordinate `1`-forms satisfies
`e₁* ∧ e₂* ≠ e₂* ∧ e₁*`. -/
theorem exists_pairedWedge_not_comm :
    ∃ φ ψ : (ℤ × ℤ) [⋀^Fin 1]→ₗ[ℤ] ℤ,
      pairedWedge (LinearMap.mul ℤ ℤ) φ ψ ≠ pairedWedge (LinearMap.mul ℤ ℤ) ψ φ := by
  let e₁ := ofSubsingleton ℤ (ℤ × ℤ) ℤ (0 : Fin 1) (LinearMap.fst ℤ ℤ ℤ)
  let e₂ := ofSubsingleton ℤ (ℤ × ℤ) ℤ (0 : Fin 1) (LinearMap.snd ℤ ℤ ℤ)
  refine ⟨e₁, e₂, fun h ↦ ?_⟩
  have heval := congr($h ![(1, 0), (0, 1)])
  rw [pairedWedge_one_one_apply, pairedWedge_one_one_apply] at heval
  simp [e₁, e₂] at heval

end AlternatingMap
