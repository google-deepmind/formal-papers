module

public import PaperLib.Combinatorics.Additive.TensorPartitionRank
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Basic.Complex.BigOperators
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Tensor Bias and Analytic Rank over Finite Fields

Character bias, zero-slice probability, and Gowers–Wolf analytic rank of order-$d$ tensors over
finite fields, together with exact agreement with matrix and partition rank at order $2$,
first-coordinate contraction averaging, coordinate-permutation invariance, and Lovett's inequality
bounding analytic rank by partition rank.

## Main declarations

* `TensorRank.exists_nontrivial_addChar`
* `TensorRank.tensorBiasChar`, `TensorRank.tensorBiasChar_eq_zeroSliceProb`,
  `TensorRank.piTensorBias`, `TensorRank.tensorBiasChar_eq_piTensorBias`,
  `TensorRank.piTensorBias_nonneg`, `TensorRank.piTensorBias_pos`, `TensorRank.piTensorBias_le_one`,
  `TensorRank.piTensorBias_zero`, `TensorRank.piTensorBias_eq_one_iff`,
  `TensorRank.piTensorBias_smul_of_ne_zero`, `TensorRank.piTensorBias_neg`,
  `TensorRank.piTensorBias_perm_pi`, `TensorRank.piTensorBias_perm`,
  `TensorRank.piTensorBias_eq_avg_contractFirst`,
  `TensorRank.piTensorBias_two_eq_inv_pow_matrix_rank_pi`
* `TensorRank.piAnalyticRank`, `TensorRank.piAnalyticRank_nonneg`, `TensorRank.piAnalyticRank_zero`,
  `TensorRank.piTensorBias_eq_rpow_neg_piAnalyticRank`, `TensorRank.piAnalyticRank_eq_zero_iff`,
  `TensorRank.piAnalyticRank_smul_of_ne_zero`, `TensorRank.piAnalyticRank_neg`,
  `TensorRank.piAnalyticRank_perm_pi`, `TensorRank.piAnalyticRank_perm`,
  `TensorRank.piAnalyticRank_two_eq_matrix_rank_pi`, `TensorRank.piAnalyticRank_two_eq_matrix_rank`,
  `TensorRank.piAnalyticRank_two_eq_partitionRank`
* `TensorRank.piTensorBias_add_partitionRankOne_ge`,
  `TensorRank.piAnalyticRank_add_partitionRankOne_le`,
  `TensorRank.piTensorBias_ge_inv_pow_partitionRank`,
  `TensorRank.piAnalyticRank_le_partitionRank`

## References

* W. T. Gowers, Thomas Karam, *Equidistribution of high-rank polynomials with variables
  restricted to subsets of $\mathbb{F}_p$*, arXiv:2209.04932 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function PaperLib PaperLib.Function
open scoped BigOperators Matrix

universe u v w

namespace TensorRank

/-! ### Nontrivial additive characters on finite fields -/

/-- Every finite field admits a nontrivial complex-valued additive character. -/
theorem exists_nontrivial_addChar (F : Type u) [Field F] [Finite F] :
    ∃ χ : AddChar F ℂ, χ ≠ 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  let p : ℕ := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : Algebra (ZMod p) F := ZMod.algebra F p
  refine ⟨(ZMod.stdAddChar (N := p)).compAddMonoidHom
    (Algebra.trace (ZMod p) F).toAddMonoidHom, ?_⟩
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at hb
  refine AddChar.ne_one_iff.mpr ⟨b, fun h ↦ hb ?_⟩
  exact ZMod.injective_stdAddChar (h.trans (ZMod.stdAddChar (N := p)).map_zero_eq_one.symm)

/-! ### Private character-sum, multilinear, and index-splitting helpers -/

private def finConsPiEquiv {d' : ℕ} (α : Fin (d' + 1) → Type*) :
    (α 0 × ∀ i : Fin d', α i.succ) ≃ ∀ i : Fin (d' + 1), α i where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _f := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

private def permPiEquiv {d : ℕ} (σ : Equiv.Perm (Fin d)) (α : Fin d → Type*) :
    (∀ i : Fin d, α i) ≃ (∀ i : Fin d, α (σ i)) where
  toFun x i := x (σ i)
  invFun y j := cast (congrArg α (σ.apply_symm_apply j)) (y (σ.symm j))
  left_inv x := funext fun j ↦ cast_eq_iff_heq.mpr (congr_arg_heq x (σ.apply_symm_apply j))
  right_inv y := funext fun i ↦ by
    dsimp only
    exact cast_eq_iff_heq.mpr (congr_arg_heq y (σ.symm_apply_apply i))

private def splitPiEquiv {d : ℕ} (I : Finset (Fin d)) (α : Fin d → Type*) :
    (∀ i : Fin d, α i) ≃ (∀ i : I, α i.val) × (∀ i : ↥Iᶜ, α i.val) where
  toFun x := (fun i ↦ x i.val, fun i ↦ x i.val)
  invFun p i := if hi : i ∈ I then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv x := funext fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
  right_inv p := Prod.ext
    (funext fun i ↦ by simp [i.property])
    (funext fun i ↦ by simp [Finset.mem_compl.mp i.property])

private lemma splitPiEquiv_symm_update_left {d : ℕ} (I : Finset (Fin d)) (α : Fin d → Type*)
    (p : ∀ i : I, α i.val) (q : ∀ i : ↥Iᶜ, α i.val) (i₀ : I) (u : α i₀.val) :
    (splitPiEquiv I α).symm (Function.update p i₀ u, q) =
      Function.update ((splitPiEquiv I α).symm (p, q)) i₀.val u := by
  funext i
  by_cases hi : i = i₀.val
  · subst hi; simp [splitPiEquiv, i₀.property]
  · by_cases hm : i ∈ I
    · have hne : (⟨i, hm⟩ : I) ≠ i₀ := fun h ↦ hi (congrArg Subtype.val h)
      simp [splitPiEquiv, hm, hi, hne]
    · simp [splitPiEquiv, hm, hi]

private lemma splitPiEquiv_symm_update_right {d : ℕ} (I : Finset (Fin d)) (α : Fin d → Type*)
    (p : ∀ i : I, α i.val) (q : ∀ i : ↥Iᶜ, α i.val) (j₀ : ↥Iᶜ) (u : α j₀.val) :
    (splitPiEquiv I α).symm (p, Function.update q j₀ u) =
      Function.update ((splitPiEquiv I α).symm (p, q)) j₀.val u := by
  funext i
  by_cases hi : i = j₀.val
  · subst hi; simp [splitPiEquiv, Finset.mem_compl.mp j₀.property]
  · by_cases hm : i ∈ I
    · simp [splitPiEquiv, hm, hi]
    · have hne : (⟨i, Finset.mem_compl.mpr hm⟩ : ↥Iᶜ) ≠ j₀ :=
        fun h ↦ hi (congrArg Subtype.val h)
      simp [splitPiEquiv, hm, hi, hne]

private lemma finCons_eq_update {d' : ℕ} {α : Fin (d' + 1) → Type*} [Zero (α 0)]
    (u : α 0) (x : ∀ i : Fin d', α i.succ) :
    Fin.cons (α := α) u x = Function.update (Fin.cons (α := α) 0 x) 0 u := by
  funext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma sum_addChar_linearMap_of_ne_zero {F : Type u} [Field F]
    {V : Type w} [AddCommGroup V] [Module F V] [Fintype V]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {ℓ : V →ₗ[F] F} (hℓ : ℓ ≠ 0) :
    ∑ u : V, χ (ℓ u) = 0 := by
  have hne : ∃ v : V, ℓ v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hℓ (LinearMap.ext hall)
  obtain ⟨v, hv⟩ := hne
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.mp hχ
  let ψ : AddChar V ℂ := χ.compAddMonoidHom ℓ.toAddMonoidHom
  have hψ : ψ ≠ 1 := AddChar.ne_one_iff.mpr ⟨(c * (ℓ v)⁻¹) • v, by
    change χ (ℓ ((c * (ℓ v)⁻¹) • v)) ≠ 1
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]
    exact hc⟩
  exact AddChar.sum_eq_zero_of_ne_one hψ

private lemma re_sum_addChar_nonneg_of_linear_at {F : Type u} [Field F] [Fintype F]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {Y : κ → Type v} [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] {χ : AddChar F ℂ} (hχ : χ ≠ 1) (i₀ : κ)
    (g : (∀ i : κ, Y i → F) → F)
    (hadd : ∀ z u₁ u₂, g (Function.update z i₀ (u₁ + u₂)) =
      g (Function.update z i₀ u₁) + g (Function.update z i₀ u₂))
    (hsmul : ∀ z (c : F) u, g (Function.update z i₀ (c • u)) =
      c * g (Function.update z i₀ u)) :
    0 ≤ (∑ z : ∀ i : κ, Y i → F, χ (g z)).re := by
  classical
  let e := Equiv.piSplitAt i₀ (fun i : κ ↦ Y i → F)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right, Complex.re_sum]
  refine Finset.sum_nonneg fun zrest _ ↦ ?_
  let base : ∀ i : κ, Y i → F := e.symm (0, zrest)
  have hupd (u : Y i₀ → F) : e.symm (u, zrest) = Function.update base i₀ u := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [e, base]
    · simp [e, base, hi]
  let ℓ : (Y i₀ → F) →ₗ[F] F :=
    { toFun := fun u ↦ g (e.symm (u, zrest))
      map_add' := fun u₁ u₂ ↦ by simp only [hupd, hadd]
      map_smul' := fun c u ↦ by simp only [hupd, hsmul, RingHom.id_apply, smul_eq_mul] }
  change 0 ≤ (∑ u : Y i₀ → F, χ (ℓ u)).re
  by_cases hℓ : ℓ = 0
  · simp only [hℓ, LinearMap.zero_apply, AddChar.map_zero_eq_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Complex.natCast_re, Nat.cast_nonneg]
  · rw [sum_addChar_linearMap_of_ne_zero hχ hℓ]; simp

private def piMultilinearForm {κ : Type*} [Fintype κ] [DecidableEq κ] {F : Type u} [CommSemiring F]
    {Y : κ → Type v} [∀ i, Fintype (Y i)] (a : (∀ i : κ, Y i) → F) :
    MultilinearMap (RingHom.id F) (fun i : κ ↦ Y i → F) F where
  toFun x := ∑ idx : ∀ i : κ, Y i, a idx * ∏ i : κ, x i (idx i)
  map_update_add' m i x y := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun idx _ ↦ congrArg (a idx * ·) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, Function.update_self, Function.update_self, Pi.add_apply, add_mul]
    have hcongr (v : Y i → F) :
        ∏ j ∈ Finset.univ.erase i, Function.update m i v j (idx j) =
          ∏ j ∈ Finset.univ.erase i, m j (idx j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [hcongr]
  map_update_smul' m i c x := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, Function.update_self, Pi.smul_apply, smul_eq_mul]
    have hcongr (v : Y i → F) :
        ∏ j ∈ Finset.univ.erase i, Function.update m i v j (idx j) =
          ∏ j ∈ Finset.univ.erase i, m j (idx j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hcongr, hcongr]; ring

private lemma toMultilinearMap_perm_eq {d : ℕ} {F : Type u} [CommSemiring F]
    {X : Fin d → Type v} [∀ i, Fintype (X i)] (σ : Equiv.Perm (Fin d))
    (T : (∀ i : Fin d, X (σ i)) → F) (x : ∀ i : Fin d, X i → F) :
    toMultilinearMap (fun idx : ∀ i : Fin d, X i ↦ T (fun i ↦ idx (σ i))) x =
      toMultilinearMap T (permPiEquiv σ (fun i ↦ X i → F) x) := by
  rw [toMultilinearMap_apply, toMultilinearMap_apply]
  rw [← Equiv.sum_comp (permPiEquiv σ X).symm]
  refine Finset.sum_congr rfl fun idx' _ ↦ ?_
  have h1 : (fun i ↦ (permPiEquiv σ X).symm idx' (σ i)) = idx' :=
    (permPiEquiv σ X).apply_symm_apply idx'
  rw [h1]
  congr 1
  rw [← Equiv.prod_comp σ]
  exact Finset.prod_congr rfl fun i _ ↦ by
    change x (σ i) ((permPiEquiv σ X).symm idx' (σ i)) = x (σ i) (idx' i)
    rw [congrFun h1 i]

/-! ### Character bias and character-independent zero-slice bias -/

section TensorBias
variable {d : ℕ} {F : Type u} [Field F] [Fintype F] {X : Fin d → Type v} [∀ i, Fintype (X i)]

/-- Character bias of an order-`d` tensor `T` over a finite field `F` with respect to an additive
character `χ : AddChar F ℂ`, defined as the uniform average of `χ (toMultilinearMap T x)`. -/
noncomputable def tensorBiasChar (χ : AddChar F ℂ) (T : (∀ i, X i) → F) : ℂ :=
  let _ : ∀ i, DecidableEq (X i) := fun _ ↦ Classical.decEq _
  (Fintype.card (∀ i : Fin d, X i → F) : ℂ)⁻¹ *
    ∑ x : (∀ i : Fin d, X i → F), χ (toMultilinearMap T x)

/-- Formula unfolding `tensorBiasChar`. -/
theorem tensorBiasChar_def [∀ i, DecidableEq (X i)] (χ : AddChar F ℂ) (T : (∀ i, X i) → F) :
    tensorBiasChar χ T =
      (Fintype.card (∀ i : Fin d, X i → F) : ℂ)⁻¹ *
        ∑ x : (∀ i : Fin d, X i → F), χ (toMultilinearMap T x) := by
  unfold tensorBiasChar; convert rfl

@[simp] theorem tensorBiasChar_zero (χ : AddChar F ℂ) :
    tensorBiasChar χ (0 : (∀ i : Fin d, X i) → F) = 1 := by
  classical
  rw [tensorBiasChar_def]
  have hcard : (Fintype.card (∀ i : Fin d, X i → F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [toMultilinearMap_zero, zero_apply, AddChar.map_zero_eq_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hcard

/-- Zero-slice probability formula for the character bias: for any nontrivial additive character
`χ ≠ 1` on a finite field `F` and any tensor `T` of order `d' + 1`, `tensorBiasChar χ T` equals the
real fraction of `d'`-tuples `x` whose first-coordinate linear functional vanishes identically. -/
theorem tensorBiasChar_eq_zeroSliceProb {d' : ℕ} {X : Fin (d' + 1) → Type v}
    [∀ i, Fintype (X i)] {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (T : (∀ i : Fin (d' + 1), X i) → F) :
    tensorBiasChar χ T =
      (((Nat.card { x : ∀ i : Fin d', X i.succ → F //
        ∀ u : X 0 → F, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0 } : ℝ) /
        (Nat.card (∀ i : Fin d', X i.succ → F) : ℝ)) : ℂ) := by
  classical
  rw [tensorBiasChar_def]
  let e := finConsPiEquiv (fun i : Fin (d' + 1) ↦ X i → F)
  have hcard : Fintype.card (∀ i : Fin (d' + 1), X i → F) =
      Fintype.card (X 0 → F) * Fintype.card (∀ i : Fin d', X i.succ → F) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e.symm
  rw [hcard, ← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  have hinner (x : ∀ i : Fin d', X i.succ → F) :
      ∑ u : X 0 → F, χ (toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x)) =
        if ∀ u : X 0 → F, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0 then
          (Fintype.card (X 0 → F) : ℂ)
        else 0 := by
    let ℓ : (X 0 → F) →ₗ[F] F :=
      { toFun := fun u ↦ toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x)
        map_add' := fun u₁ u₂ ↦ by
          rw [finCons_eq_update (α := fun i ↦ X i → F) u₁ x,
            finCons_eq_update (α := fun i ↦ X i → F) u₂ x,
            finCons_eq_update (α := fun i ↦ X i → F) (u₁ + u₂) x,
            MultilinearMap.map_update_add]
        map_smul' := fun c u ↦ by
          rw [finCons_eq_update (α := fun i ↦ X i → F) u x,
            finCons_eq_update (α := fun i ↦ X i → F) (c • u) x,
            MultilinearMap.map_update_smul, RingHom.id_apply] }
    have hiff : ℓ = 0 ↔
        ∀ u : X 0 → F, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0 :=
      LinearMap.ext_iff
    change ∑ u : X 0 → F, χ (ℓ u) = _
    by_cases hx : ∀ u : X 0 → F, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0
    · have hℓ0 : ℓ = 0 := hiff.mpr hx
      simp [hx, hℓ0]
    · have hℓ0 : ℓ ≠ 0 := fun h ↦ hx (hiff.mp h)
      rw [sum_addChar_linearMap_of_ne_zero hχ hℓ0, ite_eq_right hx]
  simp_rw [e, finConsPiEquiv, Equiv.coe_fn_mk, hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype]
  simp_rw [Nat.card_eq_fintype_card]
  have hc0 : (Fintype.card (X 0 → F) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrest0 : (Fintype.card (∀ i : Fin d', X i.succ → F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp

end TensorBias

/-- Real character-independent bias of an order-`d` tensor `T` over a finite field `F`: for
`d = d' + 1`, the fraction of `d'`-tuples `x` on which the remaining first-coordinate linear
functional vanishes identically; for `d = 0`, `1` if `T = 0` and `0` otherwise. -/
noncomputable def piTensorBias {d : ℕ} {F : Type u} [Field F]
    {X : Fin d → Type v} [instX : ∀ i, Fintype (X i)] (T : (∀ i, X i) → F) : ℝ :=
  match d, X, instX, T with
  | 0, _, _, T =>
    let _ := Classical.decEq F
    if T isEmptyElim = 0 then 1 else 0
  | d' + 1, X, _, T =>
    (Nat.card { x : ∀ i : Fin d', X i.succ → F //
      ∀ u : X 0 → F, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0 } : ℝ) /
      (Nat.card (∀ i : Fin d', X i.succ → F) : ℝ)

section TensorBias2

section FieldOnly
variable {d : ℕ} {F : Type u} [Field F] {X : Fin d → Type v} [∀ i, Fintype (X i)]

/-- Unfolding formula for `piTensorBias` at order `0`. -/
theorem piTensorBias_zero_order {X : Fin 0 → Type v} [∀ i, Fintype (X i)] [DecidableEq F]
    (T : (∀ i : Fin 0, X i) → F) :
    piTensorBias T = if T isEmptyElim = 0 then 1 else 0 := by
  unfold piTensorBias; dsimp only; by_cases h : T isEmptyElim = 0 <;> simp [h]

/-- Unfolding formula for `piTensorBias` at successor order `d' + 1`. -/
theorem piTensorBias_succ {d' : ℕ} {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → F) :
    piTensorBias T =
      (Nat.card { x : ∀ i : Fin d', X i.succ → F //
        ∀ u : X 0 → F, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0 } : ℝ) /
        (Nat.card (∀ i : Fin d', X i.succ → F) : ℝ) := by
  unfold piTensorBias; rfl

/-- Tensor bias is always nonnegative. -/
theorem piTensorBias_nonneg (T : (∀ i : Fin d, X i) → F) : 0 ≤ piTensorBias T := by
  cases d with
  | zero =>
    classical
    rw [piTensorBias_zero_order]; split_ifs <;> norm_num
  | succ d' =>
    rw [piTensorBias_succ]; positivity

/-- Scaling a tensor by a nonzero field element preserves its bias. -/
theorem piTensorBias_smul_of_ne_zero {c : F} (hc : c ≠ 0) (T : (∀ i : Fin d, X i) → F) :
    piTensorBias (c • T) = piTensorBias T := by
  cases d with
  | zero =>
    classical
    rw [piTensorBias_zero_order, piTensorBias_zero_order]
    simp [Pi.smul_apply, smul_eq_mul, hc]
  | succ d' =>
    rw [piTensorBias_succ, piTensorBias_succ]
    refine congrArg (fun k : ℕ ↦ (k : ℝ) / _) (Nat.card_congr ?_)
    exact
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, fun u ↦ by
          have hu := hx u
          rw [toMultilinearMap_smul] at hu
          change c * toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0 at hu
          exact (mul_eq_zero.mp hu).resolve_left hc⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, fun u ↦ by
          rw [toMultilinearMap_smul]
          change c * toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0
          rw [hx u, mul_zero]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

@[simp] theorem piTensorBias_neg (T : (∀ i : Fin d, X i) → F) :
    piTensorBias (-T) = piTensorBias T := by
  rw [show -T = (-1 : F) • T by ext idx; simp]
  exact piTensorBias_smul_of_ne_zero (neg_ne_zero.mpr one_ne_zero) T

end FieldOnly

section FiniteFieldOnly
variable {d : ℕ} {F : Type u} [Field F] [Finite F] {X : Fin d → Type v} [∀ i, Fintype (X i)]

/-- For every tensor of order `d ≥ 2`, the bias is strictly positive because every tuple with
second coordinate zero produces a vanishing first-coordinate slice. -/
theorem piTensorBias_pos (hd : 2 ≤ d) (T : (∀ i : Fin d, X i) → F) : 0 < piTensorBias T := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨d'', rfl⟩ := Nat.exists_eq_add_of_le' hd
  classical
  rw [piTensorBias_succ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
  rw [Nat.cast_pos, Fintype.card_pos_iff]
  exact ⟨⟨0, fun u ↦ (toMultilinearMap T).map_coord_zero (1 : Fin (d'' + 2)) rfl⟩⟩

/-- Tensor bias is always at most `1`. -/
theorem piTensorBias_le_one (T : (∀ i : Fin d, X i) → F) : piTensorBias T ≤ 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  cases d with
  | zero =>
    classical
    rw [piTensorBias_zero_order]; split_ifs <;> norm_num
  | succ d' =>
    classical
    rw [piTensorBias_succ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_
    exact_mod_cast Fintype.card_subtype_le _

@[simp] theorem piTensorBias_zero : piTensorBias (0 : (∀ i : Fin d, X i) → F) = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  cases d with
  | zero =>
    classical
    rw [piTensorBias_zero_order]; simp
  | succ d' =>
    classical
    rw [piTensorBias_succ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [toMultilinearMap_zero, zero_apply, implies_true, Finset.filter_true,
      Finset.card_univ]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- A tensor has bias `1` if and only if it is the zero tensor. -/
theorem piTensorBias_eq_one_iff (T : (∀ i : Fin d, X i) → F) : piTensorBias T = 1 ↔ T = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact piTensorBias_zero⟩
  cases d with
  | zero =>
    classical
    rw [piTensorBias_zero_order] at h
    have h0 : T isEmptyElim = 0 := by
      by_contra hne; rw [ite_eq_right hne] at h; exact zero_ne_one h
    funext idx
    have hidx : idx = isEmptyElim := funext fun i ↦ Fin.elim0 i
    rw [hidx, h0]; rfl
  | succ d' =>
    classical
    rw [piTensorBias_succ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at h
    have hpos : (0 : ℝ) < Fintype.card (∀ i : Fin d', X i.succ → F) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcard :
        (Finset.univ.filter (fun x : ∀ i : Fin d', X i.succ → F ↦
          ∀ u : X 0 → F, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0)).card =
          Fintype.card (∀ i : Fin d', X i.succ → F) := by
      exact_mod_cast (div_eq_one_iff_eq hpos.ne').mp h
    have hfilt := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
    have hm : toMultilinearMap T = 0 := by
      ext z
      have hmem : (fun i : Fin d' ↦ z i.succ) ∈ Finset.univ.filter
          (fun x : ∀ i : Fin d', X i.succ → F ↦
            ∀ u : X 0 → F, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0) := by
        rw [hfilt]; exact Finset.mem_univ _
      have hz : Fin.cons (α := fun i ↦ X i → F) (z 0) (fun i ↦ z i.succ) = z :=
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      change (toMultilinearMap T) z = 0
      simpa only [hz] using (Finset.mem_filter.mp hmem).2 (z 0)
    exact toMultilinearMap_injective (hm.trans toMultilinearMap_zero.symm)

/-- Permuting the coordinates of a dependent tensor preserves its bias. -/
theorem piTensorBias_perm_pi (σ : Equiv.Perm (Fin d)) (T : (∀ i : Fin d, X (σ i)) → F) :
    piTensorBias (fun x : ∀ i : Fin d, X i ↦ T (fun i ↦ x (σ i))) = piTensorBias T := by
  let _ : Fintype F := Fintype.ofFinite F
  cases d with
  | zero =>
    classical
    rw [piTensorBias_zero_order, piTensorBias_zero_order]
    have harg2 : (fun i : Fin 0 ↦ (Fin.elim0 (σ i) : X (σ i))) =
        (isEmptyElim : ∀ i : Fin 0, X (σ i)) := funext fun i ↦ Fin.elim0 i
    change (if T (fun i ↦ Fin.elim0 (σ i)) = 0 then (1 : ℝ) else 0) =
      if T isEmptyElim = 0 then 1 else 0
    rw [harg2]
  | succ d' =>
    classical
    obtain ⟨χ, hχ⟩ := exists_nontrivial_addChar F
    apply Complex.ofReal_injective
    have hb1 : tensorBiasChar χ (fun x : ∀ i : Fin (d' + 1), X i ↦ T (fun i ↦ x (σ i))) =
        (piTensorBias (fun x : ∀ i : Fin (d' + 1), X i ↦ T (fun i ↦ x (σ i))) : ℂ) := by
      rw [tensorBiasChar_eq_zeroSliceProb hχ, piTensorBias_succ, Complex.ofReal_div]
    have hb2 : tensorBiasChar χ T = (piTensorBias T : ℂ) := by
      rw [tensorBiasChar_eq_zeroSliceProb hχ, piTensorBias_succ, Complex.ofReal_div]
    rw [← hb1, ← hb2, tensorBiasChar_def, tensorBiasChar_def]
    let e := permPiEquiv σ (fun i : Fin (d' + 1) ↦ X i → F)
    rw [Fintype.card_congr e]
    congr 1
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun x _ ↦ congrArg χ (toMultilinearMap_perm_eq σ T x)

/-- Permuting the coordinates of a tensor `T : (Fin d → α) → F` preserves its bias. -/
theorem piTensorBias_perm {α : Type v} [Fintype α] (σ : Equiv.Perm (Fin d))
    (T : (Fin d → α) → F) : piTensorBias (fun x ↦ T (x ∘ σ)) = piTensorBias T :=
  piTensorBias_perm_pi (X := fun _ ↦ α) σ T

end FiniteFieldOnly

variable {d : ℕ} {F : Type u} [Field F] [Fintype F] {X : Fin d → Type v} [∀ i, Fintype (X i)]

/-- For every order `d ≥ 1` and every nontrivial additive character `χ ≠ 1`, `tensorBiasChar χ T`
equals the real bias `piTensorBias T` cast to `ℂ`. -/
theorem tensorBiasChar_eq_piTensorBias (hd : 1 ≤ d) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (T : (∀ i : Fin d, X i) → F) :
    tensorBiasChar χ T = (piTensorBias T : ℂ) := by
  cases d with
  | zero => omega
  | succ d' => rw [tensorBiasChar_eq_zeroSliceProb hχ T, piTensorBias_succ T, Complex.ofReal_div]

/-- For tensors of order `d' + 2`, the bias equals the average of the biases of all first-coordinate
contractions `contractFirst T u`. -/
theorem piTensorBias_eq_avg_contractFirst {d' : ℕ} {X : Fin (d' + 2) → Type v}
    [∀ i, Fintype (X i)] [DecidableEq (X 0)] (T : (∀ i : Fin (d' + 2), X i) → F) :
    piTensorBias T =
      (Fintype.card (X 0 → F) : ℝ)⁻¹ * ∑ u : X 0 → F, piTensorBias (contractFirst T u) := by
  classical
  obtain ⟨χ, hχ⟩ := exists_nontrivial_addChar F
  apply Complex.ofReal_injective
  rw [← tensorBiasChar_eq_piTensorBias (Nat.succ_pos _) hχ, tensorBiasChar_def]
  push_cast
  simp_rw [← tensorBiasChar_eq_piTensorBias (Nat.succ_pos d') hχ, tensorBiasChar_def]
  let e := finConsPiEquiv (fun i : Fin (d' + 2) ↦ X i → F)
  have hcard : Fintype.card (∀ i : Fin (d' + 2), X i → F) =
      Fintype.card (X 0 → F) * Fintype.card (∀ i : Fin (d' + 1), X i.succ → F) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e.symm
  rw [hcard, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  push_cast
  rw [mul_inv, mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcreq : Fintype.card (∀ i : Fin (d' + 1), X i.succ → F) =
      Fintype.card (∀ i : Fin d'.succ, X i.succ → F) :=
    Fintype.card_congr (Equiv.refl _)
  rw [hcreq]
  exact Finset.sum_congr rfl fun x _ ↦
    congrArg (_ * χ ·) (toMultilinearMap_contractFirst T u x).symm

/-- At order `d = 2`, the bias of `T` equals `|F| ^ (-rank M_T)` for the associated matrix `M_T`. -/
theorem piTensorBias_two_eq_inv_pow_matrix_rank_pi {X : Fin 2 → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin 2, X i) → F) :
    piTensorBias T =
      ((Fintype.card F : ℝ) ^
        (Matrix.of fun (i : X 0) (j : X 1) ↦ T (Fin.cons i (Fin.cons j finZeroElim))).rank)⁻¹ := by
  classical
  set M : Matrix (X 0) (X 1) F := Matrix.of fun i j ↦ T (Fin.cons i (Fin.cons j finZeroElim))
  have hml (u : X 0 → F) (v : X 1 → F) :
      toMultilinearMap T
          (Fin.cons (α := fun i : Fin 2 ↦ X i → F) u (Fin.cons v finZeroElim)) =
        dotProduct u (M.mulVec v) := by
    rw [toMultilinearMap_apply]
    let e2 : (X 0 × X 1) ≃ (∀ i : Fin 2, X i) :=
      { toFun := fun p ↦ Fin.cons p.1 (Fin.cons p.2 finZeroElim)
        invFun := fun idx ↦ (idx 0, idx 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun idx ↦ funext fun i ↦ by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change T (Fin.cons i (Fin.cons j finZeroElim)) *
        (∏ k : Fin 2, Fin.cons (α := fun i : Fin 2 ↦ X i → F) u
          (Fin.cons v finZeroElim) k (Fin.cons i (Fin.cons j finZeroElim) k)) =
      u i * (M i j * v j)
    rw [Fin.prod_univ_two]
    simp only [Fin.cons_zero, Fin.cons_one, M, Matrix.of_apply]
    ring
  have hker (v : X 1 → F) :
      (∀ u : X 0 → F,
        toMultilinearMap T
          (Fin.cons (α := fun i : Fin 2 ↦ X i → F) u (Fin.cons v finZeroElim)) = 0) ↔
        v ∈ LinearMap.ker M.mulVecLin := by
    simp_rw [hml, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h u ↦ by simp [h]⟩
    simpa [dotProduct, Pi.single_apply] using h (Pi.single i 1)
  let e1 : (X 1 → F) ≃ (∀ i : Fin 1, X i.succ → F) :=
    { toFun := fun v ↦ Fin.cons v finZeroElim
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl }
  have hfilt_card :
      Nat.card { x : ∀ i : Fin 1, X i.succ → F //
        ∀ u : X 0 → F, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) u x) = 0 } =
        Fintype.card (LinearMap.ker M.mulVecLin) := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.val 0, (hker (x.val 0)).mp (by
          have heq : Fin.cons (α := fun i : Fin 1 ↦ X i.succ → F) (x.val 0) finZeroElim = x.val :=
            funext fun i ↦ by fin_cases i; rfl
          simpa only [heq] using x.property)⟩
        invFun := fun v ↦ ⟨Fin.cons v.val finZeroElim, (hker v.val).mpr v.property⟩
        left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
        right_inv := fun _ ↦ rfl }
  rw [piTensorBias_succ, hfilt_card, Nat.card_eq_fintype_card, Fintype.card_congr e1.symm]
  have hker_card : Fintype.card (LinearMap.ker M.mulVecLin) =
      Fintype.card F ^ Module.finrank F (LinearMap.ker M.mulVecLin) :=
    Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker M.mulVecLin)
  have hdom_card : Fintype.card (X 1 → F) =
      Fintype.card F ^ Module.finrank F (X 1 → F) :=
    Module.card_eq_pow_finrank (K := F) (V := X 1 → F)
  have hrk : M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) =
      Module.finrank F (X 1 → F) := by
    rw [← Matrix.finrank_range_mulVecLin M]
    exact LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker_card, hdom_card, ← hrk, pow_add]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp

end TensorBias2

/-! ### Gowers–Wolf analytic rank -/

section AnalyticRank
variable {d : ℕ} {F : Type u} [Field F] [Fintype F] {X : Fin d → Type v} [∀ i, Fintype (X i)]

/-- Gowers–Wolf *analytic rank* of an order-`d` tensor `T` over a finite field `F`, defined as
`-log_{|F|} (piTensorBias T)`. -/
noncomputable def piAnalyticRank (T : (∀ i : Fin d, X i) → F) : ℝ :=
  -Real.logb (Fintype.card F) (piTensorBias T)

/-- Definitional unfolding of `piAnalyticRank`. -/
theorem piAnalyticRank_def (T : (∀ i : Fin d, X i) → F) :
    piAnalyticRank T = -Real.logb (Fintype.card F) (piTensorBias T) := by
  unfold piAnalyticRank; rfl

/-- Analytic rank is always nonnegative. -/
theorem piAnalyticRank_nonneg (T : (∀ i : Fin d, X i) → F) : 0 ≤ piAnalyticRank T := by
  rw [piAnalyticRank_def, Left.nonneg_neg_iff]
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  exact (Real.logb_nonpos_iff' hq (piTensorBias_nonneg T)).mpr (piTensorBias_le_one T)

@[simp] theorem piAnalyticRank_zero : piAnalyticRank (0 : (∀ i : Fin d, X i) → F) = 0 := by
  rw [piAnalyticRank_def, piTensorBias_zero, Real.logb_one, neg_zero]

/-- For every tensor of order `d ≥ 2`, `piTensorBias T = |F| ^ (-piAnalyticRank T)`. -/
theorem piTensorBias_eq_rpow_neg_piAnalyticRank (hd : 2 ≤ d) (T : (∀ i : Fin d, X i) → F) :
    piTensorBias T = (Fintype.card F : ℝ) ^ (-piAnalyticRank T) := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [piAnalyticRank_def, neg_neg]
  exact (Real.rpow_logb (zero_lt_one.trans hq) hq.ne' (piTensorBias_pos hd T)).symm

/-- For tensors of order `d ≥ 2`, the analytic rank vanishes if and only if the tensor is zero. -/
theorem piAnalyticRank_eq_zero_iff (hd : 2 ≤ d) (T : (∀ i : Fin d, X i) → F) :
    piAnalyticRank T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact piAnalyticRank_zero⟩
  have hbias := piTensorBias_eq_rpow_neg_piAnalyticRank hd T
  rw [h, neg_zero, Real.rpow_zero] at hbias
  exact (piTensorBias_eq_one_iff T).mp hbias

/-- Scaling a tensor by a nonzero field element preserves its analytic rank. -/
theorem piAnalyticRank_smul_of_ne_zero {c : F} (hc : c ≠ 0) (T : (∀ i : Fin d, X i) → F) :
    piAnalyticRank (c • T) = piAnalyticRank T := by
  rw [piAnalyticRank_def, piAnalyticRank_def, piTensorBias_smul_of_ne_zero hc]

@[simp] theorem piAnalyticRank_neg (T : (∀ i : Fin d, X i) → F) :
    piAnalyticRank (-T) = piAnalyticRank T := by
  rw [piAnalyticRank_def, piAnalyticRank_def, piTensorBias_neg]

/-- Permuting the coordinates of a dependent tensor preserves its analytic rank. -/
theorem piAnalyticRank_perm_pi (σ : Equiv.Perm (Fin d)) (T : (∀ i : Fin d, X (σ i)) → F) :
    piAnalyticRank (fun x : ∀ i : Fin d, X i ↦ T (fun i ↦ x (σ i))) = piAnalyticRank T := by
  rw [piAnalyticRank_def, piAnalyticRank_def, piTensorBias_perm_pi]

/-- Permuting the coordinates of a tensor `T : (Fin d → α) → F` preserves its analytic rank. -/
theorem piAnalyticRank_perm {α : Type v} [Fintype α] (σ : Equiv.Perm (Fin d))
    (T : (Fin d → α) → F) : piAnalyticRank (fun x ↦ T (x ∘ σ)) = piAnalyticRank T :=
  piAnalyticRank_perm_pi (X := fun _ ↦ α) σ T

/-- At order `d = 2`, analytic rank equals matrix rank over any finite field (dependent domains). -/
theorem piAnalyticRank_two_eq_matrix_rank_pi {X : Fin 2 → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin 2, X i) → F) :
    piAnalyticRank T =
      ((Matrix.of fun (i : X 0) (j : X 1) ↦ T (Fin.cons i (Fin.cons j finZeroElim))).rank : ℝ) := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [piAnalyticRank_def, piTensorBias_two_eq_inv_pow_matrix_rank_pi, Real.logb_inv, neg_neg,
    Real.logb_pow, Real.logb_self_eq_one hq, mul_one]

/-- Order-`2` analytic rank on `(Fin 2 → α) → F` equals `Matrix.rank (fun i j ↦ T ![i, j])`. -/
theorem piAnalyticRank_two_eq_matrix_rank {α : Type v} [Fintype α] (T : (Fin 2 → α) → F) :
    piAnalyticRank T = (Matrix.rank (fun i j ↦ T ![i, j]) : ℝ) :=
  piAnalyticRank_two_eq_matrix_rank_pi T

/-- At order `d = 2`, analytic rank coincides with partition rank over any finite field. -/
theorem piAnalyticRank_two_eq_partitionRank {X : Fin 2 → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin 2, X i) → F) : piAnalyticRank T = (partitionRank T : ℝ) := by
  rw [piAnalyticRank_two_eq_matrix_rank_pi, partitionRank_two_eq_matrix_rank_pi]

end AnalyticRank

/-! ### Lovett's inequality: analytic rank is bounded by partition rank -/

section LovettInequality
variable {d : ℕ} {F : Type u} [Field F] [Fintype F] {X : Fin d → Type v} [∀ i, Fintype (X i)]

omit [Fintype F] [∀ i, Fintype (X i)] in
private lemma two_le_of_isPartitionRankOne {S : (∀ i : Fin d, X i) → F}
    (hS : IsPartitionRankOne S) : 2 ≤ d := by
  obtain ⟨I, ⟨i, hi⟩, hproper, _, _, _⟩ := isPartitionRankOne_fin_iff.mp hS
  have hex : ∃ j : Fin d, j ∉ I := by
    by_contra hall
    push Not at hall
    exact hproper (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨j, hj⟩ := hex
  have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
  have hi' := i.isLt
  have hj' := j.isLt
  omega

/-- **Lovett (2019), Lemma 2.1 / Kazhdan–Ziegler (2018), Lemma 2.2**: adding a partition-rank-one
tensor `S` multiplies the bias by at least `|F|⁻¹`. -/
theorem piTensorBias_add_partitionRankOne_ge {S : (∀ i : Fin d, X i) → F}
    (hS : IsPartitionRankOne S) (T : (∀ i : Fin d, X i) → F) :
    (Fintype.card F : ℝ)⁻¹ * piTensorBias T ≤ piTensorBias (T + S) := by
  classical
  have hd : 2 ≤ d := two_le_of_isPartitionRankOne hS
  obtain ⟨I, ⟨i₀, hi₀⟩, hproper, a, b, hS_eq⟩ := isPartitionRankOne_fin_iff.mp hS
  have hJc : Iᶜ.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
    exact hproper hempty
  obtain ⟨j₀, hj₀⟩ := hJc
  obtain ⟨χ, hχ⟩ := exists_nontrivial_addChar F
  let A := piMultilinearForm (Y := fun i : I ↦ X i.val) a
  let B := piMultilinearForm (Y := fun i : ↥Iᶜ ↦ X i.val) b
  let eV := splitPiEquiv I (fun i : Fin d ↦ X i → F)
  let eIdx := splitPiEquiv I X
  let f : (∀ i : I, X i.val → F) → (∀ i : ↥Iᶜ, X i.val → F) → F :=
    fun xI xJ ↦ toMultilinearMap T (eV.symm (xI, xJ))
  have hS_ml (xI : ∀ i : I, X i.val → F) (xJ : ∀ i : ↥Iᶜ, X i.val → F) :
      toMultilinearMap S (eV.symm (xI, xJ)) = A xI * B xJ := by
    rw [toMultilinearMap_apply, ← Equiv.sum_comp eIdx.symm, Fintype.sum_prod_type]
    change ∑ idxI, ∑ idxJ, S (eIdx.symm (idxI, idxJ)) *
        ∏ i : Fin d, eV.symm (xI, xJ) i (eIdx.symm (idxI, idxJ) i) =
      (∑ idxI, a idxI * ∏ i : I, xI i (idxI i)) *
        (∑ idxJ, b idxJ * ∏ i : ↥Iᶜ, xJ i (idxJ i))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun idxI _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idxJ _ ↦ ?_
    rw [hS_eq, ← Finset.prod_mul_prod_compl I]
    have hidxI : (fun i : I ↦ eIdx.symm (idxI, idxJ) i.val) = idxI :=
      funext fun i ↦ by simp [eIdx, splitPiEquiv, i.property]
    have hidxJ : (fun i : ↥Iᶜ ↦ eIdx.symm (idxI, idxJ) i.val) = idxJ :=
      funext fun i ↦ by simp [eIdx, splitPiEquiv, Finset.mem_compl.mp i.property]
    rw [hidxI, hidxJ, ← Finset.prod_coe_sort I, ← Finset.prod_coe_sort Iᶜ]
    have hprodI : ∏ i : I, eV.symm (xI, xJ) i.val (eIdx.symm (idxI, idxJ) i.val) =
        ∏ i : I, xI i (idxI i) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [eV, eIdx, splitPiEquiv, i.property]
    have hprodJ : ∏ i : ↥Iᶜ, eV.symm (xI, xJ) i.val (eIdx.symm (idxI, idxJ) i.val) =
        ∏ i : ↥Iᶜ, xJ i (idxJ i) :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp [eV, eIdx, splitPiEquiv, Finset.mem_compl.mp i.property]
    rw [hprodI, hprodJ]; ring
  have hTS_sum :
      (Fintype.card (∀ i : Fin d, X i → F) : ℝ) * piTensorBias (T + S) =
        ∑ xI : ∀ i : I, X i.val → F, (∑ xJ : ∀ i : ↥Iᶜ, X i.val → F,
          χ (f xI xJ + A xI * B xJ)).re := by
    have hb := tensorBiasChar_eq_piTensorBias (by omega : 1 ≤ d) hχ (T + S)
    rw [tensorBiasChar_def] at hb
    have hcard : (Fintype.card (∀ i : Fin d, X i → F) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmul : (Fintype.card (∀ i : Fin d, X i → F) : ℂ) * (piTensorBias (T + S) : ℂ) =
        ∑ x : ∀ i : Fin d, X i → F, χ (toMultilinearMap (T + S) x) := by
      rw [← hb, mul_inv_cancel_left₀ hcard]
    have hre := congrArg Complex.re hmul
    rw [show ((Fintype.card (∀ i : Fin d, X i → F) : ℂ) * (piTensorBias (T + S) : ℂ)).re =
        (Fintype.card (∀ i : Fin d, X i → F) : ℝ) * piTensorBias (T + S) by
      norm_cast] at hre
    rw [hre, ← Equiv.sum_comp eV.symm, Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun xI _ ↦ congrArg Complex.re (Finset.sum_congr rfl fun xJ _ ↦ ?_)
    rw [toMultilinearMap_add, add_apply, hS_ml]
  have hT_sum :
      (Fintype.card (∀ i : Fin d, X i → F) : ℝ) * piTensorBias T =
        ∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, (∑ xI : ∀ i : I, X i.val → F, χ (f xI xJ)).re := by
    have hb := tensorBiasChar_eq_piTensorBias (by omega : 1 ≤ d) hχ T
    rw [tensorBiasChar_def] at hb
    have hcard : (Fintype.card (∀ i : Fin d, X i → F) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmul : (Fintype.card (∀ i : Fin d, X i → F) : ℂ) * (piTensorBias T : ℂ) =
        ∑ x : ∀ i : Fin d, X i → F, χ (toMultilinearMap T x) := by
      rw [← hb, mul_inv_cancel_left₀ hcard]
    have hre := congrArg Complex.re hmul
    rw [show ((Fintype.card (∀ i : Fin d, X i → F) : ℂ) * (piTensorBias T : ℂ)).re =
        (Fintype.card (∀ i : Fin d, X i → F) : ℝ) * piTensorBias T by
      norm_cast] at hre
    rw [hre, ← Equiv.sum_comp eV.symm, Fintype.sum_prod_type_right, Complex.re_sum]
  have hnonneg_J (xI : ∀ i : I, X i.val → F) :
      0 ≤ (∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, χ (f xI xJ + A xI * B xJ)).re :=
    re_sum_addChar_nonneg_of_linear_at hχ ⟨j₀, hj₀⟩
      (fun xJ ↦ f xI xJ + A xI * B xJ)
      (fun xJ u₁ u₂ ↦ by
        simp only [f, eV, splitPiEquiv_symm_update_right, MultilinearMap.map_update_add, mul_add]
        ring)
      (fun xJ c u ↦ by
        simp only [f, eV, splitPiEquiv_symm_update_right, MultilinearMap.map_update_smul,
          RingHom.id_apply, smul_eq_mul]
        ring)
  have hnonneg_I (c : F) (xJ : ∀ i : ↥Iᶜ, X i.val → F) :
      0 ≤ (∑ xI : ∀ i : I, X i.val → F, χ (f xI xJ + c * A xI)).re :=
    re_sum_addChar_nonneg_of_linear_at hχ ⟨i₀, hi₀⟩
      (fun xI ↦ f xI xJ + c * A xI)
      (fun xI u₁ u₂ ↦ by
        simp only [f, eV, splitPiEquiv_symm_update_left, MultilinearMap.map_update_add, mul_add]
        ring)
      (fun xI r u ↦ by
        simp only [f, eV, splitPiEquiv_symm_update_left, MultilinearMap.map_update_smul,
          RingHom.id_apply, smul_eq_mul]
        ring)
  have hstep1 :
      ∑ xI ∈ Finset.univ.filter (fun xI : ∀ i : I, X i.val → F ↦ A xI = 0),
          (∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, χ (f xI xJ)).re ≤
        (Fintype.card (∀ i : Fin d, X i → F) : ℝ) * piTensorBias (T + S) := by
    rw [hTS_sum]
    calc
      ∑ xI ∈ Finset.univ.filter (fun xI : ∀ i : I, X i.val → F ↦ A xI = 0),
          (∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, χ (f xI xJ)).re
        = ∑ xI ∈ Finset.univ.filter (fun xI : ∀ i : I, X i.val → F ↦ A xI = 0),
            (∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, χ (f xI xJ + A xI * B xJ)).re := by
          refine Finset.sum_congr rfl fun xI hxI ↦ ?_
          simp only [(Finset.mem_filter.mp hxI).2, zero_mul, add_zero]
      _ ≤ ∑ xI : ∀ i : I, X i.val → F,
            (∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, χ (f xI xJ + A xI * B xJ)).re :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun xI _ _ ↦ hnonneg_J xI
  have hstep2 :
      (Fintype.card (∀ i : Fin d, X i → F) : ℝ) * piTensorBias T ≤
        (Fintype.card F : ℝ) *
          ∑ xI ∈ Finset.univ.filter (fun xI : ∀ i : I, X i.val → F ↦ A xI = 0),
            (∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, χ (f xI xJ)).re := by
    have hexpand :
        (Fintype.card F : ℝ) *
            ∑ xI ∈ Finset.univ.filter (fun xI : ∀ i : I, X i.val → F ↦ A xI = 0),
              (∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, χ (f xI xJ)).re =
          ∑ c : F, ∑ xJ : ∀ i : ↥Iᶜ, X i.val → F,
            (∑ xI : ∀ i : I, X i.val → F, χ (f xI xJ + c * A xI)).re := by
      have hC :
          ∑ xI : ∀ i : I, X i.val → F,
              ((if A xI = 0 then Fintype.card F else 0 : ℕ) : ℂ) *
                ∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, χ (f xI xJ) =
            ∑ c : F, ∑ xJ : ∀ i : ↥Iᶜ, X i.val → F,
              ∑ xI : ∀ i : I, X i.val → F, χ (f xI xJ + c * A xI) := by
        calc
          ∑ xI : ∀ i : I, X i.val → F,
              ((if A xI = 0 then Fintype.card F else 0 : ℕ) : ℂ) *
                ∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, χ (f xI xJ)
            = ∑ xI : ∀ i : I, X i.val → F,
                (∑ c : F, χ (c * A xI)) * ∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, χ (f xI xJ) := by
              refine Finset.sum_congr rfl fun xI _ ↦ ?_
              rw [AddChar.sum_mulShift (A xI) (AddChar.IsPrimitive.of_ne_one hχ)]
          _ = ∑ xI : ∀ i : I, X i.val → F, ∑ c : F, ∑ xJ : ∀ i : ↥Iᶜ, X i.val → F,
                χ (f xI xJ + c * A xI) := by
              refine Finset.sum_congr rfl fun xI _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun xJ _ ↦ ?_
              rw [mul_comm, ← AddChar.map_add_eq_mul]
          _ = ∑ c : F, ∑ xI : ∀ i : I, X i.val → F, ∑ xJ : ∀ i : ↥Iᶜ, X i.val → F,
                χ (f xI xJ + c * A xI) := Finset.sum_comm
          _ = ∑ c : F, ∑ xJ : ∀ i : ↥Iᶜ, X i.val → F, ∑ xI : ∀ i : I, X i.val → F,
                χ (f xI xJ + c * A xI) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hre := congrArg Complex.re hC
      simp_rw [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at hre
      simp_rw [Complex.re_sum]
      rw [Finset.mul_sum, Finset.sum_filter, ← hre]
      refine Finset.sum_congr rfl fun xI _ ↦ ?_
      split_ifs <;> simp
    rw [hexpand, hT_sum]
    have h0 := Finset.single_le_sum
      (f := fun c : F ↦ ∑ xJ : ∀ i : ↥Iᶜ, X i.val → F,
        (∑ xI : ∀ i : I, X i.val → F, χ (f xI xJ + c * A xI)).re)
      (fun c _ ↦ Finset.sum_nonneg fun xJ _ ↦ hnonneg_I c xJ)
      (Finset.mem_univ (0 : F))
    simpa only [zero_mul, add_zero] using h0
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < Fintype.card (∀ i : Fin d, X i → F) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcomb : (Fintype.card (∀ i : Fin d, X i → F) : ℝ) * piTensorBias T ≤
      (Fintype.card F : ℝ) * ((Fintype.card (∀ i : Fin d, X i → F) : ℝ) * piTensorBias (T + S)) :=
    hstep2.trans (mul_le_mul_of_nonneg_left hstep1 hq_pos.le)
  have hdiv : piTensorBias T ≤ (Fintype.card F : ℝ) * piTensorBias (T + S) :=
    le_of_mul_le_mul_left (by linarith) hN_pos
  rw [inv_mul_le_iff₀ hq_pos]
  exact hdiv

/-- Adding a partition-rank-one tensor increases analytic rank by at most `1`. -/
theorem piAnalyticRank_add_partitionRankOne_le {S : (∀ i : Fin d, X i) → F}
    (hS : IsPartitionRankOne S) (T : (∀ i : Fin d, X i) → F) :
    piAnalyticRank (T + S) ≤ piAnalyticRank T + 1 := by
  have hd : 2 ≤ d := two_le_of_isPartitionRankOne hS
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hposT : 0 < piTensorBias T := piTensorBias_pos hd T
  have hpos_lhs : 0 < (Fintype.card F : ℝ)⁻¹ * piTensorBias T :=
    mul_pos (inv_pos.mpr (zero_lt_one.trans hq)) hposT
  have hle := Real.logb_le_logb_of_le hq hpos_lhs (piTensorBias_add_partitionRankOne_ge hS T)
  rw [Real.logb_mul (inv_ne_zero (zero_lt_one.trans hq).ne') hposT.ne',
    Real.logb_inv, Real.logb_self_eq_one hq] at hle
  rw [piAnalyticRank_def, piAnalyticRank_def]
  linarith

private lemma piTensorBias_ge_of_hasPartitionRankLe (hd : 2 ≤ d) :
    ∀ {k : ℕ} {T : (∀ i : Fin d, X i) → F}, HasPartitionRankLe T k →
      ((Fintype.card F : ℝ) ^ k)⁻¹ ≤ piTensorBias T := by
  intro k T hT
  induction k generalizing T with
  | zero =>
    obtain rfl : T = 0 := hasPartitionRankLe_zero_iff.mp hT
    simp
  | succ k ih =>
    obtain ⟨f, hf, rfl⟩ := (hasPartitionRankLe_fin_iff hd).mp hT
    rw [Fin.sum_univ_castSucc]
    have hprev : HasPartitionRankLe (∑ j : Fin k, f j.castSucc) k :=
      (hasPartitionRankLe_fin_iff hd).mpr ⟨fun j ↦ f j.castSucc, fun j ↦ hf j.castSucc, rfl⟩
    have hq_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
    calc
      ((Fintype.card F : ℝ) ^ (k + 1))⁻¹
        = (Fintype.card F : ℝ)⁻¹ * ((Fintype.card F : ℝ) ^ k)⁻¹ := by
          rw [pow_succ', mul_inv]
      _ ≤ (Fintype.card F : ℝ)⁻¹ * piTensorBias (∑ j : Fin k, f j.castSucc) :=
          mul_le_mul_of_nonneg_left (ih hprev) hq_nonneg
      _ ≤ piTensorBias ((∑ j : Fin k, f j.castSucc) + f (Fin.last k)) :=
          piTensorBias_add_partitionRankOne_ge (hf (Fin.last k)) _

/-- **Lovett (2019), Theorem 1.7(i) (bias form)**: for every tensor `T` of order `d ≥ 2` over a
finite field `F`, `piTensorBias T ≥ |F| ^ (-partitionRank T)`. -/
theorem piTensorBias_ge_inv_pow_partitionRank (hd : 2 ≤ d) (T : (∀ i : Fin d, X i) → F) :
    ((Fintype.card F : ℝ) ^ partitionRank T)⁻¹ ≤ piTensorBias T :=
  piTensorBias_ge_of_hasPartitionRankLe hd (hasPartitionRankLe_partitionRank (by simpa using hd) T)

/-- **Lovett (2019), Theorem 1.7(i) / Kazhdan–Ziegler (2018), Lemma 2.2**: for every tensor `T` of
order `d ≥ 2` over a finite field `F`, `piAnalyticRank T ≤ partitionRank T`. -/
theorem piAnalyticRank_le_partitionRank (hd : 2 ≤ d) (T : (∀ i : Fin d, X i) → F) :
    piAnalyticRank T ≤ (partitionRank T : ℝ) := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hpos_pow : 0 < ((Fintype.card F : ℝ) ^ partitionRank T)⁻¹ :=
    inv_pos.mpr (pow_pos (zero_lt_one.trans hq) _)
  have hle := Real.logb_le_logb_of_le hq hpos_pow (piTensorBias_ge_inv_pow_partitionRank hd T)
  rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one hq, mul_one] at hle
  rw [piAnalyticRank_def]
  linarith

end LovettInequality

end TensorRank
