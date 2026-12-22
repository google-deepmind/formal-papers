/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.Dual.Defs
public import PaperLib.Combinatorics.SetFamily.Eventown

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Walsh–Fourier Parseval on Finite $\mathbb{F}_2$-Spaces, Supersaturation, and Eventown Theorem

This module develops unnormalized integer-valued Walsh–Fourier character theory and Parseval's
identity on arbitrary finite `ZMod 2`-modules via `Module.Dual`, and applies them under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) to establish the universal quadratic
supersaturation inequality for families of even-sized sets, the real-valued supersaturation
corollaries of Wei, Zhao, Zhang, and Ge (2025), and the classical Berlekamp–Graver eventown
theorem.

## Main definitions

* `PaperLib.Module.Dual.instFintypeModuleDual`: scoped `Fintype` instance on `Module.Dual R W` for
  finite `R` and decidable finite `W`.
* `PaperLib.Module.Dual.zmodTwoSign`: integer-valued additive sign character `(-1)^(φ w)` on
  `ZMod 2`-modules.
* `PaperLib.Module.Dual.walshIndicatorCoeff`: unnormalized Walsh–Fourier indicator coefficient
  `∑ w ∈ E, zmodTwoSign φ w` of a finite subset `E : Finset W`.

## Main results

* `PaperLib.Module.Dual.zmodTwoSign_add_left`, `PaperLib.Module.Dual.zmodTwoSign_add_right`,
  `PaperLib.Module.Dual.zmodTwoSign_sq`: bimultiplicativity and unit square of `zmodTwoSign`.
* `PaperLib.Module.Dual.walshIndicatorCoeff_eq_card_sub_two_mul`: hyperplane level-set formula
  `#E - 2 * #{w ∈ E | φ w = 1}`.
* `PaperLib.Module.Dual.card_dual_zmod_two`, `PaperLib.Module.Dual.sum_zmodTwoSign_eq`,
  `PaperLib.Module.Dual.sum_sq_walshIndicatorCoeff`: dual cardinality, character orthogonality,
  and unnormalized Parseval's identity `∑ φ, walshIndicatorCoeff E φ ^ 2 = card W * #E`.
* `PaperLib.Finset.card_sq_sub_four_mul_oddInterPairs_le`: universal integer quadratic
  supersaturation bound `(#ℱ : ℤ) ^ 2 - 4 * (oddInterPairs ℱ : ℤ) ≤ 2 ^ (card α / 2) * #ℱ`.
* `PaperLib.Finset.mul_div_four_le_oddInterPairs`,
  `PaperLib.Finset.excess_mul_div_four_le_oddInterPairs`: real-valued quadratic supersaturation
  lower bounds of Wei, Zhao, Zhang, and Ge (2025).
* `PaperLib.Finset.IsEventown.card_le`: the Berlekamp–Graver eventown theorem
  `#ℱ ≤ 2 ^ (Fintype.card α / 2)`.

## References

* Elwyn R. Berlekamp, *On Subsets with Intersections of Even Cardinality*, Canadian Mathematical
  Bulletin 12 (1969), 471–474, `doi:10.4153/cmb-1969-059-3`.
* Stasys Jukna, *Extremal Combinatorics*, 2nd ed., Texts in Theoretical Computer Science,
  Springer, Heidelberg, 2011, `doi:10.1007/978-3-642-17364-6`.
* Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, New York, 2014,
  `doi:10.1017/cbo9781139814782`.
* Jason O'Neill, *A short note on supersaturation for oddtown and eventown*, Discrete Applied
  Mathematics 334 (2023), 63–67, `doi:10.1016/j.dam.2023.03.003`.
* Zicheng Han, Xiande Zhang, Yuhao Zhao, *Supersaturation for Eventown via Generator Switching*,
  arXiv:2608.16321 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib

namespace Module.Dual

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl

private lemma ite_zmodTwo_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℤ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma add_eq_zero_iff_eq_of_zmod_two {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (w₁ w₂ : W) : w₁ + w₂ = 0 ↔ w₁ = w₂ := by
  have hself : ∀ x : W, x + x = 0 := fun x ↦ by
    simpa [add_smul] using
      (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] : ((1 : ZMod 2) + 1) • x = 0)
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hself w₁⟩
  calc
    w₁ = w₁ + (w₂ + w₂) := by rw [hself, add_zero]
    _ = (w₁ + w₂) + w₂ := (add_assoc w₁ w₂ w₂).symm
    _ = w₂ := by rw [h, zero_add]

/-! ### 1. Walsh–Fourier Sign Evaluation, Indicator Transform, and Parseval on `Module.Dual` -/

section SignAndCoeff

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- Integer-valued additive sign evaluation `(-1)^(φ w)` of a linear functional
`φ : Module.Dual (ZMod 2) W` at `w : W`, equal to `1` when `φ w = 0` and `-1` otherwise. -/
@[expose] def zmodTwoSign (φ : _root_.Module.Dual (ZMod 2) W) (w : W) : ℤ :=
  if φ w = 0 then 1 else -1

/-- Definitional unfolding of `PaperLib.Module.Dual.zmodTwoSign`. -/
theorem zmodTwoSign_def (φ : _root_.Module.Dual (ZMod 2) W) (w : W) :
    zmodTwoSign φ w = if φ w = 0 then 1 else -1 :=
  rfl

/-- Evaluating the zero functional gives sign `1`. -/
@[simp]
theorem zmodTwoSign_zero_left (w : W) :
    zmodTwoSign (0 : _root_.Module.Dual (ZMod 2) W) w = 1 := by
  simp [zmodTwoSign_def]

/-- Evaluating any functional at `0 : W` gives sign `1`. -/
@[simp]
theorem zmodTwoSign_zero_right (φ : _root_.Module.Dual (ZMod 2) W) :
    zmodTwoSign φ 0 = 1 := by
  simp [zmodTwoSign_def]

/-- Multiplicativity of `zmodTwoSign` in the linear functional argument. -/
theorem zmodTwoSign_add_left (φ ψ : _root_.Module.Dual (ZMod 2) W) (w : W) :
    zmodTwoSign (φ + ψ) w = zmodTwoSign φ w * zmodTwoSign ψ w := by
  simp only [zmodTwoSign_def, LinearMap.add_apply]
  exact ite_zmodTwo_add (φ w) (ψ w)

/-- Multiplicativity of `zmodTwoSign` in the vector argument. -/
theorem zmodTwoSign_add_right (φ : _root_.Module.Dual (ZMod 2) W) (w₁ w₂ : W) :
    zmodTwoSign φ (w₁ + w₂) = zmodTwoSign φ w₁ * zmodTwoSign φ w₂ := by
  simp only [zmodTwoSign_def, map_add]
  exact ite_zmodTwo_add (φ w₁) (φ w₂)

/-- Every sign value squares to `1`. -/
@[simp]
theorem zmodTwoSign_sq (φ : _root_.Module.Dual (ZMod 2) W) (w : W) :
    zmodTwoSign φ w ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one (φ w) with h | h <;> simp [zmodTwoSign_def, h]

/-- Unnormalized integer Walsh–Fourier transform `∑ w ∈ E, zmodTwoSign φ w` of the indicator
function of a finite subset `E : Finset W` at `φ : Module.Dual (ZMod 2) W`. -/
@[expose] def walshIndicatorCoeff (E : Finset W) (φ : _root_.Module.Dual (ZMod 2) W) : ℤ :=
  ∑ w ∈ E, zmodTwoSign φ w

/-- Definitional unfolding of `PaperLib.Module.Dual.walshIndicatorCoeff`. -/
theorem walshIndicatorCoeff_def (E : Finset W) (φ : _root_.Module.Dual (ZMod 2) W) :
    walshIndicatorCoeff E φ = ∑ w ∈ E, zmodTwoSign φ w :=
  rfl

/-- The indicator Walsh–Fourier transform of the empty set vanishes identically. -/
@[simp]
theorem walshIndicatorCoeff_empty (φ : _root_.Module.Dual (ZMod 2) W) :
    walshIndicatorCoeff (∅ : Finset W) φ = 0 := by
  simp [walshIndicatorCoeff_def]

/-- Evaluating `walshIndicatorCoeff E` at the zero functional yields `(#E : ℤ)`. -/
@[simp]
theorem walshIndicatorCoeff_zero (E : Finset W) :
    walshIndicatorCoeff E 0 = (#E : ℤ) := by
  simp [walshIndicatorCoeff_def]

/-- Level-set formula expressing `walshIndicatorCoeff E φ` as `#E - 2 * #{w ∈ E | φ w = 1}`. -/
theorem walshIndicatorCoeff_eq_card_sub_two_mul (E : Finset W)
    (φ : _root_.Module.Dual (ZMod 2) W) :
    walshIndicatorCoeff E φ = (#E : ℤ) - 2 * (#(E.filter fun w ↦ φ w = 1) : ℤ) := by
  rw [walshIndicatorCoeff_def]
  have hpt : ∀ w : W, zmodTwoSign φ w = 1 - 2 * if φ w = 1 then (1 : ℤ) else 0 := by
    intro w
    rcases zmod2_eq_zero_or_one (φ w) with h | h <;> simp [zmodTwoSign_def, h]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Int.nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole]

end SignAndCoeff

section Parseval

/-- Scoped finite dual space instance on `Module.Dual R W` for a finite module `W` with decidable
equality over a finite semiring `R`. -/
noncomputable scoped instance instFintypeModuleDual {R W : Type*} [Semiring R] [Fintype R]
    [AddCommMonoid W] [Module R W] [Fintype W] [DecidableEq W] :
    Fintype (_root_.Module.Dual R W) :=
  FunLike.fintype (_root_.Module.Dual R W)

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- The dual space `Module.Dual (ZMod 2) W` of a finite `ZMod 2`-vector space `W` has the same
cardinality as `W`. -/
theorem card_dual_zmod_two :
    Fintype.card (_root_.Module.Dual (ZMod 2) W) = Fintype.card W := by
  rw [_root_.Module.card_eq_pow_finrank (K := ZMod 2) (V := _root_.Module.Dual (ZMod 2) W),
    _root_.Module.card_eq_pow_finrank (K := ZMod 2) (V := W), Subspace.dual_finrank_eq]

/-- Dual character orthogonality on a finite `ZMod 2`-vector space `W`: summing `zmodTwoSign φ w`
over all `φ : Module.Dual (ZMod 2) W` yields `Fintype.card W` if `w = 0` and `0` otherwise. -/
theorem sum_zmodTwoSign_eq (w : W) :
    ∑ φ : _root_.Module.Dual (ZMod 2) W, zmodTwoSign φ w =
      if w = 0 then (Fintype.card W : ℤ) else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [card_dual_zmod_two]
  · simp only [hw, ↓reduceIte]
    obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : _root_.Module.Dual (ZMod 2) W, φ₀ w ≠ 0 := by
      by_contra h
      push Not at h
      exact hw ((_root_.Module.forall_dual_apply_eq_zero_iff (ZMod 2) w).mp h)
    have hφ₀_one : φ₀ w = 1 := (zmod2_eq_zero_or_one (φ₀ w)).resolve_left hφ₀
    have hsign₀ : zmodTwoSign φ₀ w = -1 := by
      simp [zmodTwoSign_def, hφ₀_one]
    have hshift :
        (∑ φ : _root_.Module.Dual (ZMod 2) W, zmodTwoSign (φ + φ₀) w) =
          ∑ φ : _root_.Module.Dual (ZMod 2) W, zmodTwoSign φ w :=
      Fintype.sum_equiv (Equiv.addRight φ₀) _ _ fun _ ↦ rfl
    have hneg :
        (∑ φ : _root_.Module.Dual (ZMod 2) W, zmodTwoSign (φ + φ₀) w) =
          -∑ φ : _root_.Module.Dual (ZMod 2) W, zmodTwoSign φ w := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [zmodTwoSign_add_left, hsign₀, mul_neg_one]
    omega

/-- **Unnormalized Parseval's Identity** on a finite `ZMod 2`-vector space `W`: for every subset
`E : Finset W`, the sum of squared Walsh–Fourier indicator coefficients over
`Module.Dual (ZMod 2) W` equals `Fintype.card W * #E`. -/
theorem sum_sq_walshIndicatorCoeff (E : Finset W) :
    ∑ φ : _root_.Module.Dual (ZMod 2) W, walshIndicatorCoeff E φ ^ 2 =
      (Fintype.card W : ℤ) * (#E : ℤ) := by
  calc
    ∑ φ : _root_.Module.Dual (ZMod 2) W, walshIndicatorCoeff E φ ^ 2
      = ∑ φ : _root_.Module.Dual (ZMod 2) W,
          (∑ w₁ ∈ E, zmodTwoSign φ w₁) * (∑ w₂ ∈ E, zmodTwoSign φ w₂) := by
        simp_rw [sq, walshIndicatorCoeff_def]
    _ = ∑ φ : _root_.Module.Dual (ZMod 2) W,
          ∑ w₁ ∈ E, ∑ w₂ ∈ E, zmodTwoSign φ (w₁ + w₂) := by
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w₂ _ ↦ (zmodTwoSign_add_right φ w₁ w₂).symm
    _ = ∑ w₁ ∈ E, ∑ w₂ ∈ E, ∑ φ : _root_.Module.Dual (ZMod 2) W, zmodTwoSign φ (w₁ + w₂) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ w₁ ∈ E, ∑ w₂ ∈ E, if w₁ = w₂ then (Fintype.card W : ℤ) else 0 := by
        simp_rw [sum_zmodTwoSign_eq, add_eq_zero_iff_eq_of_zmod_two]
    _ = (Fintype.card W : ℤ) * (#E : ℤ) := by
        simp [mul_comm]

end Parseval

end Module.Dual

namespace Finset

/-! ### 2. Quadratic Fourier Supersaturation and the Berlekamp–Graver Eventown Theorem -/

section Supersaturation

open scoped PaperLib.Module.Dual

private def dotProductDualEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    (α → ZMod 2) ≃ₗ[ZMod 2] _root_.Module.Dual (ZMod 2) (α → ZMod 2) where
  toFun u :=
    { toFun := fun x ↦ u ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add u x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  map_add' u v := LinearMap.ext fun x ↦ add_dotProduct u v x
  map_smul' c u := LinearMap.ext fun x ↦ by simp [smul_dotProduct]
  invFun φ i := φ (Pi.single i 1)
  left_inv u := by
    ext i
    simp [dotProduct_single]
  right_inv φ := LinearMap.ext fun x ↦ by
    change ∑ i : α, φ (Pi.single i 1) * x i = φ x
    have hx : x = ∑ i : α, x i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

@[simp]
private lemma dotProductDualEquiv_apply {α : Type*} [Fintype α] [DecidableEq α]
    (u x : α → ZMod 2) :
    dotProductDualEquiv α u x = u ⬝ᵥ x :=
  rfl

private lemma sum_walshIndicatorCoeff_eq_card_sq_sub {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hEven : ∀ A ∈ ℱ, Even #A) :
    ∑ u ∈ ℱ.image zmodTwoIndicator,
        PaperLib.Module.Dual.walshIndicatorCoeff (ℱ.image zmodTwoIndicator)
          (dotProductDualEquiv α u) =
      (#ℱ : ℤ) ^ 2 - 4 * (oddInterPairs ℱ : ℤ) := by
  let E : Finset (α → ZMod 2) := ℱ.image zmodTwoIndicator
  have hfHat_apply : ∀ u : α → ZMod 2,
      PaperLib.Module.Dual.walshIndicatorCoeff (ℱ.image zmodTwoIndicator)
          (dotProductDualEquiv α u) =
        ∑ x ∈ E, if u ⬝ᵥ x = 0 then (1 : ℤ) else -1 := by
    intro u
    rw [PaperLib.Module.Dual.walshIndicatorCoeff_def]
    exact sum_congr rfl fun x _ ↦ by rw [PaperLib.Module.Dual.zmodTwoSign_def]; rfl
  simp_rw [hfHat_apply]
  rw [sum_image fun _ _ _ _ h ↦ zmodTwoIndicator_injective h]
  have hinner : ∀ A ∈ ℱ,
      (∑ x ∈ E, if zmodTwoIndicator A ⬝ᵥ x = 0 then (1 : ℤ) else -1) =
        ∑ B ∈ ℱ, (1 - 2 * if Odd #(A ∩ B) then (1 : ℤ) else 0) := by
    intro A _
    rw [sum_image fun _ _ _ _ h ↦ zmodTwoIndicator_injective h]
    refine sum_congr rfl fun B _ ↦ ?_
    by_cases hodd : Odd #(A ∩ B)
    · have hdot1 : zmodTwoIndicator A ⬝ᵥ zmodTwoIndicator B = 1 :=
        odd_card_inter_iff_dotProduct_eq_one.mp hodd
      simp [hodd, hdot1]
    · have hev : Even #(A ∩ B) := Nat.not_odd_iff_even.mp hodd
      have hdot0 : zmodTwoIndicator A ⬝ᵥ zmodTwoIndicator B = 0 :=
        even_card_inter_iff_dotProduct_eq_zero.mp hev
      simp [hodd, hdot0]
  rw [sum_congr rfl hinner, ← sum_product']
  have hprod :
      ∑ p ∈ ℱ ×ˢ ℱ, (1 - 2 * if Odd #(p.1 ∩ p.2) then (1 : ℤ) else 0) =
        (#(ℱ ×ˢ ℱ) : ℤ) - 2 * (#((ℱ ×ˢ ℱ).filter fun p ↦ Odd #(p.1 ∩ p.2)) : ℤ) := by
    rw [sum_sub_distrib, sum_const, Int.nsmul_eq_mul, mul_one, ← mul_sum, sum_boole]
  have hfilt_eq :
      ((ℱ ×ˢ ℱ).filter fun p ↦ Odd #(p.1 ∩ p.2)) =
        ℱ.offDiag.filter fun p ↦ Odd #(p.1 ∩ p.2) := by
    ext ⟨A, B⟩
    simp only [mem_filter, mem_product, mem_offDiag]
    refine ⟨fun ⟨⟨hA, hB⟩, hodd⟩ ↦ ⟨⟨hA, hB, fun hAB ↦ ?_⟩, hodd⟩,
      fun ⟨⟨hA, hB, _⟩, hodd⟩ ↦ ⟨⟨hA, hB⟩, hodd⟩⟩
    subst hAB
    exact (Nat.not_even_iff_odd.mpr (by simpa using hodd)) (hEven A hA)
  rw [hprod, hfilt_eq, card_product]
  have h2 : (2 * oddInterPairs ℱ : ℤ) =
      (#(ℱ.offDiag.filter fun p ↦ Odd #(p.1 ∩ p.2)) : ℤ) := by
    exact_mod_cast two_mul_oddInterPairs_eq_card_offDiag ℱ
  push_cast at h2 ⊢
  linarith

private lemma sum_sq_walshIndicatorCoeff_subset_le {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hEven : ∀ A ∈ ℱ, Even #A)
    (hparseval :
      ∑ u : α → ZMod 2,
          PaperLib.Module.Dual.walshIndicatorCoeff (ℱ.image zmodTwoIndicator)
            (dotProductDualEquiv α u) ^ 2 =
        (2 ^ Fintype.card α : ℤ) * (#ℱ : ℤ)) :
    ∑ u ∈ ℱ.image zmodTwoIndicator,
        PaperLib.Module.Dual.walshIndicatorCoeff (ℱ.image zmodTwoIndicator)
          (dotProductDualEquiv α u) ^ 2 ≤
      (2 ^ (Fintype.card α / 2) : ℤ) ^ 2 * (#ℱ : ℤ) := by
  let E : Finset (α → ZMod 2) := ℱ.image zmodTwoIndicator
  let fHat : (α → ZMod 2) → ℤ := fun u ↦
    PaperLib.Module.Dual.walshIndicatorCoeff E (dotProductDualEquiv α u)
  change ∑ u ∈ E, fHat u ^ 2 ≤ (2 ^ (Fintype.card α / 2) : ℤ) ^ 2 * (#ℱ : ℤ)
  have hx_one : ∀ x ∈ E, x ⬝ᵥ (1 : α → ZMod 2) = 0 := by
    intro x hx
    rcases mem_image.mp hx with ⟨A, hA, rfl⟩
    exact even_card_iff_dotProduct_one_eq_zero.mp (hEven A hA)
  by_cases hpar : Even (Fintype.card α)
  · have hle_univ : ∑ u ∈ E, fHat u ^ 2 ≤ ∑ u : α → ZMod 2, fHat u ^ 2 :=
      sum_le_univ_sum_of_nonneg fun u ↦ sq_nonneg (fHat u)
    have hpow : (2 ^ Fintype.card α : ℤ) = (2 ^ (Fintype.card α / 2) : ℤ) ^ 2 := by
      obtain ⟨k, hk⟩ := hpar
      have hdiv : Fintype.card α / 2 = k := by omega
      rw [hdiv, show Fintype.card α = 2 * k by omega, pow_mul']
    change ∑ u : α → ZMod 2, fHat u ^ 2 = (2 ^ Fintype.card α : ℤ) * (#ℱ : ℤ) at hparseval
    rw [hpow] at hparseval
    linarith [hle_univ, hparseval]
  · have hodd_n : Odd (Fintype.card α) := Nat.not_even_iff_odd.mp hpar
    let V : Finset (α → ZMod 2) := univ.filter fun u ↦ u ⬝ᵥ (1 : α → ZMod 2) = 0
    have hEV : E ⊆ V := fun x hx ↦ mem_filter.mpr ⟨mem_univ x, hx_one x hx⟩
    have hone_dot : (1 : α → ZMod 2) ⬝ᵥ (1 : α → ZMod 2) = 1 := by
      have h1 : zmodTwoIndicator (univ : Finset α) = 1 := by ext i; simp
      have hodd_univ :
          zmodTwoIndicator (univ : Finset α) ⬝ᵥ zmodTwoIndicator (univ : Finset α) = 1 :=
        odd_card_inter_iff_dotProduct_eq_one.mp (by simpa using hodd_n)
      rwa [h1] at hodd_univ
    let V' : Finset (α → ZMod 2) := V.image (· + 1)
    have hdisj : Disjoint V V' := by
      rw [disjoint_left]
      intro w hwV hwV'
      rcases mem_image.mp hwV' with ⟨u, huV, rfl⟩
      have hu0 : u ⬝ᵥ (1 : α → ZMod 2) = 0 := (mem_filter.mp huV).2
      have hw0 : (u + 1) ⬝ᵥ (1 : α → ZMod 2) = 0 := (mem_filter.mp hwV).2
      rw [add_dotProduct, hu0, hone_dot, zero_add] at hw0
      exact one_ne_zero hw0
    have hfHat_shift : ∀ u : α → ZMod 2, fHat (u + 1) = fHat u := by
      intro u
      simp only [fHat, PaperLib.Module.Dual.walshIndicatorCoeff_def,
        PaperLib.Module.Dual.zmodTwoSign_def]
      refine sum_congr rfl fun x hx ↦ if_congr ?_ rfl rfl
      change (u + 1) ⬝ᵥ x = 0 ↔ u ⬝ᵥ x = 0
      rw [add_dotProduct, dotProduct_comm 1 x, hx_one x hx, add_zero]
    have hV'_sum : ∑ w ∈ V', fHat w ^ 2 = ∑ u ∈ V, fHat u ^ 2 := by
      rw [sum_image fun _ _ _ _ h ↦ add_right_cancel h]
      exact sum_congr rfl fun u _ ↦ by rw [hfHat_shift]
    have h2V : 2 * ∑ u ∈ V, fHat u ^ 2 ≤ ∑ w : α → ZMod 2, fHat w ^ 2 := by
      have hunion :
          ∑ w ∈ V ∪ V', fHat w ^ 2 ≤ ∑ w : α → ZMod 2, fHat w ^ 2 :=
        sum_le_univ_sum_of_nonneg fun w ↦ sq_nonneg (fHat w)
      rw [sum_union hdisj, hV'_sum, ← two_mul] at hunion
      exact hunion
    have hpow : (2 ^ Fintype.card α : ℤ) = 2 * (2 ^ (Fintype.card α / 2) : ℤ) ^ 2 := by
      obtain ⟨k, hk⟩ := hodd_n
      have hdiv : Fintype.card α / 2 = k := by omega
      rw [hdiv, hk, pow_succ', pow_mul']
    have hEV_sum : ∑ u ∈ E, fHat u ^ 2 ≤ ∑ u ∈ V, fHat u ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hEV fun _ _ _ ↦ sq_nonneg _
    change ∑ u : α → ZMod 2, fHat u ^ 2 = (2 ^ Fintype.card α : ℤ) * (#ℱ : ℤ) at hparseval
    rw [hpow] at hparseval
    linarith [hEV_sum, h2V, hparseval]

/-- **Quadratic Walsh–Fourier Supersaturation Inequality**: for any family `ℱ` of even-sized
subsets of a finite type `α`, `(#ℱ : ℤ) ^ 2 - 4 * (oddInterPairs ℱ : ℤ) ≤ 2 ^ (card α / 2) * #ℱ`. -/
theorem card_sq_sub_four_mul_oddInterPairs_le {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hEven : ∀ A ∈ ℱ, Even #A) :
    (#ℱ : ℤ) ^ 2 - 4 * (oddInterPairs ℱ : ℤ) ≤ (2 ^ (Fintype.card α / 2) : ℤ) * (#ℱ : ℤ) := by
  let E : Finset (α → ZMod 2) := ℱ.image zmodTwoIndicator
  have hcardE : #E = #ℱ := card_image_of_injective ℱ zmodTwoIndicator_injective
  let fHat : (α → ZMod 2) → ℤ := fun u ↦
    PaperLib.Module.Dual.walshIndicatorCoeff E (dotProductDualEquiv α u)
  -- Step 1: Evaluate `∑ u ∈ E, fHat u` in terms of `#ℱ` and `oddInterPairs ℱ`.
  have hsumE : ∑ u ∈ E, fHat u = (#ℱ : ℤ) ^ 2 - 4 * (oddInterPairs ℱ : ℤ) :=
    sum_walshIndicatorCoeff_eq_card_sq_sub hEven
  -- Step 2: Apply Parseval's identity over `α → ZMod 2`.
  have hparseval :
      ∑ u : α → ZMod 2, fHat u ^ 2 = (2 ^ Fintype.card α : ℤ) * (#ℱ : ℤ) := by
    have heq :
        ∑ u : α → ZMod 2, fHat u ^ 2 =
          ∑ φ : _root_.Module.Dual (ZMod 2) (α → ZMod 2),
            PaperLib.Module.Dual.walshIndicatorCoeff E φ ^ 2 :=
      Fintype.sum_equiv (dotProductDualEquiv α).toEquiv _ _ fun _ ↦ rfl
    rw [heq, PaperLib.Module.Dual.sum_sq_walshIndicatorCoeff, hcardE]
    have hcardW : Fintype.card (α → ZMod 2) = 2 ^ Fintype.card α := by
      simp [Fintype.card_pi]
    rw [hcardW]
    push_cast
    rfl
  -- Step 3: Bound `∑ u ∈ E, fHat u ^ 2 ≤ (2 ^ (card α / 2)) ^ 2 * #ℱ` via parity splitting.
  have hsumE_sq :
      ∑ u ∈ E, fHat u ^ 2 ≤ (2 ^ (Fintype.card α / 2) : ℤ) ^ 2 * (#ℱ : ℤ) :=
    sum_sq_walshIndicatorCoeff_subset_le hEven hparseval
  -- Step 4: Apply Cauchy–Schwarz on `E` and conclude.
  have hcs := sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℤ)) fHat
  simp only [one_mul, one_pow, sum_const, Int.nsmul_eq_mul, mul_one, hcardE] at hcs
  have hsq_bound :
      (∑ u ∈ E, fHat u) ^ 2 ≤ ((2 ^ (Fintype.card α / 2) : ℤ) * (#ℱ : ℤ)) ^ 2 := by
    have hmul :
        (#ℱ : ℤ) * ∑ u ∈ E, fHat u ^ 2 ≤
          (#ℱ : ℤ) * ((2 ^ (Fintype.card α / 2) : ℤ) ^ 2 * (#ℱ : ℤ)) :=
      mul_le_mul_of_nonneg_left hsumE_sq (Nat.cast_nonneg #ℱ)
    calc
      (∑ u ∈ E, fHat u) ^ 2 ≤ (#ℱ : ℤ) * ∑ u ∈ E, fHat u ^ 2 := hcs
      _ ≤ (#ℱ : ℤ) * ((2 ^ (Fintype.card α / 2) : ℤ) ^ 2 * (#ℱ : ℤ)) := hmul
      _ = ((2 ^ (Fintype.card α / 2) : ℤ) * (#ℱ : ℤ)) ^ 2 := by ring
  have hnonneg : 0 ≤ (2 ^ (Fintype.card α / 2) : ℤ) * (#ℱ : ℤ) := by positivity
  rw [hsumE] at hsq_bound
  nlinarith

/-- **Wei–Zhao–Zhang–Ge Real Quadratic Supersaturation Bound**: for any family `ℱ` of even-sized
subsets of a finite type `α`, `((#ℱ : ℝ) - 2 ^ (card α / 2)) * #ℱ / 4 ≤ oddInterPairs ℱ`. -/
theorem mul_div_four_le_oddInterPairs {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hEven : ∀ A ∈ ℱ, Even #A) :
    ((#ℱ : ℝ) - (2 : ℝ) ^ (Fintype.card α / 2)) * (#ℱ : ℝ) / 4 ≤ (oddInterPairs ℱ : ℝ) := by
  have hint :
      (((#ℱ : ℤ) ^ 2 - 4 * (oddInterPairs ℱ : ℤ) : ℤ) : ℝ) ≤
        (((2 ^ (Fintype.card α / 2) : ℤ) * (#ℱ : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast card_sq_sub_four_mul_oddInterPairs_le hEven
  push_cast at hint
  linarith

/-- **Excess Form of the Quadratic Supersaturation Bound**: if `ℱ` is a family of even-sized
subsets of `α` with `#ℱ = 2 ^ (Fintype.card α / 2) + s`, then
`s * (2 ^ (Fintype.card α / 2) + s) / 4 ≤ oddInterPairs ℱ` in `ℝ`. -/
theorem excess_mul_div_four_le_oddInterPairs {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {s : ℕ} (hEven : ∀ A ∈ ℱ, Even #A)
    (hcard : #ℱ = 2 ^ (Fintype.card α / 2) + s) :
    (s : ℝ) * ((2 : ℝ) ^ (Fintype.card α / 2) + (s : ℝ)) / 4 ≤ (oddInterPairs ℱ : ℝ) := by
  have h := mul_div_four_le_oddInterPairs hEven
  rw [hcard] at h
  push_cast at h
  linarith

/-- **Berlekamp–Graver Eventown Theorem** (Berlekamp 1969; Graver 1975): every eventown family `ℱ`
on a finite ground type `α` satisfies `#ℱ ≤ 2 ^ (Fintype.card α / 2)`. -/
theorem IsEventown.card_le {α : Type*} [Fintype α] {ℱ : Finset (Finset α)} (hℱ : ℱ.IsEventown) :
    #ℱ ≤ 2 ^ (Fintype.card α / 2) := by
  classical
  by_cases h0 : #ℱ = 0
  · rw [h0]
    exact Nat.zero_le _
  · have hzero : oddInterPairs ℱ = 0 :=
      (oddInterPairs_eq_zero_iff_isEventown fun A hA ↦ hℱ.even_card hA).mpr hℱ
    have hint := card_sq_sub_four_mul_oddInterPairs_le (ℱ := ℱ) fun A hA ↦ hℱ.even_card hA
    rw [hzero] at hint
    have hmul : (#ℱ : ℤ) * (#ℱ : ℤ) ≤ (2 ^ (Fintype.card α / 2) : ℤ) * (#ℱ : ℤ) := by
      simpa [sq] using hint
    have hpos : (0 : ℤ) < (#ℱ : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hleZ : (#ℱ : ℤ) ≤ (2 ^ (Fintype.card α / 2) : ℤ) :=
      le_of_mul_le_mul_right hmul hpos
    exact_mod_cast hleZ

end Supersaturation

end Finset

end PaperLib
