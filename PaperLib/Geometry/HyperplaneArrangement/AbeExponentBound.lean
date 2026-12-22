/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.UnbalancedMulti
public import Mathlib.Algebra.Field.ZMod

import PaperLib.Geometry.HyperplaneArrangement.BalancedExponentBound
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Abe's Exponent-Difference Bound and Open Conjectures

Develops Abe's characteristic-zero upper bound on exponent differences for balanced
two-dimensional central multiarrangements (delegating the characteristic-zero Wronskian proof to
`PaperLib.Geometry.HyperplaneArrangement.BalancedExponentBound`) alongside its
positive-characteristic counterexample and the canonical open conjecture predicates in arrangement
theory:

1. **Abe's upper bound in characteristic zero**: `multiExponentDiff A k ≤ A.card - 2` for balanced
   multiarrangements with `2 ≤ A.card` over a characteristic-zero field
   (`multiExponentDiff_le_card_sub_two`), together with the characteristic-`3` counterexample
   `not_multiExponentDiff_le_card_sub_two_zmod3` demonstrating essentiality of `[CharZero K]`.
2. **Canonical open conjectures**: `TeraoConjectureOn`, `TeraoConjecture`,
   `teraoConjectureOn_of_finrank_eq_two`, and `CoxeterB2Conjecture`.

## Main declarations

* `multiExponentDiff_le_card_sub_two`, `not_multiExponentDiff_le_card_sub_two_zmod3`.
* `TeraoConjectureOn`, `teraoConjectureOn_iff`, `TeraoConjecture`, `teraoConjecture_iff`,
  `teraoConjectureOn_of_finrank_eq_two`, `CoxeterB2Conjecture`, `coxeterB2Conjecture_iff`.

## References

* Shota Maehara, *Exponents of $2$-multiarrangements and Wakefield--Yuzvinsky matrices*,
  arXiv:2509.16569 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open MvPolynomial (C X)
open Module (Dual finrank)

/-! ### 1. Abe's Upper Bound in Characteristic Zero and Characteristic-3 Counterexample -/

section AbeUpperBound

variable {K V : Type*} [Field K]

/-- **Abe's upper bound on exponent differences**: over a field `K` of characteristic zero, every
balanced `2`-dimensional central multiarrangement `(A, k)` with `2 ≤ A.card` satisfies
`Δ(A, k) ≤ A.card - 2`. -/
theorem multiExponentDiff_le_card_sub_two [CharZero K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    (hcard : 2 ≤ A.card) (hbal : IsBalancedMultiCentral A k) :
    multiExponentDiff A k ≤ A.card - 2 := by
  let e : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  obtain ⟨_, d, _, _, hexp, _⟩ := exists_homogeneous_basis_of_finrank_eq_two e A k
  have hmult : multiExponents A k = {d 0, d 1} := by
    rw [hexp, show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide]
    simp
  have habs := abs_sub_le_card_sub_two_of_isBalancedMulti hdim (Finset.card_pos.mp (by omega))
    ((isBalancedMultiCentral_iff_isBalancedMulti A k).mp hbal) hmult
  rw [multiExponentDiff_eq_of_degrees hexp]
  rw [abs_le] at habs
  split_ifs with h <;> omega

private lemma zmod3_line_ne {α₁ α₂ : Dual (ZMod 3) (Fin 2 → ZMod 3)}
    (h1 : α₁ ≠ 0) (h2 : α₂ ≠ 0)
    (hne : ∀ c : ZMod 3, c • α₂ ≠ α₁) :
    Projectivization.mk (ZMod 3) α₁ h1 ≠ Projectivization.mk (ZMod 3) α₂ h2 := by
  intro heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp heq
  exact hne c hc

/-- The characteristic-zero hypothesis in `multiExponentDiff_le_card_sub_two` is essential: over
`ZMod 3`, the balanced arrangement defined by `x₀^3 x₁^3 (x₀ - x₁)^3 (x₀ + x₁)^3` satisfies
`A.card = 4` and `IsBalancedMultiCentral A k`, yet `multiExponentDiff A k = 6 > 2`. -/
theorem not_multiExponentDiff_le_card_sub_two_zmod3 :
    ∃ (A : Finset (ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3))))
      (k : ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3)) → ℕ),
      A.card = 4 ∧ IsBalancedMultiCentral A k ∧ ¬ multiExponentDiff A k ≤ A.card - 2 := by
  classical
  let f₀ : Dual (ZMod 3) (Fin 2 → ZMod 3) := LinearMap.proj (R := ZMod 3) (0 : Fin 2)
  let f₁ : Dual (ZMod 3) (Fin 2 → ZMod 3) := LinearMap.proj (R := ZMod 3) (1 : Fin 2)
  let f₂ : Dual (ZMod 3) (Fin 2 → ZMod 3) := f₀ - f₁
  let f₃ : Dual (ZMod 3) (Fin 2 → ZMod 3) := f₀ + f₁
  have hf₀ : f₀ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : ZMod 3)); simp [f₀] at this
  have hf₁ : f₁ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 1 (1 : ZMod 3)); simp [f₁] at this
  have hf₂ : f₂ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : ZMod 3)); simp [f₂, f₀, f₁] at this
  have hf₃ : f₃ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : ZMod 3)); simp [f₃, f₀, f₁] at this
  let H₀ := Projectivization.mk (ZMod 3) f₀ hf₀
  let H₁ := Projectivization.mk (ZMod 3) f₁ hf₁
  let H₂ := Projectivization.mk (ZMod 3) f₂ hf₂
  let H₃ := Projectivization.mk (ZMod 3) f₃ hf₃
  have h01 : H₀ ≠ H₁ := zmod3_line_ne hf₀ hf₁ fun c hc ↦ by
    have h := LinearMap.congr_fun hc (Pi.single 0 (1 : ZMod 3))
    simp [f₀, f₁] at h
  have h02 : H₀ ≠ H₂ := zmod3_line_ne hf₀ hf₂ fun c hc ↦ by
    have ha : c = 1 := by simpa [f₂, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 0 1)
    have hb : c = 0 := by simpa [f₂, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 1 1)
    exact one_ne_zero (ha.symm.trans hb)
  have h03 : H₀ ≠ H₃ := zmod3_line_ne hf₀ hf₃ fun c hc ↦ by
    have ha : c = 1 := by simpa [f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 0 1)
    have hb : c = 0 := by simpa [f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 1 1)
    exact one_ne_zero (ha.symm.trans hb)
  have h12 : H₁ ≠ H₂ := zmod3_line_ne hf₁ hf₂ fun c hc ↦ by
    have ha : c = 0 := by simpa [f₂, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 0 1)
    have hb : -c = 1 := by simpa [f₂, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 1 1)
    rw [ha, neg_zero] at hb; exact one_ne_zero hb.symm
  have h13 : H₁ ≠ H₃ := zmod3_line_ne hf₁ hf₃ fun c hc ↦ by
    have ha : c = 0 := by simpa [f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 0 1)
    have hb : c = 1 := by simpa [f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 1 1)
    exact one_ne_zero (hb.symm.trans ha)
  have h23 : H₂ ≠ H₃ := zmod3_line_ne hf₂ hf₃ fun c hc ↦ by
    have ha : c = 1 := by simpa [f₂, f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 0 1)
    have hb : c = -1 := by simpa [f₂, f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 1 1)
    have h1 : (1 : ZMod 3) = -1 := ha.symm.trans hb
    exact absurd h1 (by decide)
  let A : Finset (ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3))) := {H₀, H₁, H₂, H₃}
  let k : ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3)) → ℕ := fun _ ↦ 3
  have hcard : A.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
    · simp [h01, h02, h03]
  have hsum : ∑ J ∈ A, k J = 12 := by simp [k, hcard]
  have hbal : IsBalancedMultiCentral A k := by
    rw [isBalancedMultiCentral_iff]
    intro H _
    rw [hsum]
    simp [k]
  have h3_zero : (3 : MvPolynomial (Fin 2) (ZMod 3)) = 0 := by
    have h3z : ((3 : ℕ) : ZMod 3) = 0 := by decide
    calc (3 : MvPolynomial (Fin 2) (ZMod 3))
        = ((3 : ℕ) : MvPolynomial (Fin 2) (ZMod 3)) := by norm_num
      _ = C ((3 : ℕ) : ZMod 3) := (map_natCast C 3).symm
      _ = 0 := by rw [h3z, map_zero]
  have hsub3 : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3 = X 0 ^ 3 - X 1 ^ 3 := by
    calc (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3
        = X 0 ^ 3 - X 1 ^ 3 + 3 * (-X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2) := by ring
      _ = X 0 ^ 3 - X 1 ^ 3 := by rw [h3_zero, zero_mul, add_zero]
  have hadd3 : (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3 = X 0 ^ 3 + X 1 ^ 3 := by
    calc (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3
        = X 0 ^ 3 + X 1 ^ 3 + 3 * (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2) := by ring
      _ = X 0 ^ 3 + X 1 ^ 3 := by rw [h3_zero, zero_mul, add_zero]
  let θ₀ : Derivation (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3)) (MvPolynomial (Fin 2) (ZMod 3)) :=
    (X 0 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)) • MvPolynomial.pderiv 0 +
      (X 1 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)) • MvPolynomial.pderiv 1
  let Q₁ : MvPolynomial (Fin 2) (ZMod 3) := X 1 ^ 3 * (X 0 - X 1) ^ 3 * (X 0 + X 1) ^ 3
  let θ₁ : Derivation (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3)) (MvPolynomial (Fin 2) (ZMod 3)) :=
    Q₁ • MvPolynomial.pderiv 1
  let θ : Fin 2 →
      Derivation (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3)) (MvPolynomial (Fin 2) (ZMod 3)) :=
    ![θ₀, θ₁]
  let d : Fin 2 → ℕ := ![3, 9]
  have hθd : ∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j) := by
    have hθ₀_mem : θ₀ ∈ logDerMultiSubmodule A k := by
      rw [mem_logDerMultiSubmodule_iff]; intro H hH
      have hp0 : linearPoly f₀ = X 0 := by simp [f₀, linearPoly_proj]
      have hp1 : linearPoly f₁ = X 1 := by simp [f₁, linearPoly_proj]
      have hp2 : linearPoly f₂ = X 0 - X 1 := by
        simp [f₂, f₀, f₁, linearPoly_sub, linearPoly_proj]
      have hp3 : linearPoly f₃ = X 0 + X 1 := by
        simp [f₃, f₀, f₁, linearPoly_add, linearPoly_proj]
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl | rfl | rfl
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₀ rfl, hp0]
        simp [θ₀, k]
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₁ rfl, hp1]
        simp [θ₀, k]
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₂ rfl, hp2]
        have heq : θ₀ (X 0 - X 1) = X 0 ^ 3 - X 1 ^ 3 := by
          simp [θ₀, map_sub]
        rw [heq, ← hsub3]
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₃ rfl, hp3]
        have heq : θ₀ (X 0 + X 1) = X 0 ^ 3 + X 1 ^ 3 := by
          simp [θ₀, map_add]
        rw [heq, ← hadd3]
    have hθ₁_mem : θ₁ ∈ logDerMultiSubmodule A k := by
      rw [mem_logDerMultiSubmodule_iff]; intro H hH
      have hp0 : linearPoly f₀ = X 0 := by simp [f₀, linearPoly_proj]
      have hp1 : linearPoly f₁ = X 1 := by simp [f₁, linearPoly_proj]
      have hp2 : linearPoly f₂ = X 0 - X 1 := by
        simp [f₂, f₀, f₁, linearPoly_sub, linearPoly_proj]
      have hp3 : linearPoly f₃ = X 0 + X 1 := by
        simp [f₃, f₀, f₁, linearPoly_add, linearPoly_proj]
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl | rfl | rfl
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₀ rfl, hp0]
        simp [θ₁]
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₁ rfl, hp1]
        simp only [θ₁, Q₁, k, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₂ rfl, hp2]
        simp only [θ₁, Q₁, k, map_sub, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Pi.single_eq_same, mul_zero, mul_one, zero_sub]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₃ rfl, hp3]
        simp only [θ₁, Q₁, k, map_add, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Pi.single_eq_same, mul_zero, mul_one, zero_add]
        exact dvd_mul_left _ _
    have hθ₀_hom : IsHomogeneousDeriv θ₀ 3 := by
      rw [isHomogeneousDeriv_iff]; intro i
      fin_cases i
      · simpa [θ₀] using (MvPolynomial.isHomogeneous_X (ZMod 3) (0 : Fin 2)).pow 3
      · simpa [θ₀] using (MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 2)).pow 3
    have hθ₁_hom : IsHomogeneousDeriv θ₁ 9 := by
      rw [isHomogeneousDeriv_iff]; intro i
      fin_cases i
      · simpa [θ₁] using MvPolynomial.isHomogeneous_zero (Fin 2) (ZMod 3) 9
      · have hQ1_hom : Q₁.IsHomogeneous 9 := by
          have h1 : (X 1 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)).IsHomogeneous 3 := by
            simpa using (MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 2)).pow 3
          have h2 : ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3).IsHomogeneous 3 := by
            have hx := (MvPolynomial.isHomogeneous_X (ZMod 3) (0 : Fin 2)).sub
              (MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 2))
            simpa using hx.pow 3
          have h3 : ((X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3).IsHomogeneous 3 := by
            have hx := (MvPolynomial.isHomogeneous_X (ZMod 3) (0 : Fin 2)).add
              (MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 2))
            simpa using hx.pow 3
          exact (h1.mul h2).mul h3
        simpa [θ₁] using hQ1_hom
    intro j
    fin_cases j
    · exact ⟨hθ₀_mem, hθ₀_hom⟩
    · exact ⟨hθ₁_mem, hθ₁_hom⟩
  have hdet_ne : (saitoMatrix θ).det ≠ 0 := by
    have hdet_eq : (saitoMatrix θ).det = X 0 ^ 3 * Q₁ := by
      rw [Matrix.det_fin_two, saitoMatrix_apply, saitoMatrix_apply, saitoMatrix_apply,
        saitoMatrix_apply]
      have h00 : θ 0 (X 0) = X 0 ^ 3 := by simp [θ, θ₀]
      have h01 : θ 1 (X 0) = 0 := by simp [θ, θ₁]
      have h11 : θ 1 (X 1) = Q₁ := by simp [θ, θ₁]
      rw [h00, h01, h11]
      ring
    rw [hdet_eq]
    have hne0 : (X 0 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hne1 : (X 1 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := MvPolynomial.X_ne_zero 1
    have hne2 : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := by
      rw [← show linearPoly f₂ = X 0 - X 1 by simp [f₂, f₀, f₁, linearPoly_sub, linearPoly_proj]]
      exact mt linearPoly_eq_zero_iff.mp hf₂
    have hne3 : (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := by
      rw [← show linearPoly f₃ = X 0 + X 1 by simp [f₃, f₀, f₁, linearPoly_add, linearPoly_proj]]
      exact mt linearPoly_eq_zero_iff.mp hf₃
    exact mul_ne_zero (pow_ne_zero 3 hne0)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hne1) (pow_ne_zero 3 hne2)) (pow_ne_zero 3 hne3))
  have hsum_d : ∑ j : Fin 2, d j = ∑ H ∈ A, k H := by
    rw [hsum, Fin.sum_univ_two]
    simp [d]
  have hdet : Associated (saitoMatrix θ).det (multiDefiningPoly A k) :=
    (associated_det_saitoMatrix_iff_of_homogeneous_multi
      (fun j ↦ (hθd j).1) (fun j ↦ (hθd j).2)).mpr ⟨hdet_ne, hsum_d⟩
  have hexp : multiExponents A k = Finset.univ.val.map d :=
    multiExponents_eq_of_saitoBasis (LinearEquiv.refl (ZMod 3) (Fin 2 → ZMod 3))
      (fun j ↦ by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hθd j)
      (by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hdet)
  have hdiff : multiExponentDiff A k = 6 := by
    rw [multiExponentDiff_eq_of_degrees hexp]
    simp [d]
  refine ⟨A, k, hcard, hbal, ?_⟩
  omega

end AbeUpperBound

/-! ### 2. Canonical Open Conjectures -/

section OpenConjectures

/-- **Terao's freeness conjecture on a fixed ambient space `V`**: for any two central hyperplane
arrangements `A₁, A₂` in `V` with order-isomorphic intersection lattices `Flat A₁ ≃o Flat A₂`,
`A₁` is free if and only if `A₂` is free (Hiroaki Terao, *Arrangements of hyperplanes and their
freeness I*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 27 (1980), 293–312). -/
def TeraoConjectureOn (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : Prop :=
  ∀ (A₁ A₂ : Finset (ℙ K (Dual K V))),
    Nonempty (Flat A₁ ≃o Flat A₂) → (IsFreeCentral A₁ ↔ IsFreeCentral A₂)

@[simp, grind =]
theorem teraoConjectureOn_iff (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    TeraoConjectureOn K V ↔
      ∀ (A₁ A₂ : Finset (ℙ K (Dual K V))),
        Nonempty (Flat A₁ ≃o Flat A₂) → (IsFreeCentral A₁ ↔ IsFreeCentral A₂) :=
  Iff.rfl

/-- **Terao's freeness conjecture over `K`**: for every finite-dimensional `K`-vector space
`K^d` (`Fin d → K`) and any two central hyperplane arrangements `A₁, A₂` in `Fin d → K` with
order-isomorphic intersection lattices `Flat A₁ ≃o Flat A₂`, `A₁` is free if and only if `A₂` is
free (Hiroaki Terao, *Arrangements of hyperplanes and their freeness I*, J. Fac. Sci. Univ. Tokyo
Sect. IA Math. 27 (1980), 293–312). -/
def TeraoConjecture (K : Type*) [Field K] : Prop :=
  ∀ d : ℕ, TeraoConjectureOn K (Fin d → K)

@[simp, grind =]
theorem teraoConjecture_iff (K : Type*) [Field K] :
    TeraoConjecture K ↔ ∀ d : ℕ, TeraoConjectureOn K (Fin d → K) :=
  Iff.rfl

/-- Terao's conjecture holds unconditionally over every field `K` on any `2`-dimensional ambient
space `V`. -/
theorem teraoConjectureOn_of_finrank_eq_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (hdim : Module.finrank K V = 2) : TeraoConjectureOn K V := by
  intro A₁ A₂ _
  simp [isFreeCentral_of_finrank_eq_two hdim]

/-- **Coxeter `B₂` asymptotic exponent conjecture**: over a field `K` of characteristic zero,
there exists `N : ℕ` such that for every balanced multiarrangement `(A, k)` supported on the four
reflection lines `{Ker(x₀), Ker(x₁), Ker(x₀ - x₁), Ker(x₀ + x₁)}` in `Fin 2 → K` with
multiplicities `m₁, m₂, m₃, m₄ ≥ 3`, `N ≤ min |m₂ - m₁| |m₄ - m₃|` implies
`multiExponentDiff A k ≤ 1` (cf. Takuro Abe, *The stability of the family of `B₂`-type
arrangements*, Comm. Algebra 37 (2009), 1193–1215). -/
@[expose] def CoxeterB2Conjecture (K : Type*) [Field K] [CharZero K] : Prop :=
  ∃ N : ℕ, ∀ (m₁ m₂ m₃ m₄ : ℕ)
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ),
    let p₀ : Dual K (Fin 2 → K) := LinearMap.proj (R := K) (0 : Fin 2)
    let p₁ : Dual K (Fin 2 → K) := LinearMap.proj (R := K) (1 : Fin 2)
    let H₁ := Projectivization.mk K p₀ (fun h ↦ by
      have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp [p₀] at this)
    let H₂ := Projectivization.mk K p₁ (fun h ↦ by
      have := LinearMap.congr_fun h (Pi.single 1 (1 : K)); simp [p₁] at this)
    let H₃ := Projectivization.mk K (p₀ - p₁) (fun h ↦ by
      have h0 := LinearMap.congr_fun h (Pi.single 0 (1 : K))
      simp [p₀, p₁] at h0)
    let H₄ := Projectivization.mk K (p₀ + p₁) (fun h ↦ by
      have h0 := LinearMap.congr_fun h (Pi.single 0 (1 : K))
      simp [p₀, p₁] at h0)
    (∀ H, H ∈ A ↔ H = H₁ ∨ H = H₂ ∨ H = H₃ ∨ H = H₄) →
    k H₁ = m₁ → k H₂ = m₂ → k H₃ = m₃ → k H₄ = m₄ →
    3 ≤ m₁ → 3 ≤ m₂ → 3 ≤ m₃ → 3 ≤ m₄ →
    IsBalancedMultiCentral A k →
    N ≤ min (Int.natAbs ((m₂ : ℤ) - m₁)) (Int.natAbs ((m₄ : ℤ) - m₃)) →
    multiExponentDiff A k ≤ 1

theorem coxeterB2Conjecture_iff (K : Type*) [Field K] [CharZero K] :
    CoxeterB2Conjecture K ↔
      ∃ N : ℕ, ∀ (m₁ m₂ m₃ m₄ : ℕ)
        (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ),
        let p₀ : Dual K (Fin 2 → K) := LinearMap.proj (R := K) (0 : Fin 2)
        let p₁ : Dual K (Fin 2 → K) := LinearMap.proj (R := K) (1 : Fin 2)
        let H₁ := Projectivization.mk K p₀ (fun h ↦ by
          have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp [p₀] at this)
        let H₂ := Projectivization.mk K p₁ (fun h ↦ by
          have := LinearMap.congr_fun h (Pi.single 1 (1 : K)); simp [p₁] at this)
        let H₃ := Projectivization.mk K (p₀ - p₁) (fun h ↦ by
          have h0 := LinearMap.congr_fun h (Pi.single 0 (1 : K))
          simp [p₀, p₁] at h0)
        let H₄ := Projectivization.mk K (p₀ + p₁) (fun h ↦ by
          have h0 := LinearMap.congr_fun h (Pi.single 0 (1 : K))
          simp [p₀, p₁] at h0)
        (∀ H, H ∈ A ↔ H = H₁ ∨ H = H₂ ∨ H = H₃ ∨ H = H₄) →
        k H₁ = m₁ → k H₂ = m₂ → k H₃ = m₃ → k H₄ = m₄ →
        3 ≤ m₁ → 3 ≤ m₂ → 3 ≤ m₃ → 3 ≤ m₄ →
        IsBalancedMultiCentral A k →
        N ≤ min (Int.natAbs ((m₂ : ℤ) - m₁)) (Int.natAbs ((m₄ : ℤ) - m₃)) →
        multiExponentDiff A k ≤ 1 :=
  Iff.rfl

end OpenConjectures

end HyperplaneArrangement
