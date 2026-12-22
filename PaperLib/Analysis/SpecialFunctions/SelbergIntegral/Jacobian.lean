/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.LinearAlgebra.Determinant.Cauchy
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Data.Sym.Basic
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Neretin's Interpolation Maps, Exact Jacobians, and Complex Weyl-Chamber Change of Variables

Over an arbitrary field `K`, this module develops the algebraic interpolation maps, exact Jacobian
determinants, complex Fréchet derivatives, and `(n!)`-to-`1` real-part Weyl-chamber change of
variables on `Fin n → ℂ` used in Neretin's evaluation of complex Selberg integrals:

1. **Primary and dual interpolation maps (`Polynomial`)**:
   `Polynomial.neretinPrimaryMap z` (`(x, y)` coordinates) and `Polynomial.neretinDualMap u`
   (`w` residue coordinates), polynomial reconstruction, partial-fraction evaluation,
   `sum_neretinDualW_eq_one`, `S_n`-orbit fiber characterizations, and surjectivity over
   `[IsAlgClosed K]`.
2. **Exact Jacobian determinants (`Matrix`)**:
   `Matrix.neretinPrimaryJacobianMatrix`, `Matrix.det_neretinPrimaryJacobianMatrix` (via Lagrange
   interpolation and Vandermonde matrices), `Matrix.neretinDualJacobianMatrix`, and
   `Matrix.det_neretinDualJacobianMatrix` (via `Matrix.det_cauchySubMatrix`).
3. **Complex Fréchet derivatives and Weyl-chamber change of variables (`Complex`)**:
   `Complex.hasFDerivAt_neretinPrimaryMap`, `Complex.hasFDerivAt_neretinDualMap`, real Jacobian
   determinants `‖det_ℂ‖ ^ 2`, `Complex.openRealPartChamber`, null complements, and
   `(m + 1)!`-to-`1` / `m!`-to-`1` change-of-variables theorems.

## Main declarations

* `Polynomial.neretinPrimaryX`, `Polynomial.neretinPrimaryY`, `Polynomial.neretinPrimaryMap`,
  `Polynomial.polynomial_prod_sub_eq_neretinPrimary`, `Polynomial.prod_add_eq_neretinPrimary_eval`,
  `Polynomial.neretinPrimaryMap_eq_iff_perm`, `Polynomial.neretinPrimaryMap_surjective`
* `Polynomial.neretinDualW`, `Polynomial.neretinDualMap`, `Polynomial.sum_neretinDualW_eq_one`,
  `Polynomial.polynomial_prod_sub_eq_neretinDual`, `Polynomial.neretinDualMap_eq_iff_perm`,
  `Polynomial.neretinDualMap_surjective`
* `Matrix.neretinPrimaryJacobianMatrix`, `Matrix.det_neretinPrimaryJacobianMatrix`,
  `Matrix.neretinDualJacobianMatrix`, `Matrix.det_neretinDualJacobianMatrix`
* `Complex.hasFDerivAt_neretinPrimaryMap`, `Complex.abs_det_fderiv_neretinPrimaryMap`,
  `Complex.hasFDerivAt_neretinDualMap`, `Complex.abs_det_fderiv_neretinDualMap`
* `Complex.openRealPartChamber`, `Complex.isOpen_openRealPartChamber`,
  `Complex.pairwise_disjoint_openRealPartChamber`,
  `Complex.volume_compl_iUnion_openRealPartChamber_eq_zero`,
  `Complex.volume_compl_image_neretinPrimaryMap_eq_zero`,
  `Complex.volume_compl_image_neretinDualMap_eq_zero`
* `Complex.integrable_neretinPrimaryMap_iff`, `Complex.lintegral_neretinPrimaryMap`,
  `Complex.integral_neretinPrimaryMap`, `Complex.integrable_neretinDualMap_iff`,
  `Complex.lintegral_neretinDualMap`, `Complex.integral_neretinDualMap`

## References

* Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, arXiv:2212.09112 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal BigOperators

/-! ### 1. Algebraic product helpers (private) -/

section Helpers

private theorem prod_sub_comm_pow {ι R : Type*} [CommRing R] (s : Finset ι) (a b : ι → R) :
    (∏ j ∈ s, (a j - b j)) = (-1 : R) ^ s.card * ∏ j ∈ s, (b j - a j) := by
  calc (∏ j ∈ s, (a j - b j)) = ∏ j ∈ s, (-1 : R) * (b j - a j) :=
        Finset.prod_congr rfl fun _ _ ↦ by ring
    _ = (-1 : R) ^ s.card * ∏ j ∈ s, (b j - a j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem prod_univ_erase_eq_prod_Ioi {α R : Type*} [Fintype α] [LinearOrder α]
    [LocallyFiniteOrderBot α] [LocallyFiniteOrderTop α] [DecidableEq α] [CommMonoid R]
    (f : α → α → R) :
    (∏ i : α, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : α, ∏ j ∈ Finset.Ioi i, f i j) * ∏ i : α, ∏ j ∈ Finset.Ioi i, f j i := by
  have huniv : ∀ i : α, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ i : α, Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    intro i; rw [Finset.disjoint_left]; intro j h1 h2
    exact lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  have hsplit : (∏ i : α, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : α, ∏ j ∈ Finset.Iio i, f i j) * ∏ i : α, ∏ j ∈ Finset.Ioi i, f i j := by
    simp_rw [huniv, Finset.prod_union (hdisj _), Finset.prod_mul_distrib]
  have hswap : (∏ i : α, ∏ j ∈ Finset.Iio i, f i j) = ∏ j : α, ∏ i ∈ Finset.Ioi j, f i j := by
    rw [Finset.prod_sigma' Finset.univ Finset.Iio f,
      Finset.prod_sigma' Finset.univ Finset.Ioi (fun i j ↦ f j i)]
    refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · simpa [Finset.mem_sigma] using hp
    · cases p₁; cases p₂; cases h; rfl
    · exact ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_sigma] using hq, rfl⟩
  rw [hsplit, hswap, mul_comm]

private theorem prod_Ioi_sub_comm {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)) =
      (-1 : R) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ]
    conv_rhs =>
      rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
      simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ]
    have hfront : (∏ j : Fin n, (x 0 - x j.succ)) =
        (-1 : R) ^ n * ∏ j : Fin n, (x j.succ - x 0) := by
      simpa only [Finset.card_fin] using
        prod_sub_comm_pow (Finset.univ : Finset (Fin n)) (fun _ ↦ x 0) (fun j ↦ x j.succ)
    have htail := ih (x ∘ Fin.succ); simp only [Function.comp_apply] at htail
    have hexp : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
      cases n with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
          Nat.add_mul_div_left _ _ (by norm_num)]; ring
    rw [hfront, htail, Nat.add_sub_cancel, ← hexp, pow_add]; ring

end Helpers

/-! ### 2. Lagrange and partial-fraction interpolation maps over a field -/

namespace Polynomial

section Interpolation

variable {K : Type*} [Field K]

/-- Primary Neretin coordinate `x_α`, defined for nodes `z : Fin m → K` and points
`u : Fin (m + 1) → K` as `-(∏ p, (u p - z α)) / ∏ β ≠ α, (z β - z α)`. -/
def neretinPrimaryX {m : ℕ} (z : Fin m → K) (u : Fin (m + 1) → K) (α : Fin m) : K :=
  -(∏ p : Fin (m + 1), (u p - z α)) / ∏ β ∈ Finset.univ.erase α, (z β - z α)

/-- Definitional unfolding of `Polynomial.neretinPrimaryX`. -/
theorem neretinPrimaryX_def {m : ℕ} (z : Fin m → K) (u : Fin (m + 1) → K) (α : Fin m) :
    neretinPrimaryX z u α =
      -(∏ p : Fin (m + 1), (u p - z α)) / ∏ β ∈ Finset.univ.erase α, (z β - z α) := rfl

/-- `Polynomial.neretinPrimaryX` is invariant under permutations of `u`. -/
@[simp]
theorem neretinPrimaryX_comp_perm {m : ℕ} (z : Fin m → K) (u : Fin (m + 1) → K)
    (σ : Equiv.Perm (Fin (m + 1))) (α : Fin m) :
    neretinPrimaryX z (u ∘ σ) α = neretinPrimaryX z u α := by
  simp only [neretinPrimaryX_def, Function.comp_apply]; rw [Equiv.prod_comp σ fun p ↦ u p - z α]

/-- Primary Neretin sum coordinate `y`, defined as `∑ p, u p - ∑ β, z β`. -/
def neretinPrimaryY {R : Type*} [CommRing R] {m : ℕ} (z : Fin m → R) (u : Fin (m + 1) → R) : R :=
  (∑ p : Fin (m + 1), u p) - ∑ β : Fin m, z β

/-- Definitional unfolding of `Polynomial.neretinPrimaryY`. -/
theorem neretinPrimaryY_def {R : Type*} [CommRing R] {m : ℕ} (z : Fin m → R)
    (u : Fin (m + 1) → R) : neretinPrimaryY z u = (∑ p : Fin (m + 1), u p) - ∑ β : Fin m, z β :=
  rfl

/-- `Polynomial.neretinPrimaryY` is invariant under permutations of `u`. -/
@[simp]
theorem neretinPrimaryY_comp_perm {R : Type*} [CommRing R] {m : ℕ} (z : Fin m → R)
    (u : Fin (m + 1) → R) (σ : Equiv.Perm (Fin (m + 1))) :
    neretinPrimaryY z (u ∘ σ) = neretinPrimaryY z u := by
  simp only [neretinPrimaryY_def, Function.comp_apply]; rw [Equiv.sum_comp σ u]

/-- The primary Neretin interpolation map `(u_0, …, u_m) ↦ (x_0, …, x_{m-1}, y)` on
`Fin (m + 1) → K`. -/
def neretinPrimaryMap {m : ℕ} (z : Fin m → K) (u : Fin (m + 1) → K) : Fin (m + 1) → K :=
  Fin.snoc (neretinPrimaryX z u) (neretinPrimaryY z u)

/-- Definitional unfolding of `Polynomial.neretinPrimaryMap`. -/
theorem neretinPrimaryMap_def {m : ℕ} (z : Fin m → K) (u : Fin (m + 1) → K) :
    neretinPrimaryMap z u = Fin.snoc (neretinPrimaryX z u) (neretinPrimaryY z u) := rfl

@[simp, grind =]
theorem neretinPrimaryMap_apply_castSucc {m : ℕ} (z : Fin m → K) (u : Fin (m + 1) → K)
    (α : Fin m) : neretinPrimaryMap z u α.castSucc = neretinPrimaryX z u α := by
  simp [neretinPrimaryMap_def]

@[simp, grind =]
theorem neretinPrimaryMap_apply_last {m : ℕ} (z : Fin m → K) (u : Fin (m + 1) → K) :
    neretinPrimaryMap z u (Fin.last m) = neretinPrimaryY z u := by
  simp [neretinPrimaryMap_def]

/-- `Polynomial.neretinPrimaryMap z` is invariant under permutations of `u`. -/
@[simp]
theorem neretinPrimaryMap_comp_perm {m : ℕ} (z : Fin m → K) (u : Fin (m + 1) → K)
    (σ : Equiv.Perm (Fin (m + 1))) : neretinPrimaryMap z (u ∘ σ) = neretinPrimaryMap z u := by
  ext i; refine Fin.lastCases ?_ (fun α ↦ ?_) i <;> simp

private theorem exists_ofFn_prod_X_sub_C {P : K[X]} {n : ℕ}
    (hM : P.Monic) (hdeg : P.natDegree = n) (hsp : P.Splits) :
    ∃ u : Fin n → K, P = ∏ p : Fin n, (X - C (u p)) := by
  have hlen : P.roots.toList.length = n := by
    simpa [Multiset.length_toList] using (splits_iff_card_roots.mp hsp).trans hdeg
  let u : Fin n → K := fun p ↦ P.roots.toList[p.val]'(hlen ▸ p.isLt)
  have hlist : List.ofFn u = P.roots.toList :=
    List.ext_get (by simp [hlen]) fun i _ _ ↦ by simp [u]
  refine ⟨u, ?_⟩
  rw [hsp.eq_prod_roots_of_monic hM, ← Multiset.coe_toList P.roots, ← hlist, Multiset.map_coe,
    Multiset.prod_coe, List.map_ofFn, Function.comp_def, List.prod_ofFn]

private theorem exists_perm_of_prod_X_sub_C_eq {n : ℕ} {u v : Fin n → K}
    (h : ∏ p : Fin n, (X - C (u p)) = ∏ p : Fin n, (X - C (v p))) :
    ∃ σ : Equiv.Perm (Fin n), u = v ∘ σ := by
  have hroots := congrArg Polynomial.roots h
  have hroots_eq : ∀ w : Fin n → K,
      (∏ p : Fin n, (X - C (w p))).roots = ↑(List.ofFn w) := fun w ↦ by
    rw [← List.prod_ofFn]
    have hmap : (List.ofFn fun p ↦ X - C (w p)) = (List.ofFn w).map (fun a ↦ X - C a) := by
      simp [List.map_ofFn, Function.comp_def]
    rw [hmap, ← Multiset.prod_coe, ← Multiset.map_coe, roots_multiset_prod_X_sub_C]
  rw [hroots_eq u, hroots_eq v, ← Sym.coe_ofFn u, ← Sym.coe_ofFn v] at hroots
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp (Sym.coe_injective hroots.symm); exact ⟨σ, hσ.symm⟩

private theorem monic_neretinPrimaryPoly {m : ℕ} (z x : Fin m → K) (y : K) :
    let P : K[X] := (X - C y) * (∏ β : Fin m, (X - C (z β))) -
      ∑ α : Fin m, C (x α) * ∏ β ∈ Finset.univ.erase α, (X - C (z β))
    P.Monic ∧ P.natDegree = m + 1 ∧ P.coeff m = -(y + ∑ β : Fin m, z β) := by
  intro P; let Q : K[X] := (X - C y) * ∏ β : Fin m, (X - C (z β))
  let S : K[X] := ∑ α : Fin m, C (x α) * ∏ β ∈ Finset.univ.erase α, (X - C (z β))
  have hQ_eq : Q = ∏ i : Fin (m + 1), (X - C (Fin.snoc z y i)) := by
    rw [Fin.prod_univ_castSucc]; simp [Q, mul_comm]
  have hQ_monic : Q.Monic := hQ_eq ▸ monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ_natDeg : Q.natDegree = m + 1 := by
    rw [hQ_eq, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
  have hQ_deg : Q.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ_monic.ne_zero, hQ_natDeg]
  have hQ_coeff : Q.coeff m = -(y + ∑ β : Fin m, z β) := by
    have h := prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (m + 1)))
      (Fin.snoc z y) (by simp)
    simp only [Finset.card_fin, Nat.add_sub_cancel, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last] at h
    rw [← hQ_eq] at h; rw [h]; ring
  cases m with
  | zero =>
    have hP : P = X - C y := by simp [P]
    refine ⟨?_, ?_, ?_⟩ <;> simp [hP, monic_X_sub_C]
  | succ k =>
    have hS_deg : S.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe _)]; intro α _
      have hpm : (∏ β ∈ Finset.univ.erase α, (X - C (z β))).Monic :=
        monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
      have hpdeg : (∏ β ∈ Finset.univ.erase α, (X - C (z β))).degree = (k : WithBot ℕ) := by
        rw [degree_eq_natDegree hpm.ne_zero, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
        simp [Finset.card_erase_of_mem]
      calc (C (x α) * ∏ β ∈ Finset.univ.erase α, (X - C (z β))).degree
          ≤ (C (x α)).degree + (∏ β ∈ Finset.univ.erase α, (X - C (z β))).degree :=
            degree_mul_le _ _
        _ ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le hpdeg.le
        _ < ((k + 1 : ℕ) : WithBot ℕ) := by
          rw [zero_add]; exact WithBot.coe_lt_coe.mpr k.lt_succ_self
    have hS_lt_Q : S.degree < Q.degree :=
      hQ_deg ▸ lt_trans hS_deg (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    have hP_natDeg : P.natDegree = k + 1 + 1 :=
      natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt hS_lt_Q).trans hQ_deg)
    have hS_coeff : S.coeff (k + 1) = 0 :=
      coeff_eq_zero_of_degree_lt (by simpa [Nat.cast_withBot] using hS_deg)
    refine ⟨hQ_monic.sub_of_left hS_lt_Q, hP_natDeg, ?_⟩
    change (Q - S).coeff (k + 1) = -(y + ∑ β : Fin (k + 1), z β)
    rw [coeff_sub, hS_coeff, sub_zero, hQ_coeff]

private theorem neretinPrimaryX_eval_at {m : ℕ} {z : Fin m → K} (hz : Function.Injective z)
    (u : Fin (m + 1) → K) (x : Fin m → K) (y : K) (γ : Fin m) :
    ((X - C y) * ∏ β : Fin m, (X - C (z β)) -
        ∑ α : Fin m, C (x α) * ∏ β ∈ Finset.univ.erase α, (X - C (z β))).eval (z γ) =
      (∏ p : Fin (m + 1), (X - C (u p))).eval (z γ) ↔ x γ = neretinPrimaryX z u γ := by
  have hZ : (∏ β : Fin m, (X - C (z β))).eval (z γ) = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ γ) (by simp)
  have hS : (∑ α : Fin m, C (x α) * ∏ β ∈ Finset.univ.erase α, (X - C (z β))).eval (z γ) =
      x γ * ∏ β ∈ Finset.univ.erase γ, (z γ - z β) := by
    rw [eval_finsetSum, Finset.sum_eq_single γ]
    · simp [eval_prod]
    · intro α _ hαγ; rw [eval_mul, eval_prod, mul_eq_zero]
      exact Or.inr (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hαγ.symm, Finset.mem_univ γ⟩)
        (by simp))
    · intro hmem; exact absurd (Finset.mem_univ γ) hmem
  have hden_sign : (∏ β ∈ Finset.univ.erase γ, (z γ - z β)) =
      (-1 : K) ^ (m - 1) * ∏ β ∈ Finset.univ.erase γ, (z β - z γ) := by
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ γ), Finset.card_fin] using
      prod_sub_comm_pow (Finset.univ.erase γ) (fun _ ↦ z γ) z
  have hnum_sign : (∏ p : Fin (m + 1), (z γ - u p)) =
      (-1 : K) ^ (m + 1) * ∏ p : Fin (m + 1), (u p - z γ) := by
    simpa only [Finset.card_fin] using
      prod_sub_comm_pow (Finset.univ : Finset (Fin (m + 1))) (fun _ ↦ z γ) u
  have hm_pos : 0 < m := Fin.pos γ
  have hpow : (-1 : K) ^ (m + 1) = (-1 : K) ^ (m - 1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; simp
  have hden_ne : (∏ β ∈ Finset.univ.erase γ, (z β - z γ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun β hβ ↦ sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hβ))
  have hpow_ne : (-1 : K) ^ (m - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  simp only [eval_sub, eval_mul, hZ, mul_zero, zero_sub, hS, hden_sign, eval_prod, eval_X, eval_C,
    hnum_sign, hpow, neretinPrimaryX_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hden_ne]⟩
  have h1 : -(x γ * ∏ β ∈ Finset.univ.erase γ, (z β - z γ)) = ∏ p : Fin (m + 1), (u p - z γ) :=
    mul_left_cancel₀ hpow_ne (by linear_combination h)
  field_simp [hden_ne]; linear_combination -h1

/-- Polynomial reconstruction for the primary Neretin interpolation map: when `z` is injective,
`∏ p, (X - C (u p))` is uniquely recovered from `neretinPrimaryX z u` and `neretinPrimaryY z u`. -/
theorem polynomial_prod_sub_eq_neretinPrimary {m : ℕ} {z : Fin m → K}
    (hz : Function.Injective z) (u : Fin (m + 1) → K) :
    ∏ p : Fin (m + 1), (X - C (u p)) =
      (X - C (neretinPrimaryY z u)) * (∏ β : Fin m, (X - C (z β))) -
        ∑ α : Fin m, C (neretinPrimaryX z u α) *
          ∏ β ∈ Finset.univ.erase α, (X - C (z β)) := by
  let P : K[X] := ∏ p : Fin (m + 1), (X - C (u p))
  let R : K[X] := (X - C (neretinPrimaryY z u)) * (∏ β : Fin m, (X - C (z β))) -
    ∑ α : Fin m, C (neretinPrimaryX z u α) * ∏ β ∈ Finset.univ.erase α, (X - C (z β))
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hP_natDeg : P.natDegree = m + 1 := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
  have hP_coeff : P.coeff m = -∑ p : Fin (m + 1), u p := by
    simpa [P] using prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (m + 1))) u (by simp)
  obtain ⟨hR_monic, hR_natDeg, hR_coeff⟩ :=
    monic_neretinPrimaryPoly z (neretinPrimaryX z u) (neretinPrimaryY z u)
  have hdeg_lt : (P - R).degree < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_fin, degree_lt_iff_coeff_zero]; intro k hk; rw [coeff_sub, sub_eq_zero]
    rcases lt_trichotomy k (m + 1) with hk_lt | rfl | hk_gt
    · obtain rfl : k = m := by omega
      rw [hP_coeff, hR_coeff, neretinPrimaryY_def]; ring
    · have h1 := hP_monic.coeff_natDegree; rw [hP_natDeg] at h1
      have h2 := hR_monic.coeff_natDegree; rw [hR_natDeg] at h2; rw [h1, h2]
    · rw [coeff_eq_zero_of_natDegree_lt (hP_natDeg ▸ hk_gt),
        coeff_eq_zero_of_natDegree_lt (hR_natDeg ▸ hk_gt)]
  exact eq_of_degree_sub_lt_of_eval_index_eq Finset.univ hz.injOn hdeg_lt fun γ _ ↦
    ((neretinPrimaryX_eval_at hz u (neretinPrimaryX z u) (neretinPrimaryY z u) γ).mpr rfl).symm

/-- Partial-fraction evaluation of `∏ p, (u p + a)` in primary Neretin coordinates. -/
theorem prod_add_eq_neretinPrimary_eval {m : ℕ} {z : Fin m → K}
    (hz : Function.Injective z) (u : Fin (m + 1) → K) {a : K}
    (ha : ∀ β : Fin m, z β + a ≠ 0) :
    (∏ p : Fin (m + 1), (u p + a)) =
      (a + neretinPrimaryY z u - ∑ α : Fin m, neretinPrimaryX z u α / (z α + a)) *
        ∏ α : Fin m, (z α + a) := by
  have heval := congrArg (Polynomial.eval (-a)) (polynomial_prod_sub_eq_neretinPrimary hz u)
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_mul, eval_finsetSum] at heval
  have hflip : ∀ {n : ℕ} (w : Fin n → K),
      (∏ i : Fin n, (-a - w i)) = (-1 : K) ^ n * ∏ i : Fin n, (w i + a) := fun {n} w ↦ by
    calc (∏ i : Fin n, (-a - w i)) = ∏ i : Fin n, (-1 : K) * (w i + a) :=
          Finset.prod_congr rfl fun _ _ ↦ by ring
      _ = (-1 : K) ^ n * ∏ i : Fin n, (w i + a) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hsum : (∑ α : Fin m, neretinPrimaryX z u α * ∏ β ∈ Finset.univ.erase α, (-a - z β)) =
      (-1 : K) ^ (m + 1) * ((∑ α : Fin m, neretinPrimaryX z u α / (z α + a)) *
        ∏ β : Fin m, (z β + a)) := by
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hm_pos : 0 < m := Fin.pos α
    have herase : (∏ β ∈ Finset.univ.erase α, (-a - z β)) =
        (-1 : K) ^ (m - 1) * ∏ β ∈ Finset.univ.erase α, (z β + a) := by
      calc (∏ β ∈ Finset.univ.erase α, (-a - z β)) =
            ∏ β ∈ Finset.univ.erase α, (-1 : K) * (z β + a) :=
          Finset.prod_congr rfl fun _ _ ↦ by ring
        _ = (-1 : K) ^ (m - 1) * ∏ β ∈ Finset.univ.erase α, (z β + a) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_fin]
    have hmul_prod : (z α + a) * ∏ β ∈ Finset.univ.erase α, (z β + a) = ∏ β : Fin m, (z β + a) :=
      Finset.mul_prod_erase Finset.univ (fun β ↦ z β + a) (Finset.mem_univ α)
    have hpow : (-1 : K) ^ (m + 1) = (-1 : K) ^ (m - 1) := by
      rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; simp
    have hza := ha α; rw [herase, ← hmul_prod, ← hpow]; field_simp [hza]
  rw [hflip u, hflip z, hsum] at heval
  have hrhs : (-a - neretinPrimaryY z u) * ((-1 : K) ^ m * ∏ β : Fin m, (z β + a)) -
      (-1 : K) ^ (m + 1) * ((∑ α : Fin m, neretinPrimaryX z u α / (z α + a)) *
        ∏ β : Fin m, (z β + a)) =
      (-1 : K) ^ (m + 1) * ((a + neretinPrimaryY z u -
        ∑ α : Fin m, neretinPrimaryX z u α / (z α + a)) * ∏ β : Fin m, (z β + a)) := by
    rw [pow_succ]; ring
  rw [hrhs] at heval; exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) heval

/-- Two tuples `u, v : Fin (m + 1) → K` have the same image under `Polynomial.neretinPrimaryMap z`
(for injective `z`) if and only if they differ by a coordinate permutation. -/
theorem neretinPrimaryMap_eq_iff_perm {m : ℕ} {z : Fin m → K}
    (hz : Function.Injective z) (u v : Fin (m + 1) → K) :
    neretinPrimaryMap z u = neretinPrimaryMap z v ↔
      ∃ σ : Equiv.Perm (Fin (m + 1)), u = v ∘ σ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ neretinPrimaryMap_comp_perm z v σ⟩
  have hx : neretinPrimaryX z u = neretinPrimaryX z v := by ext α; simpa using congrFun h α.castSucc
  have hy : neretinPrimaryY z u = neretinPrimaryY z v := by simpa using congrFun h (Fin.last m)
  refine exists_perm_of_prod_X_sub_C_eq ?_
  rw [polynomial_prod_sub_eq_neretinPrimary hz u, polynomial_prod_sub_eq_neretinPrimary hz v,
    hx, hy]

/-- Over an algebraically closed field, `Polynomial.neretinPrimaryMap z` is surjective whenever `z`
is injective. -/
theorem neretinPrimaryMap_surjective [IsAlgClosed K] {m : ℕ} {z : Fin m → K}
    (hz : Function.Injective z) : Function.Surjective (neretinPrimaryMap z) := by
  intro w; let x : Fin m → K := fun α ↦ w α.castSucc; let y : K := w (Fin.last m)
  let P : K[X] := (X - C y) * (∏ β : Fin m, (X - C (z β))) -
    ∑ α : Fin m, C (x α) * ∏ β ∈ Finset.univ.erase α, (X - C (z β))
  obtain ⟨hP_monic, hP_natDeg, hP_coeff⟩ := monic_neretinPrimaryPoly z x y
  obtain ⟨u, hu_prod⟩ := exists_ofFn_prod_X_sub_C hP_monic hP_natDeg (IsAlgClosed.splits P)
  refine ⟨u, ?_⟩; ext i; refine Fin.lastCases ?_ (fun γ ↦ ?_) i
  · rw [neretinPrimaryMap_apply_last, neretinPrimaryY_def]
    have hcoeff_prod : (∏ p : Fin (m + 1), (X - C (u p))).coeff m = -∑ p : Fin (m + 1), u p := by
      simpa using prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (m + 1))) u (by simp)
    have hcoeff : ((X - C y) * (∏ β : Fin m, (X - C (z β))) -
        ∑ α : Fin m, C (x α) * ∏ β ∈ Finset.univ.erase α, (X - C (z β))).coeff m =
        -∑ p : Fin (m + 1), u p := by rw [hu_prod]; exact hcoeff_prod
    rw [hP_coeff] at hcoeff; change (∑ p, u p) - ∑ β, z β = y; linear_combination hcoeff
  · rw [neretinPrimaryMap_apply_castSucc]
    exact ((neretinPrimaryX_eval_at hz u x y γ).mp (congrArg (Polynomial.eval (z γ)) hu_prod)).symm

/-- Dual Neretin coordinate `w_p`, defined for `u : Fin (m + 1) → K` and `z : Fin m → K`
as `(∏ α, (z α - u p)) / ∏ q ≠ p, (u q - u p)`. -/
def neretinDualW {m : ℕ} (u : Fin (m + 1) → K) (z : Fin m → K) (p : Fin (m + 1)) : K :=
  (∏ α : Fin m, (z α - u p)) / ∏ q ∈ Finset.univ.erase p, (u q - u p)

/-- Definitional unfolding of `Polynomial.neretinDualW`. -/
theorem neretinDualW_def {m : ℕ} (u : Fin (m + 1) → K) (z : Fin m → K) (p : Fin (m + 1)) :
    neretinDualW u z p =
      (∏ α : Fin m, (z α - u p)) / ∏ q ∈ Finset.univ.erase p, (u q - u p) := rfl

/-- `Polynomial.neretinDualW` is invariant under permutations of `z`. -/
@[simp]
theorem neretinDualW_comp_perm {m : ℕ} (u : Fin (m + 1) → K) (z : Fin m → K)
    (σ : Equiv.Perm (Fin m)) (p : Fin (m + 1)) :
    neretinDualW u (z ∘ σ) p = neretinDualW u z p := by
  simp only [neretinDualW_def, Function.comp_apply]; rw [Equiv.prod_comp σ fun α ↦ z α - u p]

/-- The dual Neretin interpolation map `z ↦ (w_0, …, w_{m-1})` on `Fin m → K`. -/
def neretinDualMap {m : ℕ} (u : Fin (m + 1) → K) (z : Fin m → K) : Fin m → K :=
  fun α : Fin m ↦ neretinDualW u z α.castSucc

/-- Definitional unfolding of `Polynomial.neretinDualMap`. -/
theorem neretinDualMap_def {m : ℕ} (u : Fin (m + 1) → K) (z : Fin m → K) :
    neretinDualMap u z = fun α : Fin m ↦ neretinDualW u z α.castSucc := rfl

@[simp, grind =]
theorem neretinDualMap_apply {m : ℕ} (u : Fin (m + 1) → K) (z : Fin m → K) (α : Fin m) :
    neretinDualMap u z α = neretinDualW u z α.castSucc := rfl

/-- `Polynomial.neretinDualMap u` is invariant under permutations of `z`. -/
@[simp]
theorem neretinDualMap_comp_perm {m : ℕ} (u : Fin (m + 1) → K) (z : Fin m → K)
    (σ : Equiv.Perm (Fin m)) : neretinDualMap u (z ∘ σ) = neretinDualMap u z := by ext α; simp

private theorem degree_and_coeff_neretinDualPoly {m : ℕ} (u w : Fin (m + 1) → K) :
    let Q : K[X] := ∑ p : Fin (m + 1), C (w p) * ∏ q ∈ Finset.univ.erase p, (X - C (u q))
    Q.degree ≤ (m : WithBot ℕ) ∧ Q.coeff m = ∑ p : Fin (m + 1), w p := by
  intro Q
  have hterm_monic : ∀ p : Fin (m + 1), (∏ q ∈ Finset.univ.erase p, (X - C (u q))).Monic :=
    fun p ↦ monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hterm_natDeg : ∀ p : Fin (m + 1),
      (∏ q ∈ Finset.univ.erase p, (X - C (u q))).natDegree = m := fun p ↦ by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp [Finset.card_erase_of_mem]
  have hdeg : Q.degree ≤ (m : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans (Finset.sup_le fun p _ ↦ (degree_mul_le _ _).trans ?_)
    rw [degree_eq_natDegree (hterm_monic p).ne_zero, hterm_natDeg p]
    exact (add_le_add degree_C_le le_rfl).trans (by simp)
  have hcoeff : Q.coeff m = ∑ p : Fin (m + 1), w p := by
    rw [finsetSum_coeff]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hm := (hterm_monic p).coeff_natDegree; rw [hterm_natDeg p] at hm
    rw [coeff_C_mul, hm, mul_one]
  exact ⟨hdeg, hcoeff⟩

private theorem neretinDualW_eval_at {m : ℕ} {u : Fin (m + 1) → K} (hu : Function.Injective u)
    (w : Fin (m + 1) → K) (z : Fin m → K) (r : Fin (m + 1)) :
    (∑ p : Fin (m + 1), C (w p) * ∏ q ∈ Finset.univ.erase p, (X - C (u q))).eval (u r) =
      (∏ α : Fin m, (X - C (z α))).eval (u r) ↔ w r = neretinDualW u z r := by
  have hQ_eval :
      (∑ p : Fin (m + 1), C (w p) * ∏ q ∈ Finset.univ.erase p, (X - C (u q))).eval (u r) =
        (-1 : K) ^ m * w r * ∏ q ∈ Finset.univ.erase r, (u q - u r) := by
    rw [eval_finsetSum, Finset.sum_eq_single r]
    · have hsign : (∏ q ∈ Finset.univ.erase r, (u r - u q)) =
          (-1 : K) ^ m * ∏ q ∈ Finset.univ.erase r, (u q - u r) := by
        simpa only [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin,
          Nat.add_sub_cancel] using prod_sub_comm_pow (Finset.univ.erase r) (fun _ ↦ u r) u
      simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, hsign]; ring
    · intro p _ hpr; rw [eval_mul, eval_prod, mul_eq_zero]
      exact Or.inr (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hpr.symm, Finset.mem_univ r⟩)
        (by simp))
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  have hnum_sign : (∏ α : Fin m, (u r - z α)) = (-1 : K) ^ m * ∏ α : Fin m, (z α - u r) := by
    simpa only [Finset.card_fin] using
      prod_sub_comm_pow (Finset.univ : Finset (Fin m)) (fun _ ↦ u r) z
  have hP_eval : (∏ α : Fin m, (X - C (z α))).eval (u r) = ∏ α : Fin m, (u r - z α) := by
    simp [eval_prod]
  have hden_ne : (∏ q ∈ Finset.univ.erase r, (u q - u r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ sub_ne_zero.mpr (hu.ne (Finset.ne_of_mem_erase hq))
  have hpow_ne : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  rw [hQ_eval, hP_eval, hnum_sign, neretinDualW_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hden_ne]⟩
  have h1 : w r * ∏ q ∈ Finset.univ.erase r, (u q - u r) = ∏ α : Fin m, (z α - u r) :=
    mul_left_cancel₀ hpow_ne (by linear_combination h)
  field_simp [hden_ne]; exact h1

/-- Polynomial reconstruction for the dual Neretin interpolation map: when `u` is injective,
`∏ α, (X - C (z α))` is the Lagrange partial-fraction sum over `u` with weights
`neretinDualW u z p`. -/
theorem polynomial_prod_sub_eq_neretinDual {m : ℕ} {u : Fin (m + 1) → K}
    (hu : Function.Injective u) (z : Fin m → K) :
    ∏ α : Fin m, (X - C (z α)) =
      ∑ p : Fin (m + 1), C (neretinDualW u z p) *
        ∏ q ∈ Finset.univ.erase p, (X - C (u q)) := by
  let P : K[X] := ∏ α : Fin m, (X - C (z α))
  let Q : K[X] := ∑ p : Fin (m + 1), C (neretinDualW u z p) *
    ∏ q ∈ Finset.univ.erase p, (X - C (u q))
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hP_natDeg : P.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
  have hP_deg_lt : P.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Finset.card_fin, degree_eq_natDegree hP_monic.ne_zero, hP_natDeg, Nat.cast_withBot,
      Nat.cast_withBot]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
  have hQ_deg_lt : Q.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Finset.card_fin, Nat.cast_withBot]
    exact lt_of_le_of_lt (degree_and_coeff_neretinDualPoly u (neretinDualW u z)).1
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
  exact eq_of_degrees_lt_of_eval_index_eq Finset.univ hu.injOn hP_deg_lt hQ_deg_lt fun r _ ↦
    ((neretinDualW_eval_at hu (neretinDualW u z) z r).mpr rfl).symm

/-- The dual Neretin coordinates `neretinDualW u z p` sum to `1` whenever `u` is injective. -/
theorem sum_neretinDualW_eq_one {m : ℕ} {u : Fin (m + 1) → K}
    (hu : Function.Injective u) (z : Fin m → K) :
    ∑ p : Fin (m + 1), neretinDualW u z p = 1 := by
  have hpoly := congrArg (fun p : K[X] ↦ p.coeff m) (polynomial_prod_sub_eq_neretinDual hu z)
  have hP_monic : (∏ α : Fin m, (X - C (z α))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hP_natDeg : (∏ α : Fin m, (X - C (z α))).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
  have hlhs := hP_monic.coeff_natDegree; rw [hP_natDeg] at hlhs
  rw [hlhs, (degree_and_coeff_neretinDualPoly u (neretinDualW u z)).2] at hpoly; exact hpoly.symm

/-- Two tuples `z, w : Fin m → K` have the same image under `Polynomial.neretinDualMap u`
(for injective `u`) if and only if they differ by a coordinate permutation. -/
theorem neretinDualMap_eq_iff_perm {m : ℕ} {u : Fin (m + 1) → K}
    (hu : Function.Injective u) (z w : Fin m → K) :
    neretinDualMap u z = neretinDualMap u w ↔ ∃ σ : Equiv.Perm (Fin m), z = w ∘ σ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ neretinDualMap_comp_perm u w σ⟩
  have hw_eq : neretinDualW u z = neretinDualW u w := by
    ext p; refine Fin.lastCases ?_ (fun α ↦ congrFun h α) p
    have hz_sum := sum_neretinDualW_eq_one hu z; have hw_sum := sum_neretinDualW_eq_one hu w
    rw [Fin.sum_univ_castSucc] at hz_sum hw_sum
    have hsum_cast : (∑ α : Fin m, neretinDualW u z α.castSucc) =
        ∑ α : Fin m, neretinDualW u w α.castSucc := Finset.sum_congr rfl fun α _ ↦ congrFun h α
    linear_combination hz_sum - hw_sum - hsum_cast
  refine exists_perm_of_prod_X_sub_C_eq ?_
  rw [polynomial_prod_sub_eq_neretinDual hu z, polynomial_prod_sub_eq_neretinDual hu w, hw_eq]

/-- Over an algebraically closed field, `Polynomial.neretinDualMap u` is surjective whenever `u` is
injective. -/
theorem neretinDualMap_surjective [IsAlgClosed K] {m : ℕ} {u : Fin (m + 1) → K}
    (hu : Function.Injective u) : Function.Surjective (neretinDualMap u) := by
  intro w₀; let w : Fin (m + 1) → K := Fin.snoc w₀ (1 - ∑ α : Fin m, w₀ α)
  have hw_sum : ∑ p : Fin (m + 1), w p = 1 := by rw [Fin.sum_univ_castSucc]; simp [w]
  let Q : K[X] := ∑ p : Fin (m + 1), C (w p) * ∏ q ∈ Finset.univ.erase p, (X - C (u q))
  obtain ⟨hQ_deg_le, hQ_coeff⟩ := degree_and_coeff_neretinDualPoly u w; rw [hw_sum] at hQ_coeff
  have hQ_natDeg : Q.natDegree = m :=
    le_antisymm (natDegree_le_of_degree_le hQ_deg_le)
      (le_natDegree_of_ne_zero (by rw [hQ_coeff]; exact one_ne_zero))
  have hQ_monic : Q.Monic := by rw [Monic, leadingCoeff, hQ_natDeg, hQ_coeff]
  obtain ⟨z, hz_prod⟩ := exists_ofFn_prod_X_sub_C hQ_monic hQ_natDeg (IsAlgClosed.splits Q)
  refine ⟨z, ?_⟩; ext α; rw [neretinDualMap_apply]
  have h := (neretinDualW_eval_at hu w z α.castSucc).mp
    (congrArg (Polynomial.eval (u α.castSucc)) hz_prod)
  simpa [w] using h.symm

end Interpolation

end Polynomial

/-! ### 3. Exact Jacobian matrices and determinants -/

namespace Matrix

section Jacobian

open scoped Polynomial

variable {K : Type*} [Field K]

/-- The `(m + 1) × (m + 1)` Jacobian matrix of `Polynomial.neretinPrimaryMap z` at `u`, whose
`α.castSucc` rows contain `-(∏ q ≠ p, (u q - z α)) / ∏ β ≠ α, (z β - z α)` and whose last row
is identically `1`. -/
def neretinPrimaryJacobianMatrix {m : ℕ} (z : Fin m → K) (u : Fin (m + 1) → K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of (Fin.snoc
    (fun α p ↦ -(∏ q ∈ Finset.univ.erase p, (u q - z α)) /
      ∏ β ∈ Finset.univ.erase α, (z β - z α))
    (fun _ ↦ 1))

/-- Definitional unfolding of `Matrix.neretinPrimaryJacobianMatrix`. -/
theorem neretinPrimaryJacobianMatrix_def {m : ℕ} (z : Fin m → K) (u : Fin (m + 1) → K) :
    neretinPrimaryJacobianMatrix z u = Matrix.of (Fin.snoc
      (fun α p ↦ -(∏ q ∈ Finset.univ.erase p, (u q - z α)) /
        ∏ β ∈ Finset.univ.erase α, (z β - z α))
      (fun _ ↦ 1)) := rfl

@[simp, grind =]
theorem neretinPrimaryJacobianMatrix_apply_castSucc {m : ℕ} (z : Fin m → K)
    (u : Fin (m + 1) → K) (α : Fin m) (p : Fin (m + 1)) :
    neretinPrimaryJacobianMatrix z u α.castSucc p =
      -(∏ q ∈ Finset.univ.erase p, (u q - z α)) / ∏ β ∈ Finset.univ.erase α, (z β - z α) := by
  simp [neretinPrimaryJacobianMatrix_def]

@[simp, grind =]
theorem neretinPrimaryJacobianMatrix_apply_last {m : ℕ} (z : Fin m → K)
    (u : Fin (m + 1) → K) (p : Fin (m + 1)) :
    neretinPrimaryJacobianMatrix z u (Fin.last m) p = 1 := by
  simp [neretinPrimaryJacobianMatrix_def]

private theorem det_neretinPrimaryNumerator {m : ℕ} (z : Fin m → K) {u : Fin (m + 1) → K}
    (hu : Function.Injective u) :
    (Matrix.of (Fin.snoc (fun α p ↦ ∏ q ∈ Finset.univ.erase p, (z α - u q))
      (fun _ ↦ 1))).det =
      (vandermonde z).det * ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q) := by
  classical
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of (Fin.snoc
    (fun α p ↦ ∏ q ∈ Finset.univ.erase p, (z α - u q)) (fun _ ↦ 1))
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun p k ↦
    u p ^ (k : ℕ) / ∏ q ∈ Finset.univ.erase p, (u p - u q)
  have hlagrange : ∀ k : Fin (m + 1), (Polynomial.X ^ (k : ℕ) : K[X]) = ∑ p : Fin (m + 1),
      Polynomial.C (u p ^ (k : ℕ) / ∏ q ∈ Finset.univ.erase p, (u p - u q)) *
        ∏ q ∈ Finset.univ.erase p, (Polynomial.X - Polynomial.C (u q)) := fun k ↦ by
    have hdeg_lt : ((Polynomial.X ^ (k : ℕ) : K[X])).degree <
        (Finset.univ : Finset (Fin (m + 1))).card := by
      rw [Finset.card_fin, Polynomial.degree_X_pow, Nat.cast_withBot, Nat.cast_withBot]
      exact WithBot.coe_lt_coe.mpr k.isLt
    have h := Lagrange.eq_interpolate (s := Finset.univ) (v := u) hu.injOn hdeg_lt
    rw [Lagrange.interpolate_apply] at h; conv_lhs => rw [h]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.basis, Lagrange.basisDivisor,
      Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← map_prod, ← mul_assoc,
      ← Polynomial.C_mul, div_eq_mul_inv]
  have hNW_cast : ∀ (α : Fin m) (k : Fin (m + 1)), (N * W) α.castSucc k = z α ^ (k : ℕ) := by
    intro α k; have heval := congrArg (Polynomial.eval (z α)) (hlagrange k)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub] at heval
    rw [Matrix.mul_apply]; convert heval.symm using 2 with p _
    simp only [N, W, Matrix.of_apply, Fin.snoc_castSucc]; ring
  have hNW_last : ∀ k : Fin (m + 1),
      (N * W) (Fin.last m) k = if k = Fin.last m then 1 else 0 := fun k ↦ by
    have hcoeff := congrArg (fun p : K[X] ↦ p.coeff m) (hlagrange k)
    have hlhs : (Polynomial.X ^ (k : ℕ) : K[X]).coeff m = if k = Fin.last m then 1 else 0 := by
      rw [Polynomial.coeff_X_pow]; by_cases hk : k = Fin.last m
      · subst hk; simp
      · have hne : m ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm); simp [hk, hne]
    have hrhs : (∑ p : Fin (m + 1),
        Polynomial.C (u p ^ (k : ℕ) / ∏ q ∈ Finset.univ.erase p, (u p - u q)) *
          ∏ q ∈ Finset.univ.erase p, (Polynomial.X - Polynomial.C (u q))).coeff m =
        (N * W) (Fin.last m) k := by
      rw [Polynomial.finsetSum_coeff, Matrix.mul_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hpm : (∏ q ∈ Finset.univ.erase p, (Polynomial.X - Polynomial.C (u q))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hpdeg : (∏ q ∈ Finset.univ.erase p, (Polynomial.X - Polynomial.C (u q))).natDegree =
          m := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp [Finset.card_erase_of_mem]
      have hm := hpm.coeff_natDegree; rw [hpdeg] at hm
      rw [Polynomial.coeff_C_mul, hm, mul_one]; simp [N, W]
    rw [hlhs, hrhs] at hcoeff; exact hcoeff.symm
  have hNW_det : (N * W).det = (vandermonde z).det := by
    rw [Matrix.det_succ_row _ (Fin.last m), Finset.sum_eq_single (Fin.last m)]
    · have hsub : (N * W).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
          vandermonde z := by ext α β; simp [Fin.succAbove_last, hNW_cast]
      rw [hNW_last, hsub]; simp [← two_mul, pow_mul]
    · intro k _ hk; simp [hNW_last k, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hW_eq : W = Matrix.of fun p k ↦
      (∏ q ∈ Finset.univ.erase p, (u p - u q))⁻¹ * vandermonde u p k := by
    ext p k; simp [W, div_eq_inv_mul]
  have hW_det_eq : W.det = (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q))⁻¹ := by
    have hv_ne : (vandermonde u).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hu
    have hW_det : W.det = (∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.erase p, (u p - u q))⁻¹ *
        (vandermonde u).det := by rw [hW_eq, Matrix.det_mul_column, Finset.prod_inv_distrib]
    have hu_erase : (∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.erase p, (u p - u q)) =
        (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q)) * (vandermonde u).det := by
      rw [prod_univ_erase_eq_prod_Ioi, Matrix.det_vandermonde]
    rw [hW_det, hu_erase, mul_inv, mul_assoc, inv_mul_cancel₀ hv_ne, mul_one]
  have hu_Ioi_ne : (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ Finset.prod_ne_zero_iff.mpr fun q hq ↦
      sub_ne_zero.mpr (hu.ne (Finset.mem_Ioi.mp hq).ne)
  have hmul : N.det * (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q))⁻¹ =
      (vandermonde z).det := by rw [← hW_det_eq, ← Matrix.det_mul, hNW_det]
  calc N.det = (N.det * (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q))⁻¹) *
          ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q) := by
        rw [mul_assoc, inv_mul_cancel₀ hu_Ioi_ne, mul_one]
    _ = (vandermonde z).det * ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q) := by rw [hmul]

/-- Exact determinant of `Matrix.neretinPrimaryJacobianMatrix` whenever `z` is injective:
`det (neretinPrimaryJacobianMatrix z u) = (-1) ^ (m * (m - 1) / 2) *`
`(∏ p, ∏ q ∈ Finset.Ioi p, (u p - u q)) / ∏ α, ∏ β ∈ Finset.Ioi α, (z β - z α)`. -/
theorem det_neretinPrimaryJacobianMatrix {m : ℕ} {z : Fin m → K}
    (hz : Function.Injective z) (u : Fin (m + 1) → K) :
    (neretinPrimaryJacobianMatrix z u).det =
      (-1 : K) ^ (m * (m - 1) / 2) *
        (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q)) /
          ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z β - z α) := by
  classical
  by_cases hu : Function.Injective u
  swap
  · simp only [Function.Injective, not_forall] at hu
    rcases hu with ⟨p, q, hpq, hne⟩
    have hcol : (neretinPrimaryJacobianMatrix z u)ᵀ p = (neretinPrimaryJacobianMatrix z u)ᵀ q := by
      ext i; refine Fin.lastCases (by simp) (fun α ↦ ?_) i
      simp only [Matrix.transpose_apply, neretinPrimaryJacobianMatrix_apply_castSucc]; congr 2
      have hpm : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
      have hqm : p ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase p) _ hpm,
        ← Finset.mul_prod_erase (Finset.univ.erase q) _ hqm, hpq, Finset.erase_right_comm]
    have hdet_lhs : (neretinPrimaryJacobianMatrix z u).det = 0 := by
      rw [← Matrix.det_transpose]; exact Matrix.det_zero_of_row_eq hne hcol
    have hprod_rhs : (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q)) = 0 := by
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · exact Finset.prod_eq_zero (Finset.mem_univ p)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (sub_eq_zero.mpr hpq))
      · exact absurd rfl hne
      · exact Finset.prod_eq_zero (Finset.mem_univ q)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (sub_eq_zero.mpr hpq.symm))
    rw [hdet_lhs, hprod_rhs, mul_zero, zero_div]
  let c : Fin (m + 1) → K := Fin.snoc
    (fun α ↦ (-1 : K) ^ (m + 1) / ∏ β ∈ Finset.univ.erase α, (z β - z α)) 1
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of (Fin.snoc
    (fun α p ↦ ∏ q ∈ Finset.univ.erase p, (z α - u q)) (fun _ ↦ 1))
  have hM_eq : neretinPrimaryJacobianMatrix z u = Matrix.of fun i p ↦ c i * N i p := by
    ext i p; refine Fin.lastCases (by simp [c, N]) (fun α ↦ ?_) i
    simp only [neretinPrimaryJacobianMatrix_apply_castSucc, Matrix.of_apply, c, N,
      Fin.snoc_castSucc]
    have hsign : (∏ q ∈ Finset.univ.erase p, (u q - z α)) =
        (-1 : K) ^ m * ∏ q ∈ Finset.univ.erase p, (z α - u q) := by
      simpa only [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin,
        Nat.add_sub_cancel] using prod_sub_comm_pow (Finset.univ.erase p) u (fun _ ↦ z α)
    rw [hsign, pow_succ]; ring
  have hc_prod : (∏ i : Fin (m + 1), c i) =
      (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, (z β - z α))⁻¹ := by
    rw [Fin.prod_univ_castSucc]
    simp only [c, Fin.snoc_castSucc, Fin.snoc_last, mul_one, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_fin]
    have h2 : 2 ∣ (m + 1) * m := by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
    have hpow : ((-1 : K) ^ (m + 1)) ^ m = 1 := by
      rw [← pow_mul, show (m + 1) * m = 2 * ((m + 1) * m / 2) by omega, pow_mul]; simp
    rw [hpow, one_div]
  have hz_erase : (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, (z β - z α)) =
      (-1 : K) ^ (m * (m - 1) / 2) * (vandermonde z).det ^ 2 := by
    rw [prod_univ_erase_eq_prod_Ioi fun α β ↦ z β - z α, prod_Ioi_sub_comm m z,
      ← Matrix.det_vandermonde, sq]; ring
  have hz_Ioi_ne : (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z β - z α)) ≠ 0 := by
    rw [← Matrix.det_vandermonde]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  rw [hM_eq, Matrix.det_mul_column, hc_prod, hz_erase, det_neretinPrimaryNumerator z hu,
    Matrix.det_vandermonde]
  field_simp [hz_Ioi_ne]; rw [← pow_mul, mul_comm _ 2, pow_mul]; simp

/-- The `m × m` Jacobian matrix of `Polynomial.neretinDualMap u` at `z`, with `(p, α)`-entry
`(∏ β ≠ α, (z β - u p.castSucc)) / ∏ q ≠ p.castSucc, (u q - u p.castSucc)`. -/
def neretinDualJacobianMatrix {m : ℕ} (u : Fin (m + 1) → K) (z : Fin m → K) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of fun p α ↦
    (∏ β ∈ Finset.univ.erase α, (z β - u p.castSucc)) /
      ∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc)

/-- Definitional unfolding of `Matrix.neretinDualJacobianMatrix`. -/
theorem neretinDualJacobianMatrix_def {m : ℕ} (u : Fin (m + 1) → K) (z : Fin m → K) :
    neretinDualJacobianMatrix u z = Matrix.of fun p α ↦
      (∏ β ∈ Finset.univ.erase α, (z β - u p.castSucc)) /
        ∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc) := rfl

@[simp, grind =]
theorem neretinDualJacobianMatrix_apply {m : ℕ} (u : Fin (m + 1) → K) (z : Fin m → K)
    (p α : Fin m) :
    neretinDualJacobianMatrix u z p α =
      (∏ β ∈ Finset.univ.erase α, (z β - u p.castSucc)) /
        ∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc) := rfl

private theorem Ioi_castSucc_eq {m : ℕ} (p : Fin m) :
    Finset.Ioi p.castSucc = insert (Fin.last m) ((Finset.Ioi p).map Fin.castSuccEmb) := by
  ext q; cases q using Fin.lastCases with
  | last => simp [Fin.castSucc_lt_last]
  | cast r =>
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb]
    exact ⟨fun h ↦ Or.inr ⟨r, Fin.castSucc_lt_castSucc_iff.mp h, rfl⟩,
      fun h ↦ h.elim (fun h1 ↦ absurd h1 (Fin.castSucc_lt_last r).ne)
        (fun ⟨s, hs, hsr⟩ ↦ Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_injective _ hsr ▸ hs))⟩

private theorem erase_castSucc_eq {m : ℕ} (p : Fin m) :
    Finset.univ.erase p.castSucc =
      insert (Fin.last m) ((Finset.univ.erase p).map Fin.castSuccEmb) := by
  ext q; cases q using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last p).ne']
  | cast r => simp [Fin.castSucc_inj, (Fin.castSucc_lt_last r).ne]

private theorem det_neretinDualJacobianMatrix_of_ne {m : ℕ} {u : Fin (m + 1) → K}
    (hu : Function.Injective u) {z : Fin m → K}
    (hzu : ∀ p α : Fin m, u p.castSucc - z α ≠ 0) :
    (neretinDualJacobianMatrix u z).det =
      (-1 : K) ^ (m * (m + 1) / 2) *
        (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z β - z α)) /
          ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q) := by
  let w : Fin m → K := fun p ↦ -Polynomial.neretinDualW u z p.castSucc
  have hM_eq : neretinDualJacobianMatrix u z =
      Matrix.of fun p α ↦ w p * cauchySubMatrix (u ∘ Fin.castSucc) z p α := by
    ext p α; simp only [neretinDualJacobianMatrix_apply, Matrix.of_apply, w,
      Polynomial.neretinDualW_def, cauchySubMatrix_apply, Function.comp_apply]
    have hmul : (z α - u p.castSucc) * ∏ β ∈ Finset.univ.erase α, (z β - u p.castSucc) =
        ∏ β : Fin m, (z β - u p.castSucc) :=
      Finset.mul_prod_erase Finset.univ (fun β ↦ z β - u p.castSucc) (Finset.mem_univ α)
    have hza : z α - u p.castSucc ≠ 0 := fun h ↦ hzu p α (by linear_combination -h)
    have hden : (∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ sub_ne_zero.mpr (hu.ne (Finset.ne_of_mem_erase hq))
    have hzu' := hzu p α; rw [← hmul]; field_simp [hza, hzu', hden]; ring
  rw [hM_eq, Matrix.det_mul_column, det_cauchySubMatrix (x := u ∘ Fin.castSucc) (y := z) hzu]
  simp_rw [Finset.prod_mul_distrib]
  have hw_prod : (∏ p : Fin m, w p) = (-1 : K) ^ m *
      (((-1 : K) ^ (m * m) * ∏ p : Fin m, ∏ α : Fin m, (u p.castSucc - z α)) /
        ∏ p : Fin m, ∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc)) := by
    have hneg : ∀ p : Fin m, w p = (-1 : K) * Polynomial.neretinDualW u z p.castSucc :=
      fun _ ↦ neg_eq_neg_one_mul _
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      Polynomial.neretinDualW_def, Finset.prod_div_distrib]
    have hflip : ∀ p : Fin m, (∏ α : Fin m, (z α - u p.castSucc)) =
        (-1 : K) ^ m * ∏ α : Fin m, (u p.castSucc - z α) := fun p ↦ by
      simpa only [Finset.card_fin] using
        prod_sub_comm_pow (Finset.univ : Finset (Fin m)) z (fun _ ↦ u p.castSucc)
    simp_rw [hflip, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul]
  have hu_split : (∏ p : Fin m, ∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc)) =
      ((-1 : K) ^ m * ∏ p : Fin m, ∏ q ∈ Finset.Ioi p, (u q.castSucc - u p.castSucc)) *
        ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q) := by
    have hsplit_last : ∀ p : Fin m,
        (∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc)) =
          (u (Fin.last m) - u p.castSucc) *
            ∏ r ∈ Finset.univ.erase p, (u r.castSucc - u p.castSucc) := fun p ↦ by
      rw [erase_castSucc_eq, Finset.prod_insert (by simp), Finset.prod_map]; rfl
    have hlast_flip : (∏ p : Fin m, (u (Fin.last m) - u p.castSucc)) =
        (-1 : K) ^ m * ∏ p : Fin m, (u p.castSucc - u (Fin.last m)) := by
      simpa only [Finset.card_fin, Function.comp_apply] using
        prod_sub_comm_pow (Finset.univ : Finset (Fin m)) (fun _ ↦ u (Fin.last m))
          (u ∘ Fin.castSucc)
    have h_erase : (∏ p : Fin m, ∏ r ∈ Finset.univ.erase p, (u r.castSucc - u p.castSucc)) =
        (∏ p : Fin m, ∏ q ∈ Finset.Ioi p, (u q.castSucc - u p.castSucc)) *
          ∏ p : Fin m, ∏ q ∈ Finset.Ioi p, (u p.castSucc - u q.castSucc) :=
      prod_univ_erase_eq_prod_Ioi fun p r : Fin m ↦ u r.castSucc - u p.castSucc
    have hIoi_last : Finset.Ioi (Fin.last m) = ∅ := by
      ext q; simp [Fin.not_lt.mpr (Fin.le_last q)]
    have hu_full : (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q)) =
        (∏ p : Fin m, ∏ q ∈ Finset.Ioi p, (u p.castSucc - u q.castSucc)) *
          ∏ p : Fin m, (u p.castSucc - u (Fin.last m)) := by
      rw [Fin.prod_univ_castSucc, hIoi_last, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Ioi_castSucc_eq, Finset.prod_insert (by simp), Finset.prod_map, mul_comm]
      simp [Fin.coe_castSuccEmb]
    simp_rw [hsplit_last, Finset.prod_mul_distrib]; rw [hlast_flip, h_erase, hu_full]; ring
  have hz_flip : (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z α - z β)) =
      (-1 : K) ^ (m * (m - 1) / 2) * ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z β - z α) :=
    prod_Ioi_sub_comm m z
  have hden_zu : (∏ p : Fin m, ∏ α : Fin m, (u p.castSucc - z α)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ Finset.prod_ne_zero_iff.mpr fun α _ ↦ hzu p α
  have hden_uIoi : (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ Finset.prod_ne_zero_iff.mpr fun q hq ↦
      sub_ne_zero.mpr (hu.ne (Finset.mem_Ioi.mp hq).ne)
  have hden_uIoi_sub : (∏ p : Fin m, ∏ q ∈ Finset.Ioi p, (u q.castSucc - u p.castSucc)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ Finset.prod_ne_zero_iff.mpr fun q hq ↦
      sub_ne_zero.mpr (hu.ne ((Fin.castSucc_injective _).ne (Finset.mem_Ioi.mp hq).ne'))
  have hpow : (-1 : K) ^ (m * m) * (-1 : K) ^ (m * (m - 1) / 2) =
      (-1 : K) ^ (m * (m + 1) / 2) := by
    have h2 : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
    have hexp : m * m + m * (m - 1) / 2 = 2 * (m * (m - 1) / 2) + m * (m + 1) / 2 := by
      cases m with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel] at h2 ⊢
        have h2' : 2 ∣ (k + 1) * (k + 1 + 1) := (Nat.even_mul_succ_self (k + 1)).two_dvd
        have hk1 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        have hk2 : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [hk1, hk2, Nat.add_mul_div_left _ _ (by norm_num)]; omega
    rw [← pow_add, hexp, pow_add, pow_mul]; simp
  rw [hw_prod, hu_split, hz_flip]; simp only [Function.comp_apply]
  field_simp [hden_zu, hden_uIoi, hden_uIoi_sub]; rw [← hpow]; ring

/-- Exact determinant of `Matrix.neretinDualJacobianMatrix` whenever `u` is injective:
`det (neretinDualJacobianMatrix u z) = (-1) ^ (m * (m + 1) / 2) *`
`(∏ α, ∏ β ∈ Finset.Ioi α, (z β - z α)) / ∏ p, ∏ q ∈ Finset.Ioi p, (u p - u q)`. -/
theorem det_neretinDualJacobianMatrix {m : ℕ} {u : Fin (m + 1) → K}
    (hu : Function.Injective u) (z : Fin m → K) :
    (neretinDualJacobianMatrix u z).det =
      (-1 : K) ^ (m * (m + 1) / 2) *
        (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z β - z α)) /
          ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q) := by
  let ι : K →+* FractionRing (MvPolynomial (Fin m) K) :=
    (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))).comp
      MvPolynomial.C
  have hι_inj : Function.Injective ι :=
    (IsFractionRing.injective (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K))).comp (MvPolynomial.C_injective (Fin m) K)
  let uF : Fin (m + 1) → FractionRing (MvPolynomial (Fin m) K) := fun p ↦ ι (u p)
  let zF : Fin m → FractionRing (MvPolynomial (Fin m) K) := fun α ↦
    algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) (MvPolynomial.X α)
  have huF : Function.Injective uF := fun p q h ↦ hu (hι_inj h)
  have hzuF : ∀ p α : Fin m, uF p.castSucc - zF α ≠ 0 := fun p α h ↦ by
    have hR : MvPolynomial.C (u p.castSucc) - MvPolynomial.X α = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
        (by simpa [uF, zF, ι, map_sub] using h)
    have hev := congrArg (MvPolynomial.eval₂Hom (RingHom.id K) fun _ ↦ u p.castSucc + 1) hR
    simp [MvPolynomial.coe_eval₂Hom] at hev
  let MR : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) K) := Matrix.of fun p α ↦
    (∏ β ∈ Finset.univ.erase α, (MvPolynomial.X β - MvPolynomial.C (u p.castSucc))) *
      MvPolynomial.C (∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc))⁻¹
  have hMR_F : (algebraMap (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K))).mapMatrix MR = neretinDualJacobianMatrix uF zF := by
    ext p α; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    simp only [MR, Matrix.of_apply, map_mul, map_prod, map_sub, neretinDualJacobianMatrix_apply,
      uF, zF, div_eq_mul_inv]
    rw [show (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)))
        (MvPolynomial.C (∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc))⁻¹) =
        (∏ q ∈ Finset.univ.erase p.castSucc, (uF q - uF p.castSucc))⁻¹ by
      change ι (∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc))⁻¹ = _
      rw [map_inv₀, map_prod]; simp [uF, map_sub]]
    simp [uF, ι]
  have hMR_K : (MvPolynomial.eval₂Hom (RingHom.id K) z).mapMatrix MR =
      neretinDualJacobianMatrix u z := by
    ext p α; simp [MR, neretinDualJacobianMatrix_apply, div_eq_mul_inv]
  let denK : K := ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q)
  have hdenK_ne : denK ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ sub_ne_zero.mpr (hu.ne (Finset.mem_Ioi.mp hq).ne)
  have hdenF_eq : (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (uF p - uF q)) =
      algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
        (MvPolynomial.C denK) := by
    simp [denK, uF, ι, map_prod]
  have hR_eq : MR.det * MvPolynomial.C denK =
      (-1 : MvPolynomial (Fin m) K) ^ (m * (m + 1) / 2) *
        ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (MvPolynomial.X β - MvPolynomial.X α) := by
    apply IsFractionRing.injective (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
    rw [map_mul, RingHom.map_det, hMR_F, det_neretinDualJacobianMatrix_of_ne huF hzuF]
    have hdenF_ne : algebraMap (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) (MvPolynomial.C denK) ≠ 0 :=
      fun h ↦ hdenK_ne (hι_inj (by simpa [ι] using h))
    rw [← hdenF_eq] at hdenF_ne ⊢; rw [div_mul_cancel₀ _ hdenF_ne]; simp [zF, map_prod, map_pow]
  have hK_eq := congrArg (MvPolynomial.eval₂Hom (RingHom.id K) z) hR_eq
  rw [map_mul, RingHom.map_det, hMR_K] at hK_eq
  simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_sub, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', RingHom.id_apply] at hK_eq
  exact (eq_div_iff hdenK_ne).mpr hK_eq

end Jacobian

end Matrix

/-! ### 4. Complex Fréchet derivatives, Weyl chambers, and change of variables -/

namespace Complex

section FDeriv

/-- The `ℂ`-Fréchet derivative of `Polynomial.neretinPrimaryMap z` at `u` is the continuous linear
map represented by `Matrix.neretinPrimaryJacobianMatrix z u`. -/
theorem hasFDerivAt_neretinPrimaryMap {m : ℕ} (z : Fin m → ℂ) (u : Fin (m + 1) → ℂ) :
    HasFDerivAt (Polynomial.neretinPrimaryMap z)
      (Matrix.toLin' (Matrix.neretinPrimaryJacobianMatrix z u)).toContinuousLinearMap u := by
  have hX : ∀ α : Fin m, HasFDerivAt (fun v : Fin (m + 1) → ℂ ↦ Polynomial.neretinPrimaryX z v α)
      (∑ p : Fin (m + 1), (Matrix.neretinPrimaryJacobianMatrix z u α.castSucc p) •
        (ContinuousLinearMap.proj p : (Fin (m + 1) → ℂ) →L[ℂ] ℂ)) u := fun α ↦ by
    have hprod : HasFDerivAt (fun v : Fin (m + 1) → ℂ ↦ ∏ p : Fin (m + 1), (v p - z α))
        (∑ p : Fin (m + 1), (∏ q ∈ Finset.univ.erase p, (u q - z α)) •
          (ContinuousLinearMap.proj p : (Fin (m + 1) → ℂ) →L[ℂ] ℂ)) u :=
      HasFDerivAt.finsetProd fun p _ ↦ (hasFDerivAt_apply p u).sub_const (z α)
    let c : ℂ := -((∏ β ∈ Finset.univ.erase α, (z β - z α))⁻¹)
    have hfun : (c • fun v : Fin (m + 1) → ℂ ↦ ∏ p : Fin (m + 1), (v p - z α)) =
        fun v ↦ Polynomial.neretinPrimaryX z v α := by
      ext v; simp [c, Polynomial.neretinPrimaryX_def, div_eq_mul_inv]; ring
    refine (hfun ▸ hprod.const_smul c).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Matrix.neretinPrimaryJacobianMatrix_apply_castSucc, c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hY : HasFDerivAt (fun v : Fin (m + 1) → ℂ ↦ Polynomial.neretinPrimaryY z v)
      (∑ p : Fin (m + 1), (Matrix.neretinPrimaryJacobianMatrix z u (Fin.last m) p) •
        (ContinuousLinearMap.proj p : (Fin (m + 1) → ℂ) →L[ℂ] ℂ)) u :=
    ((HasFDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦
      hasFDerivAt_apply (𝕜 := ℂ) p u).sub_const (∑ β : Fin m, z β)).congr_fderiv (by ext v; simp)
  have hpi : HasFDerivAt (Polynomial.neretinPrimaryMap z)
      (ContinuousLinearMap.pi fun i : Fin (m + 1) ↦
        ∑ p : Fin (m + 1), (Matrix.neretinPrimaryJacobianMatrix z u i p) •
          (ContinuousLinearMap.proj p : (Fin (m + 1) → ℂ) →L[ℂ] ℂ)) u :=
    hasFDerivAt_pi.mpr (Fin.lastCases (by simpa using hY) (fun α ↦ by simpa using hX α))
  exact hpi.congr_fderiv (by ext v i; simp [Matrix.mulVec, dotProduct])

/-- The `ℝ`-Fréchet derivative of `Polynomial.neretinPrimaryMap z` at `u` is the scalar
restriction of `Matrix.toLin' (Matrix.neretinPrimaryJacobianMatrix z u)`. -/
theorem hasFDerivAt_neretinPrimaryMap_real {m : ℕ} (z : Fin m → ℂ) (u : Fin (m + 1) → ℂ) :
    HasFDerivAt (Polynomial.neretinPrimaryMap z)
      ((Matrix.toLin'
        (Matrix.neretinPrimaryJacobianMatrix z u)).toContinuousLinearMap.restrictScalars ℝ) u :=
  (hasFDerivAt_neretinPrimaryMap z u).restrictScalars ℝ

/-- The absolute real Jacobian determinant of `Polynomial.neretinPrimaryMap z` at `u` equals
`‖det (neretinPrimaryJacobianMatrix z u)‖ ^ 2`. -/
theorem abs_det_fderiv_neretinPrimaryMap {m : ℕ} (z : Fin m → ℂ) (u : Fin (m + 1) → ℂ) :
    |(fderiv ℝ (Polynomial.neretinPrimaryMap z) u).det| =
      ‖(Matrix.neretinPrimaryJacobianMatrix z u).det‖ ^ 2 := by
  rw [(hasFDerivAt_neretinPrimaryMap_real z u).fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars_eq_normSq,
    LinearMap.coe_toContinuousLinearMap, Matrix.toLin'_apply', Matrix.det_mulVecLin,
    Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

/-- When `z` is injective, the absolute real Jacobian determinant of
`Polynomial.neretinPrimaryMap z` at `u` equals
`(∏ p, ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) / ∏ α, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2`. -/
theorem abs_det_fderiv_neretinPrimaryMap_of_injective {m : ℕ} {z : Fin m → ℂ}
    (hz : Function.Injective z) (u : Fin (m + 1) → ℂ) :
    |(fderiv ℝ (Polynomial.neretinPrimaryMap z) u).det| =
      (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) /
        ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2 := by
  rw [abs_det_fderiv_neretinPrimaryMap, Matrix.det_neretinPrimaryJacobianMatrix hz]
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, div_pow,
    norm_prod, Finset.prod_pow]

/-- The `ℂ`-Fréchet derivative of `Polynomial.neretinDualMap u` at `z` is the continuous linear
map represented by `Matrix.neretinDualJacobianMatrix u z`. -/
theorem hasFDerivAt_neretinDualMap {m : ℕ} (u : Fin (m + 1) → ℂ) (z : Fin m → ℂ) :
    HasFDerivAt (Polynomial.neretinDualMap u)
      (Matrix.toLin' (Matrix.neretinDualJacobianMatrix u z)).toContinuousLinearMap z := by
  have hcoord : ∀ p : Fin m, HasFDerivAt (fun w : Fin m → ℂ ↦ Polynomial.neretinDualMap u w p)
      (∑ α : Fin m, (Matrix.neretinDualJacobianMatrix u z p α) •
        (ContinuousLinearMap.proj α : (Fin m → ℂ) →L[ℂ] ℂ)) z := fun p ↦ by
    have hprod : HasFDerivAt (fun w : Fin m → ℂ ↦ ∏ α : Fin m, (w α - u p.castSucc))
        (∑ α : Fin m, (∏ β ∈ Finset.univ.erase α, (z β - u p.castSucc)) •
          (ContinuousLinearMap.proj α : (Fin m → ℂ) →L[ℂ] ℂ)) z :=
      HasFDerivAt.finsetProd fun α _ ↦ (hasFDerivAt_apply α z).sub_const (u p.castSucc)
    let c : ℂ := (∏ q ∈ Finset.univ.erase p.castSucc, (u q - u p.castSucc))⁻¹
    have hfun : (c • fun w : Fin m → ℂ ↦ ∏ α : Fin m, (w α - u p.castSucc)) =
        fun w ↦ Polynomial.neretinDualMap u w p := by
      ext w; simp [c, Polynomial.neretinDualMap_apply, Polynomial.neretinDualW_def, div_eq_mul_inv,
        mul_comm]
    refine (hfun ▸ hprod.const_smul c).congr_fderiv ?_
    ext w
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Matrix.neretinDualJacobianMatrix_apply, c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  exact (hasFDerivAt_pi.mpr hcoord).congr_fderiv
    (by ext w p; simp [Matrix.mulVec, dotProduct])

/-- The `ℝ`-Fréchet derivative of `Polynomial.neretinDualMap u` at `z` is the scalar restriction
of `Matrix.toLin' (Matrix.neretinDualJacobianMatrix u z)`. -/
theorem hasFDerivAt_neretinDualMap_real {m : ℕ} (u : Fin (m + 1) → ℂ) (z : Fin m → ℂ) :
    HasFDerivAt (Polynomial.neretinDualMap u)
      ((Matrix.toLin'
        (Matrix.neretinDualJacobianMatrix u z)).toContinuousLinearMap.restrictScalars ℝ) z :=
  (hasFDerivAt_neretinDualMap u z).restrictScalars ℝ

/-- The absolute real Jacobian determinant of `Polynomial.neretinDualMap u` at `z` equals
`‖det (neretinDualJacobianMatrix u z)‖ ^ 2`. -/
theorem abs_det_fderiv_neretinDualMap {m : ℕ} (u : Fin (m + 1) → ℂ) (z : Fin m → ℂ) :
    |(fderiv ℝ (Polynomial.neretinDualMap u) z).det| =
      ‖(Matrix.neretinDualJacobianMatrix u z).det‖ ^ 2 := by
  rw [(hasFDerivAt_neretinDualMap_real u z).fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars_eq_normSq,
    LinearMap.coe_toContinuousLinearMap, Matrix.toLin'_apply', Matrix.det_mulVecLin,
    Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

/-- When `u` is injective, the absolute real Jacobian determinant of `Polynomial.neretinDualMap u`
at `z` equals
`(∏ α, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) / ∏ p, ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2`. -/
theorem abs_det_fderiv_neretinDualMap_of_injective {m : ℕ} {u : Fin (m + 1) → ℂ}
    (hu : Function.Injective u) (z : Fin m → ℂ) :
    |(fderiv ℝ (Polynomial.neretinDualMap u) z).det| =
      (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) /
        ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2 := by
  rw [abs_det_fderiv_neretinDualMap, Matrix.det_neretinDualJacobianMatrix hu]
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, div_pow,
    norm_prod, Finset.prod_pow]

end FDeriv

section Chambers

open MeasureTheory Set

/-- The open real-part Weyl chamber in `Fin n → ℂ` indexed by a permutation `σ`, consisting of
tuples `u` such that `i ↦ (u (σ i)).re` is strictly increasing. -/
def openRealPartChamber (n : ℕ) (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℂ) :=
  { u | StrictMono fun i ↦ (u (σ i)).re }

/-- Definitional unfolding of `Complex.openRealPartChamber`. -/
theorem openRealPartChamber_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    openRealPartChamber n σ = { u | StrictMono fun i ↦ (u (σ i)).re } := rfl

@[simp, grind =]
theorem mem_openRealPartChamber_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {u : Fin n → ℂ} :
    u ∈ openRealPartChamber n σ ↔ StrictMono fun i ↦ (u (σ i)).re := Iff.rfl

/-- Each open real-part Weyl chamber `Complex.openRealPartChamber n σ` is an open subset of
`Fin n → ℂ`. -/
theorem isOpen_openRealPartChamber (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsOpen (openRealPartChamber n σ) := by
  have heq : openRealPartChamber n σ =
      ⋂ p : { p : Fin n × Fin n // p.1 < p.2 },
        { u : Fin n → ℂ | (u (σ p.val.1)).re < (u (σ p.val.2)).re } := by
    ext u; simp only [mem_openRealPartChamber_iff, mem_iInter, mem_ofPred_eq, Subtype.forall,
      Prod.forall, StrictMono]
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt (Complex.continuous_re.comp (continuous_apply _))
    (Complex.continuous_re.comp (continuous_apply _))

private theorem strictMono_perm_eq_one {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : StrictMono π) :
    π = 1 := by
  ext i; suffices h : ∀ k : ℕ, ∀ hk : k < n, π ⟨k, hk⟩ =
      ⟨k, hk⟩ from congrArg Fin.val (h i.val i.isLt)
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk; have hge : ∀ a : Fin n, a.val < k → π a = a := fun a ha ↦ ih a.val ha a.isLt
    have hle : k ≤ (π ⟨k, hk⟩).val := by
      by_contra hlt; rw [not_le] at hlt
      exact hlt.ne (congrArg Fin.val (π.injective (hge (π ⟨k, hk⟩) hlt).symm)).symm
    obtain ⟨j, hj⟩ := π.surjective ⟨k, hk⟩
    have hj_eq : j = ⟨k, hk⟩ := by
      rcases lt_trichotomy j.val k with hlt | heq | hgt
      · exact absurd (congrArg Fin.val (hj ▸ hge j hlt)) hlt.ne'
      · exact Fin.ext heq
      · have h1 := hπ (show (⟨k, hk⟩ : Fin n) < j from hgt); rw [hj] at h1
        exact absurd (Fin.lt_def.mp h1) (not_lt.mpr hle)
    rw [hj_eq] at hj; exact hj

/-- The open real-part Weyl chambers `Complex.openRealPartChamber n σ` are pairwise disjoint. -/
theorem pairwise_disjoint_openRealPartChamber (n : ℕ) :
    Pairwise fun σ τ ↦ Disjoint (openRealPartChamber n σ) (openRealPartChamber n τ) := by
  intro σ τ hne; rw [Set.disjoint_left]; intro u huσ huτ
  have hπ : StrictMono (σ⁻¹ * τ) := fun i j hij ↦
    huσ.lt_iff_lt.mp (by simpa [Equiv.Perm.mul_apply] using huτ hij)
  exact hne (by simpa [inv_mul_eq_one] using strictMono_perm_eq_one hπ)

/-- The complement of the union of all open real-part Weyl chambers has Lebesgue volume zero. -/
theorem volume_compl_iUnion_openRealPartChamber_eq_zero (n : ℕ) :
    volume (⋃ σ : Equiv.Perm (Fin n), openRealPartChamber n σ)ᶜ = 0 := by
  have hsub : (⋃ σ : Equiv.Perm (Fin n), openRealPartChamber n σ)ᶜ ⊆
      ⋃ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
        (LinearMap.ker (⟨⟨fun u : Fin n → ℂ ↦ (u p.val.1).re - (u p.val.2).re,
          fun u v ↦ by simp; ring⟩, fun c u ↦ by simp; ring⟩ : (Fin n → ℂ) →ₗ[ℝ] ℝ) :
          Set (Fin n → ℂ)) := by
    intro u hu; rw [mem_compl_iff, mem_iUnion] at hu; push Not at hu
    let r : Fin n → ℝ := fun i ↦ (u i).re
    have hnot_inj : ¬ Function.Injective r := fun hinj ↦
      hu (Tuple.sort r) ((Tuple.monotone_sort r).strictMono_of_injective
        (hinj.comp (Tuple.sort r).injective))
    simp only [Function.Injective, not_forall] at hnot_inj
    rcases hnot_inj with ⟨i, j, hij, hne⟩
    rw [mem_iUnion]; refine ⟨⟨(i, j), hne⟩, ?_⟩
    change (u i).re - (u j).re = 0; exact sub_eq_zero.mpr hij
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  let L : (Fin n → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (u p.val.1).re - (u p.val.2).re
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun c u ↦ by simp; ring }
  have hne_top : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    have hmem : Pi.single p.val.1 (1 : ℂ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    have hval : L (Pi.single p.val.1 (1 : ℂ)) = 1 := by simp [L, Ne.symm p.property]
    exact one_ne_zero (hval ▸ hmem)
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hne_top

private theorem injOn_chamber_of_eq_perm {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : ∀ x y, f x = f y → ∃ τ : Equiv.Perm (Fin n), x = y ∘ τ)
    (σ : Equiv.Perm (Fin n)) : InjOn f (openRealPartChamber n σ) := by
  intro x hx y hy hxy; obtain ⟨τ, rfl⟩ := hf x y hxy
  have hy1 : y ∈ openRealPartChamber n (τ * σ) := by
    simpa [openRealPartChamber_def, Equiv.Perm.mul_apply, Function.comp_apply] using hx
  have hτ : τ * σ = σ := by
    by_contra hne
    exact (Set.disjoint_left.mp (pairwise_disjoint_openRealPartChamber n hne)) hy1 hy
  have hτ1 : τ = 1 := mul_right_cancel (hτ.trans (one_mul σ).symm)
  subst hτ1; rfl

private theorem volume_compl_image_chamber_eq_zero {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hperm : ∀ x (τ : Equiv.Perm (Fin n)), f (x ∘ τ) = f x)
    (hsurj : Function.Surjective f) (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (σ : Equiv.Perm (Fin n)) : volume (f '' openRealPartChamber n σ)ᶜ = 0 := by
  have hsub : (f '' openRealPartChamber n σ)ᶜ ⊆
      f '' (⋃ τ : Equiv.Perm (Fin n), openRealPartChamber n τ)ᶜ := by
    intro w hw; obtain ⟨x, rfl⟩ := hsurj w; refine ⟨x, ?_, rfl⟩
    intro hx; rw [mem_iUnion] at hx; rcases hx with ⟨τ, hxτ⟩; apply hw
    refine ⟨x ∘ ⇑(τ * σ⁻¹), ?_, hperm x (τ * σ⁻¹)⟩
    simpa [mem_openRealPartChamber_iff, Function.comp_apply, Equiv.Perm.mul_apply] using hxτ
  exact measure_mono_null hsub
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun x _ ↦ (hdiff x).differentiableWithinAt)
      (volume_compl_iUnion_openRealPartChamber_eq_zero n))

/-- When `z` is injective, `Polynomial.neretinPrimaryMap z` is injective on every open real-part
Weyl chamber. -/
theorem injOn_neretinPrimaryMap_openRealPartChamber {m : ℕ} {z : Fin m → ℂ}
    (hz : Function.Injective z) (σ : Equiv.Perm (Fin (m + 1))) :
    InjOn (Polynomial.neretinPrimaryMap z) (openRealPartChamber (m + 1) σ) :=
  injOn_chamber_of_eq_perm
    (fun u v huv ↦ (Polynomial.neretinPrimaryMap_eq_iff_perm hz u v).mp huv) σ

/-- When `z` is injective, the image of any open real-part Weyl chamber under
`Polynomial.neretinPrimaryMap z` has Lebesgue-null complement in `Fin (m + 1) → ℂ`. -/
theorem volume_compl_image_neretinPrimaryMap_eq_zero {m : ℕ} {z : Fin m → ℂ}
    (hz : Function.Injective z) (σ : Equiv.Perm (Fin (m + 1))) :
    volume (Polynomial.neretinPrimaryMap z '' openRealPartChamber (m + 1) σ)ᶜ = 0 :=
  volume_compl_image_chamber_eq_zero (Polynomial.neretinPrimaryMap_comp_perm z)
    (Polynomial.neretinPrimaryMap_surjective hz)
    (fun u ↦ (hasFDerivAt_neretinPrimaryMap_real z u).differentiableAt) σ

/-- When `u` is injective, `Polynomial.neretinDualMap u` is injective on every open real-part Weyl
chamber. -/
theorem injOn_neretinDualMap_openRealPartChamber {m : ℕ} {u : Fin (m + 1) → ℂ}
    (hu : Function.Injective u) (σ : Equiv.Perm (Fin m)) :
    InjOn (Polynomial.neretinDualMap u) (openRealPartChamber m σ) :=
  injOn_chamber_of_eq_perm (fun z w hzw ↦ (Polynomial.neretinDualMap_eq_iff_perm hu z w).mp hzw) σ

/-- When `u` is injective, the image of any open real-part Weyl chamber under
`Polynomial.neretinDualMap u` has Lebesgue-null complement in `Fin m → ℂ`. -/
theorem volume_compl_image_neretinDualMap_eq_zero {m : ℕ} {u : Fin (m + 1) → ℂ}
    (hu : Function.Injective u) (σ : Equiv.Perm (Fin m)) :
    volume (Polynomial.neretinDualMap u '' openRealPartChamber m σ)ᶜ = 0 :=
  volume_compl_image_chamber_eq_zero (Polynomial.neretinDualMap_comp_perm u)
    (Polynomial.neretinDualMap_surjective hu)
    (fun z ↦ (hasFDerivAt_neretinDualMap_real u z).differentiableAt) σ

end Chambers

section ChangeOfVariables

open MeasureTheory Set

private theorem integrable_chamber_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (Fin n → ℂ) → (Fin n → ℂ)} {J : (Fin n → ℂ) → ℝ}
    (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (hinj : ∀ σ : Equiv.Perm (Fin n), InjOn f (openRealPartChamber n σ))
    (hnull : ∀ σ : Equiv.Perm (Fin n), volume (f '' openRealPartChamber n σ)ᶜ = 0)
    (hdet : ∀ x, |(fderiv ℝ f x).det| = J x) (g : (Fin n → ℂ) → F) :
    Integrable (fun x ↦ J x • g (f x)) ↔ Integrable g := by
  let H : (Fin n → ℂ) → F := fun x ↦ J x • g (f x); change Integrable H ↔ Integrable g
  have hchamber : ∀ σ : Equiv.Perm (Fin n),
      IntegrableOn H (openRealPartChamber n σ) ↔ Integrable g := fun σ ↦ by
    have heq : IntegrableOn H (openRealPartChamber n σ) ↔
        IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • g (f x)) (openRealPartChamber n σ) := by
      simp only [H, hdet]
    rw [heq, ← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (isOpen_openRealPartChamber n σ).measurableSet
      (fun x _ ↦ (hdiff x).hasFDerivAt.hasFDerivWithinAt) (hinj σ) g,
      IntegrableOn, Measure.restrict_congr_set (ae_eq_univ.mpr (hnull σ)), Measure.restrict_univ]
  have hU : Integrable H ↔
      IntegrableOn H (⋃ σ : Equiv.Perm (Fin n), openRealPartChamber n σ) := by
    rw [← integrableOn_univ, IntegrableOn, IntegrableOn, Measure.restrict_congr_set
      (ae_eq_univ.mpr (volume_compl_iUnion_openRealPartChamber_eq_zero n)).symm]
  rw [hU, integrableOn_finite_iUnion]
  exact ⟨fun h ↦ (hchamber 1).mp (h 1), fun hg σ ↦ (hchamber σ).mpr hg⟩

private theorem lintegral_chamber {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)} {J : (Fin n → ℂ) → ℝ}
    (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (hinj : ∀ σ : Equiv.Perm (Fin n), InjOn f (openRealPartChamber n σ))
    (hnull : ∀ σ : Equiv.Perm (Fin n), volume (f '' openRealPartChamber n σ)ᶜ = 0)
    (hdet : ∀ x, |(fderiv ℝ f x).det| = J x) (g : (Fin n → ℂ) → ℝ≥0∞) :
    ∫⁻ x : Fin n → ℂ, ENNReal.ofReal (J x) * g (f x) =
      (n.factorial : ℝ≥0∞) * ∫⁻ w : Fin n → ℂ, g w := by
  let H : (Fin n → ℂ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (J x) * g (f x)
  change ∫⁻ x, H x = (n.factorial : ℝ≥0∞) * ∫⁻ w, g w
  have hchamber : ∀ σ : Equiv.Perm (Fin n),
      ∫⁻ x in openRealPartChamber n σ, H x = ∫⁻ w : Fin n → ℂ, g w := fun σ ↦ by
    have heq : ∫⁻ x in openRealPartChamber n σ, H x =
        ∫⁻ x in openRealPartChamber n σ, ENNReal.ofReal |(fderiv ℝ f x).det| * g (f x) := by
      simp only [H, hdet]
    rw [heq, ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (isOpen_openRealPartChamber n σ).measurableSet
      (fun x _ ↦ (hdiff x).hasFDerivAt.hasFDerivWithinAt) (hinj σ) g,
      Measure.restrict_congr_set (ae_eq_univ.mpr (hnull σ)), Measure.restrict_univ]
  have hU_vol : volume.restrict (⋃ σ : Equiv.Perm (Fin n), openRealPartChamber n σ) = volume := by
    rw [Measure.restrict_congr_set
      (ae_eq_univ.mpr (volume_compl_iUnion_openRealPartChamber_eq_zero n)), Measure.restrict_univ]
  calc ∫⁻ x, H x = ∫⁻ x in ⋃ σ : Equiv.Perm (Fin n), openRealPartChamber n σ, H x := by rw [hU_vol]
    _ = ∑' σ : Equiv.Perm (Fin n), ∫⁻ x in openRealPartChamber n σ, H x := by
      rw [Measure.restrict_iUnion (pairwise_disjoint_openRealPartChamber n)
        (fun σ ↦ (isOpen_openRealPartChamber n σ).measurableSet), lintegral_sum_measure]
    _ = ∑ σ : Equiv.Perm (Fin n), ∫⁻ x in openRealPartChamber n σ, H x := tsum_fintype _
    _ = ∑ _σ : Equiv.Perm (Fin n), ∫⁻ w : Fin n → ℂ, g w :=
      Finset.sum_congr rfl fun σ _ ↦ hchamber σ
    _ = (n.factorial : ℝ≥0∞) * ∫⁻ w : Fin n → ℂ, g w := by
      simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]

private theorem integral_chamber {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {J : (Fin n → ℂ) → ℝ}
    (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (hinj : ∀ σ : Equiv.Perm (Fin n), InjOn f (openRealPartChamber n σ))
    (hnull : ∀ σ : Equiv.Perm (Fin n), volume (f '' openRealPartChamber n σ)ᶜ = 0)
    (hdet : ∀ x, |(fderiv ℝ f x).det| = J x) (g : (Fin n → ℂ) → F) :
    ∫ x : Fin n → ℂ, J x • g (f x) = (n.factorial : ℝ) • ∫ w : Fin n → ℂ, g w := by
  let H : (Fin n → ℂ) → F := fun x ↦ J x • g (f x); change ∫ x, H x = (n.factorial : ℝ) • ∫ w, g w
  by_cases hg : Integrable g
  · have hH : Integrable H := (integrable_chamber_iff hdiff hinj hnull hdet g).mpr hg
    have hchamber : ∀ σ : Equiv.Perm (Fin n),
        ∫ x in openRealPartChamber n σ, H x = ∫ w : Fin n → ℂ, g w := fun σ ↦ by
      have heq : ∫ x in openRealPartChamber n σ, H x =
          ∫ x in openRealPartChamber n σ, |(fderiv ℝ f x).det| • g (f x) := by
        simp only [H, hdet]
      rw [heq, ← integral_image_eq_integral_abs_det_fderiv_smul volume
        (isOpen_openRealPartChamber n σ).measurableSet
        (fun x _ ↦ (hdiff x).hasFDerivAt.hasFDerivWithinAt) (hinj σ) g,
        Measure.restrict_congr_set (ae_eq_univ.mpr (hnull σ)), Measure.restrict_univ]
    have hae : ∀ᵐ x : Fin n → ℂ ∂volume,
        x ∈ ⋃ σ : Equiv.Perm (Fin n), openRealPartChamber n σ := by
      have hset : {a : Fin n → ℂ | a ∉ ⋃ σ : Equiv.Perm (Fin n), openRealPartChamber n σ} =
          (⋃ σ : Equiv.Perm (Fin n), openRealPartChamber n σ)ᶜ := rfl
      rw [ae_iff, hset]; exact volume_compl_iUnion_openRealPartChamber_eq_zero n
    calc ∫ x, H x = ∫ x in ⋃ σ : Equiv.Perm (Fin n), openRealPartChamber n σ, H x :=
          integral_eq_setIntegral hae H
      _ = ∑ σ : Equiv.Perm (Fin n), ∫ x in openRealPartChamber n σ, H x :=
          integral_iUnion_fintype (fun σ ↦ (isOpen_openRealPartChamber n σ).measurableSet)
            (pairwise_disjoint_openRealPartChamber n) (fun _ ↦ hH.integrableOn)
      _ = ∑ _σ : Equiv.Perm (Fin n), ∫ w : Fin n → ℂ, g w :=
          Finset.sum_congr rfl fun σ _ ↦ hchamber σ
      _ = (n.factorial : ℝ) • ∫ w : Fin n → ℂ, g w := by
          simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  · have hnotH : ¬ Integrable H := mt (integrable_chamber_iff hdiff hinj hnull hdet g).mp hg
    rw [integral_undef hnotH, integral_undef hg, smul_zero]

/-- Integrability criterion for the `((m + 1)!)`-to-`1` primary Neretin change of variables. -/
theorem integrable_neretinPrimaryMap_iff {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {z : Fin m → ℂ} (hz : Function.Injective z)
    (g : (Fin (m + 1) → ℂ) → F) :
    Integrable (fun u : Fin (m + 1) → ℂ ↦
        ((∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) /
          ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) •
          g (Polynomial.neretinPrimaryMap z u)) ↔ Integrable g :=
  integrable_chamber_iff (fun u ↦ (hasFDerivAt_neretinPrimaryMap_real z u).differentiableAt)
    (injOn_neretinPrimaryMap_openRealPartChamber hz)
    (volume_compl_image_neretinPrimaryMap_eq_zero hz)
    (abs_det_fderiv_neretinPrimaryMap_of_injective hz) g

/-- Lebesgue integral change of variables for `Polynomial.neretinPrimaryMap z`: integrating against
the real Jacobian determinant over `Fin (m + 1) → ℂ` equals `(m + 1)!` times the integral over
the target space. -/
theorem lintegral_neretinPrimaryMap {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (g : (Fin (m + 1) → ℂ) → ℝ≥0∞) :
    ∫⁻ u : Fin (m + 1) → ℂ,
        ENNReal.ofReal ((∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) /
          ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) *
          g (Polynomial.neretinPrimaryMap z u) =
      ((m + 1).factorial : ℝ≥0∞) * ∫⁻ w : Fin (m + 1) → ℂ, g w :=
  lintegral_chamber (fun u ↦ (hasFDerivAt_neretinPrimaryMap_real z u).differentiableAt)
    (injOn_neretinPrimaryMap_openRealPartChamber hz)
    (volume_compl_image_neretinPrimaryMap_eq_zero hz)
    (abs_det_fderiv_neretinPrimaryMap_of_injective hz) g

/-- Bochner integral change of variables for `Polynomial.neretinPrimaryMap z`: integrating against
the real Jacobian determinant over `Fin (m + 1) → ℂ` equals `(m + 1)!` times the integral over
the target space. -/
theorem integral_neretinPrimaryMap {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {z : Fin m → ℂ} (hz : Function.Injective z)
    (g : (Fin (m + 1) → ℂ) → F) :
    ∫ u : Fin (m + 1) → ℂ,
        ((∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) /
          ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) •
          g (Polynomial.neretinPrimaryMap z u) =
      ((m + 1).factorial : ℝ) • ∫ w : Fin (m + 1) → ℂ, g w :=
  integral_chamber (fun u ↦ (hasFDerivAt_neretinPrimaryMap_real z u).differentiableAt)
    (injOn_neretinPrimaryMap_openRealPartChamber hz)
    (volume_compl_image_neretinPrimaryMap_eq_zero hz)
    (abs_det_fderiv_neretinPrimaryMap_of_injective hz) g

/-- Integrability criterion for the `(m!)`-to-`1` dual Neretin change of variables. -/
theorem integrable_neretinDualMap_iff {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : Fin (m + 1) → ℂ} (hu : Function.Injective u)
    (g : (Fin m → ℂ) → F) :
    Integrable (fun z : Fin m → ℂ ↦
        ((∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) /
          ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) •
          g (Polynomial.neretinDualMap u z)) ↔ Integrable g :=
  integrable_chamber_iff (fun z ↦ (hasFDerivAt_neretinDualMap_real u z).differentiableAt)
    (injOn_neretinDualMap_openRealPartChamber hu)
    (volume_compl_image_neretinDualMap_eq_zero hu)
    (abs_det_fderiv_neretinDualMap_of_injective hu) g

/-- Lebesgue integral change of variables for `Polynomial.neretinDualMap u`: integrating against the
real Jacobian determinant over `Fin m → ℂ` equals `m!` times the integral over the target space. -/
theorem lintegral_neretinDualMap {m : ℕ} {u : Fin (m + 1) → ℂ} (hu : Function.Injective u)
    (g : (Fin m → ℂ) → ℝ≥0∞) :
    ∫⁻ z : Fin m → ℂ,
        ENNReal.ofReal ((∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) /
          ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) *
          g (Polynomial.neretinDualMap u z) =
      (m.factorial : ℝ≥0∞) * ∫⁻ w : Fin m → ℂ, g w :=
  lintegral_chamber (fun z ↦ (hasFDerivAt_neretinDualMap_real u z).differentiableAt)
    (injOn_neretinDualMap_openRealPartChamber hu)
    (volume_compl_image_neretinDualMap_eq_zero hu)
    (abs_det_fderiv_neretinDualMap_of_injective hu) g

/-- Bochner integral change of variables for `Polynomial.neretinDualMap u`: integrating against the
real Jacobian determinant over `Fin m → ℂ` equals `m!` times the integral over the target space. -/
theorem integral_neretinDualMap {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : Fin (m + 1) → ℂ} (hu : Function.Injective u)
    (g : (Fin m → ℂ) → F) :
    ∫ z : Fin m → ℂ,
        ((∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) /
          ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) •
          g (Polynomial.neretinDualMap u z) =
      (m.factorial : ℝ) • ∫ w : Fin m → ℂ, g w :=
  integral_chamber (fun z ↦ (hasFDerivAt_neretinDualMap_real u z).differentiableAt)
    (injOn_neretinDualMap_openRealPartChamber hu)
    (volume_compl_image_neretinDualMap_eq_zero hu)
    (abs_det_fderiv_neretinDualMap_of_injective hu) g

end ChangeOfVariables

end Complex
