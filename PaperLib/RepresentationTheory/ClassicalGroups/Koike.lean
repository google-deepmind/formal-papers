/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.Contragredient
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Koike's Rational Schur Theorem and Magee's Dimension Polynomiality

This module proves Koike's signed rational Schur decomposition for composite dominant weights of
$U(N)$ and $\mathrm{GL}_N(\mathbb{C})$, together with Magee's polynomiality and degree asymptotic
for composite rational Weyl dimensions.

1. **Composite dominant weights**: `TauCeti.DominantWeight.composite` defines
   $[\alpha, \beta]_N + n \cdot \mathbf{1} = (\alpha_0 + n, \dots, n - \beta_0) \in X^+(T_N)$ for
   $\ell(\alpha) + \ell(\beta) \le N$, with shift, contragredient duality, and determinant-twist
   identities.
2. **Koike's rational Schur theorem**: `TauCeti.unitaryWeylChar_composite` proves for $U \in U(N)$
   $$\chi_{[\alpha,\beta]_N}(U) = \sum_{p_1 = 0}^{\min(|\alpha|, |\beta|)} (-1)^{p_1}
   \sum_{\mu \vdash p_1} \sum_{\alpha_1 \vdash |\alpha|-p_1} \sum_{\beta_1 \vdash |\beta|-p_1}
   c^\alpha_{\mu, \alpha_1} c^\beta_{\mu', \beta_1}
   \chi_{\alpha_1}(U) \chi_{\beta_1}(U^{-1}),$$
   via an exact $N \times N$ Cauchy-type determinant identity, Cauchy/dual Cauchy identities, and
   the Littlewood–Richardson rule. `TauCeti.koike_fin_two_witness` verifies the rank-$2$ witness
   $d((1, -1)) = 2 \cdot 2 - 1 = 3$ (versus the unsigned sum $5 \ne 3$).
3. **Magee's polynomiality**: `TauCeti.koikeDimensionPoly` and
   `TauCeti.exists_polynomial_weylDimension_composite` show that $d_{\mathrm{A}}([\alpha,\beta]_N)$
   equals a polynomial $P \in \mathbb{Q}[X]$ of degree $|\alpha| + |\beta|$ and positive leading
   coefficient $f^\alpha f^\beta / (|\alpha|! \, |\beta|!)$ for all
   $N \ge \ell(\alpha) + \ell(\beta)$.

## Main declarations

* `TauCeti.DominantWeight.composite`, `composite_def`, `composite_apply`,
  `composite_apply_eq_add_sub`, `composite_shift`, `dual_composite`, `detShift_composite_eq`,
  `detShift_composite`, `detShift_composite_succ`, `composite_bot_right`, `composite_bot_left`.
* `TauCeti.char_rationalWeylRep_composite_diagGL`, `TauCeti.unitaryWeylChar_composite`,
  `TauCeti.koike_fin_two_witness`.
* `TauCeti.hookContentPoly`, `TauCeti.koikeDimensionPoly`, `TauCeti.natDegree_koikeDimensionPoly`,
  `TauCeti.leadingCoeff_koikeDimensionPoly`, `TauCeti.eval_koikeDimensionPoly`,
  `TauCeti.exists_polynomial_weylDimension_composite`.

## References

* Thibaut Lemoine, *Almost flat highest weights and application to Wilson loops on compact
  surfaces*, arXiv:2303.11286 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open Finset

/-! ### Composite dominant weights -/

namespace DominantWeight

private theorem composite_piecewise_eq_add_sub {N : ℕ} (α β : YoungDiagram) (n : ℤ)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) (i : Fin N) :
    (if (i : ℕ) < α.colLen 0 then (α.rowLen i : ℤ) + n
      else if (i : ℕ) < N - β.colLen 0 then n
      else n - (β.rowLen (N - 1 - i) : ℤ)) =
      (α.rowLen i : ℤ) - (β.rowLen (N - 1 - i) : ℤ) + n := by
  have hiN : (i : ℕ) < N := i.isLt
  split_ifs with h1 h2
  · rw [β.rowLen_eq_zero_iff.mpr (by omega), Nat.cast_zero, sub_zero]
  · rw [α.rowLen_eq_zero_iff.mpr (not_lt.mp h1), β.rowLen_eq_zero_iff.mpr (by omega)]
    simp
  · rw [α.rowLen_eq_zero_iff.mpr (by omega), Nat.cast_zero, zero_sub]; ring

/-- The **composite dominant weight** $[\alpha, \beta]_N + n \cdot \mathbf{1} \in X^+(T_N)$
associated to Young diagrams $\alpha, \beta$ satisfying $\ell(\alpha) + \ell(\beta) \le N$ and an
integer determinant shift $n \in \mathbb{Z}$. -/
@[expose]
def composite (N : ℕ) (α β : YoungDiagram) (n : ℤ)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) : DominantWeight N :=
  ⟨fun i : Fin N ↦
    if (i : ℕ) < α.colLen 0 then (α.rowLen i : ℤ) + n
    else if (i : ℕ) < N - β.colLen 0 then n
    else n - (β.rowLen (N - 1 - i) : ℤ), by
      intro i j hij; dsimp only
      rw [composite_piecewise_eq_add_sub α β n hN i, composite_piecewise_eq_add_sub α β n hN j]
      have hij' : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
      have hα := α.rowLen_anti i j hij'
      have hβ := β.rowLen_anti _ _ (by omega : N - 1 - (j : ℕ) ≤ N - 1 - (i : ℕ))
      omega⟩

/-- Definitional unfolding of `TauCeti.DominantWeight.composite`. -/
theorem composite_def (N : ℕ) (α β : YoungDiagram) (n : ℤ)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) :
    composite N α β n hN =
      ⟨fun i : Fin N ↦
        if (i : ℕ) < α.colLen 0 then (α.rowLen i : ℤ) + n
        else if (i : ℕ) < N - β.colLen 0 then n
        else n - (β.rowLen (N - 1 - i) : ℤ),
        (composite N α β n hN).property⟩ := rfl

/-- Entrywise piecewise formula for `TauCeti.DominantWeight.composite`. -/
@[simp, grind =]
theorem composite_apply (N : ℕ) (α β : YoungDiagram) (n : ℤ)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) (i : Fin N) :
    (composite N α β n hN).val i =
      if (i : ℕ) < α.colLen 0 then (α.rowLen i : ℤ) + n
      else if (i : ℕ) < N - β.colLen 0 then n
      else n - (β.rowLen (N - 1 - i) : ℤ) := rfl

/-- Uniform difference formula for the coordinates of `TauCeti.DominantWeight.composite`:
$([\alpha, \beta]_N + n \cdot \mathbf{1})_i = \alpha_i - \beta_{N - 1 - i} + n$. -/
theorem composite_apply_eq_add_sub (N : ℕ) (α β : YoungDiagram) (n : ℤ)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) (i : Fin N) :
    (composite N α β n hN).val i =
      (α.rowLen i : ℤ) - (β.rowLen (N - 1 - i) : ℤ) + n := by
  rw [composite_apply, composite_piecewise_eq_add_sub α β n hN i]

/-- Shifting a composite dominant weight by `m` translates its determinant shift parameter. -/
@[simp]
theorem composite_shift (N : ℕ) (α β : YoungDiagram) (n m : ℤ)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) :
    (composite N α β n hN).shift m = composite N α β (n + m) hN := by
  ext i; rw [shift_apply, composite_apply_eq_add_sub, composite_apply_eq_add_sub]; ring

/-- Contragredient duality swaps the two diagrams and negates the shift of a composite dominant
weight. -/
@[simp]
theorem dual_composite (N : ℕ) (α β : YoungDiagram) (n : ℤ)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) :
    (composite N α β n hN).dual = composite N β α (-n) (by omega) := by
  ext i; have hi : (i : ℕ) < N := i.isLt
  rw [dual_apply, composite_apply_eq_add_sub, composite_apply_eq_add_sub, Fin.val_rev,
    show N - ((i : ℕ) + 1) = N - 1 - (i : ℕ) by omega,
    show N - 1 - (N - 1 - (i : ℕ)) = (i : ℕ) by omega]; ring

/-- Determinant-shift exponent of a nonempty composite dominant weight in full generality. -/
theorem detShift_composite_eq {N : ℕ} (hpos : 0 < N) (α β : YoungDiagram) (n : ℤ)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) :
    (composite N α β n hN).detShift = (α.rowLen (N - 1) : ℤ) - (β.rowLen 0 : ℤ) + n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [detShift_succ, composite_apply_eq_add_sub, Fin.val_last,
    show m + 1 - 1 = m by omega, show m - m = 0 by omega]

/-- Determinant-shift exponent of a composite dominant weight when `α.colLen 0 < N`
(in particular whenever `β ≠ ⊥` or `α.colLen 0 + β.colLen 0 < N`): `n - β.rowLen 0`. -/
theorem detShift_composite {N : ℕ} {α : YoungDiagram} (hα : α.colLen 0 < N) (β : YoungDiagram)
    (n : ℤ) (hN : α.colLen 0 + β.colLen 0 ≤ N) :
    (composite N α β n hN).detShift = n - (β.rowLen 0 : ℤ) := by
  rw [detShift_composite_eq (Nat.zero_lt_of_lt hα) α β n hN,
    α.rowLen_eq_zero_iff.mpr (Nat.le_sub_one_of_lt hα), Nat.cast_zero, zero_sub]; ring

/-- Determinant-shift exponent of a composite dominant weight in rank `m + 1` when
`α.colLen 0 ≤ m`. -/
theorem detShift_composite_succ (m : ℕ) {α : YoungDiagram} (hα : α.colLen 0 ≤ m)
    (β : YoungDiagram) (n : ℤ) (hN : α.colLen 0 + β.colLen 0 ≤ m + 1) :
    (composite (m + 1) α β n hN).detShift = n - (β.rowLen 0 : ℤ) :=
  detShift_composite (Nat.lt_succ_of_le hα) β n hN

/-- With empty negative part and shift `0`, `composite` recovers `weightOfShape N α`. -/
@[simp]
theorem composite_bot_right (N : ℕ) (α : YoungDiagram)
    (hN : α.colLen 0 + (⊥ : YoungDiagram).colLen 0 ≤ N) :
    composite N α ⊥ 0 hN = weightOfShape N α := by
  ext i; rw [composite_apply_eq_add_sub, weightOfShape_apply]; simp

/-- With empty positive part and shift `0`, `composite` recovers `(weightOfShape N β).dual`. -/
@[simp]
theorem composite_bot_left (N : ℕ) (β : YoungDiagram)
    (hN : (⊥ : YoungDiagram).colLen 0 + β.colLen 0 ≤ N) :
    composite N ⊥ β 0 hN = (weightOfShape N β).dual := by
  ext i; have hi : (i : ℕ) < N := i.isLt
  rw [composite_apply_eq_add_sub, dual_apply, weightOfShape_apply, Fin.val_rev,
    YoungDiagram.rowLen_bot, Nat.cast_zero, zero_sub, add_zero,
    show N - ((i : ℕ) + 1) = N - 1 - (i : ℕ) by omega]

end DominantWeight

private def finSplitEquiv {N p q : ℕ} (hN : p + q ≤ N) :
    Fin p ⊕ Fin (N - p - q) ⊕ Fin q ≃ Fin N where
  toFun
    | Sum.inl i => ⟨i, by omega⟩
    | Sum.inr (Sum.inl j) => ⟨p + j, by omega⟩
    | Sum.inr (Sum.inr k) => ⟨N - 1 - k, by omega⟩
  invFun x :=
    if h1 : (x : ℕ) < p then Sum.inl ⟨x, h1⟩
    else if h2 : (x : ℕ) < N - q then Sum.inr (Sum.inl ⟨(x : ℕ) - p, by omega⟩)
    else Sum.inr (Sum.inr ⟨N - 1 - (x : ℕ), by have := x.isLt; omega⟩)
  left_inv x := by
    rcases x with i | j | k
    · simp [i.isLt]
    · have := j.isLt; dsimp only; split_ifs <;> first | omega | (congr 2; ext; dsimp; omega)
    · have := k.isLt; dsimp only; split_ifs <;> first | omega | (congr 2; ext; dsimp; omega)
  right_inv x := by have := x.isLt; dsimp only; split_ifs <;> ext <;> dsimp <;> omega

/-! ### Exact Cauchy-type `N × N` matrix determinant identity -/

section CauchyDet

open Polynomial

private noncomputable def koikeRowPoly {R : Type*} [CommRing R] (N p q : ℕ) (hN : p + q ≤ N)
    (u : Fin p → R) (v : Fin q → R) (i : Fin N) : Polynomial R :=
  if hi : (i : ℕ) < p then
    X ^ (N - p - q) * (∏ i' ∈ univ.erase ⟨i, hi⟩, (1 - C (u i') * X)) *
      (∏ k' : Fin q, (X - C (v k')))
  else if _ : (i : ℕ) < N - q then
    X ^ (N - 1 - (i : ℕ) - q) * (∏ i' : Fin p, (1 - C (u i') * X)) *
      (∏ k' : Fin q, (X - C (v k')))
  else
    (∏ i' : Fin p, (1 - C (u i') * X)) *
      (∏ k' ∈ univ.erase ⟨N - 1 - (i : ℕ), by have := i.isLt; omega⟩, (X - C (v k')))

private theorem natDegree_koikeRowPoly_lt {R : Type*} [CommRing R] {N p q : ℕ}
    (hN : p + q ≤ N) (u : Fin p → R) (v : Fin q → R) (i : Fin N) :
    (koikeRowPoly N p q hN u v i).natDegree < N := by
  have hiN := i.isLt
  have hd1 : ∀ s : Finset (Fin p), (∏ a ∈ s, (1 - C (u a) * X)).natDegree ≤ s.card := fun s ↦
    (natDegree_prod_le s _).trans <| (sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦
      (natDegree_sub_le _ _).trans <| max_le (by simp) <|
        natDegree_mul_le.trans <| by simpa using (natDegree_X_le (R := R))).trans (by simp)
  have hd2 : ∀ s : Finset (Fin q), (∏ b ∈ s, (X - C (v b))).natDegree ≤ s.card := fun s ↦
    (natDegree_prod_le s _).trans <| (sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦
      (natDegree_sub_le _ _).trans <| max_le (natDegree_X_le (R := R)) (by simp)).trans (by simp)
  unfold koikeRowPoly; split_ifs with h1 h2
  · exact (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (natDegree_X_pow_le _) (hd1 _))) (hd2 _))).trans_lt
      (by simp [card_erase_of_mem]; omega)
  · exact (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (natDegree_X_pow_le _) (hd1 _))) (hd2 _))).trans_lt (by simp; omega)
  · exact (natDegree_mul_le.trans (add_le_add (hd1 _) (hd2 _))).trans_lt
      (by simp [card_erase_of_mem]; omega)

private theorem map_koikeRowPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {N p q : ℕ} (hN : p + q ≤ N) (u : Fin p → R) (v : Fin q → R) (i : Fin N) :
    (koikeRowPoly N p q hN u v i).map φ = koikeRowPoly N p q hN (φ ∘ u) (φ ∘ v) i := by
  unfold koikeRowPoly
  split_ifs <;> simp [Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_one, map_C, map_X]

private theorem det_revVandermonde {R : Type*} [CommRing R] (N : ℕ) (z : Fin N → R) :
    (Matrix.of fun i j : Fin N ↦ z j ^ (N - 1 - (i : ℕ))).det =
      ∏ a : Fin N, ∏ b ∈ Ioi a, (z a - z b) := by
  have h := congrArg (MvPolynomial.eval z) (alternant_staircase_eq_prod_sub (R := R) N)
  rw [alternant_def, ← Matrix.det_transpose, RingHom.map_det, map_prod,
    show (MvPolynomial.eval z).mapMatrix (Matrix.of fun i j : Fin N ↦
        (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ (N - 1 - (j : ℕ))).transpose =
      Matrix.of fun i j : Fin N ↦ z j ^ (N - 1 - (i : ℕ)) by ext i j; simp] at h
  exact h.trans <| prod_congr rfl fun _ _ ↦ by rw [map_prod]; exact prod_congr rfl fun _ _ ↦ by simp

private theorem det_koike_eval_eq_det_coeff_mul {R : Type*} [CommRing R] {N p q : ℕ}
    (hN : p + q ≤ N) (u : Fin p → R) (v : Fin q → R) (z : Fin N → R) :
    (Matrix.of fun i j : Fin N ↦ (koikeRowPoly N p q hN u v i).eval (z j)).det =
      (Matrix.of fun i m : Fin N ↦
        (koikeRowPoly N p q hN u v i).coeff (N - 1 - (m : ℕ))).det *
        ∏ a : Fin N, ∏ b ∈ Ioi a, (z a - z b) := by
  rw [← det_revVandermonde N z, ← Matrix.det_mul]; congr 1; ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, eval_eq_sum_range' (natDegree_koikeRowPoly_lt hN u v i),
    ← Fin.sum_univ_eq_sum_range]
  refine (Equiv.sum_comp Fin.revPerm
    (fun m : Fin N ↦ (koikeRowPoly N p q hN u v i).coeff m * z j ^ (m : ℕ))).symm.trans <|
    sum_congr rfl fun m _ ↦ by
      simp [Fin.val_rev, show N - ((m : ℕ) + 1) = N - 1 - (m : ℕ) by omega]

private theorem det_eq_prod_mul_det_submatrix {N p q : ℕ} (hN : p + q ≤ N)
    {K : Type*} [CommRing K] (M : Matrix (Fin N) (Fin N) K)
    (h1 : ∀ i j : Fin N, (j : ℕ) < p → i ≠ j → M i j = 0)
    (h3 : ∀ i j : Fin N, N - q ≤ (j : ℕ) → i ≠ j → M i j = 0) :
    M.det = (∏ j : Fin p, M ⟨j, by omega⟩ ⟨j, by omega⟩) *
      (∏ k : Fin q, M ⟨N - 1 - k, by omega⟩ ⟨N - 1 - k, by omega⟩) *
      (M.submatrix (fun i : Fin (N - p - q) ↦ ⟨p + i, by omega⟩)
        (fun j : Fin (N - p - q) ↦ ⟨p + j, by omega⟩)).det := by
  classical
  let pred : Fin N → Prop := fun x ↦ p ≤ (x : ℕ) ∧ (x : ℕ) < N - q
  let emb : Fin (N - p - q) ≃ {x : Fin N // pred x} :=
    ⟨fun i ↦ ⟨⟨p + i, by omega⟩, Nat.le_add_right p i, by dsimp; omega⟩,
      fun x ↦ ⟨(x.val : ℕ) - p, by have := x.property; omega⟩, fun i ↦ Fin.ext (by dsimp; omega),
      fun x ↦ Subtype.ext (Fin.ext (by have := x.property; dsimp; omega))⟩
  have hprod_eq : ∀ τ : Equiv.Perm (Fin (N - p - q)),
      (∏ i : Fin N, M ((τ.extendDomain emb) i) i) =
        (∏ j : Fin p, M ⟨j, by omega⟩ ⟨j, by omega⟩) *
        (∏ k : Fin q, M ⟨N - 1 - k, by omega⟩ ⟨N - 1 - k, by omega⟩) *
        (∏ i : Fin (N - p - q), M (emb (τ i)).val (emb i).val) := fun τ ↦ by
    rw [← Equiv.prod_comp (finSplitEquiv hN), Fintype.prod_sum_type, Fintype.prod_sum_type]
    dsimp only [finSplitEquiv, Equiv.coe_fn_mk]
    rw [mul_comm (∏ _ : Fin (N - p - q), _), ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (prod_congr rfl fun j _ ↦ by
        rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ (fun h ↦ by dsimp [pred] at h; omega)])
      (prod_congr rfl fun k _ ↦ by
        have := k.isLt
        rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ (fun h ↦ by dsimp [pred] at h; omega)]))
      (prod_congr rfl fun i _ ↦
        congrArg (fun x ↦ M x (emb i).val) (Equiv.Perm.extendDomain_apply_image τ emb i))
  rw [Matrix.det_apply, Matrix.det_apply, mul_sum]; symm
  refine sum_bij_ne_zero (fun τ _ _ ↦ Equiv.Perm.extendDomain τ emb) (fun _ _ _ ↦ mem_univ _)
    (fun _ _ _ _ _ _ h ↦ Equiv.ext fun a ↦ emb.injective <| Subtype.ext <| by
      simpa only [Equiv.Perm.extendDomain_apply_image] using
        congrArg (fun σ : Equiv.Perm (Fin N) ↦ σ (emb a).val) h) (fun σ _ hne ↦ ?_) (fun τ _ _ ↦ by
      simp only [Units.smul_def, zsmul_eq_mul, Equiv.Perm.sign_extendDomain, hprod_eq τ,
        Matrix.submatrix_apply, emb, Equiv.coe_fn_mk]; ring)
  have hfix : ∀ j : Fin N, ¬ pred j → σ j = j := fun j hj ↦ by
    by_contra hne_j; rw [Units.smul_def, zsmul_eq_mul] at hne
    exact hne (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j)
      ((lt_or_ge (j : ℕ) p).elim (fun hlt ↦ h1 (σ j) j hlt hne_j)
        (fun hge ↦ h3 (σ j) j (not_lt.mp fun h2 ↦ hj ⟨hge, h2⟩) hne_j))))
  let τ : Equiv.Perm (Fin (N - p - q)) := emb.symm.permCongr
    ⟨fun x ↦ ⟨σ x.val, by_contra fun h ↦ h ((σ.injective (hfix _ h)).symm ▸ x.property)⟩,
      fun x ↦ ⟨σ⁻¹ x.val, by_contra fun h ↦ h (by
        have heq := hfix _ h; rw [Equiv.Perm.inv_def, σ.apply_symm_apply] at heq; exact heq ▸
            x.property)⟩,
      fun x ↦ Subtype.ext (σ.symm_apply_apply x.val), fun x ↦ Subtype.ext
          (σ.apply_symm_apply x.val)⟩
  have hτ_eq : τ.extendDomain emb = σ := Equiv.ext fun x ↦ by
    by_cases hx : pred x
    · rw [Equiv.Perm.extendDomain_apply_subtype _ _ hx]; simp [τ]
    · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hx, hfix x hx]
  refine ⟨τ, mem_univ _, fun h0 ↦ hne ?_, hτ_eq⟩
  rw [← hτ_eq, Units.smul_def, zsmul_eq_mul, Equiv.Perm.sign_extendDomain, hprod_eq τ]
  rw [Units.smul_def, zsmul_eq_mul] at h0
  simp only [Matrix.submatrix_apply, emb, Equiv.coe_fn_mk] at h0 ⊢; linear_combination h0

private theorem prod_Ioi_fin_add {M : Type*} [CommMonoid M] (a b : ℕ)
    (f : Fin (a + b) → Fin (a + b) → M) :
    (∏ i : Fin (a + b), ∏ j ∈ Ioi i, f i j) =
      (∏ i : Fin a, ∏ j ∈ Ioi i, f (Fin.castAdd b i) (Fin.castAdd b j)) *
      (∏ i : Fin a, ∏ j : Fin b, f (Fin.castAdd b i) (Fin.natAdd a j)) *
      (∏ i : Fin b, ∏ j ∈ Ioi i, f (Fin.natAdd a i) (Fin.natAdd a j)) := by
  rw [Fin.prod_univ_add, ← prod_mul_distrib]; congr 1
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [show Ioi (Fin.castAdd b i) = (Ioi i).map (Fin.castAddEmb b) ∪ univ.map (Fin.natAddEmb a)
        by ext x; simp only [mem_Ioi, mem_union, mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
            mem_univ, true_and, Fin.lt_def, Fin.val_castAdd]
           refine ⟨fun hx ↦ ?_, by rintro (⟨_, _, rfl⟩ | ⟨_, rfl⟩) <;> simp <;> omega⟩
           by_cases hxa : (x : ℕ) < a
           · exact Or.inl ⟨⟨x, hxa⟩, hx, Fin.ext rfl⟩
           · exact Or.inr ⟨⟨(x : ℕ) - a, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      prod_union (disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := mem_map.mp h1; obtain ⟨_, _, h⟩ := mem_map.mp h2
        have := congrArg Fin.val h; simp at this; omega), prod_map, prod_map]; rfl
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [show Ioi (Fin.natAdd a i) = (Ioi i).map (Fin.natAddEmb a) by
        ext x; simp only [mem_Ioi, mem_map, Fin.natAddEmb_apply, Fin.lt_def, Fin.val_natAdd]
        exact ⟨fun hx ↦ ⟨⟨(x : ℕ) - a, by omega⟩, by dsimp; omega, Fin.ext (by dsimp; omega)⟩,
          fun ⟨_, _, h⟩ ↦ h ▸ by dsimp; omega⟩, prod_map]; rfl

private theorem prod_erase_eq_prod_Ioi_mul_Iio {M : Type*} [CommMonoid M] (n : ℕ)
    (g : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ univ.erase i, g i j) =
      (∏ i : Fin n, ∏ j ∈ Ioi i, g i j) * (∏ i : Fin n, ∏ j ∈ Ioi i, g j i) := by
  have h1 : ∀ i : Fin n, univ.erase i = Iio i ∪ Ioi i := fun i ↦ by
    ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  simp_rw [h1, prod_union (disjoint_left.mpr fun _ h1 h2 ↦ (mem_Iio.mp h1).not_gt (mem_Ioi.mp h2)),
    prod_mul_distrib, mul_comm (∏ i, ∏ j ∈ Iio i, _)]
  congr 1; rw [prod_sigma', prod_sigma']
  exact prod_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun x ↦ ⟨x.2, x.1⟩) (fun _ hx ↦ by simpa using hx)
    (fun _ hx ↦ by simpa using hx) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem det_koike_coeff_universal (N p q : ℕ) (hpos : 0 < N) (hN : p + q ≤ N) :
    let R₀ := MvPolynomial (Fin p ⊕ Fin q) ℤ
    let u₀ : Fin p → R₀ := fun i ↦ MvPolynomial.X (Sum.inl i)
    let v₀ : Fin q → R₀ := fun k ↦ MvPolynomial.X (Sum.inr k)
    (Matrix.of fun i m : Fin N ↦
      (koikeRowPoly N p q hN u₀ v₀ i).coeff (N - 1 - (m : ℕ))).det =
      (∏ i : Fin p, ∏ i' ∈ Ioi i, (u₀ i - u₀ i')) * (∏ k : Fin q, ∏ k' ∈ Ioi k, (v₀ k - v₀ k')) *
      (∏ i : Fin p, ∏ k : Fin q, (1 - u₀ i * v₀ k)) := by
  intro R₀ u₀ v₀
  let F := FractionRing R₀; let φ : R₀ →+* F := algebraMap R₀ F
  have hinj : Function.Injective φ := IsFractionRing.injective R₀ F; refine hinj ?_
  let uF : Fin p → F := φ ∘ u₀; let vF : Fin q → F := φ ∘ v₀
  have hu_ne : ∀ i : Fin p, uF i ≠ 0 := fun i h ↦ by
    simpa [u₀] using congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ)))
      (hinj (by simpa [uF, φ] using h) : u₀ i = 0)
  let r := N - p - q; have hN_split : N = p + (r + q) := by omega
  let yVal : Fin p ⊕ Fin r ⊕ Fin q → F :=
    Sum.elim (fun i ↦ (uF i)⁻¹) (Sum.elim (fun j' ↦ (j' : F)) vF)
  let yF : Fin N → F := fun j ↦ yVal ((finSplitEquiv hN).symm j)
  have hy_eval : ∀ z, yF (finSplitEquiv hN z) = yVal z := fun _ ↦ by simp [yF]
  have hy_l : ∀ j : Fin p, yF ⟨j, by omega⟩ = (uF j)⁻¹ := fun j ↦ hy_eval (Sum.inl j)
  have hy_m : ∀ j : Fin r, yF ⟨p + j, by omega⟩ = (j : F) := fun j ↦ hy_eval (Sum.inr (Sum.inl j))
  have hy_r' : ∀ k : Fin q, yF ⟨N - 1 - k, by omega⟩ = vF k := fun k ↦ hy_eval (Sum.inr (Sum.inr k))
  have hy_inj : Function.Injective yF := by
    have h_inv_ne : ∀ (i : Fin p) (z : R₀), (uF i)⁻¹ ≠ φ z := fun i z h ↦ by
      have heq : (1 : R₀) = z * u₀ i := hinj <| by
        simpa [φ, uF] using (inv_mul_cancel₀ (hu_ne i)).symm.trans (congrArg (· * uF i) h)
      simpa [u₀] using congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℤ))) heq
    have h_natv : ∀ (m : ℕ) (k : Fin q), (m : F) ≠ vF k := fun m k h ↦ by
      have heq : (m : R₀) = v₀ k := hinj (by simpa [φ, vF] using h)
      have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℤ))) heq
      have h1 := congrArg (MvPolynomial.eval (fun x ↦ if x = Sum.inr k then (1 : ℤ) else 0)) heq
      simp [v₀] at h0 h1; omega
    refine Function.Injective.comp (fun a b hab ↦ ?_) (finSplitEquiv hN).symm.injective
    rcases a with i₁ | j₁ | k₁ <;> rcases b with i₂ | j₂ | k₂ <;> dsimp only [yVal, Sum.elim] at hab
    · exact congrArg Sum.inl (Sum.inl.inj (MvPolynomial.X_injective (hinj (inv_injective hab))))
    · exact absurd (by simpa [φ] using hab) (h_inv_ne i₁ j₂)
    · exact absurd hab (h_inv_ne i₁ (v₀ k₂))
    · exact absurd (by simpa [φ] using hab.symm) (h_inv_ne i₂ j₁)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (Nat.cast_injective hab))
    · exact absurd hab (h_natv j₁ k₂)
    · exact absurd hab.symm (h_inv_ne i₂ (v₀ k₁))
    · exact absurd hab.symm (h_natv j₂ k₁)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Sum.inr.inj (MvPolynomial.X_injective (hinj hab)))
  have hvd_ne : (∏ j : Fin N, ∏ j' ∈ Ioi j, (yF j - yF j')) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ prod_ne_zero_iff.mpr fun _ hb ↦
      sub_ne_zero.mpr (hy_inj.ne (mem_Ioi.mp hb).ne)
  refine mul_right_cancel₀ hvd_ne ?_
  let M : Matrix (Fin N) (Fin N) F :=
    Matrix.of fun i j : Fin N ↦ (koikeRowPoly N p q hN uF vF i).eval (yF j)
  rw [RingHom.map_det, show φ.mapMatrix (Matrix.of fun i m : Fin N ↦
        (koikeRowPoly N p q hN u₀ v₀ i).coeff (N - 1 - (m : ℕ))) =
      Matrix.of fun i m : Fin N ↦ (koikeRowPoly N p q hN uF vF i).coeff (N - 1 - (m : ℕ)) from by
        ext i m; simp [← coeff_map, map_koikeRowPoly φ hN u₀ v₀ i, uF, vF],
    ← det_koike_eval_eq_det_coeff_mul hN uF vF yF]
  change M.det = _
  have h1 : ∀ i j : Fin N, (j : ℕ) < p → i ≠ j → M i j = 0 := fun i j hj hij ↦ by
    have hz : 1 - uF ⟨j, hj⟩ * (uF ⟨j, hj⟩)⁻¹ = 0 := by rw [mul_inv_cancel₀ (hu_ne _), sub_self]
    dsimp [M, koikeRowPoly]; rw [hy_l ⟨j, hj⟩]
    split_ifs with h1i <;>
      simp only [eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_one, eval_C]
    · have hprod : (∏ x ∈ univ.erase (⟨i, h1i⟩ : Fin p), (1 - uF x * (uF ⟨j, hj⟩)⁻¹)) = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨Fin.ext_iff.ne.mpr fun h ↦ hij (Fin.ext h.symm),
          mem_univ _⟩) hz
      simp [hprod]
    all_goals rw [prod_eq_zero (mem_univ (⟨j, hj⟩ : Fin p)) hz]; simp
  have h3 : ∀ i j : Fin N, N - q ≤ (j : ℕ) → i ≠ j → M i j = 0 := fun i j hj hij ↦ by
    have hjN := j.isLt; have hiN := i.isLt
    have hjy : yF j = vF ⟨N - 1 - (j : ℕ), by omega⟩ :=
      (congrArg yF (Fin.ext (by dsimp; omega) :
        j = ⟨N - 1 - (N - 1 - (j : ℕ)), by omega⟩)).trans (hy_r' ⟨N - 1 - (j : ℕ), by omega⟩)
    dsimp [M, koikeRowPoly]; rw [hjy]
    split_ifs <;> simp only [eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_one, eval_C]
    · rw [prod_eq_zero (mem_univ (⟨N - 1 - (j : ℕ), by omega⟩ : Fin q)) (sub_self _), mul_zero]
    · rw [prod_eq_zero (mem_univ (⟨N - 1 - (j : ℕ), by omega⟩ : Fin q)) (sub_self _), mul_zero]
    · rw [prod_eq_zero (mem_erase.mpr ⟨fun h ↦ hij (Fin.ext (by
        have hv := congrArg Fin.val h; dsimp at hv; omega)), mem_univ _⟩) (sub_self _), mul_zero]
  rw [det_eq_prod_mul_det_submatrix hN M h1 h3]
  have hdiag1 : (∏ j : Fin p, M ⟨j, by omega⟩ ⟨j, by omega⟩) =
      (∏ j : Fin p, (uF j)⁻¹ ^ r) * (∏ j : Fin p, ∏ i' ∈ univ.erase j, (1 - uF i' * (uF j)⁻¹)) *
      (∏ j : Fin p, ∏ k' : Fin q, ((uF j)⁻¹ - vF k')) := by
    simp_rw [← prod_mul_distrib]; refine prod_congr rfl fun j _ ↦ ?_
    dsimp [M, koikeRowPoly]; rw [hy_l j, ite_eq_left j.isLt]; simp [eval_prod, r]
  have hdiag3 : (∏ k : Fin q, M ⟨N - 1 - k, by omega⟩ ⟨N - 1 - k, by omega⟩) =
      (∏ k : Fin q, ∏ i' : Fin p, (1 - uF i' * vF k)) *
      (∏ k : Fin q, ∏ k' ∈ univ.erase k, (vF k - vF k')) := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun k _ ↦ ?_; have hk := k.isLt
    dsimp [M, koikeRowPoly]; rw [hy_r' k, dite_eq_right (by omega), dite_eq_right (by omega)]
    simp [eval_prod, show N - 1 - (N - 1 - (k : ℕ)) = k by omega]
  have hmid : (M.submatrix (fun i : Fin r ↦ ⟨p + i, by omega⟩)
      (fun j : Fin r ↦ ⟨p + j, by omega⟩)).det =
      (∏ j : Fin r, (∏ i' : Fin p, (1 - uF i' * (j : F))) * (∏ k' : Fin q, ((j : F) - vF k'))) *
      (∏ a : Fin r, ∏ b ∈ Ioi a, ((a : F) - (b : F))) := by
    rw [show M.submatrix (fun i : Fin r ↦ ⟨p + i, by omega⟩) (fun j : Fin r ↦ ⟨p + j, by omega⟩) =
        Matrix.of fun i j : Fin r ↦
          ((∏ i' : Fin p, (1 - uF i' * (j : F))) * (∏ k' : Fin q, ((j : F) - vF k'))) *
          ((j : F) ^ (r - 1 - (i : ℕ))) from by
        ext i j; have hi := i.isLt; dsimp only [M, Matrix.submatrix_apply, Matrix.of_apply]
        dsimp only [koikeRowPoly]; rw [hy_m j, dite_eq_right (by omega), dite_eq_left (by omega)]
        simp only [eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_C, eval_one]
        rw [show N - 1 - (p + (i : ℕ)) - q = r - 1 - (i : ℕ) by omega]; ring,
      ← det_revVandermonde r (fun j : Fin r ↦ (j : F)), ← Matrix.det_mul_row]; rfl
  have hvand_split : (∏ a : Fin N, ∏ b ∈ Ioi a, (yF a - yF b)) =
      (∏ i : Fin p, ∏ i' ∈ Ioi i, ((uF i)⁻¹ - (uF i')⁻¹)) *
      (∏ i : Fin p, ∏ j' : Fin r, ((uF i)⁻¹ - (j' : F))) *
      (∏ i : Fin p, ∏ k : Fin q, ((uF i)⁻¹ - vF k)) *
      (∏ a : Fin r, ∏ b ∈ Ioi a, ((a : F) - (b : F))) *
      (∏ j' : Fin r, ∏ k : Fin q, ((j' : F) - vF k)) *
      (∏ k : Fin q, ∏ k' ∈ Ioi k, (vF k' - vF k)) := by
    have hcast : ∀ {a b : ℕ} (h : a = b) (g : Fin b → Fin b → F), (∏ i : Fin b, ∏ j ∈ Ioi i, g i j)
        = ∏ i : Fin a, ∏ j ∈ Ioi i, g (Fin.cast h i) (Fin.cast h j) := fun h _ ↦ by subst h; rfl
    have hy_q : ∀ k : Fin q, yF (Fin.cast hN_split.symm (Fin.natAdd p (Fin.natAdd r k))) =
        vF k.rev := fun k ↦ (congrArg yF (Fin.ext (by have := k.isLt; dsimp [r]; omega) :
      Fin.cast hN_split.symm (Fin.natAdd p (Fin.natAdd r k)) = ⟨N - 1 - k.rev, by omega⟩)).trans
      (hy_r' k.rev)
    rw [hcast hN_split.symm, prod_Ioi_fin_add p (r + q), prod_Ioi_fin_add r q]
    have hy_p : ∀ i : Fin p, yF (Fin.cast hN_split.symm (Fin.castAdd (r + q) i)) = (uF i)⁻¹ := hy_l
    have hy_r : ∀ j' : Fin r,
        yF (Fin.cast hN_split.symm (Fin.natAdd p (Fin.castAdd q j'))) = (j' : F) := hy_m
    simp_rw [hy_p, hy_r, hy_q, Fin.prod_univ_add, hy_r, hy_q, prod_mul_distrib,
      show ∀ x : F, (∏ k : Fin q, (x - vF k.rev)) = ∏ k : Fin q, (x - vF k) from
        fun x ↦ Equiv.prod_comp Fin.revPerm (fun k : Fin q ↦ x - vF k)]
    rw [show (∏ k : Fin q, ∏ l ∈ Ioi k, (vF k.rev - vF l.rev)) =
        ∏ k : Fin q, ∏ l ∈ Ioi k, (vF l - vF k) from by
      rw [prod_sigma', prod_sigma']
      exact prod_nbij' (fun x ↦ ⟨x.2.rev, x.1.rev⟩) (fun x ↦ ⟨x.2.rev, x.1.rev⟩)
        (fun _ hx ↦ by simpa [Fin.rev_lt_rev] using hx)
        (fun _ hx ↦ by simpa [Fin.rev_lt_rev] using hx)
        (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) fun _ _ ↦ by simp]; ring
  have hu_factor : (∏ j : Fin p, ∏ i' ∈ univ.erase j, (1 - uF i' * (uF j)⁻¹)) =
      (∏ i : Fin p, ∏ i' ∈ Ioi i, (uF i - uF i')) *
      (∏ i : Fin p, ∏ i' ∈ Ioi i, ((uF i)⁻¹ - (uF i')⁻¹)) := by
    simp_rw [show ∀ j i' : Fin p, 1 - uF i' * (uF j)⁻¹ = (uF j)⁻¹ * (uF j - uF i') from
        fun j i' ↦ by rw [mul_sub, inv_mul_cancel₀ (hu_ne j), mul_comm],
      prod_mul_distrib, prod_erase_eq_prod_Ioi_mul_Iio]
    rw [show (∏ i : Fin p, ∏ j ∈ Ioi i, ((uF i)⁻¹ - (uF j)⁻¹)) =
        (∏ i : Fin p, ∏ j ∈ Ioi i, (uF i)⁻¹) * (∏ i : Fin p, ∏ j ∈ Ioi i, (uF j)⁻¹) *
        (∏ i : Fin p, ∏ j ∈ Ioi i, (uF j - uF i)) from by
      simp_rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by
        field_simp [hu_ne i, hu_ne j]]; ring
  have hur_factor : (∏ j : Fin p, (uF j)⁻¹ ^ r) * (∏ j : Fin r, ∏ i' : Fin p, (1 - uF i' * (j : F)))
      = ∏ i : Fin p, ∏ j' : Fin r, ((uF i)⁻¹ - (j' : F)) := by
    rw [prod_comm (s := univ) (t := univ), show (∏ j : Fin p, (uF j)⁻¹ ^ r) =
      ∏ j : Fin p, ∏ _ : Fin r, (uF j)⁻¹ from prod_congr rfl fun _ _ ↦ by simp]
    simp_rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ prod_congr rfl fun _ _ ↦ by
      rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ (hu_ne i), one_mul]
  rw [hdiag1, hdiag3, hmid, hvand_split, hu_factor, prod_erase_eq_prod_Ioi_mul_Iio q,
    prod_comm (f := fun k i' ↦ (1 - uF i' * vF k)), prod_mul_distrib, ← hur_factor]
  simp only [map_mul, map_prod, map_sub, map_one, uF, vF, Function.comp_apply]; ring

private theorem det_koikeClearedMatrix {R : Type*} [CommRing R] {N p q : ℕ}
    (hN : p + q ≤ N) (u : Fin p → R) (v : Fin q → R) (x : Fin N → R) :
    (Matrix.of fun i j : Fin N ↦ (koikeRowPoly N p q hN u v i).eval (x j)).det =
      (∏ i : Fin p, ∏ i' ∈ Ioi i, (u i - u i')) * (∏ k : Fin q, ∏ k' ∈ Ioi k, (v k - v k')) *
      (∏ i : Fin p, ∏ k : Fin q, (1 - u i * v k)) * (∏ a : Fin N, ∏ b ∈ Ioi a, (x a - x b)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩; simp
  · let ev : MvPolynomial (Fin p ⊕ Fin q) ℤ →+* R :=
      MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim u v)
    have hcoeff := congrArg ev (det_koike_coeff_universal N p q hpos hN)
    rw [RingHom.map_det, show ev.mapMatrix (Matrix.of fun i m : Fin N ↦
        (koikeRowPoly N p q hN (fun a ↦ MvPolynomial.X (Sum.inl a))
          (fun b ↦ MvPolynomial.X (Sum.inr b)) i).coeff (N - 1 - (m : ℕ))) =
        Matrix.of fun i m : Fin N ↦ (koikeRowPoly N p q hN u v i).coeff (N - 1 - (m : ℕ)) from by
        ext i m; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        rw [← coeff_map, map_koikeRowPoly ev hN,
          show (ev ∘ fun a ↦ MvPolynomial.X (Sum.inl a)) = u from funext fun _ ↦ by simp [ev],
          show (ev ∘ fun b ↦ MvPolynomial.X (Sum.inr b)) = v from funext fun _ ↦ by simp [ev]]]
      at hcoeff
    rw [det_koike_eval_eq_det_coeff_mul hN u v x, hcoeff]; simp [ev]

end CauchyDet

/-! ### Koike's signed rational Schur theorem -/

section KoikeTheorem

open MvPolynomial
open YoungDiagram (ofPartition card_ofPartition)

private theorem one_sub_C_mul_X_mul_mk_pow {R : Type*} [CommRing R] (z : R) :
    (1 - PowerSeries.C z * PowerSeries.X) * PowerSeries.mk (fun n ↦ z ^ n) = 1 := by
  ext n; cases n with
  | zero => simp
  | succ n =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]; simp [pow_succ']

private theorem coeff_rename_inl_mul_rename_inr {p q : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin p) R) (Q : MvPolynomial (Fin q) R) (m₁ : Fin p →₀ ℕ) (m₂ : Fin q →₀ ℕ) :
    (rename Sum.inl P * rename Sum.inr Q).coeff
        (m₁.mapDomain Sum.inl + m₂.mapDomain Sum.inr) = P.coeff m₁ * Q.coeff m₂ := by
  classical
  have hm1 : ∀ (f : Fin p →₀ ℕ) (k : Fin q), f.mapDomain Sum.inl (Sum.inr k) = 0 := fun f k ↦
    Finsupp.mapDomain_of_notMem_range f (Sum.inr k) (by rintro ⟨_, h⟩; cases h)
  have hm2 : ∀ (g : Fin q →₀ ℕ) (i : Fin p), g.mapDomain Sum.inr (Sum.inl i) = 0 := fun g i ↦
    Finsupp.mapDomain_of_notMem_range g (Sum.inl i) (by rintro ⟨_, h⟩; cases h)
  rw [coeff_mul, sum_eq_single (m₁.mapDomain Sum.inl, m₂.mapDomain Sum.inr)]
  · rw [coeff_rename_mapDomain _ Sum.inl_injective, coeff_rename_mapDomain _ Sum.inr_injective]
  · intro ⟨a, b⟩ hab hne
    by_cases ha : (rename Sum.inl P).coeff a = 0; · simp [ha]
    by_cases hb : (rename Sum.inr Q).coeff b = 0; · simp [hb]
    obtain ⟨a₀, rfl, _⟩ := coeff_rename_ne_zero Sum.inl P a ha
    obtain ⟨b₀, rfl, _⟩ := coeff_rename_ne_zero Sum.inr Q b hb
    have hab' := Finsupp.ext_iff.mp (mem_antidiagonal.mp hab)
    exfalso; apply hne
    refine Prod.ext (Finsupp.ext fun x ↦ ?_) (Finsupp.ext fun x ↦ ?_) <;> rcases x with i | k
    · simpa [hm2] using hab' (Sum.inl i)
    · rw [hm1, hm1]
    · rw [hm2, hm2]
    · simpa [hm1] using hab' (Sum.inr k)
  · intro h; exfalso; exact h (mem_antidiagonal.mpr rfl)

private noncomputable def betaFinsupp (μ : YoungDiagram) (p : ℕ) : Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin p ↦ μ.betaNumber p i

private theorem coeff_betaFinsupp_diagramSchurPoly_mul_alternant_self {p : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ p) :
    (diagramSchurPoly p ℂ μ * alternant (Fin p) ℂ (fun j ↦ p - 1 - (j : ℕ))).coeff
        (betaFinsupp μ p) = 1 := by
  rw [diagramSchurPoly_mul_alternant p μ hμ]
  simpa [betaFinsupp] using
    coeff_alternant_of_injective (R := ℂ) (μ.strictAnti_betaNumber p).injective 1

private theorem coeff_betaFinsupp_diagramSchurPoly_mul_alternant_ne {p : ℕ}
    (μ γ : YoungDiagram) (hμ : μ.colLen 0 ≤ p) (hne : γ ≠ μ) :
    (diagramSchurPoly p ℂ γ * alternant (Fin p) ℂ (fun j ↦ p - 1 - (j : ℕ))).coeff
        (betaFinsupp μ p) = 0 := by
  by_cases hγ : γ.colLen 0 ≤ p
  · rw [diagramSchurPoly_mul_alternant p γ hγ, coeff_alternant]
    refine sum_eq_zero fun τ hτ ↦ ?_; exfalso; apply hne
    have hτ' : ∀ j : Fin p, μ.betaNumber p (τ j) = γ.betaNumber p j := fun j ↦ by
      simpa [betaFinsupp] using congrFun (mem_filter.mp hτ).2 j
    have hmono : StrictMono (τ : Fin p → Fin p) := fun i j hij ↦ by
      by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with h | h
      · exact hij.ne (τ.injective h.symm)
      · have h1 : γ.betaNumber p j < γ.betaNumber p i := γ.strictAnti_betaNumber p hij
        rw [← hτ' i, ← hτ' j] at h1; exact h1.not_gt (μ.strictAnti_betaNumber p h)
    have hτ1 : ∀ j : Fin p, τ j = j := fun j ↦ by
      have hcard := congrArg card (show Iio (τ j) = (Iio j).image τ by
        ext k; simp only [mem_Iio, mem_image]
        exact ⟨fun hk ↦ ⟨τ.symm k, by_contra fun hge ↦
            (τ.apply_symm_apply k ▸ hmono.monotone (not_lt.mp hge)).not_gt hk,
            τ.apply_symm_apply k⟩, fun ⟨_, ha, h⟩ ↦ h ▸ hmono ha⟩)
      rw [card_image_of_injective _ τ.injective, Fin.card_Iio, Fin.card_Iio] at hcard
      exact Fin.ext hcard
    exact YoungDiagram.eq_of_betaNumber_eq hγ hμ fun i hi ↦ by
      simpa [hτ1 ⟨i, hi⟩] using (hτ' ⟨i, hi⟩).symm
  · rw [diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hγ), zero_mul]; simp

private theorem colLen_zero_le_of_lrTableau {inner outer μ : YoungDiagram}
    (hne : Nat.card (LRTableau inner outer μ) ≠ 0) : μ.colLen 0 ≤ outer.colLen 0 := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨T⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).1
  have hpos : 0 < μ.rowLen (outer.colLen 0) := YoungDiagram.mem_iff_lt_rowLen.mp <|
    YoungDiagram.up_left_mem _ le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
  rw [← show T.val.content (outer.colLen 0) = μ.rowLen (outer.colLen 0) by
      simpa using congrFun T.property.1 (outer.colLen 0),
    SkewSemistandardYoungTableau.content_apply] at hpos
  obtain ⟨c, hc⟩ := card_pos.mp hpos
  simp only [mem_filter, mem_sdiff, YoungDiagram.mem_cells] at hc
  have h1 : c.1 < outer.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (outer.up_left_mem le_rfl (Nat.zero_le _) hc.1.1)
  have h2 := (T.entry_le c.1 c.2).trans_lt h1; omega

private noncomputable def koikeColScale (N p q : ℕ) (t : Fin N → ℂˣ) (j : Fin N) :
    PowerSeries (MvPolynomial (Fin p ⊕ Fin q) ℂ) :=
  PowerSeries.C (C (((t⁻¹ j : ℂˣ) : ℂ) ^ q)) *
    (∏ i : Fin p, PowerSeries.mk fun m ↦ (X (Sum.inl i) * C (t j : ℂ)) ^ m) *
    (∏ k : Fin q, PowerSeries.mk fun m ↦ (X (Sum.inr k) * C ((t⁻¹ j : ℂˣ) : ℂ)) ^ m)

private noncomputable def koikeMatrixB (N p q : ℕ) (hN : p + q ≤ N) (t : Fin N → ℂˣ) :
    Matrix (Fin N) (Fin N) (PowerSeries (MvPolynomial (Fin p ⊕ Fin q) ℂ)) :=
  Matrix.of fun i j ↦
    (koikeRowPoly N p q hN (fun a ↦ PowerSeries.C (X (Sum.inl a)) * PowerSeries.X)
      (fun b ↦ PowerSeries.C (X (Sum.inr b)) * PowerSeries.X) i).eval
      (PowerSeries.C (C (t j : ℂ))) * koikeColScale N p q t j

private theorem koike_cancel_prod_u {R : Type*} [CommRing R] {p : ℕ}
    (u : Fin p → R) (s : Finset (Fin p)) :
    (∏ i' ∈ s, (1 - PowerSeries.C (u i') * PowerSeries.X)) *
      (∏ i' ∈ s, PowerSeries.mk fun m ↦ (u i') ^ m) = 1 := by
  rw [← prod_mul_distrib]; exact prod_eq_one fun _ _ ↦ one_sub_C_mul_X_mul_mk_pow _

private theorem koike_cancel_prod_v {R : Type*} [CommRing R] {q : ℕ}
    (v : Fin q → R) (x xInv : R) (hx : x * xInv = 1) (s : Finset (Fin q)) :
    (∏ k' ∈ s, (PowerSeries.C x - PowerSeries.C (v k') * PowerSeries.X)) *
      (PowerSeries.C (xInv ^ s.card) * ∏ k' ∈ s, PowerSeries.mk fun m ↦ (v k' * xInv) ^ m) = 1 := by
  have hterm : ∀ k' ∈ s, (PowerSeries.C x - PowerSeries.C (v k') * PowerSeries.X) *
      (PowerSeries.C xInv * PowerSeries.mk fun m ↦ (v k' * xInv) ^ m) = 1 := fun k' _ ↦ by
    rw [← mul_assoc, show (PowerSeries.C x - PowerSeries.C (v k') * PowerSeries.X) *
        PowerSeries.C xInv = 1 - PowerSeries.C (v k' * xInv) * PowerSeries.X by
      rw [sub_mul, ← map_mul, hx, map_one]; simp only [map_mul]; ring, one_sub_C_mul_X_mul_mk_pow]
  rw [← prod_eq_one hterm]; simp only [prod_mul_distrib, prod_const, ← map_pow]

private theorem koikeMatrixB_entry {N p q : ℕ} (hN : p + q ≤ N) (t : Fin N → ℂˣ) (i j : Fin N) :
    koikeMatrixB N p q hN t i j =
      if hi1 : (i : ℕ) < p then
        PowerSeries.mk fun m ↦ X (Sum.inl ⟨i, hi1⟩) ^ m * C ((t j : ℂ) ^ (m + (N - p - q)))
      else if _ : (i : ℕ) < N - q then PowerSeries.C (C ((t j : ℂ) ^ (N - 1 - (i : ℕ) - q)))
      else PowerSeries.mk fun m ↦
          X (Sum.inr ⟨N - 1 - (i : ℕ), by have := i.isLt; omega⟩) ^ m *
            C (((t⁻¹ j : ℂˣ) : ℂ) ^ (m + 1)) := by
  let S₀ := MvPolynomial (Fin p ⊕ Fin q) ℂ
  let x : S₀ := C (t j : ℂ); let xInv : S₀ := C ((t⁻¹ j : ℂˣ) : ℂ)
  have hxinv : x * xInv = 1 := by
    rw [← map_mul, show (t j : ℂ) * ((t⁻¹ j : ℂˣ) : ℂ) = 1 by simp, map_one]
  have hu_fac : ∀ i' : Fin p,
      1 - PowerSeries.C (X (Sum.inl i') : S₀) * PowerSeries.X * PowerSeries.C (C (t j : ℂ)) =
        1 - PowerSeries.C (X (Sum.inl i') * x) * PowerSeries.X := fun _ ↦ by
    rw [mul_assoc, mul_comm PowerSeries.X, ← mul_assoc, ← PowerSeries.C.map_mul]
  have hcq : xInv ^ q = xInv ^ (univ : Finset (Fin q)).card := by rw [card_fin]
  have hcu := koike_cancel_prod_u (fun a : Fin p ↦ (X (Sum.inl a) : S₀) * x)
  have hcv := koike_cancel_prod_v (fun b : Fin q ↦ (X (Sum.inr b) : S₀)) x xInv hxinv
  dsimp only [koikeMatrixB, Matrix.of_apply, koikeRowPoly, koikeColScale]
  change _ * (PowerSeries.C (C (((t⁻¹ j : ℂˣ) : ℂ) ^ q)) *
    (∏ i' : Fin p, PowerSeries.mk fun m ↦ (X (Sum.inl i') * x) ^ m) *
    (∏ k' : Fin q, PowerSeries.mk fun m ↦ (X (Sum.inr k') * xInv) ^ m)) = _
  rw [map_pow (C : ℂ →+* S₀)]
  split_ifs with hi1 hi2 <;> simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_one, hu_fac]
  · rw [← mul_prod_erase univ _ (mem_univ (⟨i, hi1⟩ : Fin p)), hcq,
      show ∀ a b c d e f g : PowerSeries S₀, (a * b) * c * (d * (e * f) * g) =
        (a * e) * (b * f) * (c * (d * g)) from fun _ _ _ _ _ _ _ ↦ by ring,
      hcu, hcv, mul_one, mul_one]
    apply PowerSeries.ext; intro m
    simp only [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_pow, pow_add, map_mul,
      x]; ring
  · rw [hcq, show ∀ a b c d e f : PowerSeries S₀, (a * b) * c * (d * e * f) =
        a * (b * e) * (c * (d * f)) from fun _ _ _ _ _ _ ↦ by ring,
      hcu, hcv, mul_one, mul_one, ← map_pow PowerSeries.C, ← map_pow (C : ℂ →+* S₀)]
  · have hiN := i.isLt; let k₀ : Fin q := ⟨N - 1 - (i : ℕ), by omega⟩
    have hq : xInv ^ q = xInv * xInv ^ (univ.erase k₀).card := by
      rw [← pow_succ', card_erase_of_mem (mem_univ k₀), card_fin, Nat.sub_add_cancel k₀.pos]
    rw [← mul_prod_erase univ _ (mem_univ k₀), hq, map_mul,
      show ∀ a b c₁ c₂ d e f : PowerSeries S₀, a * b * (c₁ * c₂ * d * (e * f)) =
        (c₁ * e) * (a * d) * (b * (c₂ * f)) from fun _ _ _ _ _ _ _ ↦ by ring,
      hcu, hcv, mul_one, mul_one]
    apply PowerSeries.ext; intro m
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_pow, pow_succ', map_mul,
      xInv, k₀, ← map_pow]; ring

private theorem coeff_prod_u_mul_prod_v {p q : ℕ}
    (u : Fin p → ℕ) (v : Fin q → ℕ) (m₁ : Fin p →₀ ℕ) (m₂ : Fin q →₀ ℕ) :
    ((∏ i : Fin p, (X (Sum.inl i) : MvPolynomial (Fin p ⊕ Fin q) ℂ) ^ u i) *
      (∏ k : Fin q, (X (Sum.inr k) : MvPolynomial (Fin p ⊕ Fin q) ℂ) ^ v k)).coeff
        (m₁.mapDomain Sum.inl + m₂.mapDomain Sum.inr) =
      if (∀ i, u i = m₁ i) ∧ (∀ k, v k = m₂ k) then 1 else 0 := by
  have hF : ∀ {r : ℕ} (w : Fin r → ℕ) (m : Fin r →₀ ℕ),
      (∏ i : Fin r, (X i : MvPolynomial (Fin r) ℂ) ^ w i).coeff m =
        if ∀ i, w i = m i then 1 else 0 := fun w m ↦ by
    rw [prod_X_pow w univ, coeff_monomial]; simp [Finsupp.ext_iff, eq_comm]
  rw [show (∏ i : Fin p, (X (Sum.inl i) : MvPolynomial (Fin p ⊕ Fin q) ℂ) ^ u i) =
      rename Sum.inl (∏ i : Fin p, X i ^ u i) by simp [map_prod, map_pow],
    show (∏ k : Fin q, (X (Sum.inr k) : MvPolynomial (Fin p ⊕ Fin q) ℂ) ^ v k) =
      rename Sum.inr (∏ k : Fin q, X k ^ v k) by simp [map_prod, map_pow],
    coeff_rename_inl_mul_rename_inr, hF u m₁, hF v m₂]; split_ifs <;> simp_all

private theorem koikeMatrixB_coeff_lhs {N : ℕ} (α β : YoungDiagram)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) (t : Fin N → ℂˣ) :
    let p := α.colLen 0; let q := β.colLen 0
    let mon : Fin p ⊕ Fin q →₀ ℕ :=
      (betaFinsupp α p).mapDomain Sum.inl + (betaFinsupp β q).mapDomain Sum.inr
    let M : ℕ := (∑ i : Fin p, α.betaNumber p i) + (∑ k : Fin q, β.betaNumber q k)
    ((koikeMatrixB N p q hN t).det.coeff M).coeff mon =
      (∏ j : Fin N, ((t⁻¹ j : ℂˣ) : ℂ) ^ q) *
        glWeylNum N (DominantWeight.composite N α β 0 hN).val t := by
  intro p q mon M
  let a : Fin p → ℕ := fun i ↦ α.betaNumber p i; let b : Fin q → ℕ := fun k ↦ β.betaNumber q k
  let x₀ : Fin N → ℂ := fun j ↦ (t j : ℂ); let x₀Inv : Fin N → ℂ := fun j ↦ ((t⁻¹ j : ℂˣ) : ℂ)
  let u₀ : Fin p → MvPolynomial (Fin p ⊕ Fin q) ℂ := fun i ↦ X (Sum.inl i)
  let v₀ : Fin q → MvPolynomial (Fin p ⊕ Fin q) ℂ := fun k ↦ X (Sum.inr k)
  rw [Matrix.det_apply]
  simp only [map_sum, coeff_sum, Units.smul_def, zsmul_eq_mul,
    ← map_intCast (PowerSeries.C : MvPolynomial (Fin p ⊕ Fin q) ℂ →+* _),
    PowerSeries.coeff_C_mul, ← map_intCast (C : ℂ →+* _), coeff_C_mul, PowerSeries.coeff_prod]
  rw [glWeylNum_def, Matrix.det_apply, mul_sum]; refine sum_congr rfl fun σ _ ↦ ?_
  let lVal : Fin p ⊕ Fin (N - p - q) ⊕ Fin q → ℕ := Sum.elim a (Sum.elim (fun _ ↦ 0) b)
  let l₀ : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ lVal ((finSplitEquiv hN).symm (σ i))
  have hl₀_eval : ∀ z, l₀ (σ.symm (finSplitEquiv hN z)) = lVal z := fun _ ↦ by simp [l₀]
  have hl₀_at : ∀ i z, finSplitEquiv hN z = σ i → l₀ i = lVal z := fun i z hz ↦ by
    have h := hl₀_eval z; rwa [hz, σ.symm_apply_apply] at h
  let cFun (l : Fin N →₀ ℕ) (i : Fin N) : ℂ :=
    if (σ i : ℕ) < p then x₀ i ^ (l i + (N - p - q))
    else if (σ i : ℕ) < N - q then if l i = 0 then x₀ i ^ (N - 1 - (σ i : ℕ) - q) else 0
    else x₀Inv i ^ (l i + 1)
  have hterm_l : ∀ l : Fin N →₀ ℕ,
      (∏ i : Fin N, (koikeMatrixB N p q hN t (σ i) i).coeff (l i)) = C (∏ i : Fin N, cFun l i) *
        ((∏ i : Fin p, u₀ i ^ (l (σ.symm ⟨i, by omega⟩))) *
          (∏ k : Fin q, v₀ k ^ (l (σ.symm ⟨N - 1 - k, by omega⟩)))) := fun l ↦ by
    have hperm : ∀ i : Fin N, (koikeMatrixB N p q hN t (σ i) i).coeff (l i) =
        (if hi1 : (σ i : ℕ) < p then u₀ ⟨σ i, hi1⟩ ^ (l i)
          else if _ : (σ i : ℕ) < N - q then 1
          else v₀ ⟨N - 1 - (σ i : ℕ), by have := (σ i).isLt; omega⟩ ^ (l i)) *
        C (cFun l i) := fun i ↦ by
      rw [koikeMatrixB_entry hN t (σ i) i]; dsimp only [cFun, p, q]
      by_cases hi1 : (σ i : ℕ) < α.colLen 0; · simp [hi1, u₀, x₀]
      by_cases hi2 : (σ i : ℕ) < N - β.colLen 0
      · simp only [hi1, hi2, ↓reduceDIte, ↓reduceIte, PowerSeries.coeff_C, one_mul, x₀]
        by_cases h0 : l i = 0 <;> simp [h0]
      · simp [hi1, hi2, v₀, x₀Inv]
    simp_rw [hperm, prod_mul_distrib, ← map_prod]; rw [mul_comm]; congr 1
    rw [← Equiv.prod_comp σ.symm, ← Equiv.prod_comp (finSplitEquiv hN), Fintype.prod_sum_type,
      Fintype.prod_sum_type]; dsimp only [finSplitEquiv, Equiv.coe_fn_mk]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i _ ↦ by
      simp only [σ.apply_symm_apply, Fin.val_mk]; rw [dite_eq_left i.isLt]) ?_
    rw [prod_eq_one (fun j _ ↦ by
      have := j.isLt; simp only [σ.apply_symm_apply, Fin.val_mk]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]), one_mul]
    exact prod_congr rfl fun k _ ↦ by
      have hk := k.isLt; simp only [σ.apply_symm_apply, Fin.val_mk]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 2; ext; dsimp; omega
  have hl₀_mem : l₀ ∈ univ.finsuppAntidiag M := by
    rw [mem_finsuppAntidiag]; refine ⟨?_, fun _ _ ↦ mem_univ _⟩
    rw [← Equiv.sum_comp σ.symm, ← Equiv.sum_comp (finSplitEquiv hN), Fintype.sum_sum_type,
      Fintype.sum_sum_type]; simp [hl₀_eval, lVal, M]; rfl
  have hprod_term : (∑ l ∈ univ.finsuppAntidiag M,
      (∏ i : Fin N, (koikeMatrixB N p q hN t (σ i) i).coeff (l i)).coeff mon) =
      ∏ i : Fin N, x₀Inv i ^ q *
        ((t i ^ ((DominantWeight.composite N α β 0 hN).val (σ i) + glRho N (σ i)) : ℂˣ) : ℂ) := by
    rw [sum_eq_single l₀]
    · rw [hterm_l l₀, coeff_C_mul, coeff_prod_u_mul_prod_v,
        ite_eq_left (⟨fun i ↦ hl₀_eval (Sum.inl i), fun k ↦ hl₀_eval (Sum.inr (Sum.inr k))⟩ :
          (∀ i : Fin p, l₀ (σ.symm ⟨i, by omega⟩) = betaFinsupp α p i) ∧
          (∀ k : Fin q, l₀ (σ.symm ⟨N - 1 - k, by omega⟩) = betaFinsupp β q k)), mul_one]
      refine prod_congr rfl fun i _ ↦ ?_
      have hcomp := DominantWeight.composite_apply N α β 0 hN (σ i)
      have hrho := glRho_apply N (σ i); have hiN := (σ i).isLt
      have hzpow : ∀ (z e : ℤ), z = e - (q : ℤ) →
          (t i : ℂ) ^ z = ((t⁻¹ i : ℂˣ) : ℂ) ^ q * (t i : ℂ) ^ e := fun z e h ↦ by
        rw [h, zpow_sub₀ (t i).ne_zero, zpow_natCast, div_eq_inv_mul, ← inv_pow,
          ← Units.val_inv_eq_inv_val]; rfl
      dsimp only [cFun, p, q]; simp only [x₀, x₀Inv, Units.val_zpow_eq_zpow_val]
      by_cases hi1 : (σ i : ℕ) < α.colLen 0
      · have hl' : l₀ i = a ⟨σ i, hi1⟩ := hl₀_at i (Sum.inl ⟨σ i, hi1⟩) (Fin.ext rfl)
        simp only [hl', hcomp, hi1, ↓reduceIte, add_zero, hrho]
        exact (zpow_natCast _ _).symm.trans (hzpow _ _
          (by simp only [a, YoungDiagram.betaNumber_def]; omega))
      · by_cases hi2 : (σ i : ℕ) < N - β.colLen 0
        · have hl0 : l₀ i = 0 := hl₀_at i (Sum.inr (Sum.inl ⟨(σ i : ℕ) - p, by omega⟩))
            (Fin.ext (by dsimp [finSplitEquiv]; omega))
          simp only [hl0, hcomp, hi1, hi2, ↓reduceIte, zero_add, hrho]
          exact (zpow_natCast _ _).symm.trans (hzpow _ _ (by omega))
        · have hl' : l₀ i = b ⟨N - 1 - (σ i : ℕ), by omega⟩ :=
            hl₀_at i (Sum.inr (Sum.inr ⟨N - 1 - (σ i : ℕ), by omega⟩))
              (Fin.ext (by dsimp [finSplitEquiv]; omega))
          simp only [hl', hcomp, hi1, hi2, ↓reduceIte, zero_sub, hrho]
          rw [show ((t⁻¹ i : ℂˣ) : ℂ) ^ (b ⟨N - 1 - (σ i : ℕ), by omega⟩ + 1) =
              (t i : ℂ) ^ (-((b ⟨N - 1 - (σ i : ℕ), by omega⟩ + 1 : ℕ) : ℤ)) by
            simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, inv_pow, zpow_neg, zpow_natCast]]
          exact hzpow _ _ (by simp only [b, YoungDiagram.betaNumber_def]; omega)
    · intro l hl hne; rw [hterm_l l, coeff_C_mul, coeff_prod_u_mul_prod_v]
      split_ifs with hmatch
      · exfalso; apply hne
        have ha : ∀ i : Fin p, l (σ.symm ⟨i, by omega⟩) = a i :=
          fun i ↦ by simpa [betaFinsupp] using hmatch.1 i
        have hb : ∀ k : Fin q, l (σ.symm ⟨N - 1 - k, by omega⟩) = b k :=
          fun k ↦ by simpa [betaFinsupp] using hmatch.2 k
        have hsum : ∑ x : Fin N, l (σ.symm x) = M := by
          rw [Equiv.sum_comp σ.symm]; exact (mem_finsuppAntidiag.mp hl).1
        rw [← Equiv.sum_comp (finSplitEquiv hN), Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
        dsimp only [finSplitEquiv, Equiv.coe_fn_mk, M] at hsum
        simp_rw [ha, hb] at hsum; dsimp only [a, b, p, q] at hsum
        have h1 := Nat.add_left_cancel hsum
        have hmid_sum := Nat.add_right_cancel (h1.trans (Nat.zero_add _).symm)
        have hmid0 : ∀ j : Fin (N - p - q), l (σ.symm ⟨p + j, by omega⟩) = 0 := fun j ↦
          sum_eq_zero_iff.mp hmid_sum j (mem_univ _)
        ext x; obtain ⟨z, hz⟩ := (finSplitEquiv hN).surjective (σ x)
        rw [show x = σ.symm (finSplitEquiv hN z) by rw [hz, σ.symm_apply_apply], hl₀_eval]
        rcases z with i | j | k; exacts [ha i, hmid0 j, hb k]
      · rw [mul_zero]
    · intro h; exact absurd hl₀_mem h
  rw [hprod_term, prod_mul_distrib]
  simp only [Units.smul_def, zsmul_eq_mul, glAlternantMatrix_apply, Pi.add_apply]; ring

private theorem prod_sub_mul_X {p : ℕ} {S : Type*} [CommRing S] (u : Fin p → S) :
    (∏ i : Fin p, ∏ i' ∈ Ioi i,
      (PowerSeries.C (u i) * PowerSeries.X - PowerSeries.C (u i') * PowerSeries.X)) =
      PowerSeries.C (∏ i : Fin p, ∏ i' ∈ Ioi i, (u i - u i')) *
        PowerSeries.X ^ (∑ i : Fin p, (p - 1 - (i : ℕ))) := by
  simp_rw [show ∀ i i' : Fin p, PowerSeries.C (u i) * PowerSeries.X -
      PowerSeries.C (u i') * PowerSeries.X = PowerSeries.C (u i - u i') * PowerSeries.X from
      fun _ _ ↦ by simp [sub_mul], prod_mul_distrib, prod_const, prod_pow_eq_pow_sum,
    ← map_prod PowerSeries.C, show (∑ i : Fin p, (Ioi i).card) = ∑ i : Fin p, (p - 1 - (i : ℕ))
      from sum_congr rfl fun _ _ ↦ by simp [Fin.card_Ioi]]

private theorem prod_cauchy_eq_mk {N p q r : ℕ} (ι : Fin r → Fin p ⊕ Fin q) (y : Fin N → ℂ) :
    (∏ j : Fin N, ∏ i : Fin r, PowerSeries.mk fun m ↦
        ((X (ι i) : MvPolynomial (Fin p ⊕ Fin q) ℂ) * C (y j)) ^ m) =
      PowerSeries.mk fun n ↦ ∑ ν : n.Partition, rename ι (diagramSchurPoly r ℂ (ofPartition ν)) *
          C (eval y (diagramSchurPoly N ℂ (ofPartition ν))) := by
  rw [prod_comm, ← mk_sum_aeval_schurPoly_mul_aeval_schurPoly
    (R := ℂ) (S := MvPolynomial (Fin p ⊕ Fin q) ℂ) (fun i ↦ X (ι i)) (fun j ↦ C (y j))]
  congr 1; funext _; refine sum_congr rfl fun ν _ ↦ ?_
  rw [schurPoly_eq_rename, rename_diagramSchurPoly, schurPoly_eq_rename, rename_diagramSchurPoly]
  exact congrArg₂ (· * ·) (by rw [rename_eq_aeval]; rfl) (by
    rw [aeval_def, algebraMap_eq, ← eval₂_id, hom_eval₂, RingHom.comp_id])

private theorem koikeMatrixB_det_eq_rhs {N p q : ℕ} (hN : p + q ≤ N) (t : Fin N → ℂˣ) :
    let S₀ := MvPolynomial (Fin p ⊕ Fin q) ℂ
    let x₀ : Fin N → ℂ := fun j ↦ (t j : ℂ); let x₀Inv : Fin N → ℂ := fun j ↦ ((t⁻¹ j : ℂˣ) : ℂ)
    (koikeMatrixB N p q hN t).det =
      PowerSeries.C (C (∏ j : Fin N, x₀Inv j ^ q)) * PowerSeries.C (C (glWeylDenom N t)) *
      (PowerSeries.C (rename Sum.inl (alternant (Fin p) ℂ fun j ↦ p - 1 - (j : ℕ))) *
        PowerSeries.X ^ (∑ i : Fin p, (p - 1 - (i : ℕ)))) *
      (PowerSeries.C (rename Sum.inr (alternant (Fin q) ℂ fun k ↦ q - 1 - (k : ℕ))) *
        PowerSeries.X ^ (∑ k : Fin q, (q - 1 - (k : ℕ)))) *
      (PowerSeries.expand 2 two_ne_zero (PowerSeries.mk fun p₁ ↦ ∑ μ : p₁.Partition,
          (-1 : S₀) ^ p₁ * rename Sum.inl (diagramSchurPoly p ℂ (ofPartition μ)) *
            rename Sum.inr (diagramSchurPoly q ℂ (ofPartition μ.conjugate))) *
        PowerSeries.mk (fun n₁ ↦ ∑ α₁ : n₁.Partition,
          rename Sum.inl (diagramSchurPoly p ℂ (ofPartition α₁)) *
            C (eval x₀ (diagramSchurPoly N ℂ (ofPartition α₁)))) *
        PowerSeries.mk (fun n₂ ↦ ∑ β₁ : n₂.Partition,
          rename Sum.inr (diagramSchurPoly q ℂ (ofPartition β₁)) *
            C (eval x₀Inv (diagramSchurPoly N ℂ (ofPartition β₁))))) := by
  intro S₀ x₀ x₀Inv
  let u₀ : Fin p → S₀ := fun i ↦ X (Sum.inl i); let v₀ : Fin q → S₀ := fun k ↦ X (Sum.inr k)
  let uS : Fin p → PowerSeries S₀ := fun i ↦ PowerSeries.C (u₀ i) * PowerSeries.X
  let vS : Fin q → PowerSeries S₀ := fun k ↦ PowerSeries.C (v₀ k) * PowerSeries.X
  let xS : Fin N → PowerSeries S₀ := fun j ↦ PowerSeries.C (C (x₀ j))
  rw [show (koikeMatrixB N p q hN t).det = (∏ j : Fin N, koikeColScale N p q t j) *
      (Matrix.of fun i j : Fin N ↦ (koikeRowPoly N p q hN uS vS i).eval (xS j)).det from by
      rw [← Matrix.det_mul_row]; congr 1; ext i j
      simp [koikeMatrixB, uS, vS, xS, u₀, v₀, x₀, mul_comm],
    det_koikeClearedMatrix hN uS vS xS]
  have halt : ∀ {r : ℕ} (ι : Fin r → Fin p ⊕ Fin q),
      (∏ i : Fin r, ∏ i' ∈ Ioi i, (X (ι i) - X (ι i') : S₀)) =
        rename ι (alternant (Fin r) ℂ fun j ↦ r - 1 - (j : ℕ)) := fun ι ↦ by
    rw [alternant_staircase_eq_prod_sub, map_prod]
    exact prod_congr rfl fun _ _ ↦ by rw [map_prod]; exact prod_congr rfl fun _ _ ↦ by simp
  have hV_x : (∏ a : Fin N, ∏ b ∈ Ioi a, (xS a - xS b)) = PowerSeries.C (C (glWeylDenom N t)) := by
    rw [glWeylDenom_eq_prod_sub, map_prod, map_prod PowerSeries.C]
    exact prod_congr rfl fun _ _ ↦ by
      rw [map_prod, map_prod PowerSeries.C]; exact prod_congr rfl fun _ _ ↦ by simp [xS, x₀]
  have hDC : (∏ i : Fin p, ∏ k : Fin q, (1 - uS i * vS k)) = PowerSeries.expand 2 two_ne_zero
      (PowerSeries.mk fun p₁ ↦ ∑ μ : p₁.Partition, (-1 : S₀) ^ p₁ *
        rename Sum.inl (diagramSchurPoly p ℂ (ofPartition μ)) *
        rename Sum.inr (diagramSchurPoly q ℂ (ofPartition μ.conjugate))) := by
    have hmk := congrArg (PowerSeries.expand 2 two_ne_zero)
      (mk_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate (R := ℂ) (S := S₀) (-u₀) v₀)
    simp only [map_prod, map_add, map_one, map_mul, PowerSeries.expand_C, PowerSeries.expand_X]
      at hmk
    refine (prod_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ by
      simp only [uS, vS, pow_two, Pi.neg_apply, map_neg]; ring).trans <| hmk.symm.trans <|
      congrArg (PowerSeries.expand 2 two_ne_zero) <| congrArg PowerSeries.mk <| funext fun _ ↦
        sum_congr rfl fun μ _ ↦ by
          rw [schurPoly_eq_rename, rename_diagramSchurPoly, schurPoly_eq_rename,
            rename_diagramSchurPoly]
          have hhom := isHomogeneous_diagramSchurPoly (N := p) (R := ℂ) (μ := ofPartition μ)
          rw [card_ofPartition] at hhom
          have hev := hhom.eval₂_const_mul (algebraMap ℂ S₀) u₀ (-1 : S₀)
          simp only [← aeval_def, neg_one_mul] at hev
          rw [show (-u₀ : Fin p → S₀) = fun i ↦ -u₀ i from rfl, hev, rename_eq_aeval,
            rename_eq_aeval]; rfl
  rw [prod_sub_mul_X u₀, halt Sum.inl, prod_sub_mul_X v₀, halt Sum.inr, hV_x, hDC,
    show (∏ j : Fin N, koikeColScale N p q t j) = PowerSeries.C (C (∏ j : Fin N, x₀Inv j ^ q)) *
      (∏ j : Fin N, ∏ i : Fin p, PowerSeries.mk fun m ↦ (X (Sum.inl i) * C (x₀ j)) ^ m) *
      (∏ j : Fin N, ∏ k : Fin q, PowerSeries.mk fun m ↦ (X (Sum.inr k) * C (x₀Inv j)) ^ m) by
      simp only [koikeColScale, x₀, x₀Inv, prod_mul_distrib, ← map_prod PowerSeries.C,
        ← map_prod (C : ℂ →+* S₀)],
    prod_cauchy_eq_mk Sum.inl x₀, prod_cauchy_eq_mk Sum.inr x₀Inv]; ring

private theorem sum_partition_cast {n m : ℕ} (h : n = m) {M : Type*} [AddCommMonoid M]
    (f : YoungDiagram → M) :
    (∑ ν : n.Partition, f (ofPartition ν)) = ∑ ν : m.Partition, f (ofPartition ν) := by subst h; rfl

private theorem coeff_lr_mul_alternant_betaFinsupp (γ : YoungDiagram) {k m : ℕ}
    (μ : k.Partition) (ν : m.Partition) :
    (diagramSchurPoly (γ.colLen 0) ℂ (ofPartition μ) *
        diagramSchurPoly (γ.colLen 0) ℂ (ofPartition ν) *
        alternant (Fin (γ.colLen 0)) ℂ (fun j ↦ γ.colLen 0 - 1 - (j : ℕ))).coeff
        (betaFinsupp γ (γ.colLen 0)) =
      if k + m = γ.card then (Nat.card (LRTableau (ofPartition μ) γ (ofPartition ν)) : ℂ)
      else 0 := by
  rw [diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau, sum_mul, coeff_sum]
  simp only [nsmul_eq_mul, mul_assoc, ← map_natCast (C : ℂ →+* _), coeff_C_mul]
  split_ifs with hcard
  · rw [sum_partition_cast (by simpa [card_ofPartition] using hcard) (fun ξ ↦
        (Nat.card (LRTableau (ofPartition μ) ξ (ofPartition ν)) : ℂ) *
          (diagramSchurPoly (γ.colLen 0) ℂ ξ *
            alternant (Fin (γ.colLen 0)) ℂ (fun j ↦ γ.colLen 0 - 1 - (j : ℕ))).coeff
            (betaFinsupp γ (γ.colLen 0))), sum_eq_single (shapePartition γ)]
    · rw [ofPartition_shapePartition,
        coeff_betaFinsupp_diagramSchurPoly_mul_alternant_self γ le_rfl, mul_one]
    · intro ξ _ hne
      rw [coeff_betaFinsupp_diagramSchurPoly_mul_alternant_ne γ _ le_rfl fun heq ↦
        hne (YoungDiagram.ofPartition_injective (heq.trans (ofPartition_shapePartition γ).symm)),
        mul_zero]
    · intro h; exact absurd (mem_univ _) h
  · exact sum_eq_zero fun _ _ ↦ by
      rw [coeff_betaFinsupp_diagramSchurPoly_mul_alternant_ne γ _ le_rfl fun heq ↦ hcard (by
        have hc := congrArg YoungDiagram.card heq; rw [card_ofPartition] at hc
        simpa [card_ofPartition] using hc), mul_zero]

private noncomputable def koikeLRSum {R : Type*} [CommRing R] (α β : YoungDiagram)
    (f g : YoungDiagram → R) : R :=
  ∑ p₁ ∈ range (min α.card β.card + 1),
    ∑ μ : p₁.Partition, ∑ α₁ : (α.card - p₁).Partition, ∑ β₁ : (β.card - p₁).Partition,
      (-1 : R) ^ p₁ * (Nat.card (LRTableau (ofPartition μ) α (ofPartition α₁)) : R) *
        (Nat.card (LRTableau (ofPartition μ.conjugate) β (ofPartition β₁)) : R) *
        (f (ofPartition α₁) * g (ofPartition β₁))

private theorem koikeMatrixB_coeff_rhs {N : ℕ} (α β : YoungDiagram)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) (t : Fin N → ℂˣ) :
    let p := α.colLen 0; let q := β.colLen 0
    let mon : Fin p ⊕ Fin q →₀ ℕ :=
      (betaFinsupp α p).mapDomain Sum.inl + (betaFinsupp β q).mapDomain Sum.inr
    let M : ℕ := (∑ i : Fin p, α.betaNumber p i) + (∑ k : Fin q, β.betaNumber q k)
    ((koikeMatrixB N p q hN t).det.coeff M).coeff mon =
      (∏ j : Fin N, ((t⁻¹ j : ℂˣ) : ℂ) ^ q) * glWeylDenom N t *
        koikeLRSum α β (fun γ ↦ eval (fun j ↦ (t j : ℂ)) (diagramSchurPoly N ℂ γ))
          (fun γ ↦ eval (fun j ↦ ((t⁻¹ j : ℂˣ) : ℂ)) (diagramSchurPoly N ℂ γ)) := by
  intro p q mon M
  let S₀ := MvPolynomial (Fin p ⊕ Fin q) ℂ
  let x₀ : Fin N → ℂ := fun j ↦ (t j : ℂ); let x₀Inv : Fin N → ℂ := fun j ↦ ((t⁻¹ j : ℂˣ) : ℂ)
  let sP := diagramSchurPoly p ℂ; let sQ := diagramSchurPoly q ℂ
  let eP := fun γ ↦ eval x₀ (diagramSchurPoly N ℂ γ)
  let eQ := fun γ ↦ eval x₀Inv (diagramSchurPoly N ℂ γ)
  let d₀ := (∑ i : Fin p, (p - 1 - (i : ℕ))) + (∑ k : Fin q, (q - 1 - (k : ℕ)))
  have hM_split : M = d₀ + (α.card + β.card) := by
    have := α.sum_betaNumber (le_refl p); have := β.sum_betaNumber (le_refl q)
    dsimp only [M, d₀]; omega
  let F_dc : PowerSeries S₀ := PowerSeries.expand 2 two_ne_zero (PowerSeries.mk fun p₁ ↦
    ∑ μ : p₁.Partition, (-1 : S₀) ^ p₁ * rename Sum.inl (sP (ofPartition μ)) *
      rename Sum.inr (sQ (ofPartition μ.conjugate)))
  let F_1 : PowerSeries S₀ := PowerSeries.mk fun n₁ ↦ ∑ α₁ : n₁.Partition,
    rename Sum.inl (sP (ofPartition α₁)) * C (eP (ofPartition α₁))
  let F_2 : PowerSeries S₀ := PowerSeries.mk fun n₂ ↦ ∑ β₁ : n₂.Partition,
    rename Sum.inr (sQ (ofPartition β₁)) * C (eQ (ofPartition β₁))
  let altP := alternant (Fin p) ℂ fun j ↦ p - 1 - (j : ℕ)
  let altQ := alternant (Fin q) ℂ fun k ↦ q - 1 - (k : ℕ)
  let term (p₁ n₁ n₂ : ℕ) : ℂ :=
    ∑ μ : p₁.Partition, ∑ α₁ : n₁.Partition, ∑ β₁ : n₂.Partition, (-1 : ℂ) ^ p₁ *
      (if p₁ + n₁ = α.card then
        (Nat.card (LRTableau (ofPartition μ) α (ofPartition α₁)) : ℂ) else 0) *
      (if p₁ + n₂ = β.card then
        (Nat.card (LRTableau (ofPartition μ.conjugate) β (ofPartition β₁)) : ℂ) else 0) *
      (eP (ofPartition α₁) * eQ (ofPartition β₁))
  rw [show (koikeMatrixB N p q hN t).det =
      PowerSeries.C (C ((∏ j : Fin N, x₀Inv j ^ q) * glWeylDenom N t)) *
      PowerSeries.C (rename Sum.inl altP * rename Sum.inr altQ) *
      PowerSeries.X ^ d₀ * (F_dc * (F_1 * F_2)) by
        rw [koikeMatrixB_det_eq_rhs hN t]; simp only [d₀, pow_add, map_mul]; ring,
    hM_split, mul_assoc (PowerSeries.C (C _)), mul_assoc (PowerSeries.C (C _)),
    PowerSeries.coeff_C_mul, coeff_C_mul,
    mul_assoc (PowerSeries.C (rename Sum.inl altP * rename Sum.inr altQ)), PowerSeries.coeff_C_mul,
    add_comm d₀, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mul, mul_sum, coeff_sum]
  rw [sum_congr rfl fun x _ ↦ show (rename Sum.inl altP * rename Sum.inr altQ *
        (F_dc.coeff x.1 * (F_1 * F_2).coeff x.2)).coeff mon =
      if 2 ∣ x.1 then ∑ y ∈ antidiagonal x.2, term (x.1 / 2) y.1 y.2 else 0 by
    dsimp only [F_dc]; rw [PowerSeries.coeff_expand]; split_ifs with hx2
    · rw [PowerSeries.coeff_mul]; simp_rw [mul_sum, coeff_sum]; refine sum_congr rfl fun y _ ↦ ?_
      dsimp only [F_1, F_2, term]; simp_rw [PowerSeries.coeff_mk, sum_mul, mul_sum, coeff_sum]
      refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun α₁ _ ↦ sum_congr rfl fun β₁ _ ↦ ?_
      rw [show rename Sum.inl altP * rename Sum.inr altQ *
          ((-1 : S₀) ^ (x.1 / 2) * rename Sum.inl (sP (ofPartition μ)) *
            rename Sum.inr (sQ (ofPartition μ.conjugate)) *
            (rename Sum.inl (sP (ofPartition α₁)) * C (eP (ofPartition α₁)) *
              (rename Sum.inr (sQ (ofPartition β₁)) * C (eQ (ofPartition β₁))))) =
          C ((-1 : ℂ) ^ (x.1 / 2) * (eP (ofPartition α₁) * eQ (ofPartition β₁))) *
            (rename Sum.inl (sP (ofPartition μ) * sP (ofPartition α₁) * altP) *
             rename Sum.inr (sQ (ofPartition μ.conjugate) * sQ (ofPartition β₁) * altQ)) by
          simp only [map_mul, map_pow, map_neg, map_one]; ring,
        coeff_C_mul, coeff_rename_inl_mul_rename_inr, coeff_lr_mul_alternant_betaFinsupp α μ α₁,
        coeff_lr_mul_alternant_betaFinsupp β μ.conjugate β₁]; ring
    · simp]; congr 1; symm
  have hterm_zero : ∀ p₁ n₁ n₂, ¬(p₁ + n₁ = α.card ∧ p₁ + n₂ = β.card) → term p₁ n₁ n₂ = 0 :=
    fun p₁ n₁ n₂ h ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by
      by_cases ha : p₁ + n₁ = α.card
      · simp [ha, show p₁ + n₂ ≠ β.card from fun hb ↦ h ⟨ha, hb⟩]
      · simp [ha]
  have hinner : ∀ p₁ m, p₁ + p₁ + m = α.card + β.card →
      (∑ y ∈ antidiagonal m, term p₁ y.1 y.2) =
        if p₁ ≤ α.card ∧ p₁ ≤ β.card then term p₁ (α.card - p₁) (β.card - p₁) else 0 :=
    fun p₁ m hm ↦ by
      split_ifs with hp
      · rw [sum_eq_single (α.card - p₁, β.card - p₁)
          (fun _ _ hy ↦ hterm_zero _ _ _ fun ⟨h1, h2⟩ ↦ hy (Prod.ext (by omega) (by omega)))
          (fun hmem ↦ absurd (mem_antidiagonal.mpr (by omega)) hmem)]
      · exact sum_eq_zero fun _ _ ↦ hterm_zero _ _ _ fun ⟨h1, h2⟩ ↦ hp ⟨by omega, by omega⟩
  refine sum_bij_ne_zero (fun p₁ _ _ ↦ (2 * p₁, α.card - p₁ + (β.card - p₁)))
    (fun p₁ hp₁ _ ↦ mem_antidiagonal.mpr (by rw [mem_range] at hp₁; omega))
    (fun _ _ _ _ _ _ h ↦ by have h1 := congrArg Prod.fst h; dsimp at h1; omega)
    (fun x hx hne ↦ by
      have hx' := mem_antidiagonal.mp hx
      by_cases hdiv : 2 ∣ x.1
      · obtain ⟨p₁, hp₁_eq⟩ := hdiv
        rw [ite_eq_left ⟨p₁, hp₁_eq⟩, show x.1 / 2 = p₁ by omega, hinner p₁ x.2 (by omega)] at hne
        split_ifs at hne with hp
        · refine ⟨p₁, mem_range.mpr (by omega), fun h0 ↦ hne ?_, Prod.ext (by omega) (by omega)⟩
          simpa only [term, eP, eQ, x₀, x₀Inv, Nat.add_sub_cancel' hp.1, Nat.add_sub_cancel' hp.2,
            ↓reduceIte] using h0
        · exact absurd rfl hne
      · exact absurd (ite_eq_right hdiv) hne)
    (fun p₁ hp₁ _ ↦ by
      have hle : p₁ ≤ α.card ∧ p₁ ≤ β.card := by rw [mem_range] at hp₁; omega
      rw [ite_eq_left ⟨p₁, rfl⟩, show 2 * p₁ / 2 = p₁ from Nat.mul_div_right p₁ two_pos,
        hinner p₁ (α.card - p₁ + (β.card - p₁)) (by omega), ite_eq_left hle]
      simp only [term, eP, eQ, x₀, x₀Inv, Nat.add_sub_cancel' hle.1, Nat.add_sub_cancel' hle.2,
        ↓reduceIte])

private theorem glWeylNum_composite_eq_mul {N : ℕ} (α β : YoungDiagram)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) (t : Fin N → ℂˣ) :
    glWeylNum N (DominantWeight.composite N α β 0 hN).val t = glWeylDenom N t *
      koikeLRSum α β (fun γ ↦ eval (fun j ↦ (t j : ℂ)) (diagramSchurPoly N ℂ γ))
        (fun γ ↦ eval (fun j ↦ ((t⁻¹ j : ℂˣ) : ℂ)) (diagramSchurPoly N ℂ γ)) :=
  mul_left_cancel₀ (prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (t⁻¹ j).ne_zero)
    (((koikeMatrixB_coeff_lhs α β hN t).symm.trans (koikeMatrixB_coeff_rhs α β hN t)).trans
      (mul_assoc _ _ _))

private theorem character_rationalWeylFDRep (N : ℕ) (l : DominantWeight N) (g : GL (Fin N) ℂ) :
    (rationalWeylFDRep ℂ N l).character g =
      Representation.character (V := ↥(weylModuleOfShape ℂ N l.detShiftShape).toSubmodule)
        (rationalWeylRep ℂ N l) g := rfl

/-- **Koike's signed rational Schur theorem on the diagonal torus of `GL(N, ℂ)`**:
for any Young diagrams `α, β` with `α.colLen 0 + β.colLen 0 ≤ N` and any `t : Fin N → ℂˣ`,
the character of `rationalWeylRep ℂ N (DominantWeight.composite N α β 0 hN)` on
`Matrix.GeneralLinearGroup.diagonal t` decomposes as the alternating signed LR sum
`∑_{p₁} (-1)^{p₁} ∑_{μ,α₁,β₁} c^α_{μ,α₁} c^β_{μ',β₁} χ_{α₁}(t) χ_{β₁}(t⁻¹)`. -/
theorem char_rationalWeylRep_composite_diagGL {N : ℕ} (α β : YoungDiagram)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) (t : Fin N → ℂˣ) :
    Representation.character (V := ↥(weylModuleOfShape ℂ N
        (DominantWeight.composite N α β 0 hN).detShiftShape).toSubmodule)
      (rationalWeylRep ℂ N (DominantWeight.composite N α β 0 hN))
      (Matrix.GeneralLinearGroup.diagonal t) =
      ∑ p₁ ∈ Finset.range (min α.card β.card + 1),
        ∑ μ : p₁.Partition, ∑ α₁ : (α.card - p₁).Partition, ∑ β₁ : (β.card - p₁).Partition,
          (-1 : ℂ) ^ p₁ * (Nat.card (LRTableau (ofPartition μ) α (ofPartition α₁)) : ℂ) *
            (Nat.card (LRTableau (ofPartition μ.conjugate) β (ofPartition β₁)) : ℂ) *
            (Representation.character (V := ↥(weylModuleOfShape ℂ N
                (weightOfShape N (ofPartition α₁)).detShiftShape).toSubmodule)
              (rationalWeylRep ℂ N (weightOfShape N (ofPartition α₁)))
              (Matrix.GeneralLinearGroup.diagonal t) *
             Representation.character (V := ↥(weylModuleOfShape ℂ N
                (weightOfShape N (ofPartition β₁)).detShiftShape).toSubmodule)
              (rationalWeylRep ℂ N (weightOfShape N (ofPartition β₁)))
              (Matrix.GeneralLinearGroup.diagonal t⁻¹)) := by
  simp_rw [← character_rationalWeylFDRep]
  let rhs : (Fin N → ℂˣ) → ℂ := fun s ↦ koikeLRSum α β
    (fun γ ↦ (rationalWeylFDRep ℂ N (weightOfShape N γ)).character
      (Matrix.GeneralLinearGroup.diagonal s))
    (fun γ ↦ (rationalWeylFDRep ℂ N (weightOfShape N γ)).character
      (Matrix.GeneralLinearGroup.diagonal s⁻¹))
  have hsh0 : ∀ γ, (weightOfShape N γ).shift 0 = weightOfShape N γ := fun _ ↦ by ext; simp
  have hreg : ∀ s : Fin N → ℂˣ, glWeylDenom N s ≠ 0 →
      (rationalWeylFDRep ℂ N (DominantWeight.composite N α β 0 hN)).character
        (Matrix.GeneralLinearGroup.diagonal s) = rhs s := fun s hs ↦ by
    have hchar := char_rationalWeylFDRep_diagGL_mul_glWeylDenom
      (DominantWeight.composite N α β 0 hN) s
    rw [glWeylNum_composite_eq_mul α β hN s, mul_comm (glWeylDenom N s)] at hchar
    refine (mul_right_cancel₀ hs hchar).trans <| sum_congr rfl fun _ _ ↦
      sum_congr rfl fun μ _ ↦ sum_congr rfl fun α₁ _ ↦ sum_congr rfl fun β₁ _ ↦ ?_
    by_cases hα₁ : Nat.card (LRTableau (ofPartition μ) α (ofPartition α₁)) = 0; · simp [hα₁]
    by_cases hβ₁ : Nat.card (LRTableau (ofPartition μ.conjugate) β (ofPartition β₁)) = 0
    · rw [hβ₁]; simp
    have hchα := char_rationalWeylFDRep_shift_weightOfShape_diagonal ℂ N
      ((colLen_zero_le_of_lrTableau hα₁).trans (by omega)) 0 s
    have hchβ := char_rationalWeylFDRep_shift_weightOfShape_diagonal ℂ N
      ((colLen_zero_le_of_lrTableau hβ₁).trans (by omega)) 0 s⁻¹
    rw [hsh0, zpow_zero, Units.val_one, one_mul] at hchα hchβ; dsimp only; rw [hchα, hchβ]
  let f : ℕ → Fin N → ℂ := fun n i ↦ (t i : ℂ) + ((i : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ)
  have hf_tend : ∀ i : Fin N, Filter.Tendsto (fun n ↦ f n i) Filter.atTop (nhds (t i : ℂ)) :=
    fun i ↦ by
      simpa [f, Function.comp_def] using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)) :
            Filter.Tendsto (fun n : ℕ ↦ ((i : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0)))
  have hf_ne : ∀ᶠ n in Filter.atTop, ∀ i : Fin N, f n i ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦ (hf_tend i).eventually_ne (t i).ne_zero
  have hf_inj : ∀ᶠ n in Filter.atTop, Function.Injective (f n) :=
    (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      if hij : i = j then Filter.Eventually.of_forall fun _ h ↦ absurd hij h
      else if hteq : (t i : ℂ) = (t j : ℂ) then Filter.Eventually.of_forall fun n _ heq ↦
        hij <| Fin.ext <| Nat.cast_injective <|
          (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).mp <| by
            dsimp only [f] at heq; rw [hteq] at heq; exact add_left_cancel heq
      else (((hf_tend i).sub (hf_tend j)).eventually_ne (sub_ne_zero.mpr hteq)).mono
        fun _ hn _ heq ↦ hn (sub_eq_zero.mpr heq)).mono
      fun _ hn i j heq ↦ by by_contra hij; exact hn i j hij heq
  let γ : ℕ → Fin N → ℂˣ := fun n i ↦ if h : f n i ≠ 0 then Units.mk0 (f n i) h else 1
  have hγ_tend : ∀ i : Fin N, Filter.Tendsto (fun n ↦ (γ n i : ℂ)) Filter.atTop (nhds (t i : ℂ)) :=
    fun i ↦ (hf_tend i).congr' (hf_ne.mono fun n hn ↦ by simp [γ, hn i])
  have hden : ∀ᶠ n in Filter.atTop, glWeylDenom N (γ n) ≠ 0 :=
    (hf_ne.and hf_inj).mono fun _ ⟨hne, hinj⟩ ↦ (glWeylDenom_ne_zero_iff N _).mpr fun i j h ↦
      hinj (by simpa [γ, hne i, hne j] using congrArg Units.val h)
  exact tendsto_nhds_unique
    (tendsto_char_rationalWeylFDRep_diagGL (DominantWeight.composite N α β 0 hN) hγ_tend)
    ((tendsto_finsetSum _ fun _ _ ↦ tendsto_finsetSum _ fun _ _ ↦ tendsto_finsetSum _ fun α₁ _ ↦
      tendsto_finsetSum _ fun β₁ _ ↦ tendsto_const_nhds.mul
        ((tendsto_char_rationalWeylFDRep_diagGL (weightOfShape N (ofPartition α₁)) hγ_tend).mul
          (tendsto_char_rationalWeylFDRep_diagGL (weightOfShape N (ofPartition β₁))
            fun i ↦ by simpa using (hγ_tend i).inv₀ (t i).ne_zero))).congr'
      (hden.mono fun n hn ↦ (hreg (γ n) hn).symm))

/-- **Koike's signed rational Schur theorem on `U(N)`**:
for any Young diagrams `α, β` with `α.colLen 0 + β.colLen 0 ≤ N` and every `U ∈ U(N)`,
$$\chi_{[\alpha,\beta]_N}(U) = \sum_{p_1=0}^{\min(|\alpha|,|\beta|)} (-1)^{p_1}
\sum_{\mu \vdash p_1} \sum_{\alpha_1 \vdash |\alpha|-p_1} \sum_{\beta_1 \vdash |\beta|-p_1}
c^\alpha_{\mu,\alpha_1} c^\beta_{\mu',\beta_1}
\chi_{\alpha_1}(U) \chi_{\beta_1}(U^{-1}).$$ -/
theorem unitaryWeylChar_composite {N : ℕ} (α β : YoungDiagram)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N (DominantWeight.composite N α β 0 hN) U =
      ∑ p₁ ∈ Finset.range (min α.card β.card + 1),
        ∑ μ : p₁.Partition, ∑ α₁ : (α.card - p₁).Partition, ∑ β₁ : (β.card - p₁).Partition,
          (-1 : ℂ) ^ p₁ * (Nat.card (LRTableau (ofPartition μ) α (ofPartition α₁)) : ℂ) *
            (Nat.card (LRTableau (ofPartition μ.conjugate) β (ofPartition β₁)) : ℂ) *
            (unitaryWeylChar N (weightOfShape N (ofPartition α₁)) U *
              unitaryWeylChar N (weightOfShape N (ofPartition β₁)) U⁻¹) := by
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom U
  have hz_inv : IsConj U⁻¹ (unitaryTorusHom (Fin N) z)⁻¹ := by
    rcases hz with ⟨c, hc⟩
    exact ⟨c, eq_inv_mul_iff_mul_eq.mpr <| by
      rw [← mul_assoc, ← hc.eq, mul_assoc, mul_inv_cancel, mul_one]⟩
  rw [(isClassFunction_unitaryWeylChar N _).apply_eq_of_isConj hz, unitaryWeylChar_apply,
    toUnits_unitaryTorusHom, char_rationalWeylRep_composite_diagGL α β hN]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ ?_
  rw [(isClassFunction_unitaryWeylChar N _).apply_eq_of_isConj hz, unitaryWeylChar_apply,
    toUnits_unitaryTorusHom, (isClassFunction_unitaryWeylChar N _).apply_eq_of_isConj hz_inv,
    unitaryWeylChar_apply, map_inv, map_inv, toUnits_unitaryTorusHom]

private theorem unitaryWeylChar_one (N : ℕ) (l : DominantWeight N) :
    unitaryWeylChar N l 1 = (weylDimension l : ℂ) := by
  rw [unitaryWeylChar_apply, map_one, ← character_rationalWeylFDRep]
  simpa only [map_one] using char_rationalWeylFDRep_diagGL_one (K := ℂ) l

private theorem ofPartition_partition_zero (ν : Nat.Partition 0) : ofPartition ν = ⊥ :=
  YoungDiagram.ext ((card_eq_zero.mp (card_ofPartition ν)).trans YoungDiagram.cells_bot.symm)

private theorem sum_partition_zero {M : Type*} [AddCommMonoid M] (f : Nat.Partition 0 → M) :
    (∑ ν : Nat.Partition 0, f ν) = f default :=
  sum_eq_single default (fun ν _ hne ↦ absurd (YoungDiagram.ofPartition_injective
    ((ofPartition_partition_zero ν).trans (ofPartition_partition_zero default).symm)) hne)
    (fun h ↦ absurd (mem_univ _) h)

private theorem partition_one_eq_indiscrete (ν : Nat.Partition 1) :
    ν = Nat.Partition.indiscrete 1 := by
  apply Nat.Partition.ext; have hsum : ν.parts.sum = 1 := ν.parts_sum
  have hle : ν.parts.card ≤ 1 := by
    have := Multiset.card_nsmul_le_sum fun _ h ↦ ν.parts_pos h; simp_all
  have hne : ν.parts.card ≠ 0 := fun h0 ↦ by rw [Multiset.card_eq_zero.mp h0] at hsum; simp at hsum
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp (by omega : ν.parts.card = 1)
  rw [hx] at hsum ⊢; simp only [Multiset.sum_singleton] at hsum; subst hsum; simp

private theorem sum_partition_one {M : Type*} [AddCommMonoid M] (f : Nat.Partition 1 → M) :
    (∑ ν : Nat.Partition 1, f ν) = f (Nat.Partition.indiscrete 1) :=
  sum_eq_single (Nat.Partition.indiscrete 1)
    (fun ν _ hne ↦ absurd (partition_one_eq_indiscrete ν) hne) (fun h ↦ absurd (mem_univ _) h)

/-- **Rank-2 signed-vs-unsigned Koike witness**: for `N = 2` and `α = β = (1)`, the composite
weight is `(1, -1)` of Weyl dimension `3`; evaluating `TauCeti.unitaryWeylChar_composite` at
`U = 1` gives `2 * 2 - 1 = 3`, whereas omitting the alternating sign `(-1) ^ p₁` yields
`2 * 2 + 1 = 5 ≠ 3`. -/
theorem koike_fin_two_witness :
    let oneBox := ofPartition (Nat.Partition.indiscrete 1)
    have hcol : oneBox.colLen 0 + oneBox.colLen 0 ≤ 2 := by
      have h1 : oneBox.colLen 0 ≤ 1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one 1; omega
    (DominantWeight.composite 2 oneBox oneBox 0 hcol).val = ![1, -1] ∧
    weylDimension (DominantWeight.composite 2 oneBox oneBox 0 hcol) = 3 ∧
    (∑ p₁ ∈ Finset.range (min oneBox.card oneBox.card + 1),
      ∑ μ : p₁.Partition, ∑ α₁ : (oneBox.card - p₁).Partition, ∑ β₁ : (oneBox.card - p₁).Partition,
        (-1 : ℂ) ^ p₁ * (Nat.card (LRTableau (ofPartition μ) oneBox (ofPartition α₁)) : ℂ) *
          (Nat.card (LRTableau (ofPartition μ.conjugate) oneBox (ofPartition β₁)) : ℂ) *
          (unitaryWeylChar 2 (weightOfShape 2 (ofPartition α₁)) 1 *
            unitaryWeylChar 2 (weightOfShape 2 (ofPartition β₁)) 1)) = 3 ∧
    (∑ p₁ ∈ Finset.range (min oneBox.card oneBox.card + 1),
      ∑ μ : p₁.Partition, ∑ α₁ : (oneBox.card - p₁).Partition, ∑ β₁ : (oneBox.card - p₁).Partition,
        (Nat.card (LRTableau (ofPartition μ) oneBox (ofPartition α₁)) : ℂ) *
          (Nat.card (LRTableau (ofPartition μ.conjugate) oneBox (ofPartition β₁)) : ℂ) *
          (unitaryWeylChar 2 (weightOfShape 2 (ofPartition α₁)) 1 *
            unitaryWeylChar 2 (weightOfShape 2 (ofPartition β₁)) 1)) = 5 := by
  let oneBox := ofPartition (Nat.Partition.indiscrete 1)
  have hcol : oneBox.colLen 0 + oneBox.colLen 0 ≤ 2 := by
    have h1 : oneBox.colLen 0 ≤ 1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one 1; omega
  have hcard1 : oneBox.card = 1 := card_ofPartition _
  have hrow0 : oneBox.rowLen 0 = 1 := by simp [oneBox, YoungDiagram.rowLen_ofPartition]
  have hrow1 : oneBox.rowLen 1 = 0 := by simp [oneBox, YoungDiagram.rowLen_ofPartition]
  have hwt : (DominantWeight.composite 2 oneBox oneBox 0 hcol).val = ![1, -1] := by
    ext i; rw [DominantWeight.composite_apply_eq_add_sub]; fin_cases i <;> simp [hrow0, hrow1]
  have hdim : weylDimension (DominantWeight.composite 2 oneBox oneBox 0 hcol) = 3 := by
    have h := weylDimension_fin_two (DominantWeight.composite 2 oneBox oneBox 0 hcol)
    rw [hwt] at h; norm_num at h; exact_mod_cast h
  have hchar : ∀ γ : YoungDiagram, γ.rowLen 1 = 0 →
      unitaryWeylChar 2 (weightOfShape 2 γ) 1 = (γ.rowLen 0 + 1 : ℂ) := fun γ h1 ↦ by
    rw [unitaryWeylChar_one]; have h := weylDimension_fin_two (weightOfShape 2 γ)
    simp only [weightOfShape_apply, Fin.val_zero, Fin.val_one, h1] at h; norm_num at h
    exact_mod_cast h
  let F (a b c d : YoungDiagram) : ℂ :=
    (Nat.card (LRTableau a oneBox c) : ℂ) * (Nat.card (LRTableau b oneBox d) : ℂ) *
      (unitaryWeylChar 2 (weightOfShape 2 c) 1 * unitaryWeylChar 2 (weightOfShape 2 d) 1)
  have hS0 : (∑ μ : (0 : ℕ).Partition, ∑ α₁ : (oneBox.card - 0).Partition,
      ∑ β₁ : (oneBox.card - 0).Partition,
        F (ofPartition μ) (ofPartition μ.conjugate) (ofPartition α₁) (ofPartition β₁)) = 4 := by
    rw [sum_partition_zero, ofPartition_partition_zero, ofPartition_partition_zero,
      sum_congr rfl fun α₁ _ ↦ (sum_partition_cast (by omega)
        (F ⊥ ⊥ (ofPartition α₁))).trans (sum_partition_one _),
      (sum_partition_cast (by omega) (fun γ ↦ F ⊥ ⊥ γ oneBox)).trans (sum_partition_one _)]
    dsimp only [F]; rw [natCard_lrTableau_bot_left, hchar oneBox hrow1, hrow0]; simp [oneBox]
    norm_num
  have hS1 : (∑ μ : (1 : ℕ).Partition, ∑ α₁ : (oneBox.card - 1).Partition,
      ∑ β₁ : (oneBox.card - 1).Partition,
        F (ofPartition μ) (ofPartition μ.conjugate) (ofPartition α₁) (ofPartition β₁)) = 1 := by
    rw [sum_partition_one, partition_one_eq_indiscrete (Nat.Partition.indiscrete 1).conjugate,
      sum_congr rfl fun α₁ _ ↦ (sum_partition_cast (by omega) (F oneBox oneBox (ofPartition α₁)))
        |>.trans ((sum_partition_zero _).trans (by rw [ofPartition_partition_zero])),
      (sum_partition_cast (by omega) (fun γ ↦ F oneBox oneBox γ ⊥)).trans
        ((sum_partition_zero _).trans (by rw [ofPartition_partition_zero]))]
    dsimp only [F]; rw [natCard_lrTableau_bot_right, hchar ⊥ (YoungDiagram.rowLen_bot 1)]; simp
  have hrng : range (min oneBox.card oneBox.card + 1) = {0, 1} := by rw [hcard1, min_self]; rfl
  refine ⟨hwt, hdim, ?_, ?_⟩
  · rw [hrng, sum_pair (by decide)]
    simp only [pow_zero, one_mul, pow_one, neg_mul, sum_neg_distrib]
    dsimp only [F] at hS0 hS1; rw [hS0, hS1]; norm_num
  · rw [hrng, sum_pair (by decide)]; dsimp only [F] at hS0 hS1; rw [hS0, hS1]; norm_num

end KoikeTheorem

/-! ### Magee's polynomiality and degree asymptotic -/

section MageePoly

open Polynomial
open YoungDiagram (ofPartition card_ofPartition)

/-- The rational **hook-content polynomial** of a Young diagram `γ`:
`P_γ(X) = ∏_{(i, j) ∈ γ} (h_γ(i, j))⁻¹ (X + j - i) ∈ ℚ[X]`,
whose evaluation at every integer `N ≥ γ.colLen 0` equals `weylDimension (weightOfShape N γ)`. -/
@[expose]
noncomputable def hookContentPoly (γ : YoungDiagram) : Polynomial ℚ :=
  ∏ c ∈ γ.cells,
    Polynomial.C ((γ.hookLength c : ℚ)⁻¹) * (Polynomial.X + Polynomial.C ((c.2 : ℚ) - c.1))

theorem hookContentPoly_def (γ : YoungDiagram) :
    hookContentPoly γ = ∏ c ∈ γ.cells,
      Polynomial.C ((γ.hookLength c : ℚ)⁻¹) * (Polynomial.X + Polynomial.C ((c.2 : ℚ) - c.1)) := rfl

/-- The degree of `TauCeti.hookContentPoly γ` is `γ.card`. -/
@[simp]
theorem natDegree_hookContentPoly (γ : YoungDiagram) : (hookContentPoly γ).natDegree = γ.card := by
  have hne : ∀ c, ((γ.hookLength c : ℚ)⁻¹) ≠ 0 :=
    fun c ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (γ.hookLength_pos c).ne')
  rw [hookContentPoly_def, natDegree_prod' _ _ (prod_ne_zero_iff.mpr fun c _ ↦ by
    rw [(monic_X_add_C _).leadingCoeff_C_mul]; exact hne c)]
  simp only [natDegree_C_mul (hne _), natDegree_X_add_C, sum_const, smul_eq_mul, mul_one,
    YoungDiagram.card]

/-- The leading coefficient of `TauCeti.hookContentPoly γ` equals `f^γ / |γ|!`. -/
theorem leadingCoeff_hookContentPoly (γ : YoungDiagram) :
    (hookContentPoly γ).leadingCoeff =
      (Fintype.card (StandardYoungTableau γ) : ℚ) / (γ.card.factorial : ℚ) := by
  rw [hookContentPoly_def, leadingCoeff_prod]
  simp only [(monic_X_add_C _).leadingCoeff_C_mul, prod_inv_distrib]
  rw [← standardCount_def, cast_standardCount_eq_factorial_div_prod_hookLength (K := ℚ) γ]
  field_simp

/-- The leading coefficient of `TauCeti.hookContentPoly γ` is strictly positive. -/
theorem leadingCoeff_hookContentPoly_pos (γ : YoungDiagram) :
    0 < (hookContentPoly γ).leadingCoeff := by
  rw [leadingCoeff_hookContentPoly, ← standardCount_def]
  have := Nat.pos_of_ne_zero (standardCount_ne_zero γ); positivity

/-- For `γ.colLen 0 ≤ N`, evaluating `TauCeti.hookContentPoly γ` at `N` gives
`weylDimension (weightOfShape N γ)`. -/
theorem eval_hookContentPoly {N : ℕ} (γ : YoungDiagram) (hγ : γ.colLen 0 ≤ N) :
    (hookContentPoly γ).eval (N : ℚ) = (weylDimension (weightOfShape N γ) : ℚ) := by
  rw [hookContentPoly_def, eval_prod, weylDimension_weightOfShape_eq_prod_div hγ]
  exact prod_congr rfl fun _ _ ↦ by simp only [eval_mul, eval_C, eval_add, eval_X]; ring

/-- **Magee's composite dimension polynomial** for fixed Young diagrams `α, β`:
the signed linear combination of products `hookContentPoly α₁ * hookContentPoly β₁`
coming from Koike's rational Schur theorem. -/
@[expose]
noncomputable def koikeDimensionPoly (α β : YoungDiagram) : Polynomial ℚ :=
  ∑ p₁ ∈ Finset.range (min α.card β.card + 1),
    ∑ μ : p₁.Partition, ∑ α₁ : (α.card - p₁).Partition, ∑ β₁ : (β.card - p₁).Partition,
      Polynomial.C ((-1 : ℚ) ^ p₁ *
        (Nat.card (LRTableau (ofPartition μ) α (ofPartition α₁)) : ℚ) *
        (Nat.card (LRTableau (ofPartition μ.conjugate) β (ofPartition β₁)) : ℚ)) *
        (hookContentPoly (ofPartition α₁) * hookContentPoly (ofPartition β₁))

theorem koikeDimensionPoly_def (α β : YoungDiagram) :
    koikeDimensionPoly α β =
      ∑ p₁ ∈ Finset.range (min α.card β.card + 1),
        ∑ μ : p₁.Partition, ∑ α₁ : (α.card - p₁).Partition, ∑ β₁ : (β.card - p₁).Partition,
          Polynomial.C ((-1 : ℚ) ^ p₁ *
            (Nat.card (LRTableau (ofPartition μ) α (ofPartition α₁)) : ℚ) *
            (Nat.card (LRTableau (ofPartition μ.conjugate) β (ofPartition β₁)) : ℚ)) *
            (hookContentPoly (ofPartition α₁) * hookContentPoly (ofPartition β₁)) := rfl

private noncomputable def koikeDimensionPolyTail (α β : YoungDiagram) : Polynomial ℚ :=
  ∑ p₁ ∈ (range (min α.card β.card + 1)).erase 0,
    ∑ μ : p₁.Partition, ∑ α₁ : (α.card - p₁).Partition, ∑ β₁ : (β.card - p₁).Partition,
      C ((-1 : ℚ) ^ p₁ * (Nat.card (LRTableau (ofPartition μ) α (ofPartition α₁)) : ℚ) *
        (Nat.card (LRTableau (ofPartition μ.conjugate) β (ofPartition β₁)) : ℚ)) *
        (hookContentPoly (ofPartition α₁) * hookContentPoly (ofPartition β₁))

private theorem sum_lr_bot_left_poly (γ : YoungDiagram) (f : YoungDiagram → Polynomial ℚ) :
    (∑ δ : (γ.card - 0).Partition,
      C (Nat.card (LRTableau ⊥ γ (ofPartition δ)) : ℚ) * f (ofPartition δ)) = f γ := by
  rw [sum_partition_cast (Nat.sub_zero γ.card) (fun δ ↦ C (Nat.card (LRTableau ⊥ γ δ) : ℚ) * f δ),
    sum_eq_single (shapePartition γ) (fun δ _ hne ↦ by
      simp [natCard_lrTableau_bot_left, show γ ≠ ofPartition δ from fun h ↦
        hne (YoungDiagram.ofPartition_injective
          (h.symm.trans (ofPartition_shapePartition γ).symm))])
      (fun h ↦ absurd (mem_univ _) h),
    ofPartition_shapePartition, natCard_lrTableau_bot_left γ γ]; simp

private theorem koikeDimensionPoly_split (α β : YoungDiagram) :
    koikeDimensionPoly α β =
      hookContentPoly α * hookContentPoly β + koikeDimensionPolyTail α β := by
  rw [koikeDimensionPoly_def, koikeDimensionPolyTail,
    ← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos _))]
  congr 1; simp only [pow_zero, one_mul, map_mul, mul_assoc]
  rw [sum_partition_zero, ofPartition_partition_zero, ofPartition_partition_zero]
  simp_rw [← mul_sum, show ∀ γ : YoungDiagram, (∑ β₁ : (β.card - 0).Partition,
      C (Nat.card (LRTableau ⊥ β (ofPartition β₁)) : ℚ) *
        (hookContentPoly γ * hookContentPoly (ofPartition β₁))) =
      hookContentPoly γ * hookContentPoly β from
      fun γ ↦ sum_lr_bot_left_poly β (fun δ ↦ hookContentPoly γ * hookContentPoly δ)]
  exact sum_lr_bot_left_poly α (fun γ ↦ hookContentPoly γ * hookContentPoly β)

private theorem degree_hookContentPoly_mul (α β : YoungDiagram) :
    (hookContentPoly α * hookContentPoly β).degree = ((α.card + β.card : ℕ) : WithBot ℕ) := by
  have hne := mul_ne_zero (leadingCoeff_hookContentPoly_pos α).ne'
    (leadingCoeff_hookContentPoly_pos β).ne'
  rw [degree_eq_natDegree (mul_ne_zero
    (leadingCoeff_ne_zero.mp (leadingCoeff_hookContentPoly_pos α).ne')
    (leadingCoeff_ne_zero.mp (leadingCoeff_hookContentPoly_pos β).ne')), natDegree_mul' hne,
    natDegree_hookContentPoly, natDegree_hookContentPoly]

private theorem degree_sum_lt_coe {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (n : ℕ)
    (h : ∀ i ∈ s, (f i).degree < (n : WithBot ℕ)) : (∑ i ∈ s, f i).degree < (n : WithBot ℕ) :=
  (degree_sum_le s f).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr h)

private theorem degree_C_mul_hookContentPoly_mul_lt {α β : YoungDiagram} {p₁ : ℕ} (hp₁_pos : 0 < p₁)
    (hp₁_le : p₁ ≤ min α.card β.card) (c : ℚ) (α₁ : (α.card - p₁).Partition)
    (β₁ : (β.card - p₁).Partition) :
    (C c * (hookContentPoly (ofPartition α₁) * hookContentPoly (ofPartition β₁))).degree <
      ((α.card + β.card : ℕ) : WithBot ℕ) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [degree_C_mul hc, degree_hookContentPoly_mul, card_ofPartition, card_ofPartition]
    exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_of_lt_of_le
      (Nat.sub_lt (lt_of_lt_of_le hp₁_pos (hp₁_le.trans (min_le_left _ _))) hp₁_pos)
      (Nat.sub_le _ _))

private theorem degree_koikeDimensionPolyTail_lt (α β : YoungDiagram) :
    (koikeDimensionPolyTail α β).degree < (hookContentPoly α * hookContentPoly β).degree := by
  rw [degree_hookContentPoly_mul, koikeDimensionPolyTail]
  exact degree_sum_lt_coe _ _ _ fun p₁ hp₁ ↦ degree_sum_lt_coe _ _ _ fun _ _ ↦
    degree_sum_lt_coe _ _ _ fun α₁ _ ↦ degree_sum_lt_coe _ _ _ fun β₁ _ ↦
      degree_C_mul_hookContentPoly_mul_lt (Nat.pos_of_ne_zero (mem_erase.mp hp₁).1)
        (Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hp₁).2)) _ α₁ β₁

/-- The degree of `TauCeti.koikeDimensionPoly α β` is `α.card + β.card`. -/
@[simp]
theorem natDegree_koikeDimensionPoly (α β : YoungDiagram) :
    (koikeDimensionPoly α β).natDegree = α.card + β.card := by
  have hlt := degree_koikeDimensionPolyTail_lt α β
  have hne := mul_ne_zero (leadingCoeff_hookContentPoly_pos α).ne'
    (leadingCoeff_hookContentPoly_pos β).ne'
  rw [koikeDimensionPoly_split, natDegree_add_eq_left_of_degree_lt hlt, natDegree_mul' hne,
    natDegree_hookContentPoly, natDegree_hookContentPoly]

/-- The leading coefficient of `TauCeti.koikeDimensionPoly α β` equals
`f^α * f^β / (|α|! * |β|!)`. -/
theorem leadingCoeff_koikeDimensionPoly (α β : YoungDiagram) :
    (koikeDimensionPoly α β).leadingCoeff =
      (Fintype.card (StandardYoungTableau α) : ℚ) * (Fintype.card (StandardYoungTableau β) : ℚ) /
        ((α.card.factorial : ℚ) * (β.card.factorial : ℚ)) := by
  have hlt := degree_koikeDimensionPolyTail_lt α β
  rw [koikeDimensionPoly_split, leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_mul,
    leadingCoeff_hookContentPoly, leadingCoeff_hookContentPoly]; ring

/-- The leading coefficient of `TauCeti.koikeDimensionPoly α β` is strictly positive. -/
theorem leadingCoeff_koikeDimensionPoly_pos (α β : YoungDiagram) :
    0 < (koikeDimensionPoly α β).leadingCoeff := by
  have hlt := degree_koikeDimensionPolyTail_lt α β
  rw [koikeDimensionPoly_split, leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_mul]
  exact mul_pos (leadingCoeff_hookContentPoly_pos α) (leadingCoeff_hookContentPoly_pos β)

/-- For every `N ≥ α.colLen 0 + β.colLen 0`, evaluating `TauCeti.koikeDimensionPoly α β` at `N`
equals `weylDimension (DominantWeight.composite N α β 0 hN)`. -/
theorem eval_koikeDimensionPoly {N : ℕ} (α β : YoungDiagram)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) :
    (koikeDimensionPoly α β).eval (N : ℚ) =
      (weylDimension (DominantWeight.composite N α β 0 hN) : ℚ) := by
  refine Rat.cast_injective (α := ℂ) ?_
  rw [Rat.cast_natCast, ← unitaryWeylChar_one, unitaryWeylChar_composite α β hN 1,
    koikeDimensionPoly_def]
  simp_rw [← coe_evalRingHom, map_sum, coe_evalRingHom]
  simp only [eval_mul, eval_C, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_natCast]
  refine sum_congr rfl fun p₁ _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun α₁ _ ↦
    sum_congr rfl fun β₁ _ ↦ ?_
  by_cases hα₁ : Nat.card (LRTableau (ofPartition μ) α (ofPartition α₁)) = 0; · simp [hα₁]
  by_cases hβ₁ : Nat.card (LRTableau (ofPartition μ.conjugate) β (ofPartition β₁)) = 0
  · rw [hβ₁]; simp
  rw [inv_one, unitaryWeylChar_one, unitaryWeylChar_one,
    ← Rat.cast_natCast (weylDimension (weightOfShape N (ofPartition α₁))),
    ← Rat.cast_natCast (weylDimension (weightOfShape N (ofPartition β₁))),
    ← eval_hookContentPoly _ ((colLen_zero_le_of_lrTableau hα₁).trans (by omega)),
    ← eval_hookContentPoly _ ((colLen_zero_le_of_lrTableau hβ₁).trans (by omega))]

/-- **Magee's polynomiality and degree asymptotic**: for fixed Young diagrams `α, β`, there exists
a polynomial `P ∈ ℚ[X]` of degree `|α| + |β|` and positive leading coefficient
`f^α * f^β / (|α|! * |β|!)` such that `weylDimension (DominantWeight.composite N α β 0 hN) = P(N)`
for every `N ≥ α.colLen 0 + β.colLen 0`. -/
theorem exists_polynomial_weylDimension_composite (α β : YoungDiagram) :
    ∃ P : Polynomial ℚ, P.natDegree = α.card + β.card ∧
      P.leadingCoeff = (Fintype.card (StandardYoungTableau α) : ℚ) *
        (Fintype.card (StandardYoungTableau β) : ℚ) /
        ((α.card.factorial : ℚ) * (β.card.factorial : ℚ)) ∧
      0 < P.leadingCoeff ∧
      ∀ (N : ℕ) (hN : α.colLen 0 + β.colLen 0 ≤ N),
        (weylDimension (DominantWeight.composite N α β 0 hN) : ℚ) = P.eval (N : ℚ) :=
  ⟨koikeDimensionPoly α β, natDegree_koikeDimensionPoly α β,
    leadingCoeff_koikeDimensionPoly α β, leadingCoeff_koikeDimensionPoly_pos α β,
    fun _ hN ↦ (eval_koikeDimensionPoly α β hN).symm⟩
end MageePoly

end TauCeti
