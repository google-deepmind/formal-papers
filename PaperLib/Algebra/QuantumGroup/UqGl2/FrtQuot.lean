/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqGl2.FRT

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# FRT Quantum Determinants and Central Quotient of $U_q(\mathfrak{gl}_2)$

This module completes the Faddeev--Reshetikhin--Takhtajan (FRT) theory of $U_q(\mathfrak{gl}_2)$
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by developing:

1. the quantum determinants `QuantumGroup.UqGl2.qDet1` and `QuantumGroup.UqGl2.qDet2` via
   `heckeU` and `tr12`, and their identifications with the central elements `omega1` and `omega2`;
2. centrality and invertibility of `l11p q * l22p q` in `Frt 𝕜 q`, the central Hopf ideal
   `QuantumGroup.UqGl2.frtQuotHopfIdeal`, the quotient Hopf algebra
   `QuantumGroup.UqGl2.FrtQuot`, and its Hopf algebra isomorphism
   `QuantumGroup.UqGl2.frtQuotBialgEquivUqGl2Quot` with `UqGl2Quot 𝕜 q` when `q ≠ 0` and
   `q - q⁻¹ ≠ 0`.

## Main definitions

* `QuantumGroup.UqGl2.qDet1`, `QuantumGroup.UqGl2.qDet2`: first and second FRT quantum determinants
  in `QuantumGroup.UqGl2 𝕜 q`.
* `QuantumGroup.UqGl2.FrtQuot`, `QuantumGroup.UqGl2.frtQuotHopfIdeal`,
  `QuantumGroup.UqGl2.frtQuotMk`, `QuantumGroup.UqGl2.frtQuotMkBialgHom`,
  `QuantumGroup.UqGl2.frtQuotLift`: central FRT quotient `Frt 𝕜 q ⧸ ⟨l11p * l22p - 1⟩`, its
  defining Hopf ideal, canonical quotient maps, and universal property.
* `QuantumGroup.UqGl2.frtQuotToUqGl2Quot`, `QuantumGroup.UqGl2.frtQuotToUqGl2QuotBialgHom`,
  `QuantumGroup.UqGl2.uqGl2QuotToFrtQuot`, `QuantumGroup.UqGl2.frtQuotEquivUqGl2Quot`,
  `QuantumGroup.UqGl2.frtQuotBialgEquivUqGl2Quot`: algebra and Hopf algebra isomorphism with
  `UqGl2Quot 𝕜 q` for `q ≠ 0` and `q - q⁻¹ ≠ 0`.

## Main results

* `QuantumGroup.UqGl2.tr12_heckeU_mul_leg1_mul_leg2`, `QuantumGroup.UqGl2.qDet1_eq_omega1`,
  `QuantumGroup.UqGl2.qDet2_eq_omega2`: explicit partial-trace expansion and identifications of
  `qDet1` and `qDet2` as scalar multiples of `omega1` and `omega2`.
* `QuantumGroup.UqGl2.frt_commute_of_commute_generators`,
  `QuantumGroup.UqGl2.l11p_mul_l22p_mem_center`,
  `QuantumGroup.UqGl2.l11p_mul_l22p_mul_l11m_mul_l22m`,
  `QuantumGroup.UqGl2.l11m_mul_l22m_mul_l11p_mul_l22p`: generator commutation criterion,
  centrality of `l11p q * l22p q`, and its explicit inverse `l11m q * l22m q` in `Frt 𝕜 q`.
* `QuantumGroup.UqGl2.instIsTwoSidedFrtQuotIdeal`, `QuantumGroup.UqGl2.instIsHopfIdealFrtQuotIdeal`,
  `QuantumGroup.UqGl2.instHopfAlgebraFrtQuot`, `QuantumGroup.UqGl2.instNontrivialFrtQuot`:
  two-sidedness, Hopf ideal structure, quotient Hopf algebra instance, and nontriviality of
  `FrtQuot 𝕜 q`.

## References

* L. D. Faddeev, N. Yu. Reshetikhin, and L. A. Takhtajan, *Quantization of Lie Groups and Lie
  Algebras*, in *Algebraic Analysis*, Vol. 1, Academic Press, Boston, 1988, pp. 129–139,
  `doi:10.1016/b978-0-12-400465-8.50019-5`.
* A. Klimyk and K. Schmüdgen, *Quantum Groups and Their Representations*, Texts and Monographs in
  Physics, Springer-Verlag, Berlin, 1997, `doi:10.1007/978-3-642-60896-4`.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics, Vol. 155, Springer-Verlag, New York,
  1995, `doi:10.1007/978-1-4612-0783-2`.
* Pascal Baseilhac, *Freidel-Maillet type presentations of $U_q(sl_2)$*, arXiv:2106.11715 (2021)
  (source licensed under CC BY 4.0).

## Tags

quantum groups, FRT presentation, quantum determinant, Hopf ideal, central quotient
-/

public section

open scoped TensorProduct Matrix

namespace QuantumGroup

namespace UqGl2

/-! ### 1. Quantum determinants in `UqGl2 𝕜 q` -/

section QuantumDeterminants

variable {𝕜 : Type*} [Field 𝕜]

/-- First quantum determinant $\det_q^{(1)} = \mathrm{tr}_{12}(U_{12} \Psi(\mathcal{L}^+)_1
\Psi(\mathcal{L}^+)_2)$ in `UqGl2 𝕜 q`. -/
@[expose] def qDet1 (q : 𝕜) : UqGl2 𝕜 q :=
  tr12 ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (heckeU q) *
    leg1 (frtPsiLPlus q) * leg2 (frtPsiLPlus q))

/-- Definitional expansion of `qDet1 q`. -/
theorem qDet1_def (q : 𝕜) :
    qDet1 q = tr12 ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (heckeU q) *
      leg1 (frtPsiLPlus q) * leg2 (frtPsiLPlus q)) := rfl

/-- Second quantum determinant $\det_q^{(2)} = \mathrm{tr}_{12}(U_{12} \Psi(\mathcal{L}^+)_1
\Psi(\mathcal{L}^-)_2)$ in `UqGl2 𝕜 q`. -/
@[expose] def qDet2 (q : 𝕜) : UqGl2 𝕜 q :=
  tr12 ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (heckeU q) *
    leg1 (frtPsiLPlus q) * leg2 (frtPsiLMinus q))

/-- Definitional expansion of `qDet2 q`. -/
theorem qDet2_def (q : 𝕜) :
    qDet2 q = tr12 ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (heckeU q) *
      leg1 (frtPsiLPlus q) * leg2 (frtPsiLMinus q)) := rfl

/-- Explicit trace formula $\mathrm{tr}_{12}(U_{12} A_1 B_2) =
-q A_{00} B_{11} + A_{10} B_{01} + A_{01} B_{10} - q^{-1} A_{11} B_{00}$. -/
theorem tr12_heckeU_mul_leg1_mul_leg2 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜)
    (X Y : Matrix (Fin 2) (Fin 2) A) :
    tr12 ((algebraMap 𝕜 A).mapMatrix (heckeU q) * leg1 X * leg2 Y) =
      -(q • (X 0 0 * Y 1 1)) + X 1 0 * Y 0 1 + X 0 1 * Y 1 0 - q⁻¹ • (X 1 1 * Y 0 0) := by
  have hentry : ∀ p : Fin 2 × Fin 2,
      ((algebraMap 𝕜 A).mapMatrix (heckeU q) * leg1 X * leg2 Y) p p =
        ∑ a : Fin 2, ∑ b : Fin 2, heckeU q p (a, b) • (X a p.1 * Y b p.2) := fun p ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, leg1_mul_leg2_apply, ← Algebra.smul_def]
  have hsub : q - q⁻¹ - q = -q⁻¹ := by ring
  simp only [tr12_def, Fintype.sum_prod_type, Fin.sum_univ_two, hentry, heckeU_apply,
    rMatrix_apply, Matrix.one_apply, Prod.mk.injEq, Prod.swap_prod_mk, Fin.isValue,
    zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
    sub_zero, zero_sub, sub_self, hsub, zero_smul, one_smul, neg_smul, add_zero, zero_add]
  abel

/-- Identification $\det_q^{(1)} = -(q + q^{-1}) \Omega_{1,c}$ in `UqGl2 𝕜 q` for every `q : 𝕜`.
-/
theorem qDet1_eq_omega1 (q : 𝕜) :
    qDet1 q = -(q + q⁻¹) • omega1 q := by
  rw [qDet1_def, tr12_heckeU_mul_leg1_mul_leg2, omega1_def]
  simp only [frtPsiLPlus_00, frtPsiLPlus_01, frtPsiLPlus_10, frtPsiLPlus_11, zero_mul, mul_zero,
    add_zero, ← k₁_mul_k₂, neg_smul, add_smul]
  abel

/-- Identification $\det_q^{(2)} = -(q - q^{-1})^2 \Omega_{2,c}$ in `UqGl2 𝕜 q` when `q ≠ 0`
and `q - q⁻¹ ≠ 0`. -/
theorem qDet2_eq_omega2 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    qDet2 q = -((q - q⁻¹) ^ 2) • omega2 q := by
  have hfe : (k₁ q * f q) * (e q * k₁Inv q) = f q * e q := by
    rw [k₁_mul_f, e_mul_k₁Inv, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hq,
      one_smul, mul_assoc (f q), ← mul_assoc (k₁ q), k₁_mul_k₁Inv, one_mul]
  rw [qDet2_def, tr12_heckeU_mul_leg1_mul_leg2, omega2_def]
  simp only [frtPsiLPlus_00, frtPsiLPlus_01, frtPsiLPlus_10, frtPsiLPlus_11,
    frtPsiLMinus_00, frtPsiLMinus_10, frtPsiLMinus_11, zero_mul, add_zero, neg_smul, mul_neg,
    smul_mul_assoc, mul_smul_comm, hfe, k₂_mul_k₁Inv]
  rw [smul_smul, ← sq, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hqd), one_smul,
    neg_add_rev, neg_add_rev]
  abel

end QuantumDeterminants

/-! ### 2. Central FRT quotient `FrtQuot 𝕜 q` and Hopf isomorphism with `UqGl2Quot 𝕜 q` -/

section FrtQuotient

variable {𝕜 : Type*} [Field 𝕜]

/-- An element of `Frt 𝕜 q` commuting with `l11p`, `l12p`, `l22p`, and `l21m` lies in the center
(commutation with `l11m` and `l22m` is automatic by invertibility). -/
theorem frt_commute_of_commute_generators {q : 𝕜} {z : Frt 𝕜 q}
    (h11p : Commute (l11p q) z) (h12p : Commute (l12p q) z)
    (h22p : Commute (l22p q) z) (h21m : Commute (l21m q) z) (a : Frt 𝕜 q) : Commute a z := by
  have h11m : Commute (l11m q) z := by
    rw [← l11pUnit_inv]; exact Commute.units_inv_left (by rwa [l11pUnit_val])
  have h22m : Commute (l22m q) z := by
    rw [← l22pUnit_inv]; exact Commute.units_inv_left (by rwa [l22pUnit_val])
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := 𝕜)
    (s := Set.range (frtGenerator q)) ?_ ?_).symm
  · rw [adjoin_range_frtGenerator]; exact Algebra.mem_top
  · rintro _ ⟨g, rfl⟩
    cases g
    exacts [h11p.symm, h12p.symm, h22p.symm, h11m.symm, h21m.symm, h22m.symm]

/-- For every `q : 𝕜`, the product $\mathcal{L}^+_{11} \mathcal{L}^+_{22}$ lies in the center of
`Frt 𝕜 q`. -/
theorem l11p_mul_l22p_mem_center (q : 𝕜) :
    l11p q * l22p q ∈ Subalgebra.center 𝕜 (Frt 𝕜 q) := by
  rw [Subalgebra.mem_center_iff]
  refine fun a ↦ (frt_commute_of_commute_generators ?_ ?_ ?_ ?_ a).eq
  · rw [Commute, SemiconjBy, mul_assoc, ← l11p_mul_l22p, ← mul_assoc]
  · rw [Commute, SemiconjBy]
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · calc l12p q * (l11p q * l22p q)
          = (l12p q * l11p q) * l22p q := (mul_assoc _ _ _).symm
        _ = q • (l11p q * (l12p q * l22p q)) := by
          rw [← q_smul_l11p_mul_l12p, smul_mul_assoc, mul_assoc]
        _ = (q * q⁻¹) • ((l11p q * l22p q) * l12p q) := by
          rw [l12p_mul_l22p, mul_smul_comm, smul_smul, mul_assoc]
        _ = (l11p q * l22p q) * l12p q := by rw [mul_inv_cancel₀ hq, one_smul]
  · rw [Commute, SemiconjBy, ← mul_assoc, ← l11p_mul_l22p, mul_assoc]
  · rw [Commute, SemiconjBy]
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · calc l21m q * (l11p q * l22p q)
          = (l21m q * l11p q) * l22p q := (mul_assoc _ _ _).symm
        _ = q⁻¹ • (l11p q * (l21m q * l22p q)) := by
          rw [l21m_mul_l11p, smul_mul_assoc, mul_assoc]
        _ = (q⁻¹ * q) • ((l11p q * l22p q) * l21m q) := by
          rw [← q_smul_l22p_mul_l21m, mul_smul_comm, smul_smul, mul_assoc]
        _ = (l11p q * l22p q) * l21m q := by rw [inv_mul_cancel₀ hq, one_smul]

/-- The inverse of `l11p q * l22p q` in `Frt 𝕜 q` is `l11m q * l22m q`. -/
@[simp] theorem l11p_mul_l22p_mul_l11m_mul_l22m (q : 𝕜) :
    (l11p q * l22p q) * (l11m q * l22m q) = 1 := by
  rw [mul_assoc (l11p q), ← mul_assoc (l22p q), l22p_mul_l11m, mul_assoc (l11m q),
    l22p_mul_l22m, mul_one, l11p_mul_l11m]

/-- Left inverse identity `(l11m q * l22m q) * (l11p q * l22p q) = 1`. -/
@[simp] theorem l11m_mul_l22m_mul_l11p_mul_l22p (q : 𝕜) :
    (l11m q * l22m q) * (l11p q * l22p q) = 1 := by
  rw [mul_assoc (l11m q), ← mul_assoc (l22m q), ← l11p_mul_l22m, mul_assoc (l11p q),
    l22m_mul_l22p, mul_one, l11m_mul_l11p]

end FrtQuotient

/-- The central quotient `FrtQuot 𝕜 q := Frt 𝕜 q ⧸ ⟨l11p * l22p - 1⟩`. -/
abbrev FrtQuot (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ :=
  Frt 𝕜 q ⧸ Ideal.span {l11p q * l22p q - 1}

section FrtQuotientAPI

variable {𝕜 : Type*} [Field 𝕜]

/-- Since `l11p q * l22p q - 1` is central, its spanned ideal is two-sided. -/
instance instIsTwoSidedFrtQuotIdeal (q : 𝕜) :
    (Ideal.span {l11p q * l22p q - 1}).IsTwoSided := by
  refine ⟨fun {x} b hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem s hs =>
    rcases hs with rfl
    have hsc : l11p q * l22p q - 1 ∈ Subalgebra.center 𝕜 (Frt 𝕜 q) :=
      sub_mem (l11p_mul_l22p_mem_center q) (one_mem _)
    rw [← Subalgebra.mem_center_iff.mp hsc b]
    exact Ideal.mul_mem_left _ b (Ideal.subset_span rfl)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a hx

/-- The Hopf ideal `⟨l11p q * l22p q - 1⟩` of `Frt 𝕜 q`. -/
@[expose] noncomputable def frtQuotHopfIdeal (q : 𝕜) : TauCeti.HopfIdeal 𝕜 (Frt 𝕜 q) :=
  TauCeti.HopfIdeal.ofSpan (R := 𝕜) (H := Frt 𝕜 q) {l11p q * l22p q - 1}
    (fun s hs ↦ by
      rcases Set.mem_singleton_iff.mp hs with rfl
      have hmem : l11p q * l22p q - 1 ∈ Ideal.span ({l11p q * l22p q - 1} : Set (Frt 𝕜 q)) :=
        Ideal.mem_span_singleton_self _
      have hcomul : Coalgebra.comul (R := 𝕜) (l11p q * l22p q - 1) =
          (l11p q * l22p q - 1) ⊗ₜ[𝕜] (l11p q * l22p q) +
            1 ⊗ₜ[𝕜] (l11p q * l22p q - 1) := by
        rw [map_sub, Bialgebra.comul_mul, comul_l11p, comul_l22p,
          Algebra.TensorProduct.tmul_mul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
          TensorProduct.sub_tmul, TensorProduct.tmul_sub, sub_add_sub_cancel]
      rw [hcomul]
      exact add_mem
        (Ideal.mem_sup_left (Ideal.tmul_mem_leftTensorIdeal 𝕜 (Frt 𝕜 q) hmem _))
        (Ideal.mem_sup_right (Ideal.tmul_mem_rightTensorIdeal 𝕜 (Frt 𝕜 q) 1 hmem)))
    (fun s hs ↦ by rcases Set.mem_singleton_iff.mp hs with rfl; simp)
    (fun s hs ↦ by
      rcases Set.mem_singleton_iff.mp hs with rfl
      have hmem : l11p q * l22p q - 1 ∈ Ideal.span ({l11p q * l22p q - 1} : Set (Frt 𝕜 q)) :=
        Ideal.mem_span_singleton_self _
      have hant : HopfAlgebra.antipode 𝕜 (l11p q * l22p q - 1) =
          -(l11m q * l22m q) * (l11p q * l22p q - 1) := by
        rw [map_sub, HopfAlgebra.antipode_mul_antidistrib, antipode_l11p, antipode_l22p,
          HopfAlgebra.antipode_one, mul_sub, neg_mul, mul_one, l11m_mul_l22m_mul_l11p_mul_l22p,
          ← l11m_mul_l22m]
        abel
      rw [hant]
      exact Ideal.mul_mem_left _ _ hmem)

/-- The underlying ideal of `frtQuotHopfIdeal q` is `Ideal.span {l11p q * l22p q - 1}`. -/
@[simp] theorem frtQuotHopfIdeal_toIdeal (q : 𝕜) :
    (frtQuotHopfIdeal q).toIdeal = Ideal.span {l11p q * l22p q - 1} :=
  TauCeti.HopfIdeal.ofSpan_toIdeal (hS := _) ..

/-- `Ideal.span {l11p q * l22p q - 1}` is a Mathlib Hopf ideal of `Frt 𝕜 q`. -/
instance instIsHopfIdealFrtQuotIdeal (q : 𝕜) :
    (Ideal.span {l11p q * l22p q - 1}).IsHopfIdeal 𝕜 :=
  frtQuotHopfIdeal_toIdeal q ▸ TauCeti.HopfIdeal.instIsHopfIdeal (frtQuotHopfIdeal q)

/-- Quotient Hopf algebra structure on `FrtQuot 𝕜 q`. -/
noncomputable instance instHopfAlgebraFrtQuot (q : 𝕜) :
    HopfAlgebra 𝕜 (FrtQuot 𝕜 q) :=
  inferInstance

/-- Canonical quotient `𝕜`-algebra homomorphism `Frt 𝕜 q →ₐ[𝕜] FrtQuot 𝕜 q`. -/
@[expose] def frtQuotMk (q : 𝕜) : Frt 𝕜 q →ₐ[𝕜] FrtQuot 𝕜 q :=
  Ideal.Quotient.mkₐ 𝕜 (Ideal.span {l11p q * l22p q - 1})

/-- `frtQuotMk q` bundled as a bialgebra homomorphism. -/
@[expose] noncomputable def frtQuotMkBialgHom (q : 𝕜) : Frt 𝕜 q →ₐc[𝕜] FrtQuot 𝕜 q :=
  Bialgebra.Quotient.mkBialgHom (Ideal.span {l11p q * l22p q - 1})

/-- Evaluating `frtQuotMkBialgHom q` agrees with `frtQuotMk q`. -/
@[simp] theorem frtQuotMkBialgHom_apply (q : 𝕜) (x : Frt 𝕜 q) :
    frtQuotMkBialgHom q x = frtQuotMk q x := rfl

/-- `frtQuotMk q` intertwines the comultiplication of `Frt 𝕜 q` and `FrtQuot 𝕜 q`. -/
@[simp] theorem frtQuotMk_comul (q : 𝕜) (x : Frt 𝕜 q) :
    Coalgebra.comul (R := 𝕜) (frtQuotMk q x) =
      TensorProduct.map (frtQuotMk q).toLinearMap (frtQuotMk q).toLinearMap
        (Coalgebra.comul (R := 𝕜) x) :=
  Bialgebra.Quotient.comul_mk (Ideal.span {l11p q * l22p q - 1}) x

/-- `frtQuotMk q` preserves the counit. -/
@[simp] theorem frtQuotMk_counit (q : 𝕜) (x : Frt 𝕜 q) :
    Coalgebra.counit (R := 𝕜) (frtQuotMk q x) = Coalgebra.counit (R := 𝕜) x :=
  Bialgebra.Quotient.counit_mk (Ideal.span {l11p q * l22p q - 1}) x

/-- `frtQuotMk q` intertwines the antipode. -/
@[simp] theorem frtQuotMk_antipode (q : 𝕜) (x : Frt 𝕜 q) :
    HopfAlgebra.antipode 𝕜 (frtQuotMk q x) = frtQuotMk q (HopfAlgebra.antipode 𝕜 x) :=
  HopfAlgebra.Quotient.antipode_mk (Ideal.span {l11p q * l22p q - 1}) x

/-- In `FrtQuot 𝕜 q`, `l11p * l22p = 1`. -/
theorem frtQuotMk_l11p_mul_l22p (q : 𝕜) :
    frtQuotMk q (l11p q) * frtQuotMk q (l22p q) = 1 := by
  have hz : frtQuotMk q (l11p q * l22p q - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rwa [map_sub, map_mul, map_one, sub_eq_zero] at hz

/-- Universal property of `FrtQuot 𝕜 q`. -/
@[expose] def frtQuotLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (φ : Frt 𝕜 q →ₐ[𝕜] B)
    (hφ : φ (l11p q) * φ (l22p q) = 1) : FrtQuot 𝕜 q →ₐ[𝕜] B :=
  Ideal.Quotient.liftₐ (Ideal.span {l11p q * l22p q - 1}) φ fun a ha ↦ by
    induction ha using Submodule.span_induction with
    | mem s hs => rcases hs with rfl; rw [map_sub, map_mul, map_one, hφ, sub_self]
    | zero => exact map_zero φ
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

/-- Evaluating `frtQuotLift` on `frtQuotMk q x` recovers `φ x`. -/
@[simp] theorem frtQuotLift_frtQuotMk {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜)
    (φ : Frt 𝕜 q →ₐ[𝕜] B) (hφ : φ (l11p q) * φ (l22p q) = 1) (x : Frt 𝕜 q) :
    frtQuotLift q φ hφ (frtQuotMk q x) = φ x := rfl

/-- Canonical `𝕜`-algebra homomorphism `FrtQuot 𝕜 q →ₐ[𝕜] UqGl2Quot 𝕜 q`, valid for every
`q : 𝕜`. -/
@[expose] def frtQuotToUqGl2Quot (q : 𝕜) : FrtQuot 𝕜 q →ₐ[𝕜] UqGl2Quot 𝕜 q :=
  frtQuotLift q ((quotMk q).comp (frtToUqGl2 q)) (by simp [quotMk_k₁_mul_k₂])

/-- Action of `frtQuotToUqGl2Quot q` on a quotient class `frtQuotMk q x`. -/
@[simp] theorem frtQuotToUqGl2Quot_mk (q : 𝕜) (x : Frt 𝕜 q) :
    frtQuotToUqGl2Quot q (frtQuotMk q x) = quotMk q (frtToUqGl2 q x) := rfl

/-- `frtQuotToUqGl2Quot q` bundled as a bialgebra (hence Hopf algebra) homomorphism. -/
@[expose] noncomputable def frtQuotToUqGl2QuotBialgHom (q : 𝕜) :
    FrtQuot 𝕜 q →ₐc[𝕜] UqGl2Quot 𝕜 q :=
  BialgHom.ofAlgHom (frtQuotToUqGl2Quot q)
    (Ideal.Quotient.algHom_ext 𝕜 (by
      have hcL := BialgHom.counitAlgHom_comp ((quotMkBialgHom q).comp (frtToUqGl2BialgHom q))
      have hcR := BialgHom.counitAlgHom_comp (frtQuotMkBialgHom q)
      exact hcL.trans hcR.symm))
    (Ideal.Quotient.algHom_ext 𝕜 (by
      have hc := BialgHom.map_comp_comulAlgHom ((quotMkBialgHom q).comp (frtToUqGl2BialgHom q))
      apply AlgHom.ext; intro x
      have hx := AlgHom.congr_fun hc x
      change Algebra.TensorProduct.map (frtQuotToUqGl2Quot q) (frtQuotToUqGl2Quot q)
          (Coalgebra.comul (R := 𝕜) (frtQuotMk q x)) =
        Coalgebra.comul (R := 𝕜) (frtQuotToUqGl2Quot q (frtQuotMk q x))
      rw [frtQuotToUqGl2Quot_mk, frtQuotMk_comul]
      have hmap : (Algebra.TensorProduct.map (frtQuotToUqGl2Quot q) (frtQuotToUqGl2Quot q)).comp
          (Algebra.TensorProduct.map (frtQuotMk q) (frtQuotMk q)) =
          Algebra.TensorProduct.map ((quotMk q).comp (frtToUqGl2 q))
            ((quotMk q).comp (frtToUqGl2 q)) := by
        ext <;> rfl
      exact (AlgHom.congr_fun hmap (Coalgebra.comul x)).trans hx))

/-- Evaluating `frtQuotToUqGl2QuotBialgHom q` agrees with `frtQuotToUqGl2Quot q`. -/
@[simp] theorem frtQuotToUqGl2QuotBialgHom_apply (q : 𝕜) (z : FrtQuot 𝕜 q) :
    frtQuotToUqGl2QuotBialgHom q z = frtQuotToUqGl2Quot q z := rfl

/-- Inverse `𝕜`-algebra homomorphism `UqGl2Quot 𝕜 q →ₐ[𝕜] FrtQuot 𝕜 q` when `q ≠ 0` and
`q - q⁻¹ ≠ 0`. -/
@[expose] def uqGl2QuotToFrtQuot {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    UqGl2Quot 𝕜 q →ₐ[𝕜] FrtQuot 𝕜 q :=
  quotLift q ((frtQuotMk q).comp (uqGl2ToFrt q hq hqd)) (by simp [frtQuotMk_l11p_mul_l22p])

/-- Action of `uqGl2QuotToFrtQuot` on a quotient class `quotMk q y`. -/
@[simp] theorem uqGl2QuotToFrtQuot_mk {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (y : UqGl2 𝕜 q) :
    uqGl2QuotToFrtQuot hq hqd (quotMk q y) = frtQuotMk q (uqGl2ToFrt q hq hqd y) := rfl

/-- Algebra isomorphism `FrtQuot 𝕜 q ≃ₐ[𝕜] UqGl2Quot 𝕜 q` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
@[expose] def frtQuotEquivUqGl2Quot {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    FrtQuot 𝕜 q ≃ₐ[𝕜] UqGl2Quot 𝕜 q :=
  AlgEquiv.ofAlgHom (frtQuotToUqGl2Quot q) (uqGl2QuotToFrtQuot hq hqd)
    (Ideal.Quotient.algHom_ext 𝕜 (AlgHom.ext fun y ↦ by
      change quotMk q (frtToUqGl2 q (uqGl2ToFrt q hq hqd y)) = quotMk q y
      rw [← frtEquivUqGl2_apply q hq hqd, ← frtEquivUqGl2_symm_apply q hq hqd,
        AlgEquiv.apply_symm_apply]))
    (Ideal.Quotient.algHom_ext 𝕜 (AlgHom.ext fun x ↦ by
      change frtQuotMk q (uqGl2ToFrt q hq hqd (frtToUqGl2 q x)) = frtQuotMk q x
      rw [← frtEquivUqGl2_symm_apply q hq hqd, ← frtEquivUqGl2_apply q hq hqd,
        AlgEquiv.symm_apply_apply]))

/-- Forward evaluation of `frtQuotEquivUqGl2Quot` agrees with `frtQuotToUqGl2Quot q`. -/
@[simp] theorem frtQuotEquivUqGl2Quot_apply {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (z : FrtQuot 𝕜 q) :
    frtQuotEquivUqGl2Quot hq hqd z = frtQuotToUqGl2Quot q z := rfl

/-- Inverse evaluation of `frtQuotEquivUqGl2Quot` agrees with `uqGl2QuotToFrtQuot`. -/
@[simp] theorem frtQuotEquivUqGl2Quot_symm_apply {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (w : UqGl2Quot 𝕜 q) :
    (frtQuotEquivUqGl2Quot hq hqd).symm w = uqGl2QuotToFrtQuot hq hqd w := rfl

/-- Hopf (bialgebra) isomorphism `FrtQuot 𝕜 q ≃ₐc[𝕜] UqGl2Quot 𝕜 q` when `q ≠ 0` and
`q - q⁻¹ ≠ 0`. -/
@[expose] noncomputable def frtQuotBialgEquivUqGl2Quot {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    FrtQuot 𝕜 q ≃ₐc[𝕜] UqGl2Quot 𝕜 q :=
  BialgEquiv.ofBijective (frtQuotToUqGl2QuotBialgHom q) (frtQuotEquivUqGl2Quot hq hqd).bijective

/-- Forward evaluation of `frtQuotBialgEquivUqGl2Quot` agrees with `frtQuotToUqGl2Quot q`. -/
@[simp] theorem frtQuotBialgEquivUqGl2Quot_apply {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (z : FrtQuot 𝕜 q) :
    frtQuotBialgEquivUqGl2Quot hq hqd z = frtQuotToUqGl2Quot q z := rfl

/-- Inverse evaluation of `frtQuotBialgEquivUqGl2Quot` agrees with `uqGl2QuotToFrtQuot`. -/
@[simp] theorem frtQuotBialgEquivUqGl2Quot_symm_apply {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (w : UqGl2Quot 𝕜 q) :
    (frtQuotBialgEquivUqGl2Quot hq hqd).symm w = uqGl2QuotToFrtQuot hq hqd w := by
  apply (frtQuotEquivUqGl2Quot hq hqd).injective
  have hL : frtQuotEquivUqGl2Quot hq hqd ((frtQuotBialgEquivUqGl2Quot hq hqd).symm w) = w :=
    (frtQuotBialgEquivUqGl2Quot hq hqd).apply_symm_apply w
  have hR : frtQuotEquivUqGl2Quot hq hqd (uqGl2QuotToFrtQuot hq hqd w) = w :=
    (frtQuotEquivUqGl2Quot hq hqd).apply_symm_apply w
  exact hL.trans hR.symm

/-- `FrtQuot 𝕜 q` is nontrivial for every field `𝕜` and parameter `q : 𝕜`. -/
instance instNontrivialFrtQuot (q : 𝕜) : Nontrivial (FrtQuot 𝕜 q) :=
  (frtQuotLift q (frtCounit q) (by simp)).toRingHom.domain_nontrivial

end FrtQuotientAPI

end UqGl2

end QuantumGroup
