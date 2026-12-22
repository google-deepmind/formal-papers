/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqGl2.Basic
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
public import TauCeti.QuantumGroups.UqSl2.Hopf

import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Tactic
import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Hopf Algebra Structure on $U_q(\mathfrak{gl}_2)$ and $U_q(\mathfrak{sl}_2)$ Embedding

This module equips `UqGl2 𝕜 q` over an arbitrary field `𝕜` and parameter `q : 𝕜` with its
standard Hopf algebra structure `(\Delta, \varepsilon, S)`, computes the square and inverse of the
antipode (`S^2(x) = (K_1^{-1} K_2) x (K_1 K_2^{-1})`), proves that the central ideal
`\langle K_1 K_2 - 1 \rangle` is a Hopf ideal so `UqGl2Quot 𝕜 q` inherits a quotient Hopf algebra
structure, and constructs the Hopf algebra embeddings of `TauCeti.UqSl2 q` into `UqGl2 ℂ q` and
`UqGl2Quot ℂ q`, establishing unconditional injectivity for all `q : ℂ` via the crossed-product
extension `CrossedExtension q`.

## Main declarations

* `QuantumGroup.UqGl2.comul`, `QuantumGroup.UqGl2.counit`, `QuantumGroup.UqGl2.instBialgebra`,
  `QuantumGroup.UqGl2.antipodeOp`,
  `QuantumGroup.UqGl2.instHopfAlgebra`: comultiplication, counit, opposite-valued antipode, and
  bialgebra and
  Hopf algebra instances on `UqGl2 𝕜 q`.
* `QuantumGroup.UqGl2.comul_e`, `QuantumGroup.UqGl2.comul_f`, `QuantumGroup.UqGl2.comul_k₁`,
  `QuantumGroup.UqGl2.comul_k₁Inv`, `QuantumGroup.UqGl2.comul_k₂`,
  `QuantumGroup.UqGl2.comul_k₂Inv`, `QuantumGroup.UqGl2.counit_e`,
  `QuantumGroup.UqGl2.counit_f`, `QuantumGroup.UqGl2.counit_k₁`,
  `QuantumGroup.UqGl2.counit_k₁Inv`, `QuantumGroup.UqGl2.counit_k₂`,
  `QuantumGroup.UqGl2.counit_k₂Inv`, `QuantumGroup.UqGl2.antipode_e`,
  `QuantumGroup.UqGl2.antipode_f`, `QuantumGroup.UqGl2.antipode_k₁`,
  `QuantumGroup.UqGl2.antipode_k₁Inv`, `QuantumGroup.UqGl2.antipode_k₂`,
  `QuantumGroup.UqGl2.antipode_k₂Inv`, `QuantumGroup.UqGl2.comul_apply`,
  `QuantumGroup.UqGl2.counit_apply`, `QuantumGroup.UqGl2.antipodeOp_apply`:
  generator evaluation lemmas and native coalgebra/Hopf operation bridges.
* `QuantumGroup.UqGl2.antipode_antipode`, `QuantumGroup.UqGl2.antipode_bijective`,
  `QuantumGroup.UqGl2.antipodeEquiv`,
  `QuantumGroup.UqGl2.antipodeEquiv_symm_apply`: inner-automorphism formula for `S^2`,
  bijectivity of `S`,
  and explicit inverse antipode `S^{-1}(x) = (K_1 K_2^{-1}) S(x) (K_1^{-1} K_2)`.
* `QuantumGroup.UqGl2.quotHopfIdeal`, `QuantumGroup.UqGl2.quotHopfIdeal_toIdeal`,
  `QuantumGroup.UqGl2.instIsHopfIdealQuotIdeal`,
  `QuantumGroup.UqGl2.instHopfAlgebraQuot`, `QuantumGroup.UqGl2.quotMk_comul`,
  `QuantumGroup.UqGl2.quotMk_counit`,
  `QuantumGroup.UqGl2.quotMk_antipode`, `QuantumGroup.UqGl2.quotMkBialgHom`: Hopf ideal `\langle
  K_1 K_2 - 1 \rangle` and
  quotient Hopf algebra structure on `UqGl2Quot 𝕜 q`.
* `QuantumGroup.UqGl2.tauCetiToUqGl2`, `QuantumGroup.UqGl2.tauCetiToUqGl2Quot`,
  `QuantumGroup.UqGl2.comul_tauCetiToUqGl2`,
  `QuantumGroup.UqGl2.counit_tauCetiToUqGl2`, `QuantumGroup.UqGl2.antipode_tauCetiToUqGl2`,
  `QuantumGroup.UqGl2.tauCetiToUqGl2BialgHom`, `QuantumGroup.UqGl2.comul_tauCetiToUqGl2Quot`,
  `QuantumGroup.UqGl2.counit_tauCetiToUqGl2Quot`,
  `QuantumGroup.UqGl2.antipode_tauCetiToUqGl2Quot`,
  `QuantumGroup.UqGl2.tauCetiToUqGl2QuotBialgHom`: Hopf embeddings of `TauCeti.UqSl2 q` into
  `UqGl2 ℂ q` and
  `UqGl2Quot ℂ q`.
* `QuantumGroup.UqGl2.crossedTwist`, `QuantumGroup.UqGl2.CrossedExtension`,
  `QuantumGroup.UqGl2.quotToCrossedExtension`,
  `QuantumGroup.UqGl2.crossedExtensionToQuot`, `QuantumGroup.UqGl2.quotEquivCrossedExtension`,
  `QuantumGroup.UqGl2.tauCetiToUqGl2Quot_injective`,
  `QuantumGroup.UqGl2.tauCetiToUqGl2_injective`,
  `QuantumGroup.UqGl2.quot_existsUnique_decomp`: crossed-product extension isomorphism
  `U'_q(\mathfrak{sl}_2) \simeq U_q(\mathfrak{sl}_2) \oplus U_q(\mathfrak{sl}_2)\xi`,
  unconditional injectivity of `tauCetiToUqGl2Quot` and `tauCetiToUqGl2` for all `q : ℂ`, and
  unique direct-sum decomposition.

## References

* Pascal Baseilhac, *Freidel-Maillet type presentations of $U_q(sl_2)$*, arXiv:2106.11715 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace QuantumGroup

namespace UqGl2

section HopfStructure

variable {𝕜 : Type*} [Field 𝕜] (q : 𝕜)

private lemma k₁_mul_k₂Inv_mul_f_aux :
    (k₁ q * k₂Inv q) * f q = q⁻¹ ^ 2 • (f q * (k₁ q * k₂Inv q)) := by
  rw [mul_assoc, k₂Inv_mul_f, mul_smul_comm, ← mul_assoc, k₁_mul_f, smul_mul_assoc, smul_smul,
    sq, mul_assoc]

private lemma e_mul_k₁Inv_mul_k₂_aux :
    e q * (k₁Inv q * k₂ q) = q ^ 2 • ((k₁Inv q * k₂ q) * e q) := by
  rw [← mul_assoc, e_mul_k₁Inv, smul_mul_assoc, mul_assoc, e_mul_k₂, mul_smul_comm, smul_smul,
    sq, mul_assoc]

private lemma k₁Inv_mul_k₂_mul_e_aux :
    (k₁Inv q * k₂ q) * e q = q⁻¹ ^ 2 • (e q * (k₁Inv q * k₂ q)) := by
  rw [mul_assoc, k₂_mul_e, mul_smul_comm, ← mul_assoc, k₁Inv_mul_e, smul_mul_assoc, smul_smul,
    sq, mul_assoc]

private lemma f_mul_k₁_mul_k₂Inv_aux :
    f q * (k₁ q * k₂Inv q) = q ^ 2 • ((k₁ q * k₂Inv q) * f q) := by
  rw [← mul_assoc, f_mul_k₁, smul_mul_assoc, mul_assoc, f_mul_k₂Inv, mul_smul_comm, smul_smul,
    sq, mul_assoc]

private lemma k₁_mul_k₂Inv_mul_k₁Inv_mul_k₂ :
    (k₁ q * k₂Inv q) * (k₁Inv q * k₂ q) = 1 := by
  rw [mul_assoc (k₁ q), ← mul_assoc (k₂Inv q), ← k₁Inv_mul_k₂Inv, mul_assoc (k₁Inv q)]
  simp

private lemma k₁Inv_mul_k₂_mul_k₁_mul_k₂Inv :
    (k₁Inv q * k₂ q) * (k₁ q * k₂Inv q) = 1 := by
  rw [mul_assoc (k₁Inv q), ← mul_assoc (k₂ q), ← k₁_mul_k₂, mul_assoc (k₁ q)]
  simp

/-- The comultiplication `𝕜`-algebra homomorphism on `UqGl2 𝕜 q`, sending `E` to
`E ⊗ 1 + K₁ K₂⁻¹ ⊗ E`, `F` to `F ⊗ K₁⁻¹ K₂ + 1 ⊗ F`, and `Kᵢ^{\pm 1}` to `Kᵢ^{\pm 1} ⊗ Kᵢ^{\pm
1}`.
-/
noncomputable def comul : UqGl2 𝕜 q →ₐ[𝕜] UqGl2 𝕜 q ⊗[𝕜] UqGl2 𝕜 q :=
  lift q
    (e q ⊗ₜ[𝕜] 1 + (k₁ q * k₂Inv q) ⊗ₜ[𝕜] e q)
    (f q ⊗ₜ[𝕜] (k₁Inv q * k₂ q) + 1 ⊗ₜ[𝕜] f q)
    (k₁ q ⊗ₜ[𝕜] k₁ q)
    (k₁Inv q ⊗ₜ[𝕜] k₁Inv q)
    (k₂ q ⊗ₜ[𝕜] k₂ q)
    (k₂Inv q ⊗ₜ[𝕜] k₂Inv q)
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, k₁_mul_k₂])
    (by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        k₁_mul_e, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add]
      rw [k₁_mul_k₂Inv, ← mul_assoc, k₁_mul_k₂Inv])
    (by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        k₁_mul_f, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add]
      rw [k₁_mul_k₁Inv_mul, mul_assoc (k₁Inv q), ← k₁_mul_k₂, k₁Inv_mul_k₁_mul])
    (by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        k₂_mul_e, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add]
      rw [← mul_assoc (k₂ q), ← k₁_mul_k₂, mul_assoc (k₁ q), k₂_mul_k₂Inv, mul_one,
        mul_assoc (k₁ q), k₂Inv_mul_k₂, mul_one])
    (by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        k₂_mul_f, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add]
      rw [← mul_assoc (k₂ q), k₂_mul_k₁Inv, mul_assoc])
    (by
      rcases eq_or_ne q 0 with rfl | hq
      · simp [e_zero, f_zero]
      · simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [k₁_mul_k₂Inv_mul_f_aux, e_mul_k₁Inv_mul_k₂_aux]
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero 2 hq), one_smul]
        calc
          _ = (e q * f q - f q * e q) ⊗ₜ[𝕜] (k₁Inv q * k₂ q) +
                (k₁ q * k₂Inv q) ⊗ₜ[𝕜] (e q * f q - f q * e q) := by
            simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
            abel
          _ = _ := by
            rw [e_mul_f_sub_f_mul_e]
            simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.sub_tmul,
              TensorProduct.tmul_sub, ← smul_add]
            congr 1
            abel)

private theorem comul_eAux : comul q (e q) = e q ⊗ₜ[𝕜] 1 + (k₁ q * k₂Inv q) ⊗ₜ[𝕜] e q :=
  lift_e ..

private theorem comul_fAux : comul q (f q) = f q ⊗ₜ[𝕜] (k₁Inv q * k₂ q) + 1 ⊗ₜ[𝕜] f q :=
  lift_f ..

private theorem comul_k₁Aux : comul q (k₁ q) = k₁ q ⊗ₜ[𝕜] k₁ q := lift_k₁ ..

private theorem comul_k₁InvAux : comul q (k₁Inv q) = k₁Inv q ⊗ₜ[𝕜] k₁Inv q := lift_k₁Inv ..

private theorem comul_k₂Aux : comul q (k₂ q) = k₂ q ⊗ₜ[𝕜] k₂ q := lift_k₂ ..

private theorem comul_k₂InvAux : comul q (k₂Inv q) = k₂Inv q ⊗ₜ[𝕜] k₂Inv q := lift_k₂Inv ..

/-- The counit `𝕜`-algebra homomorphism on `UqGl2 𝕜 q`, sending `E, F ↦ 0` and
`K₁, K₁⁻¹, K₂, K₂⁻¹ ↦ 1`. -/
def counit : UqGl2 𝕜 q →ₐ[𝕜] 𝕜 :=
  lift q 0 0 1 1 1 1
    (by simp) (by simp) (by simp) (by simp) rfl
    (by simp) (by simp) (by simp) (by simp) (by simp)

private theorem counit_eAux : counit q (e q) = 0 := lift_e ..

private theorem counit_fAux : counit q (f q) = 0 := lift_f ..

private theorem counit_k₁Aux : counit q (k₁ q) = 1 := lift_k₁ ..

private theorem counit_k₁InvAux : counit q (k₁Inv q) = 1 := lift_k₁Inv ..

private theorem counit_k₂Aux : counit q (k₂ q) = 1 := lift_k₂ ..

private theorem counit_k₂InvAux : counit q (k₂Inv q) = 1 := lift_k₂Inv ..

/-- The bialgebra structure on `UqGl2 𝕜 q` induced by `comul` and `counit`. -/
noncomputable instance instBialgebra : Bialgebra 𝕜 (UqGl2 𝕜 q) :=
  Bialgebra.ofAlgHom (comul q) (counit q)
    (by
      apply hom_ext <;>
        simp [comul_eAux, comul_fAux, comul_k₁Aux, comul_k₁InvAux, comul_k₂Aux, comul_k₂InvAux,
          TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc,
          Algebra.TensorProduct.one_def])
    (by
      apply hom_ext <;>
        simp [comul_eAux, comul_fAux, comul_k₁Aux, comul_k₂Aux, counit_eAux, counit_fAux,
          counit_k₁Aux, counit_k₂Aux, counit_k₂InvAux])
    (by
      apply hom_ext <;>
        simp [comul_eAux, comul_fAux, comul_k₁Aux, comul_k₂Aux, counit_eAux, counit_fAux,
          counit_k₁Aux, counit_k₁InvAux, counit_k₂Aux])

/-- The opposite-valued antipode `𝕜`-algebra homomorphism on `UqGl2 𝕜 q`, sending
`E ↦ -K₁⁻¹ K₂ E`, `F ↦ -F K₁ K₂⁻¹`, and `Kᵢ^{\pm 1} ↦ Kᵢ^{\mp 1}`. -/
def antipodeOp : UqGl2 𝕜 q →ₐ[𝕜] (UqGl2 𝕜 q)ᵐᵒᵖ :=
  lift q
    (MulOpposite.op (-(k₁Inv q * k₂ q * e q)))
    (MulOpposite.op (-(f q * k₁ q * k₂Inv q)))
    (MulOpposite.op (k₁Inv q))
    (MulOpposite.op (k₁ q))
    (MulOpposite.op (k₂Inv q))
    (MulOpposite.op (k₂ q))
    (by apply MulOpposite.unop_injective; simp)
    (by apply MulOpposite.unop_injective; simp)
    (by apply MulOpposite.unop_injective; simp)
    (by apply MulOpposite.unop_injective; simp)
    (by apply MulOpposite.unop_injective; simp [k₁Inv_mul_k₂Inv])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul,
        neg_mul, mul_neg, mul_assoc]
      rw [e_mul_k₁Inv, mul_smul_comm, ← mul_assoc (k₂ q), k₂_mul_k₁Inv, mul_assoc (k₁Inv q),
        mul_smul_comm, smul_neg])
    (by
      apply MulOpposite.unop_injective
      rcases eq_or_ne q 0 with rfl | hq
      · simp [f_zero]
      · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul,
          neg_mul, mul_neg]
        rw [mul_assoc (f q * k₁ q), ← k₁Inv_mul_k₂Inv, ← mul_assoc (f q * k₁ q), mul_assoc (f q),
          k₁_mul_k₁Inv, mul_one, ← mul_assoc (k₁Inv q) (f q * k₁ q), ← mul_assoc (k₁Inv q) (f q),
          k₁Inv_mul_f, smul_mul_assoc, smul_mul_assoc, mul_assoc (f q) (k₁Inv q),
          k₁Inv_mul_k₁, mul_one, smul_neg, smul_smul, inv_mul_cancel₀ hq, one_smul])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul,
        neg_mul, mul_neg, mul_assoc]
      rw [e_mul_k₂Inv, mul_smul_comm, k₂_mul_k₂Inv_mul, ← mul_assoc (k₂Inv q), ← k₁Inv_mul_k₂Inv,
        mul_assoc (k₁Inv q), k₂Inv_mul_k₂_mul, mul_smul_comm, smul_neg])
    (by
      apply MulOpposite.unop_injective
      rcases eq_or_ne q 0 with rfl | hq
      · simp [f_zero]
      · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul,
          neg_mul, mul_neg]
        rw [← mul_assoc (k₂Inv q) (f q * k₁ q), ← mul_assoc (k₂Inv q) (f q), k₂Inv_mul_f,
          smul_mul_assoc, smul_mul_assoc, mul_assoc (f q) (k₂Inv q) (k₁ q), k₂Inv_mul_k₁,
          ← mul_assoc (f q), mul_assoc (f q) (k₁ q) (k₂Inv q), smul_neg, smul_smul,
          mul_inv_cancel₀ hq, one_smul])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op,
        MulOpposite.unop_smul, neg_mul_neg]
      rcases eq_or_ne q 0 with rfl | hq
      · simp [e_zero, f_zero]
      · have h1 : (f q * k₁ q * k₂Inv q) * (k₁Inv q * k₂ q * e q) = f q * e q := by
          rw [mul_assoc (f q) (k₁ q), mul_assoc (f q), ← mul_assoc (k₁ q * k₂Inv q),
            k₁_mul_k₂Inv_mul_k₁Inv_mul_k₂, one_mul]
        have h2 : (k₁Inv q * k₂ q * e q) * (f q * k₁ q * k₂Inv q) = e q * f q := by
          rw [mul_assoc (f q), mul_assoc (k₁Inv q * k₂ q) (e q), f_mul_k₁_mul_k₂Inv_aux]
          simp only [mul_smul_comm]
          rw [← mul_assoc (k₁Inv q * k₂ q) (e q), k₁Inv_mul_k₂_mul_e_aux, smul_mul_assoc,
            smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hq), one_smul, mul_assoc (e q),
            ← mul_assoc (k₁Inv q * k₂ q), k₁Inv_mul_k₂_mul_k₁_mul_k₂Inv, one_mul]
        rw [h1, h2, ← neg_sub, e_mul_f_sub_f_mul_e, ← smul_neg, neg_sub, k₂_mul_k₁Inv,
          k₂Inv_mul_k₁])

private theorem antipodeOp_eAux :
    antipodeOp q (e q) = MulOpposite.op (-(k₁Inv q * k₂ q * e q)) := lift_e ..

private theorem antipodeOp_fAux :
    antipodeOp q (f q) = MulOpposite.op (-(f q * k₁ q * k₂Inv q)) := lift_f ..

private theorem antipodeOp_k₁Aux : antipodeOp q (k₁ q) = MulOpposite.op (k₁Inv q) := lift_k₁ ..

private theorem antipodeOp_k₁InvAux :
    antipodeOp q (k₁Inv q) = MulOpposite.op (k₁ q) := lift_k₁Inv ..

private theorem antipodeOp_k₂Aux : antipodeOp q (k₂ q) = MulOpposite.op (k₂Inv q) := lift_k₂ ..

private theorem antipodeOp_k₂InvAux :
    antipodeOp q (k₂Inv q) = MulOpposite.op (k₂ q) := lift_k₂Inv ..

/-- The Hopf algebra structure on `UqGl2 𝕜 q`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra 𝕜 (UqGl2 𝕜 q) :=
  HopfAlgebra.ofAntipodeOfAdjoin (antipodeOp q) (adjoin_range_generator q)
    (by
      rintro _ ⟨g, rfl⟩
      cases g
      · suffices -(k₁Inv q * k₂ q * e q) * 1 + (k₂ q * k₁Inv q) * e q = 0 by
          simpa [Coalgebra.comul, Coalgebra.counit, comul_eAux, counit_eAux, antipodeOp_eAux,
            antipodeOp_k₁Aux, antipodeOp_k₂InvAux, mul_assoc] using this
        rw [mul_one, k₂_mul_k₁Inv, neg_add_cancel]
      · suffices -(f q * (k₁ q * k₂Inv q)) * (k₁Inv q * k₂ q) + 1 * f q = 0 by
          simpa [Coalgebra.comul, Coalgebra.counit, comul_fAux, counit_fAux, antipodeOp_fAux,
            mul_assoc] using this
        rw [neg_mul, mul_assoc (f q), k₁_mul_k₂Inv_mul_k₁Inv_mul_k₂, mul_one, one_mul,
          neg_add_cancel]
      all_goals
        simp [Coalgebra.comul, Coalgebra.counit, comul_k₁Aux, comul_k₁InvAux, comul_k₂Aux,
          comul_k₂InvAux, counit_k₁Aux, counit_k₁InvAux, counit_k₂Aux, counit_k₂InvAux,
          antipodeOp_k₁Aux, antipodeOp_k₁InvAux, antipodeOp_k₂Aux, antipodeOp_k₂InvAux])
    (by
      rintro _ ⟨g, rfl⟩
      cases g
      · suffices e q * 1 + -(k₁ q * k₂Inv q * k₁Inv q * k₂ q * e q) = 0 by
          simpa [Coalgebra.comul, Coalgebra.counit, comul_eAux, counit_eAux, antipodeOp_eAux,
            mul_assoc] using this
        rw [mul_one, mul_assoc (k₁ q * k₂Inv q), k₁_mul_k₂Inv_mul_k₁Inv_mul_k₂, one_mul,
          add_neg_cancel]
      · simp [Coalgebra.comul, Coalgebra.counit, comul_fAux, counit_fAux, antipodeOp_fAux,
          antipodeOp_k₁InvAux, antipodeOp_k₂Aux, k₂Inv_mul_k₁, mul_assoc]
      all_goals
        simp [Coalgebra.comul, Coalgebra.counit, comul_k₁Aux, comul_k₁InvAux, comul_k₂Aux,
          comul_k₂InvAux, counit_k₁Aux, counit_k₁InvAux, counit_k₂Aux, counit_k₂InvAux,
          antipodeOp_k₁Aux, antipodeOp_k₁InvAux, antipodeOp_k₂Aux, antipodeOp_k₂InvAux])

/-- The coproduct of the raising generator `E`. -/
@[simp] theorem comul_e :
    Coalgebra.comul (R := 𝕜) (e q) = e q ⊗ₜ[𝕜] 1 + (k₁ q * k₂Inv q) ⊗ₜ[𝕜] e q :=
  comul_eAux q

/-- The coproduct of the lowering generator `F`. -/
@[simp] theorem comul_f :
    Coalgebra.comul (R := 𝕜) (f q) = f q ⊗ₜ[𝕜] (k₁Inv q * k₂ q) + 1 ⊗ₜ[𝕜] f q :=
  comul_fAux q

/-- The first Cartan generator `K₁` is group-like. -/
@[simp] theorem comul_k₁ : Coalgebra.comul (R := 𝕜) (k₁ q) = k₁ q ⊗ₜ[𝕜] k₁ q :=
  comul_k₁Aux q

/-- The inverse first Cartan generator `K₁⁻¹` is group-like. -/
@[simp] theorem comul_k₁Inv : Coalgebra.comul (R := 𝕜) (k₁Inv q) = k₁Inv q ⊗ₜ[𝕜] k₁Inv q :=
  comul_k₁InvAux q

/-- The second Cartan generator `K₂` is group-like. -/
@[simp] theorem comul_k₂ : Coalgebra.comul (R := 𝕜) (k₂ q) = k₂ q ⊗ₜ[𝕜] k₂ q :=
  comul_k₂Aux q

/-- The inverse second Cartan generator `K₂⁻¹` is group-like. -/
@[simp] theorem comul_k₂Inv : Coalgebra.comul (R := 𝕜) (k₂Inv q) = k₂Inv q ⊗ₜ[𝕜] k₂Inv q :=
  comul_k₂InvAux q

/-- The raising generator `E` has counit zero. -/
@[simp] theorem counit_e : Coalgebra.counit (R := 𝕜) (e q) = 0 := counit_eAux q

/-- The lowering generator `F` has counit zero. -/
@[simp] theorem counit_f : Coalgebra.counit (R := 𝕜) (f q) = 0 := counit_fAux q

/-- The first Cartan generator `K₁` has counit one. -/
@[simp] theorem counit_k₁ : Coalgebra.counit (R := 𝕜) (k₁ q) = 1 := counit_k₁Aux q

/-- The inverse first Cartan generator `K₁⁻¹` has counit one. -/
@[simp] theorem counit_k₁Inv : Coalgebra.counit (R := 𝕜) (k₁Inv q) = 1 := counit_k₁InvAux q

/-- The second Cartan generator `K₂` has counit one. -/
@[simp] theorem counit_k₂ : Coalgebra.counit (R := 𝕜) (k₂ q) = 1 := counit_k₂Aux q

/-- The inverse second Cartan generator `K₂⁻¹` has counit one. -/
@[simp] theorem counit_k₂Inv : Coalgebra.counit (R := 𝕜) (k₂Inv q) = 1 := counit_k₂InvAux q

/-- The antipode of the raising generator `E` is `-K₁⁻¹ K₂ E`. -/
@[simp] theorem antipode_e :
    HopfAlgebra.antipode 𝕜 (e q) = -(k₁Inv q * k₂ q * e q) := by
  simp [HopfAlgebra.antipode, antipodeOp_eAux]

/-- The antipode of the lowering generator `F` is `-F K₁ K₂⁻¹`. -/
@[simp] theorem antipode_f :
    HopfAlgebra.antipode 𝕜 (f q) = -(f q * k₁ q * k₂Inv q) := by
  simp [HopfAlgebra.antipode, antipodeOp_fAux]

/-- The antipode sends `K₁` to `K₁⁻¹`. -/
@[simp] theorem antipode_k₁ : HopfAlgebra.antipode 𝕜 (k₁ q) = k₁Inv q := by
  simp [HopfAlgebra.antipode, antipodeOp_k₁Aux]

/-- The antipode sends `K₁⁻¹` to `K₁`. -/
@[simp] theorem antipode_k₁Inv : HopfAlgebra.antipode 𝕜 (k₁Inv q) = k₁ q := by
  simp [HopfAlgebra.antipode, antipodeOp_k₁InvAux]

/-- The antipode sends `K₂` to `K₂⁻¹`. -/
@[simp] theorem antipode_k₂ : HopfAlgebra.antipode 𝕜 (k₂ q) = k₂Inv q := by
  simp [HopfAlgebra.antipode, antipodeOp_k₂Aux]

/-- The antipode sends `K₂⁻¹` to `K₂`. -/
@[simp] theorem antipode_k₂Inv : HopfAlgebra.antipode 𝕜 (k₂Inv q) = k₂ q := by
  simp [HopfAlgebra.antipode, antipodeOp_k₂InvAux]

/-- The constructed coproduct agrees with `Coalgebra.comul`. -/
@[simp] theorem comul_apply (x : UqGl2 𝕜 q) : comul q x = Coalgebra.comul x := (rfl)

/-- The constructed counit agrees with `Coalgebra.counit`. -/
@[simp] theorem counit_apply (x : UqGl2 𝕜 q) : counit q x = Coalgebra.counit x := (rfl)

/-- The opposite-valued antipode agrees with `MulOpposite.op ∘ HopfAlgebra.antipode 𝕜`. -/
@[simp] theorem antipodeOp_apply (x : UqGl2 𝕜 q) :
    antipodeOp q x = MulOpposite.op (HopfAlgebra.antipode 𝕜 x) := (rfl)

private theorem opComm_antipodeOp_comp_antipodeOp :
    (AlgHom.opComm (antipodeOp q)).comp (antipodeOp q) =
      (MulSemiringAction.toAlgEquiv 𝕜 (UqGl2 𝕜 q)
        (ConjAct.toConjAct ((k₁Unit q)⁻¹ * k₂Unit q))).toAlgHom := by
  apply hom_ext
  · simp [ConjAct.units_smul_def, HopfAlgebra.antipode_mul_antidistrib, mul_assoc, k₂Inv_mul_k₁]
  · simp [ConjAct.units_smul_def, HopfAlgebra.antipode_mul_antidistrib, mul_assoc, k₂_mul_k₁Inv,
      k₂Inv_mul_k₁]
  · suffices k₁ q = k₁Inv q * k₂ q * k₁ q * (k₁ q * k₂Inv q) by
      simpa [ConjAct.units_smul_def, mul_assoc, k₂Inv_mul_k₁] using this
    have hcomm : k₁ q * (k₁ q * k₂Inv q) = (k₁ q * k₂Inv q) * k₁ q := by
      conv_lhs => rw [k₁_mul_k₂Inv, ← mul_assoc]
    rw [mul_assoc (k₁Inv q * k₂ q), hcomm, ← mul_assoc, k₁Inv_mul_k₂_mul_k₁_mul_k₂Inv, one_mul]
  · suffices k₂ q = k₁Inv q * (k₂ q * (k₂ q * (k₁ q * k₂Inv q))) by
      simpa [ConjAct.units_smul_def, mul_assoc, k₂Inv_mul_k₁] using this
    rw [← mul_assoc (k₂ q) (k₁ q), ← k₁_mul_k₂, mul_assoc (k₁ q), k₂_mul_k₂Inv, mul_one,
      ← k₁_mul_k₂, k₁Inv_mul_k₁_mul]

/-- The square of the antipode on `UqGl2 𝕜 q` is conjugation by `K₁⁻¹ K₂`:
`S²(x) = (K₁⁻¹ K₂) x (K₁ K₂⁻¹)`. -/
theorem antipode_antipode (x : UqGl2 𝕜 q) :
    HopfAlgebra.antipode 𝕜 (HopfAlgebra.antipode 𝕜 x) =
      (k₁Inv q * k₂ q) * x * (k₁ q * k₂Inv q) := by
  have h := AlgHom.congr_fun (opComm_antipodeOp_comp_antipodeOp q) x
  simpa [ConjAct.units_smul_def, k₂Inv_mul_k₁, mul_assoc] using h

/-- The antipode of `UqGl2 𝕜 q` is bijective. -/
theorem antipode_bijective :
    Function.Bijective (HopfAlgebra.antipode 𝕜 : UqGl2 𝕜 q →ₗ[𝕜] UqGl2 𝕜 q) :=
  TauCeti.HopfAlgebra.antipode_bijective_of_antipode_antipode
    (g := (k₁Unit q)⁻¹ * k₂Unit q) fun x ↦ by
      simpa [k₂Inv_mul_k₁, mul_assoc] using antipode_antipode q x

/-- The antipode of `UqGl2 𝕜 q`, bundled as an algebra isomorphism onto the opposite algebra. -/
noncomputable def antipodeEquiv : UqGl2 𝕜 q ≃ₐ[𝕜] (UqGl2 𝕜 q)ᵐᵒᵖ :=
  AlgEquiv.ofBijective (antipodeOp q)
    ((MulOpposite.opEquiv.bijective).comp (antipode_bijective q))

/-- The algebra homomorphism underlying `antipodeEquiv` is `antipodeOp`. -/
@[simp] theorem antipodeEquiv_toAlgHom : (antipodeEquiv q).toAlgHom = antipodeOp q := (rfl)

/-- The equivalence `antipodeEquiv` acts by the antipode. -/
@[simp] theorem antipodeEquiv_apply (x : UqGl2 𝕜 q) :
    antipodeEquiv q x = MulOpposite.op (HopfAlgebra.antipode 𝕜 x) := (rfl)

/-- The inverse of the antipode on `UqGl2 𝕜 q` is `x ↦ (K₁ K₂⁻¹) S(x) (K₁⁻¹ K₂)`. -/
theorem antipodeEquiv_symm_apply (x : (UqGl2 𝕜 q)ᵐᵒᵖ) :
    (antipodeEquiv q).symm x =
      (k₁ q * k₂Inv q) * HopfAlgebra.antipode 𝕜 x.unop * (k₁Inv q * k₂ q) := by
  rw [AlgEquiv.symm_apply_eq, antipodeEquiv_apply, ← MulOpposite.unop_inj, MulOpposite.unop_op]
  simp only [HopfAlgebra.antipode_mul_antidistrib, antipode_antipode, antipode_k₁, antipode_k₁Inv,
    antipode_k₂, antipode_k₂Inv]
  rw [k₂Inv_mul_k₁, k₂_mul_k₁Inv]
  symm
  rw [mul_assoc (k₁Inv q * k₂ q * x.unop), k₁_mul_k₂Inv_mul_k₁Inv_mul_k₂, mul_one,
    ← mul_assoc, k₁_mul_k₂Inv_mul_k₁Inv_mul_k₂, one_mul]

/-- The inverse antipode sends `E` to `-E K₁⁻¹ K₂`. -/
@[simp] theorem antipodeEquiv_symm_op_e :
    (antipodeEquiv q).symm (MulOpposite.op (e q)) = -(e q * k₁Inv q * k₂ q) := by
  rw [AlgEquiv.symm_apply_eq]
  apply MulOpposite.unop_injective
  simp only [antipodeEquiv_apply, MulOpposite.unop_op, map_neg, MulOpposite.unop_neg,
    HopfAlgebra.antipode_mul_antidistrib, antipode_k₂, antipode_k₁Inv, antipode_e, mul_neg,
    neg_neg]
  rw [← mul_assoc (k₂Inv q), k₂Inv_mul_k₁, ← mul_assoc (k₁ q * k₂Inv q),
    k₁_mul_k₂Inv_mul_k₁Inv_mul_k₂, one_mul]

/-- The inverse antipode sends `F` to `-K₁ K₂⁻¹ F`. -/
@[simp] theorem antipodeEquiv_symm_op_f :
    (antipodeEquiv q).symm (MulOpposite.op (f q)) = -(k₁ q * k₂Inv q * f q) := by
  rw [AlgEquiv.symm_apply_eq]
  apply MulOpposite.unop_injective
  simp only [antipodeEquiv_apply, MulOpposite.unop_op, map_neg, MulOpposite.unop_neg,
    HopfAlgebra.antipode_mul_antidistrib, antipode_f, antipode_k₂Inv, antipode_k₁, neg_mul,
    neg_neg, mul_assoc]
  simp

/-- The inverse antipode sends `K₁` to `K₁⁻¹`. -/
@[simp] theorem antipodeEquiv_symm_op_k₁ :
    (antipodeEquiv q).symm (MulOpposite.op (k₁ q)) = k₁Inv q := by
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- The inverse antipode sends `K₁⁻¹` to `K₁`. -/
@[simp] theorem antipodeEquiv_symm_op_k₁Inv :
    (antipodeEquiv q).symm (MulOpposite.op (k₁Inv q)) = k₁ q := by
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- The inverse antipode sends `K₂` to `K₂⁻¹`. -/
@[simp] theorem antipodeEquiv_symm_op_k₂ :
    (antipodeEquiv q).symm (MulOpposite.op (k₂ q)) = k₂Inv q := by
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- The inverse antipode sends `K₂⁻¹` to `K₂`. -/
@[simp] theorem antipodeEquiv_symm_op_k₂Inv :
    (antipodeEquiv q).symm (MulOpposite.op (k₂Inv q)) = k₂ q := by
  rw [AlgEquiv.symm_apply_eq]
  simp

end HopfStructure

section QuotientHopf

variable {𝕜 : Type*} [Field 𝕜] (q : 𝕜)

/-- The Hopf ideal `⟨K₁ K₂ - 1⟩` of `UqGl2 𝕜 q`. -/
noncomputable def quotHopfIdeal : TauCeti.HopfIdeal 𝕜 (UqGl2 𝕜 q) :=
  TauCeti.HopfIdeal.ofSpan (R := 𝕜) (H := UqGl2 𝕜 q) {k₁ q * k₂ q - 1}
    (fun s hs ↦ by
      rcases Set.mem_singleton_iff.mp hs with rfl
      have hmem : k₁ q * k₂ q - 1 ∈ Ideal.span ({k₁ q * k₂ q - 1} : Set (UqGl2 𝕜 q)) :=
        Ideal.mem_span_singleton_self _
      have hcomul : Coalgebra.comul (R := 𝕜) (k₁ q * k₂ q - 1) =
          (k₁ q * k₂ q - 1) ⊗ₜ[𝕜] (k₁ q * k₂ q) + 1 ⊗ₜ[𝕜] (k₁ q * k₂ q - 1) := by
        rw [map_sub, Bialgebra.comul_mul, comul_k₁, comul_k₂, Algebra.TensorProduct.tmul_mul_tmul,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.sub_tmul,
          TensorProduct.tmul_sub, sub_add_sub_cancel]
      rw [hcomul]
      exact add_mem
        (Ideal.mem_sup_left (Ideal.tmul_mem_leftTensorIdeal 𝕜 (UqGl2 𝕜 q) hmem _))
        (Ideal.mem_sup_right (Ideal.tmul_mem_rightTensorIdeal 𝕜 (UqGl2 𝕜 q) 1 hmem)))
    (fun s hs ↦ by
      rcases Set.mem_singleton_iff.mp hs with rfl
      simp)
    (fun s hs ↦ by
      rcases Set.mem_singleton_iff.mp hs with rfl
      have hmem : k₁ q * k₂ q - 1 ∈ Ideal.span ({k₁ q * k₂ q - 1} : Set (UqGl2 𝕜 q)) :=
        Ideal.mem_span_singleton_self _
      have hant : HopfAlgebra.antipode 𝕜 (k₁ q * k₂ q - 1) =
          -(k₁Inv q * k₂Inv q) * (k₁ q * k₂ q - 1) := by
        rw [map_sub, HopfAlgebra.antipode_mul_antidistrib, antipode_k₁, antipode_k₂,
          HopfAlgebra.antipode_one, mul_sub, neg_mul, mul_one, mul_assoc (k₁Inv q),
          ← mul_assoc (k₂Inv q), k₂Inv_mul_k₁, mul_assoc (k₁ q)]
        simp only [k₂Inv_mul_k₂, mul_one, k₁Inv_mul_k₁]
        rw [← k₁Inv_mul_k₂Inv]
        abel
      rw [hant]
      exact Ideal.mul_mem_left _ _ hmem)

/-- The ideal underlying `quotHopfIdeal q` is `Ideal.span {k₁ q * k₂ q - 1}`. -/
@[simp] theorem quotHopfIdeal_toIdeal :
    (quotHopfIdeal q).toIdeal = Ideal.span {k₁ q * k₂ q - 1} :=
  TauCeti.HopfIdeal.ofSpan_toIdeal (hS := _) ..

/-- `Ideal.span {k₁ q * k₂ q - 1}` is a Mathlib Hopf ideal of `UqGl2 𝕜 q`. -/
instance instIsHopfIdealQuotIdeal :
    (Ideal.span {k₁ q * k₂ q - 1}).IsHopfIdeal 𝕜 :=
  quotHopfIdeal_toIdeal q ▸ TauCeti.HopfIdeal.instIsHopfIdeal (quotHopfIdeal q)

/-- The quotient `UqGl2Quot 𝕜 q` inherits a `𝕜`-Hopf algebra structure. -/
noncomputable instance instHopfAlgebraQuot : HopfAlgebra 𝕜 (UqGl2Quot 𝕜 q) :=
  inferInstance

/-- The quotient map `quotMk q` commutes with comultiplication. -/
@[simp] theorem quotMk_comul (x : UqGl2 𝕜 q) :
    Coalgebra.comul (R := 𝕜) (quotMk q x) =
      TensorProduct.map (quotMk q).toLinearMap (quotMk q).toLinearMap
        (Coalgebra.comul (R := 𝕜) x) :=
  Bialgebra.Quotient.comul_mk (Ideal.span {k₁ q * k₂ q - 1}) x

/-- The quotient map `quotMk q` commutes with the counit. -/
@[simp] theorem quotMk_counit (x : UqGl2 𝕜 q) :
    Coalgebra.counit (R := 𝕜) (quotMk q x) = Coalgebra.counit (R := 𝕜) x :=
  Bialgebra.Quotient.counit_mk (Ideal.span {k₁ q * k₂ q - 1}) x

/-- The quotient map `quotMk q` commutes with the antipode. -/
@[simp] theorem quotMk_antipode (x : UqGl2 𝕜 q) :
    HopfAlgebra.antipode 𝕜 (quotMk q x) = quotMk q (HopfAlgebra.antipode 𝕜 x) :=
  HopfAlgebra.Quotient.antipode_mk (Ideal.span {k₁ q * k₂ q - 1}) x

/-- The quotient algebra map `quotMk q`, bundled as a bialgebra homomorphism. -/
noncomputable def quotMkBialgHom : UqGl2 𝕜 q →ₐc[𝕜] UqGl2Quot 𝕜 q :=
  BialgHom.ofAlgHom (quotMk q)
    (by ext <;> simp)
    (by ext <;> simp)

/-- Applying `quotMkBialgHom q` agrees with applying `quotMk q`. -/
@[simp] theorem quotMkBialgHom_apply (x : UqGl2 𝕜 q) :
    quotMkBialgHom q x = quotMk q x := (rfl)

/-- The algebra homomorphism underlying `quotMkBialgHom q` is `quotMk q`. -/
@[simp] theorem quotMkBialgHom_toAlgHom :
    (quotMkBialgHom q : UqGl2 𝕜 q →ₐ[𝕜] UqGl2Quot 𝕜 q) = quotMk q := (rfl)

end QuotientHopf

section UqSl2Embedding

/-- The canonical `ℂ`-algebra homomorphism from `TauCeti.UqSl2 q` into `UqGl2 ℂ q`, sending
`E ↦ E`, `F ↦ F`, `K ↦ K₁ K₂⁻¹`, and `K⁻¹ ↦ K₁⁻¹ K₂`. -/
noncomputable def tauCetiToUqGl2 (q : ℂ) : TauCeti.UqSl2 q →ₐ[ℂ] UqGl2 ℂ q :=
  TauCeti.UqSl2.lift
    { e := e q
      f := f q
      k := k₁ q * k₂Inv q
      kInv := k₁Inv q * k₂ q
      k_mul_kInv := by
        rw [mul_assoc (k₁ q), ← mul_assoc (k₂Inv q), ← k₁Inv_mul_k₂Inv, mul_assoc (k₁Inv q)]
        simp
      kInv_mul_k := by
        rw [mul_assoc (k₁Inv q), ← mul_assoc (k₂ q), ← k₁_mul_k₂, mul_assoc (k₁ q)]
        simp
      k_mul_e := by
        rw [mul_assoc, k₂Inv_mul_e, mul_smul_comm, ← mul_assoc, k₁_mul_e, smul_mul_assoc,
          smul_smul, sq, mul_assoc]
      k_mul_f := by
        rw [mul_assoc, k₂Inv_mul_f, mul_smul_comm, ← mul_assoc, k₁_mul_f, smul_mul_assoc,
          smul_smul, sq, mul_assoc]
      e_mul_f_sub_f_mul_e := e_mul_f_sub_f_mul_e }

/-- `tauCetiToUqGl2 q` sends the raising generator of `TauCeti.UqSl2 q` to `e q`. -/
@[simp] theorem tauCetiToUqGl2_e (q : ℂ) :
    tauCetiToUqGl2 q (TauCeti.UqSl2.e q) = e q := by
  unfold tauCetiToUqGl2
  rw [← TauCeti.UqSl2.liftEquiv_symm_apply, ← TauCeti.UqSl2.liftEquiv_apply_e]
  exact congrArg TauCeti.UqSl2.GeneratorTuple.e (TauCeti.UqSl2.liftEquiv.apply_symm_apply _)

/-- `tauCetiToUqGl2 q` sends the lowering generator of `TauCeti.UqSl2 q` to `f q`. -/
@[simp] theorem tauCetiToUqGl2_f (q : ℂ) :
    tauCetiToUqGl2 q (TauCeti.UqSl2.f q) = f q := by
  unfold tauCetiToUqGl2
  rw [← TauCeti.UqSl2.liftEquiv_symm_apply, ← TauCeti.UqSl2.liftEquiv_apply_f]
  exact congrArg TauCeti.UqSl2.GeneratorTuple.f (TauCeti.UqSl2.liftEquiv.apply_symm_apply _)

/-- `tauCetiToUqGl2 q` sends the Cartan generator of `TauCeti.UqSl2 q` to `K₁ K₂⁻¹`. -/
@[simp] theorem tauCetiToUqGl2_k (q : ℂ) :
    tauCetiToUqGl2 q (TauCeti.UqSl2.k q) = k₁ q * k₂Inv q := by
  unfold tauCetiToUqGl2
  rw [← TauCeti.UqSl2.liftEquiv_symm_apply, ← TauCeti.UqSl2.liftEquiv_apply_k]
  exact congrArg TauCeti.UqSl2.GeneratorTuple.k (TauCeti.UqSl2.liftEquiv.apply_symm_apply _)

/-- `tauCetiToUqGl2 q` sends the inverse Cartan generator of `TauCeti.UqSl2 q` to `K₁⁻¹ K₂`. -/
@[simp] theorem tauCetiToUqGl2_kInv (q : ℂ) :
    tauCetiToUqGl2 q (TauCeti.UqSl2.kInv q) = k₁Inv q * k₂ q := by
  unfold tauCetiToUqGl2
  rw [← TauCeti.UqSl2.liftEquiv_symm_apply, ← TauCeti.UqSl2.liftEquiv_apply_kInv]
  exact congrArg TauCeti.UqSl2.GeneratorTuple.kInv (TauCeti.UqSl2.liftEquiv.apply_symm_apply _)

/-- The canonical `ℂ`-algebra homomorphism from `TauCeti.UqSl2 q` into `UqGl2Quot ℂ q`,
given by `(quotMk q).comp (tauCetiToUqGl2 q)`. -/
noncomputable def tauCetiToUqGl2Quot (q : ℂ) : TauCeti.UqSl2 q →ₐ[ℂ] UqGl2Quot ℂ q :=
  (quotMk q).comp (tauCetiToUqGl2 q)

/-- Evaluating `tauCetiToUqGl2Quot q` factors through `quotMk q` and `tauCetiToUqGl2 q`. -/
@[simp] theorem tauCetiToUqGl2Quot_apply (q : ℂ) (x : TauCeti.UqSl2 q) :
    tauCetiToUqGl2Quot q x = quotMk q (tauCetiToUqGl2 q x) := (rfl)

/-- `tauCetiToUqGl2Quot q` sends `E` to `quotMk q (e q)`. -/
theorem tauCetiToUqGl2Quot_e (q : ℂ) :
    tauCetiToUqGl2Quot q (TauCeti.UqSl2.e q) = quotMk q (e q) := by simp

/-- `tauCetiToUqGl2Quot q` sends `F` to `quotMk q (f q)`. -/
theorem tauCetiToUqGl2Quot_f (q : ℂ) :
    tauCetiToUqGl2Quot q (TauCeti.UqSl2.f q) = quotMk q (f q) := by simp

/-- `tauCetiToUqGl2Quot q` sends `K` to `(quotMk q (k₁ q)) ^ 2`. -/
theorem tauCetiToUqGl2Quot_k (q : ℂ) :
    tauCetiToUqGl2Quot q (TauCeti.UqSl2.k q) = quotMk q (k₁ q) ^ 2 := by
  simp [quotMk_k₂Inv_eq_k₁, sq]

/-- `tauCetiToUqGl2Quot q` sends `K⁻¹` to `(quotMk q (k₁Inv q)) ^ 2`. -/
theorem tauCetiToUqGl2Quot_kInv (q : ℂ) :
    tauCetiToUqGl2Quot q (TauCeti.UqSl2.kInv q) = quotMk q (k₁Inv q) ^ 2 := by
  simp [quotMk_k₂_eq_k₁Inv, sq]

section HopfCompatibility

variable (q : ℂ) [Fact (q ≠ 0)]

/-- When `[Fact (q ≠ 0)]`, `tauCetiToUqGl2 q` intertwines comultiplication. -/
theorem comul_tauCetiToUqGl2 (x : TauCeti.UqSl2 q) :
    Coalgebra.comul (R := ℂ) (tauCetiToUqGl2 q x) =
      TensorProduct.map (tauCetiToUqGl2 q).toLinearMap (tauCetiToUqGl2 q).toLinearMap
        (Coalgebra.comul (R := ℂ) x) := by
  have h : (Bialgebra.comulAlgHom ℂ (UqGl2 ℂ q)).comp (tauCetiToUqGl2 q) =
      (Algebra.TensorProduct.map (tauCetiToUqGl2 q) (tauCetiToUqGl2 q)).comp
        (Bialgebra.comulAlgHom ℂ (TauCeti.UqSl2 q)) := by
    apply TauCeti.UqSl2.hom_ext <;>
      simp [Algebra.TensorProduct.tmul_mul_tmul]
  exact DFunLike.congr_fun h x

/-- When `[Fact (q ≠ 0)]`, `tauCetiToUqGl2 q` intertwines the counit. -/
theorem counit_tauCetiToUqGl2 (x : TauCeti.UqSl2 q) :
    Coalgebra.counit (R := ℂ) (tauCetiToUqGl2 q x) = Coalgebra.counit (R := ℂ) x := by
  have h : (Bialgebra.counitAlgHom ℂ (UqGl2 ℂ q)).comp (tauCetiToUqGl2 q) =
      Bialgebra.counitAlgHom ℂ (TauCeti.UqSl2 q) := by
    apply TauCeti.UqSl2.hom_ext <;> simp
  exact DFunLike.congr_fun h x

/-- When `[Fact (q ≠ 0)]`, `tauCetiToUqGl2 q` intertwines the antipode. -/
theorem antipode_tauCetiToUqGl2 (x : TauCeti.UqSl2 q) :
    HopfAlgebra.antipode ℂ (tauCetiToUqGl2 q x) =
      tauCetiToUqGl2 q (HopfAlgebra.antipode ℂ x) := by
  induction x using TauCeti.UqSl2.induction with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one, map_one]
  | generator g =>
    cases g <;>
      simp [HopfAlgebra.antipode_mul_antidistrib, mul_assoc, k₂_mul_k₁Inv, k₂Inv_mul_k₁]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [HopfAlgebra.antipode_mul_antidistrib, map_mul, ha, hb]

/-- When `[Fact (q ≠ 0)]`, `tauCetiToUqGl2 q` as a bundled bialgebra (hence Hopf algebra)
homomorphism. -/
noncomputable def tauCetiToUqGl2BialgHom : TauCeti.UqSl2 q →ₐc[ℂ] UqGl2 ℂ q :=
  BialgHom.ofAlgHom (tauCetiToUqGl2 q)
    (by ext <;> simp)
    (by ext <;> simp [Algebra.TensorProduct.tmul_mul_tmul])

/-- Applying `tauCetiToUqGl2BialgHom q` agrees with applying `tauCetiToUqGl2 q`. -/
@[simp] theorem tauCetiToUqGl2BialgHom_apply (x : TauCeti.UqSl2 q) :
    tauCetiToUqGl2BialgHom q x = tauCetiToUqGl2 q x := (rfl)

/-- The algebra homomorphism underlying `tauCetiToUqGl2BialgHom q` is `tauCetiToUqGl2 q`. -/
@[simp] theorem tauCetiToUqGl2BialgHom_toAlgHom :
    (tauCetiToUqGl2BialgHom q : TauCeti.UqSl2 q →ₐ[ℂ] UqGl2 ℂ q) = tauCetiToUqGl2 q := (rfl)

/-- When `[Fact (q ≠ 0)]`, `tauCetiToUqGl2Quot q` intertwines comultiplication. -/
theorem comul_tauCetiToUqGl2Quot (x : TauCeti.UqSl2 q) :
    Coalgebra.comul (R := ℂ) (tauCetiToUqGl2Quot q x) =
      TensorProduct.map (tauCetiToUqGl2Quot q).toLinearMap (tauCetiToUqGl2Quot q).toLinearMap
        (Coalgebra.comul (R := ℂ) x) := by
  rw [tauCetiToUqGl2Quot_apply, quotMk_comul, comul_tauCetiToUqGl2,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

/-- When `[Fact (q ≠ 0)]`, `tauCetiToUqGl2Quot q` intertwines the counit. -/
theorem counit_tauCetiToUqGl2Quot (x : TauCeti.UqSl2 q) :
    Coalgebra.counit (R := ℂ) (tauCetiToUqGl2Quot q x) = Coalgebra.counit (R := ℂ) x := by
  rw [tauCetiToUqGl2Quot_apply, quotMk_counit, counit_tauCetiToUqGl2]

/-- When `[Fact (q ≠ 0)]`, `tauCetiToUqGl2Quot q` intertwines the antipode. -/
theorem antipode_tauCetiToUqGl2Quot (x : TauCeti.UqSl2 q) :
    HopfAlgebra.antipode ℂ (tauCetiToUqGl2Quot q x) =
      tauCetiToUqGl2Quot q (HopfAlgebra.antipode ℂ x) := by
  rw [tauCetiToUqGl2Quot_apply, quotMk_antipode, antipode_tauCetiToUqGl2,
    ← tauCetiToUqGl2Quot_apply]

/-- When `[Fact (q ≠ 0)]`, `tauCetiToUqGl2Quot q` as a bundled bialgebra (hence Hopf algebra)
homomorphism. -/
noncomputable def tauCetiToUqGl2QuotBialgHom : TauCeti.UqSl2 q →ₐc[ℂ] UqGl2Quot ℂ q :=
  (quotMkBialgHom q).comp (tauCetiToUqGl2BialgHom q)

/-- Applying `tauCetiToUqGl2QuotBialgHom q` agrees with applying `tauCetiToUqGl2Quot q`. -/
@[simp] theorem tauCetiToUqGl2QuotBialgHom_apply (x : TauCeti.UqSl2 q) :
    tauCetiToUqGl2QuotBialgHom q x = tauCetiToUqGl2Quot q x := (rfl)

/-- The algebra homomorphism underlying `tauCetiToUqGl2QuotBialgHom q` is
`tauCetiToUqGl2Quot q`. -/
@[simp] theorem tauCetiToUqGl2QuotBialgHom_toAlgHom :
    (tauCetiToUqGl2QuotBialgHom q : TauCeti.UqSl2 q →ₐ[ℂ] UqGl2Quot ℂ q) =
      tauCetiToUqGl2Quot q := (rfl)

end HopfCompatibility

section CrossedProductInjectivity

/-- The rescaling endomorphism `σ : TauCeti.UqSl2 q →ₐ[ℂ] TauCeti.UqSl2 q` sending
`E ↦ q • E`, `F ↦ q⁻¹ • F`, `K ↦ K`, and `K⁻¹ ↦ K⁻¹`, defined for every `q : ℂ`. -/
noncomputable def crossedTwist (q : ℂ) : TauCeti.UqSl2 q →ₐ[ℂ] TauCeti.UqSl2 q :=
  TauCeti.UqSl2.lift
    { e := q • TauCeti.UqSl2.e q
      f := q⁻¹ • TauCeti.UqSl2.f q
      k := TauCeti.UqSl2.k q
      kInv := TauCeti.UqSl2.kInv q
      k_mul_kInv := TauCeti.UqSl2.k_mul_kInv
      kInv_mul_k := TauCeti.UqSl2.kInv_mul_k
      k_mul_e := by rw [mul_smul_comm, TauCeti.UqSl2.k_mul_e, smul_mul_assoc, smul_comm]
      k_mul_f := by rw [mul_smul_comm, TauCeti.UqSl2.k_mul_f, smul_mul_assoc, smul_comm]
      e_mul_f_sub_f_mul_e := by
        rcases eq_or_ne q 0 with rfl | hq
        · simp
        · simp [smul_smul, hq, TauCeti.UqSl2.e_mul_f_sub_f_mul_e] }

/-- `crossedTwist q` scales `E` by `q`. -/
@[simp] theorem crossedTwist_e (q : ℂ) :
    crossedTwist q (TauCeti.UqSl2.e q) = q • TauCeti.UqSl2.e q := by
  unfold crossedTwist
  rw [← TauCeti.UqSl2.liftEquiv_symm_apply, ← TauCeti.UqSl2.liftEquiv_apply_e]
  exact congrArg TauCeti.UqSl2.GeneratorTuple.e (TauCeti.UqSl2.liftEquiv.apply_symm_apply _)

/-- `crossedTwist q` scales `F` by `q⁻¹`. -/
@[simp] theorem crossedTwist_f (q : ℂ) :
    crossedTwist q (TauCeti.UqSl2.f q) = q⁻¹ • TauCeti.UqSl2.f q := by
  unfold crossedTwist
  rw [← TauCeti.UqSl2.liftEquiv_symm_apply, ← TauCeti.UqSl2.liftEquiv_apply_f]
  exact congrArg TauCeti.UqSl2.GeneratorTuple.f (TauCeti.UqSl2.liftEquiv.apply_symm_apply _)

/-- `crossedTwist q` fixes `K`. -/
@[simp] theorem crossedTwist_k (q : ℂ) :
    crossedTwist q (TauCeti.UqSl2.k q) = TauCeti.UqSl2.k q := by
  unfold crossedTwist
  rw [← TauCeti.UqSl2.liftEquiv_symm_apply, ← TauCeti.UqSl2.liftEquiv_apply_k]
  exact congrArg TauCeti.UqSl2.GeneratorTuple.k (TauCeti.UqSl2.liftEquiv.apply_symm_apply _)

/-- `crossedTwist q` fixes `K⁻¹`. -/
@[simp] theorem crossedTwist_kInv (q : ℂ) :
    crossedTwist q (TauCeti.UqSl2.kInv q) = TauCeti.UqSl2.kInv q := by
  unfold crossedTwist
  rw [← TauCeti.UqSl2.liftEquiv_symm_apply, ← TauCeti.UqSl2.liftEquiv_apply_kInv]
  exact congrArg TauCeti.UqSl2.GeneratorTuple.kInv (TauCeti.UqSl2.liftEquiv.apply_symm_apply _)

/-- The crossed-product twist satisfies `σ²(x) K = K x` for every `x : TauCeti.UqSl2 q`. -/
theorem crossedTwist_crossedTwist_mul_k (q : ℂ) (x : TauCeti.UqSl2 q) :
    crossedTwist q (crossedTwist q x) * TauCeti.UqSl2.k q = TauCeti.UqSl2.k q * x := by
  induction x using TauCeti.UqSl2.induction with
  | algebraMap c => simp [Algebra.commutes]
  | generator g =>
    cases g
    · simp [TauCeti.UqSl2.k_mul_e, smul_smul, sq]
    · simp [TauCeti.UqSl2.k_mul_f, smul_smul, sq]
    · simp
    · simp
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | mul a b ha hb =>
    calc
      crossedTwist q (crossedTwist q (a * b)) * TauCeti.UqSl2.k q
        = crossedTwist q (crossedTwist q a) *
            (crossedTwist q (crossedTwist q b) * TauCeti.UqSl2.k q) := by
        simp only [map_mul, mul_assoc]
      _ = crossedTwist q (crossedTwist q a) * (TauCeti.UqSl2.k q * b) := by rw [hb]
      _ = (crossedTwist q (crossedTwist q a) * TauCeti.UqSl2.k q) * b := (mul_assoc _ _ _).symm
      _ = TauCeti.UqSl2.k q * (a * b) := by rw [ha, mul_assoc]

/-- The crossed-product extension algebra `U_q(\mathfrak{sl}_2) \oplus U_q(\mathfrak{sl}_2)\xi`
on `TauCeti.UqSl2 q × TauCeti.UqSl2 q` with `\xi^2 = K` and `\xi x = \sigma(x)\xi`. -/
@[ext]
structure CrossedExtension (q : ℂ) where
  /-- The untwisted component in `TauCeti.UqSl2 q`. -/
  fst : TauCeti.UqSl2 q
  /-- The `\xi`-component in `TauCeti.UqSl2 q`. -/
  snd : TauCeti.UqSl2 q

namespace CrossedExtension

/-- Zero element `(0, 0)` of `CrossedExtension q`. -/
instance instZero (q : ℂ) : Zero (CrossedExtension q) where
  zero := ⟨0, 0⟩

/-- Componentwise addition on `CrossedExtension q`. -/
instance instAdd (q : ℂ) : Add (CrossedExtension q) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩

/-- Componentwise negation on `CrossedExtension q`. -/
instance instNeg (q : ℂ) : Neg (CrossedExtension q) where
  neg x := ⟨-x.fst, -x.snd⟩

/-- Multiplicative identity `(1, 0)` of `CrossedExtension q`. -/
instance instOne (q : ℂ) : One (CrossedExtension q) where
  one := ⟨1, 0⟩

/-- Crossed-product multiplication on `CrossedExtension q` determined by `ξ x = σ(x) ξ` and
`ξ² = K`. -/
noncomputable instance instMul (q : ℂ) : Mul (CrossedExtension q) where
  mul x y :=
    ⟨x.fst * y.fst + x.snd * crossedTwist q y.snd * TauCeti.UqSl2.k q,
      x.fst * y.snd + x.snd * crossedTwist q y.fst⟩

@[simp] theorem zero_fst (q : ℂ) : (0 : CrossedExtension q).fst = 0 := (rfl)

@[simp] theorem zero_snd (q : ℂ) : (0 : CrossedExtension q).snd = 0 := (rfl)

@[simp] theorem add_fst (q : ℂ) (x y : CrossedExtension q) : (x + y).fst = x.fst + y.fst := (rfl)

@[simp] theorem add_snd (q : ℂ) (x y : CrossedExtension q) : (x + y).snd = x.snd + y.snd := (rfl)

@[simp] theorem neg_fst (q : ℂ) (x : CrossedExtension q) : (-x).fst = -x.fst := (rfl)

@[simp] theorem neg_snd (q : ℂ) (x : CrossedExtension q) : (-x).snd = -x.snd := (rfl)

@[simp] theorem one_fst (q : ℂ) : (1 : CrossedExtension q).fst = 1 := (rfl)

@[simp] theorem one_snd (q : ℂ) : (1 : CrossedExtension q).snd = 0 := (rfl)

@[simp] theorem mul_fst (q : ℂ) (x y : CrossedExtension q) :
    (x * y).fst = x.fst * y.fst + x.snd * crossedTwist q y.snd * TauCeti.UqSl2.k q := (rfl)

@[simp] theorem mul_snd (q : ℂ) (x y : CrossedExtension q) :
    (x * y).snd = x.fst * y.snd + x.snd * crossedTwist q y.fst := (rfl)

/-- Unital associative ring structure on `CrossedExtension q`. -/
noncomputable instance instRing (q : ℂ) : Ring (CrossedExtension q) where
  zero := 0
  add := (· + ·)
  neg := (-·)
  one := 1
  mul := (· * ·)
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp [mul_add, add_mul] <;> abel
  right_distrib a b c := by ext <;> simp [add_mul] <;> abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by
    ext
    · simp only [mul_fst, mul_snd, mul_add, add_mul, map_add, map_mul, mul_assoc]
      rw [crossedTwist_crossedTwist_mul_k]
      abel
    · simp only [mul_fst, mul_snd, mul_add, add_mul, map_add, map_mul, crossedTwist_k, mul_assoc]
      rw [crossedTwist_crossedTwist_mul_k]
      abel
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast_zero := CrossedExtension.ext Nat.cast_zero rfl
  natCast_succ n := CrossedExtension.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := CrossedExtension.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := CrossedExtension.ext (Int.cast_negSucc n) (neg_zero).symm

@[simp] theorem sub_fst (q : ℂ) (x y : CrossedExtension q) :
    (x - y).fst = x.fst - y.fst := by
  rw [sub_eq_add_neg, add_fst, neg_fst, sub_eq_add_neg]

@[simp] theorem sub_snd (q : ℂ) (x y : CrossedExtension q) :
    (x - y).snd = x.snd - y.snd := by
  rw [sub_eq_add_neg, add_snd, neg_snd, sub_eq_add_neg]

/-- Componentwise scalar multiplication by `ℂ` on `CrossedExtension q`. -/
instance instSMul (q : ℂ) : SMul ℂ (CrossedExtension q) where
  smul c x := ⟨c • x.fst, c • x.snd⟩

@[simp] theorem smul_fst (q : ℂ) (c : ℂ) (x : CrossedExtension q) :
    (c • x).fst = c • x.fst := (rfl)

@[simp] theorem smul_snd (q : ℂ) (c : ℂ) (x : CrossedExtension q) :
    (c • x).snd = c • x.snd := (rfl)

/-- `ℂ`-module structure on `CrossedExtension q`. -/
instance instModule (q : ℂ) : Module ℂ (CrossedExtension q) where
  one_smul x := by ext <;> simp
  mul_smul c d x := by ext <;> simp [mul_smul]
  smul_zero c := by ext <;> simp
  smul_add c x y := by ext <;> simp
  add_smul c d x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

/-- `ℂ`-algebra structure on `CrossedExtension q`. -/
noncomputable instance instAlgebra (q : ℂ) : Algebra ℂ (CrossedExtension q) :=
  Algebra.ofModule
    (fun r x y ↦ by ext <;> simp [smul_add])
    (fun r x y ↦ by ext <;> simp [smul_add])

@[simp] theorem algebraMap_fst (q : ℂ) (c : ℂ) :
    (algebraMap ℂ (CrossedExtension q) c).fst = algebraMap ℂ (TauCeti.UqSl2 q) c := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_fst, one_fst]

@[simp] theorem algebraMap_snd (q : ℂ) (c : ℂ) :
    (algebraMap ℂ (CrossedExtension q) c).snd = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_snd, one_snd, smul_zero]

end CrossedExtension

/-- The canonical `ℂ`-algebra homomorphism from `UqGl2Quot ℂ q` to `CrossedExtension q`,
mapping `E ↦ (e, 0)`, `F ↦ (f, 0)`, `K₁ ↦ (0, 1)`, and `K₂ ↦ (0, k⁻¹)`. -/
noncomputable def quotToCrossedExtension (q : ℂ) : UqGl2Quot ℂ q →ₐ[ℂ] CrossedExtension q :=
  quotLift q
    (lift q
      ⟨TauCeti.UqSl2.e q, 0⟩
      ⟨TauCeti.UqSl2.f q, 0⟩
      ⟨0, 1⟩
      ⟨0, TauCeti.UqSl2.kInv q⟩
      ⟨0, TauCeti.UqSl2.kInv q⟩
      ⟨0, 1⟩
      (by ext <;> simp)
      (by ext <;> simp)
      (by ext <;> simp)
      (by ext <;> simp)
      (by ext <;> simp)
      (by ext <;> simp)
      (by ext <;> simp)
      (by
        ext
        · simp
        · rcases eq_or_ne q 0 with rfl | hq
          · simp
          · simp only [CrossedExtension.mul_snd, CrossedExtension.smul_snd, zero_mul, zero_add,
              add_zero, crossedTwist_e, mul_smul_comm, TauCeti.UqSl2.e_mul_kInv, smul_smul]
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hq, one_mul])
      (by
        ext
        · simp
        · rcases eq_or_ne q 0 with rfl | hq
          · simp
          · simp only [CrossedExtension.mul_snd, CrossedExtension.smul_snd, zero_mul, zero_add,
              add_zero, crossedTwist_f, mul_smul_comm, TauCeti.UqSl2.kInv_mul_f, smul_smul]
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hq, one_mul])
      (by
        ext
        · simp [TauCeti.UqSl2.e_mul_f_sub_f_mul_e, mul_assoc]
        · simp))
    (by
      rw [lift_k₁, lift_k₂]
      ext <;> simp)

@[simp] theorem quotToCrossedExtension_quotMk_e (q : ℂ) :
    quotToCrossedExtension q (quotMk q (e q)) = ⟨TauCeti.UqSl2.e q, 0⟩ := by
  rw [quotToCrossedExtension, quotLift_quotMk, lift_e]

@[simp] theorem quotToCrossedExtension_quotMk_f (q : ℂ) :
    quotToCrossedExtension q (quotMk q (f q)) = ⟨TauCeti.UqSl2.f q, 0⟩ := by
  rw [quotToCrossedExtension, quotLift_quotMk, lift_f]

@[simp] theorem quotToCrossedExtension_quotMk_k₁ (q : ℂ) :
    quotToCrossedExtension q (quotMk q (k₁ q)) = ⟨0, 1⟩ := by
  rw [quotToCrossedExtension, quotLift_quotMk, lift_k₁]

@[simp] theorem quotToCrossedExtension_quotMk_k₁Inv (q : ℂ) :
    quotToCrossedExtension q (quotMk q (k₁Inv q)) = ⟨0, TauCeti.UqSl2.kInv q⟩ := by
  rw [quotToCrossedExtension, quotLift_quotMk, lift_k₁Inv]

@[simp] theorem quotToCrossedExtension_quotMk_k₂ (q : ℂ) :
    quotToCrossedExtension q (quotMk q (k₂ q)) = ⟨0, TauCeti.UqSl2.kInv q⟩ := by
  rw [quotToCrossedExtension, quotLift_quotMk, lift_k₂]

@[simp] theorem quotToCrossedExtension_quotMk_k₂Inv (q : ℂ) :
    quotToCrossedExtension q (quotMk q (k₂Inv q)) = ⟨0, 1⟩ := by
  rw [quotToCrossedExtension, quotLift_quotMk, lift_k₂Inv]

private lemma quotMk_k₁_mul_tauCetiToUqGl2Quot (q : ℂ) (x : TauCeti.UqSl2 q) :
    quotMk q (k₁ q) * tauCetiToUqGl2Quot q x =
      tauCetiToUqGl2Quot q (crossedTwist q x) * quotMk q (k₁ q) := by
  induction x using TauCeti.UqSl2.induction with
  | algebraMap c =>
    simp only [AlgHom.commutes]
    exact (Algebra.commutes c (quotMk q (k₁ q))).symm
  | generator g =>
    cases g
    · simp [← map_mul, k₁_mul_e]
    · simp [← map_mul, k₁_mul_f]
    · simp only [tauCetiToUqGl2Quot_apply, tauCetiToUqGl2_k, crossedTwist_k, ← map_mul]
      conv_lhs => rw [k₁_mul_k₂Inv, ← mul_assoc]
    · simp only [tauCetiToUqGl2Quot_apply, tauCetiToUqGl2_kInv, crossedTwist_kInv, ← map_mul]
      rw [k₁_mul_k₁Inv_mul, mul_assoc (k₁Inv q), ← k₁_mul_k₂, k₁Inv_mul_k₁_mul]
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | mul a b ha hb =>
    calc
      quotMk q (k₁ q) * tauCetiToUqGl2Quot q (a * b)
        = (quotMk q (k₁ q) * tauCetiToUqGl2Quot q a) * tauCetiToUqGl2Quot q b := by
        rw [map_mul, mul_assoc]
      _ = tauCetiToUqGl2Quot q (crossedTwist q a) *
            (quotMk q (k₁ q) * tauCetiToUqGl2Quot q b) := by rw [ha, mul_assoc]
      _ = tauCetiToUqGl2Quot q (crossedTwist q (a * b)) * quotMk q (k₁ q) := by
        rw [hb, map_mul, map_mul, mul_assoc]

private lemma quotMk_k₁_mul_k₁ (q : ℂ) :
    quotMk q (k₁ q) * quotMk q (k₁ q) = tauCetiToUqGl2Quot q (TauCeti.UqSl2.k q) := by
  rw [tauCetiToUqGl2Quot_k, sq]

/-- The inverse `ℂ`-algebra homomorphism from `CrossedExtension q` to `UqGl2Quot ℂ q`,
mapping `(a, b) ↦ tauCetiToUqGl2Quot q a + tauCetiToUqGl2Quot q b * quotMk q (k₁ q)`. -/
noncomputable def crossedExtensionToQuot (q : ℂ) :
    CrossedExtension q →ₐ[ℂ] UqGl2Quot ℂ q where
  toFun x := tauCetiToUqGl2Quot q x.fst + tauCetiToUqGl2Quot q x.snd * quotMk q (k₁ q)
  map_one' := by simp
  map_mul' x y := by
    simp only [CrossedExtension.mul_fst, CrossedExtension.mul_snd, map_add, map_mul,
      add_mul, mul_add]
    have h1 :
        tauCetiToUqGl2Quot q x.snd * quotMk q (k₁ q) * tauCetiToUqGl2Quot q y.fst =
          tauCetiToUqGl2Quot q x.snd * tauCetiToUqGl2Quot q (crossedTwist q y.fst) *
            quotMk q (k₁ q) := by
      rw [mul_assoc (tauCetiToUqGl2Quot q x.snd), quotMk_k₁_mul_tauCetiToUqGl2Quot, mul_assoc]
    have h2 :
        tauCetiToUqGl2Quot q x.snd * quotMk q (k₁ q) *
            (tauCetiToUqGl2Quot q y.snd * quotMk q (k₁ q)) =
          tauCetiToUqGl2Quot q x.snd *
            (tauCetiToUqGl2Quot q (crossedTwist q y.snd) *
              tauCetiToUqGl2Quot q (TauCeti.UqSl2.k q)) := by
      rw [mul_assoc (tauCetiToUqGl2Quot q x.snd), ← mul_assoc (quotMk q (k₁ q)),
        quotMk_k₁_mul_tauCetiToUqGl2Quot, mul_assoc (tauCetiToUqGl2Quot q (crossedTwist q y.snd)),
        quotMk_k₁_mul_k₁]
    rw [h1, h2]
    simp only [mul_assoc]
    abel
  map_zero' := by simp
  map_add' x y := by
    simp only [CrossedExtension.add_fst, CrossedExtension.add_snd, map_add, add_mul]
    abel
  commutes' c := by
    simp only [CrossedExtension.algebraMap_fst, CrossedExtension.algebraMap_snd, map_zero,
      zero_mul, add_zero, AlgHom.commutes]

@[simp] theorem crossedExtensionToQuot_apply (q : ℂ) (x : CrossedExtension q) :
    crossedExtensionToQuot q x =
      tauCetiToUqGl2Quot q x.fst + tauCetiToUqGl2Quot q x.snd * quotMk q (k₁ q) := (rfl)

private lemma quotToCrossedExtension_tauCetiToUqGl2Quot (q : ℂ) (a : TauCeti.UqSl2 q) :
    quotToCrossedExtension q (quotMk q (tauCetiToUqGl2 q a)) = ⟨a, 0⟩ := by
  have h : (quotToCrossedExtension q).comp (tauCetiToUqGl2Quot q) =
      { toFun := fun x ↦ ⟨x, 0⟩
        map_one' := rfl
        map_mul' := fun x y ↦ by ext <;> simp
        map_zero' := rfl
        map_add' := fun x y ↦ by ext <;> simp
        commutes' := fun c ↦ by ext <;> simp } := by
    apply TauCeti.UqSl2.hom_ext
    · simp
    · simp
    · simp only [AlgHom.comp_apply, tauCetiToUqGl2Quot_apply, tauCetiToUqGl2_k, map_mul,
        quotToCrossedExtension_quotMk_k₁, quotToCrossedExtension_quotMk_k₂Inv, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      ext <;> simp
  exact DFunLike.congr_fun h a

/-- The algebra isomorphism `UqGl2Quot ℂ q ≃ₐ[ℂ] CrossedExtension q`, valid unconditionally for
all `q : ℂ`. -/
noncomputable def quotEquivCrossedExtension (q : ℂ) : UqGl2Quot ℂ q ≃ₐ[ℂ] CrossedExtension q :=
  AlgEquiv.ofAlgHom (quotToCrossedExtension q) (crossedExtensionToQuot q)
    (by
      ext x <;> simp [quotToCrossedExtension_tauCetiToUqGl2Quot])
    (by
      apply quot_hom_ext <;> simp)

/-- The forward algebra homomorphism of `quotEquivCrossedExtension q` is
`quotToCrossedExtension q`. -/
@[simp] theorem quotEquivCrossedExtension_toAlgHom (q : ℂ) :
    (quotEquivCrossedExtension q).toAlgHom = quotToCrossedExtension q := (rfl)

/-- The inverse of `quotEquivCrossedExtension q` sends `(a, b)` to `ι'(a) + ι'(b) K₁`. -/
@[simp] theorem quotEquivCrossedExtension_symm_apply (q : ℂ) (x : CrossedExtension q) :
    (quotEquivCrossedExtension q).symm x =
      tauCetiToUqGl2Quot q x.fst + tauCetiToUqGl2Quot q x.snd * quotMk q (k₁ q) := (rfl)

/-- `quotEquivCrossedExtension q` embeds `TauCeti.UqSl2 q` as the untwisted first summand. -/
theorem quotEquivCrossedExtension_tauCetiToUqGl2Quot (q : ℂ) (x : TauCeti.UqSl2 q) :
    quotEquivCrossedExtension q (tauCetiToUqGl2Quot q x) = ⟨x, 0⟩ := by
  apply (quotEquivCrossedExtension q).symm.injective
  simp

/-- Unconditional injectivity of `tauCetiToUqGl2Quot q : TauCeti.UqSl2 q →ₐ[ℂ] UqGl2Quot ℂ q`
for every `q : ℂ`. -/
theorem tauCetiToUqGl2Quot_injective (q : ℂ) :
    Function.Injective (tauCetiToUqGl2Quot q) := by
  intro x y hxy
  have h := congrArg (quotEquivCrossedExtension q) hxy
  rw [quotEquivCrossedExtension_tauCetiToUqGl2Quot,
    quotEquivCrossedExtension_tauCetiToUqGl2Quot] at h
  exact congrArg CrossedExtension.fst h

/-- Unconditional injectivity of `tauCetiToUqGl2 q : TauCeti.UqSl2 q →ₐ[ℂ] UqGl2 ℂ q`
for every `q : ℂ`. -/
theorem tauCetiToUqGl2_injective (q : ℂ) :
    Function.Injective (tauCetiToUqGl2 q) :=
  fun x y hxy ↦ tauCetiToUqGl2Quot_injective q (by simp [hxy])

/-- Direct-sum decomposition of `UqGl2Quot ℂ q`: every element decomposes uniquely as
`ι'(a) + ι'(b) K₁` with `a, b : TauCeti.UqSl2 q`. -/
theorem quot_existsUnique_decomp (q : ℂ) (z : UqGl2Quot ℂ q) :
    ∃! p : TauCeti.UqSl2 q × TauCeti.UqSl2 q,
      z = tauCetiToUqGl2Quot q p.1 + tauCetiToUqGl2Quot q p.2 * quotMk q (k₁ q) := by
  refine ⟨((quotEquivCrossedExtension q z).fst, (quotEquivCrossedExtension q z).snd), ?_, ?_⟩
  · dsimp only
    rw [← quotEquivCrossedExtension_symm_apply, AlgEquiv.symm_apply_apply]
  · rintro ⟨a, b⟩ hab
    have h : (quotEquivCrossedExtension q).symm ⟨a, b⟩ = z := by
      rw [quotEquivCrossedExtension_symm_apply]
      exact hab.symm
    have h' := congrArg (quotEquivCrossedExtension q) h
    rw [AlgEquiv.apply_symm_apply] at h'
    exact Prod.ext (congrArg CrossedExtension.fst h') (congrArg CrossedExtension.snd h')

end CrossedProductInjectivity

end UqSl2Embedding

end UqGl2

end QuantumGroup
